/*
 * Pixels++ v0.1 Native Custody & Guarded Arena Closure Implementation
 *
 * Security invariants enforced in this translation unit:
 * - PXP-008: Page-aligned anonymous mmap flanked by PROT_NONE guard pages,
 *            MADV_DONTFORK, MADV_DONTDUMP, and mlock for all slot, scratch,
 *            and 1 MiB native operation stack regions.
 * - PXP-009: Checked RLIMIT_MEMLOCK preflight + fail-closed teardown on any
 *            mmap/mprotect/madvise/mlock failure before loading secrets.
 * - PXP-010: Per-slot explicit_bzero + volatile barrier + volatile readback
 *            verification on Punc and full arena teardown.
 * - PXP-022: Unbiased rejection scalar sampling from Linux getrandom()
 *            (EINTR/short-read safe, max 128 draws, immediate scratch wipe).
 * - PXP-030: CRYPTO-Q4 self-verification under locally pinned registered key
 *            before puncture/release; fences custody handle on fault.
 * - PXP-033: Per-handle mutex serialization and fork-child pointer dropping.
 * - ZERO raw fork() calls in this shipped translation unit.
 */

#define _GNU_SOURCE
#include "pixelspp_custody_ffi.h"

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <pthread.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/types.h>
#include <unistd.h>

#ifdef __linux__
#include <sys/prctl.h>
#include <sys/random.h>
#ifndef MADV_DONTFORK
#error "MADV_DONTFORK is required on Linux for guarded secret arenas"
#endif
#ifndef MADV_DONTDUMP
#error "MADV_DONTDUMP is required on Linux for guarded secret arenas"
#endif
#endif

/* -------------------------------------------------------------------------- */
/* Compile-time layout assertions                                             */
/* -------------------------------------------------------------------------- */

_Static_assert(offsetof(pxp_secret_slot_t, d0) == PXP_SLOT_OFFSET_D0, "d0 offset != 0");
_Static_assert(offsetof(pxp_secret_slot_t, d1) == PXP_SLOT_OFFSET_D1, "d1 offset != 288");
_Static_assert(offsetof(pxp_secret_slot_t, d2) == PXP_SLOT_OFFSET_D2, "d2 offset != 432");
_Static_assert(sizeof(pxp_secret_slot_t) == PXP_SLOT_STRIDE, "slot stride != 576");

/* -------------------------------------------------------------------------- */
/* Explicit zeroization & volatile readback verification                      */
/* -------------------------------------------------------------------------- */

void pxp_secure_zero(void *ptr, size_t len) {
    if (ptr == NULL || len == 0U) {
        return;
    }
#if defined(__STDC_VERSION__) && __STDC_VERSION__ >= 202311L
    memset_explicit(ptr, 0, len);
#elif (defined(__GLIBC__) && (__GLIBC__ > 2 || (__GLIBC__ == 2 && __GLIBC_MINOR__ >= 25))) || \
      defined(__OpenBSD__) || defined(__FreeBSD__) || defined(__NetBSD__)
    explicit_bzero(ptr, len);
#endif
    volatile unsigned char *p = (volatile unsigned char *)ptr;
    for (size_t i = 0U; i < len; ++i) {
        p[i] = 0U;
    }
#if defined(__GNUC__) || defined(__clang__)
    __asm__ __volatile__("" : : "r"(ptr) : "memory");
#endif
}

int pxp_volatile_is_all_zero(const void *ptr, size_t len) {
    if (ptr == NULL) {
        return 0;
    }
    const volatile unsigned char *p = (const volatile unsigned char *)ptr;
    unsigned char acc = 0U;
    for (size_t i = 0U; i < len; ++i) {
        acc |= p[i];
    }
#if defined(__GNUC__) || defined(__clang__)
    __asm__ __volatile__("" : : "r"(ptr) : "memory");
#endif
    return acc == 0U ? 1 : 0;
}

/* -------------------------------------------------------------------------- */
/* Target-specific guarded operation stack trampoline (x86_64 SysV ABI)       */
/* -------------------------------------------------------------------------- */

typedef void (*pxp_stack_fn_t)(void *arg);

#if defined(__x86_64__) && !defined(__SANITIZE_ADDRESS__)
extern void pxp_call_on_stack_x86_64(void *stack_top_16aligned,
                                     pxp_stack_fn_t fn,
                                     void *arg);

__asm__(
    ".pushsection .text.pxp_call_on_stack_x86_64,\"ax\",@progbits\n"
    ".p2align 4\n"
    ".type pxp_call_on_stack_x86_64, @function\n"
    "pxp_call_on_stack_x86_64:\n"
    "  pushq %rbp\n"
    "  movq  %rsp, %rbp\n"
    "  movq  %rdi, %rsp\n"
    "  movq  %rdx, %rdi\n"
    "  callq *%rsi\n"
    "  movq  %rbp, %rsp\n"
    "  popq  %rbp\n"
    "  ret\n"
    ".size pxp_call_on_stack_x86_64, .-pxp_call_on_stack_x86_64\n"
    ".popsection\n"
);
#endif

static void pxp_run_on_guarded_stack(pxp_arena_t *arena,
                                     pxp_stack_fn_t fn,
                                     void *arg) {
#if defined(__x86_64__) && !defined(__SANITIZE_ADDRESS__)
    uintptr_t top = (uintptr_t)(arena->op_stack.data_base + arena->op_stack.data_bytes);
    /* Stay strictly inside interior and preserve 16-byte SysV alignment before CALL */
    top = (top - 16U) & ~(uintptr_t)15U;
    pxp_call_on_stack_x86_64((void *)top, fn, arg);
#else
    /* Under ASan or non-x86_64 architectures, execute directly and still wipe op_stack */
    fn(arg);
#endif
    pxp_secure_zero(arena->op_stack.data_base, arena->op_stack.data_bytes);
}

/* -------------------------------------------------------------------------- */
/* Process-global memlock accounting & fork safety                            */
/* -------------------------------------------------------------------------- */

static pthread_mutex_t g_memlock_mu          = PTHREAD_MUTEX_INITIALIZER;
static pthread_once_t  g_custody_init_once   = PTHREAD_ONCE_INIT;
static size_t          g_tracked_locked_bytes = 0U;
static volatile pid_t  g_fork_epoch_pid       = 0;
static volatile int    g_custody_init_ok      = 0;

static void pxp_custody_atfork_child(void) {
    /*
     * Runs strictly in a forked child. Reset mutex and record new pid so any
     * inherited custody handles fail closed without touching parent MADV_DONTFORK
     * pages.
     */
    pthread_mutex_init(&g_memlock_mu, NULL);
    g_tracked_locked_bytes = 0U;
    g_fork_epoch_pid       = getpid();
}

static void pxp_custody_global_init(void) {
    g_fork_epoch_pid = getpid();
    if (pthread_atfork(NULL, NULL, pxp_custody_atfork_child) != 0) {
        g_custody_init_ok = 0;
        return;
    }
#if defined(__linux__) && !defined(__SANITIZE_ADDRESS__)
    /* Fail closed if disabling core dumps & unauthorized ptrace fails */
    if (prctl(PR_SET_DUMPABLE, 0, 0, 0, 0) != 0) {
        g_custody_init_ok = 0;
        return;
    }
#endif
    g_custody_init_ok = 1;
}

static int pxp_region_is_forked(const pxp_guarded_region_t *reg) {
    if (reg == NULL || reg->owner_pid <= 0) {
        return 1;
    }
    return ((pid_t)reg->owner_pid != getpid()) ? 1 : 0;
}

static size_t pxp_get_page_size(void) {
    long ps = sysconf(_SC_PAGESIZE);
    if (ps <= 0) {
        return 4096U;
    }
    size_t ups = (size_t)ps;
    if ((ups & (ups - 1U)) != 0U) {
        return 4096U;
    }
    return ups;
}

static int pxp_round_up_checked(size_t raw, size_t page_size, size_t *out) {
    if (page_size == 0U || (page_size & (page_size - 1U)) != 0U || out == NULL) {
        return 0;
    }
    if (raw == 0U) {
        *out = page_size;
        return 1;
    }
    if (raw > SIZE_MAX - (page_size - 1U)) {
        return 0;
    }
    *out = (raw + (page_size - 1U)) & ~(page_size - 1U);
    return 1;
}

static uint64_t pxp_read_proc_vmlck_bytes(void) {
#ifdef __linux__
    FILE *fp = fopen("/proc/self/status", "r");
    if (fp == NULL) {
        return 0ULL;
    }
    char line[256];
    uint64_t kb = 0ULL;
    while (fgets(line, sizeof(line), fp) != NULL) {
        if (strncmp(line, "VmLck:", 6U) == 0) {
            unsigned long long val = 0ULL;
            if (sscanf(line + 6U, "%llu", &val) == 1) {
                kb = (uint64_t)val;
            }
            break;
        }
    }
    fclose(fp);
    if (kb > UINT64_MAX / 1024ULL) {
        return UINT64_MAX;
    }
    return kb * 1024ULL;
#else
    return 0ULL;
#endif
}

static pxp_status pxp_memlock_preflight_locked(size_t needed_bytes,
                                               uint64_t *out_rlim_cur,
                                               uint64_t *out_rlim_max,
                                               uint64_t *out_current_locked) {
    struct rlimit rl;
    if (getrlimit(RLIMIT_MEMLOCK, &rl) != 0) {
        return PXP_RESOURCE;
    }

    uint64_t proc_locked = pxp_read_proc_vmlck_bytes();
    uint64_t current_locked = proc_locked > (uint64_t)g_tracked_locked_bytes
                                  ? proc_locked
                                  : (uint64_t)g_tracked_locked_bytes;

    if (out_rlim_cur != NULL) {
        *out_rlim_cur = (rl.rlim_cur == RLIM_INFINITY) ? UINT64_MAX : (uint64_t)rl.rlim_cur;
    }
    if (out_rlim_max != NULL) {
        *out_rlim_max = (rl.rlim_max == RLIM_INFINITY) ? UINT64_MAX : (uint64_t)rl.rlim_max;
    }
    if (out_current_locked != NULL) {
        *out_current_locked = current_locked;
    }

    if (rl.rlim_cur != RLIM_INFINITY) {
        uint64_t limit = (uint64_t)rl.rlim_cur;
        uint64_t need  = (uint64_t)needed_bytes;
        if (need > limit || current_locked > limit - need) {
            return PXP_RESOURCE;
        }
    }
    return PXP_OK;
}

pxp_status pxp_arena_memlock_preflight(size_t needed_bytes,
                                       uint64_t *out_rlim_cur,
                                       uint64_t *out_current_locked) {
    pthread_once(&g_custody_init_once, pxp_custody_global_init);
    if (!g_custody_init_ok) {
        return PXP_RESOURCE;
    }
    pthread_mutex_lock(&g_memlock_mu);
    pxp_status st = pxp_memlock_preflight_locked(needed_bytes, out_rlim_cur, NULL,
                                                 out_current_locked);
    pthread_mutex_unlock(&g_memlock_mu);
    return st;
}

/* -------------------------------------------------------------------------- */
/* Guarded region allocation & teardown                                       */
/* -------------------------------------------------------------------------- */

static pxp_status guarded_region_alloc_locked(pxp_guarded_region_t *reg,
                                              size_t raw_bytes,
                                              size_t page_size) {
    memset(reg, 0, sizeof(*reg));

    size_t data_bytes = 0U;
    if (!pxp_round_up_checked(raw_bytes, page_size, &data_bytes)) {
        return PXP_RESOURCE;
    }
    if (data_bytes > SIZE_MAX - (2U * page_size)) {
        return PXP_RESOURCE;
    }
    size_t total_bytes = data_bytes + 2U * page_size;

    void *mapped = mmap(NULL, total_bytes, PROT_NONE,
                        MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mapped == MAP_FAILED) {
        reg->state = -1;
        return PXP_RESOURCE;
    }

    uint8_t *base = (uint8_t *)mapped;
    uint8_t *data = base + page_size;

    if ((((uintptr_t)data & (page_size - 1U)) != 0U) ||
        mprotect(data, data_bytes, PROT_READ | PROT_WRITE) != 0) {
        (void)munmap(base, total_bytes);
        reg->state = -1;
        return PXP_RESOURCE;
    }

    uint32_t flags = PXP_ARENA_FLAG_PAGE_ALIGNED | PXP_ARENA_FLAG_GUARD_PAGES;

#ifdef __linux__
    /* Fail closed if either MADV_DONTFORK or MADV_DONTDUMP fails */
    if (madvise(data, data_bytes, MADV_DONTFORK) != 0 ||
        madvise(data, data_bytes, MADV_DONTDUMP) != 0) {
        (void)munmap(base, total_bytes);
        reg->state = -1;
        return PXP_RESOURCE;
    }
    flags |= PXP_ARENA_FLAG_DONTFORK | PXP_ARENA_FLAG_DONTDUMP;
#endif

    /* Fail closed if mlock fails */
    if (mlock(data, data_bytes) != 0) {
        pxp_secure_zero(data, data_bytes);
        (void)munmap(base, total_bytes);
        reg->state = -1;
        return PXP_RESOURCE;
    }
    flags |= PXP_ARENA_FLAG_MLOCKED;

    pxp_secure_zero(data, data_bytes);

    reg->mmap_base    = base;
    reg->data_base    = data;
    reg->data_bytes   = data_bytes;
    reg->total_bytes  = total_bytes;
    reg->page_size    = page_size;
    reg->policy_flags = flags;
    reg->mlocked      = 1;
    reg->state        = 1;
    reg->owner_pid    = (int64_t)getpid();

    g_tracked_locked_bytes += data_bytes;
    return PXP_OK;
}

static int guarded_region_destroy_locked(pxp_guarded_region_t *reg) {
    if (reg == NULL || reg->state != 1 || reg->mmap_base == NULL) {
        return 1;
    }
    if (pxp_region_is_forked(reg)) {
        /* Never dereference or unmap parent MADV_DONTFORK range in child */
        memset(reg, 0, sizeof(*reg));
        reg->state = -1;
        return 0;
    }

    pxp_secure_zero(reg->data_base, reg->data_bytes);
    int teardown_ok = pxp_volatile_is_all_zero(reg->data_base, reg->data_bytes);

    if (reg->mlocked) {
        if (munlock(reg->data_base, reg->data_bytes) != 0) {
            teardown_ok = 0;
        } else {
            if (g_tracked_locked_bytes >= reg->data_bytes) {
                g_tracked_locked_bytes -= reg->data_bytes;
            } else {
                g_tracked_locked_bytes = 0U;
            }
        }
    }
    if (munmap(reg->mmap_base, reg->total_bytes) != 0) {
        teardown_ok = 0;
    }
    pxp_secure_zero(reg, sizeof(*reg));
    return teardown_ok;
}

pxp_status pxp_arena_create(uint32_t ell, pxp_arena_t **out_arena) {
    if (out_arena == NULL) {
        return PXP_INVALID;
    }
    *out_arena = NULL;
    if (ell == 0U || ell > PXP_MAX_ELL) {
        return PXP_INVALID;
    }

    pthread_once(&g_custody_init_once, pxp_custody_global_init);
    if (!g_custody_init_ok) {
        return PXP_RESOURCE;
    }

    size_t page_size = pxp_get_page_size();
    size_t slots_raw = 0U;
    if (__builtin_mul_overflow((size_t)ell, (size_t)PXP_SLOT_STRIDE, &slots_raw)) {
        return PXP_RESOURCE;
    }

    size_t slots_rounded = 0U, scratch_rounded = 0U, stack_rounded = 0U;
    if (!pxp_round_up_checked(slots_raw, page_size, &slots_rounded) ||
        !pxp_round_up_checked(PXP_SCRATCH_MIN_BYTES, page_size, &scratch_rounded) ||
        !pxp_round_up_checked(PXP_OP_STACK_BYTES, page_size, &stack_rounded)) {
        return PXP_RESOURCE;
    }

    if (slots_rounded > SIZE_MAX - scratch_rounded ||
        slots_rounded + scratch_rounded > SIZE_MAX - stack_rounded) {
        return PXP_RESOURCE;
    }
    size_t total_lock_needed = slots_rounded + scratch_rounded + stack_rounded;

    pxp_arena_t *arena = (pxp_arena_t *)calloc(1U, sizeof(pxp_arena_t));
    if (arena == NULL) {
        return PXP_RESOURCE;
    }
    arena->ell = ell;

    pthread_mutex_lock(&g_memlock_mu);

    pxp_status st = pxp_memlock_preflight_locked(total_lock_needed, NULL, NULL, NULL);
    if (st != PXP_OK) {
        pthread_mutex_unlock(&g_memlock_mu);
        free(arena);
        return PXP_RESOURCE;
    }

    if ((st = guarded_region_alloc_locked(&arena->slots, slots_raw, page_size)) != PXP_OK ||
        (st = guarded_region_alloc_locked(&arena->scratch, PXP_SCRATCH_MIN_BYTES, page_size)) != PXP_OK ||
        (st = guarded_region_alloc_locked(&arena->op_stack, PXP_OP_STACK_BYTES, page_size)) != PXP_OK) {
        (void)guarded_region_destroy_locked(&arena->op_stack);
        (void)guarded_region_destroy_locked(&arena->scratch);
        (void)guarded_region_destroy_locked(&arena->slots);
        pthread_mutex_unlock(&g_memlock_mu);
        free(arena);
        return PXP_RESOURCE;
    }

    arena->policy_flags = (arena->slots.policy_flags &
                           arena->scratch.policy_flags &
                           arena->op_stack.policy_flags);
#if defined(__x86_64__) && !defined(__SANITIZE_ADDRESS__)
    arena->policy_flags |= PXP_ARENA_FLAG_STACK_GUARD;
#endif

    pthread_mutex_unlock(&g_memlock_mu);

    *out_arena = arena;
    return PXP_OK;
}

pxp_status pxp_arena_wipe_slot(pxp_arena_t *arena, uint32_t slot_index) {
    if (arena == NULL || slot_index >= arena->ell) {
        return PXP_INVALID;
    }
    if (pxp_region_is_forked(&arena->slots) || arena->slots.state != 1) {
        return PXP_FENCED;
    }
    uint8_t *slot_ptr = arena->slots.data_base + (size_t)slot_index * PXP_SLOT_STRIDE;
    pxp_secure_zero(slot_ptr, PXP_SLOT_STRIDE);
    if (!pxp_volatile_is_all_zero(slot_ptr, PXP_SLOT_STRIDE)) {
        return PXP_CRYPTO_FAULT;
    }
    return PXP_OK;
}

int pxp_arena_verify_slot_zero(const pxp_arena_t *arena, uint32_t slot_index) {
    if (arena == NULL || slot_index >= arena->ell ||
        pxp_region_is_forked(&arena->slots) || arena->slots.state != 1) {
        return 0;
    }
    const uint8_t *slot_ptr = arena->slots.data_base + (size_t)slot_index * PXP_SLOT_STRIDE;
    return pxp_volatile_is_all_zero(slot_ptr, PXP_SLOT_STRIDE);
}

int pxp_arena_destroy(pxp_arena_t *arena) {
    if (arena == NULL) {
        return 1;
    }
    pthread_mutex_lock(&g_memlock_mu);
    int z1 = guarded_region_destroy_locked(&arena->op_stack);
    int z2 = guarded_region_destroy_locked(&arena->scratch);
    int z3 = guarded_region_destroy_locked(&arena->slots);
    pthread_mutex_unlock(&g_memlock_mu);
    pxp_secure_zero(arena, sizeof(*arena));
    free(arena);
    return (z1 && z2 && z3) ? 1 : 0;
}

/* -------------------------------------------------------------------------- */
/* System CSPRNG & unbiased scalar rejection sampling (PXP-022)               */
/* -------------------------------------------------------------------------- */

pxp_status pxp_csprng_bytes(uint8_t *out, size_t len) {
    if (len == 0U) {
        return PXP_OK;
    }
    if (out == NULL) {
        return PXP_INVALID;
    }

    size_t got = 0U;
    while (got < len) {
#ifdef __linux__
        ssize_t n = getrandom(out + got, len - got, 0U);
        if (n > 0) {
            got += (size_t)n;
            continue;
        }
        if (n < 0 && errno == EINTR) {
            continue;
        }
        if (n < 0 && errno != ENOSYS) {
            pxp_secure_zero(out, len);
            return PXP_ENTROPY;
        }
#endif
        /* Fallback only if getrandom() is unavailable (ENOSYS) */
        int fd = open("/dev/urandom", O_RDONLY | O_CLOEXEC);
        if (fd < 0) {
            pxp_secure_zero(out, len);
            return PXP_ENTROPY;
        }
        while (got < len) {
            ssize_t r = read(fd, out + got, len - got);
            if (r > 0) {
                got += (size_t)r;
                continue;
            }
            if (r < 0 && errno == EINTR) {
                continue;
            }
            close(fd);
            pxp_secure_zero(out, len);
            return PXP_ENTROPY;
        }
        close(fd);
    }
    return PXP_OK;
}

pxp_status pxp_csprng_scalar_nonzero(blst_scalar *out) {
    if (out == NULL) {
        return PXP_INVALID;
    }
    uint8_t draw[32];
    blst_scalar candidate;

    for (uint32_t attempt = 0U; attempt < PXP_MAX_HASH_DRAWS; ++attempt) {
        pxp_status st = pxp_csprng_bytes(draw, sizeof(draw));
        if (st != PXP_OK) {
            pxp_secure_zero(draw, sizeof(draw));
            pxp_secure_zero(&candidate, sizeof(candidate));
            return PXP_ENTROPY;
        }
        blst_scalar_from_bendian(&candidate, draw);
        pxp_secure_zero(draw, sizeof(draw));

        /* Unbiased rejection of 0 and values >= r */
        if (blst_sk_check(&candidate)) {
            *out = candidate;
            pxp_secure_zero(&candidate, sizeof(candidate));
            return PXP_OK;
        }
        pxp_secure_zero(&candidate, sizeof(candidate));
    }

    pxp_secure_zero(draw, sizeof(draw));
    pxp_secure_zero(&candidate, sizeof(candidate));
    return PXP_ENTROPY;
}

/* -------------------------------------------------------------------------- */
/* Custody handle (`pxp_custody`) & Guarded-Stack KeyGen / Sign / Punc        */
/* -------------------------------------------------------------------------- */

/* Layout placed strictly inside arena->scratch (locked, guarded, DONTFORK) */
typedef struct {
    blst_scalar x;
    blst_scalar rho;
    blst_scalar eta;
    blst_scalar s_h1;
    blst_scalar s_h3;
    blst_p1     xh;
    blst_p1     h2_pk;
    blst_p1     pop_proj;
    blst_p1     tmp_g1_a;
    blst_p1     tmp_g1_b;
    blst_p1     F_proj;
    blst_p1     s1_proj;
    blst_p2     pk_proj;
    blst_p2     s2_proj;
    blst_p1_affine F_aff;
    blst_p1_affine s1_aff;
    blst_p2_affine s2_aff;
    uint8_t     reg_buf[PXP_REG_LEN];
    uint8_t     share_buf[PXP_SHARE_LEN];
    /* Guarded-arena sealing/unsealing workspace (NEVER on caller stack) */
    pxp_sha256_ctx_t hmac_ctx;
    uint8_t     seal_kek[PXP_SEAL_KEY_LEN];
    uint8_t     seal_kenc[32];
    uint8_t     seal_kmac[32];
    uint8_t     seal_nonce[PXP_SEAL_NONCE_LEN];
    uint8_t     seal_slot_pt[PXP_SEAL_SLOT_LEN];
    uint8_t     seal_ks[32];
    uint8_t     seal_mac_calc[PXP_SEAL_MAC_LEN];
    uint8_t     hmac_ipad[64];
    uint8_t     hmac_opad[64];
    uint8_t     hmac_inner[32];
    blst_p2     unseal_d0;
    blst_p1     unseal_d1;
    blst_p1     unseal_d2;
} pxp_guarded_scratch_t;

_Static_assert(sizeof(pxp_guarded_scratch_t) <= PXP_SCRATCH_MIN_BYTES,
               "pxp_guarded_scratch_t exceeds guarded scratch region");

struct pxp_custody {
    pthread_mutex_t  mu;
    int              active;        /* 0=inactive (provisioned), 1=active, 2=retired */
    int              fenced;        /* 1=permanently fenced on error/fault */
    int              allow_profile_ell;
    int64_t          owner_pid;
    uint8_t          params_raw[PXP_PARAMS_LEN];
    pxp_pub_params_t pp;
    pxp_public      *pub_ctx;       /* bound authenticated roster (when active) */
    uint16_t         member_index;
    uint8_t          pk_comp[PXP_PK_LEN];
    uint8_t          pop_comp[PXP_POP_LEN];
    blst_p2_affine   pk_aff;
    pxp_arena_t     *arena;
    uint8_t         *bitmap;        /* ceil(ell / 8) bits, LSB-first */
    size_t           bitmap_bytes;
    uint32_t         burn_count;
    uint32_t         occupied_count;
    int              has_pending_sign;
    uint32_t         pending_positions[PXP_MAX_K];
    uint8_t          pending_tag_digest[32];
};

static uint16_t custody_read_be16(const uint8_t *p) {
    return (uint16_t)(((uint16_t)p[0] << 8) | (uint16_t)p[1]);
}

static uint32_t custody_read_be32(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
           ((uint32_t)p[2] << 8)  | (uint32_t)p[3];
}

static void custody_write_be16(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v >> 8);
    p[1] = (uint8_t)(v & 0xFFU);
}

static void custody_write_be32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v >> 24);
    p[1] = (uint8_t)((v >> 16) & 0xFFU);
    p[2] = (uint8_t)((v >> 8) & 0xFFU);
    p[3] = (uint8_t)(v & 0xFFU);
}

static void custody_write_be64(uint8_t *p, uint64_t v) {
    custody_write_be32(p, (uint32_t)(v >> 32));
    custody_write_be32(p + 4U, (uint32_t)(v & 0xFFFFFFFFULL));
}

static int pxp_custody_ranges_overlap(const void *a, size_t alen,
                                      const void *b, size_t blen) {
    if (a == NULL || b == NULL || alen == 0U || blen == 0U) {
        return 0;
    }
    uintptr_t a0 = (uintptr_t)a;
    uintptr_t b0 = (uintptr_t)b;
    if (a0 > UINTPTR_MAX - alen || b0 > UINTPTR_MAX - blen) {
        return 1;
    }
    uintptr_t a1 = a0 + alen;
    uintptr_t b1 = b0 + blen;
    return (a0 < b1 && b0 < a1) ? 1 : 0;
}

static int pxp_ct_eq32(const uint8_t a[32], const uint8_t b[32]) {
    uint8_t diff = 0U;
    for (size_t i = 0U; i < 32U; ++i) {
        diff |= (uint8_t)(a[i] ^ b[i]);
    }
    return diff == 0U ? 1 : 0;
}

static inline int bitmap_get(const uint8_t *bm, uint32_t pos) {
    return (bm[pos >> 3] >> (pos & 7U)) & 1U;
}

static inline void bitmap_set(uint8_t *bm, uint32_t pos) {
    bm[pos >> 3] |= (uint8_t)(1U << (pos & 7U));
}

static int custody_is_forked(const pxp_custody *ctx) {
    if (ctx == NULL || ctx->owner_pid <= 0 || ctx->arena == NULL) {
        return 1;
    }
    return ((pid_t)ctx->owner_pid != getpid() ||
            pxp_region_is_forked(&ctx->arena->slots)) ? 1 : 0;
}

/* Guarded-stack worker for KeyGen */
typedef struct {
    pxp_custody *ctx;
    pxp_status   status;
} pxp_keygen_args_t;

static void pxp_keygen_on_stack(void *raw_arg) {
    pxp_keygen_args_t *ka = (pxp_keygen_args_t *)raw_arg;
    pxp_custody *ctx = ka->ctx;
    pxp_guarded_scratch_t *sc = (pxp_guarded_scratch_t *)ctx->arena->scratch.data_base;
    pxp_secret_slot_t *slots = (pxp_secret_slot_t *)ctx->arena->slots.data_base;

    pxp_secure_zero(sc, sizeof(*sc));

    /* 1. Sample fresh nonzero secret scalar x */
    pxp_status st = pxp_csprng_scalar_nonzero(&sc->x);
    if (st != PXP_OK) {
        pxp_secure_zero(sc, sizeof(*sc));
        ka->status = st;
        return;
    }

    /* 2. pk = [x]g2 */
    blst_p2_mult(&sc->pk_proj, blst_p2_generator(), sc->x.b, 255U);
    if (blst_p2_is_inf(&sc->pk_proj) || !blst_p2_in_g2(&sc->pk_proj)) {
        pxp_secure_zero(sc, sizeof(*sc));
        ka->status = PXP_CRYPTO_FAULT;
        return;
    }
    blst_p2_compress(sc->reg_buf, &sc->pk_proj);

    /* 3. pop = [x] H_2(ppid || compressed_pk) */
    st = pxp_pub_h2(ctx->pp.ppid, sc->reg_buf, &sc->h2_pk);
    if (st != PXP_OK) {
        pxp_secure_zero(sc, sizeof(*sc));
        ka->status = st;
        return;
    }
    blst_p1_mult(&sc->pop_proj, &sc->h2_pk, sc->x.b, 255U);
    if (blst_p1_is_inf(&sc->pop_proj) || !blst_p1_in_g1(&sc->pop_proj)) {
        pxp_secure_zero(sc, sizeof(*sc));
        ka->status = PXP_CRYPTO_FAULT;
        return;
    }
    blst_p1_compress(sc->reg_buf + PXP_PK_LEN, &sc->pop_proj);

    /* Self-verify KeyVerify(pk, pop) */
    st = pxp_pub_key_verify_raw(ctx->pp.ppid, sc->reg_buf, sc->reg_buf + PXP_PK_LEN);
    if (st != PXP_OK) {
        pxp_secure_zero(sc, sizeof(*sc));
        ka->status = PXP_CRYPTO_FAULT;
        return;
    }

    /* 4. Precompute xh = [x] h, then immediately erase x */
    blst_p1_mult(&sc->xh, &ctx->pp.h, sc->x.b, 255U);
    pxp_secure_zero(&sc->x, sizeof(sc->x));
    if (blst_p1_is_inf(&sc->xh)) {
        pxp_secure_zero(sc, sizeof(*sc));
        ka->status = PXP_CRYPTO_FAULT;
        return;
    }

    /* 5. Generate ell independent triples D[l] directly in guarded mlock arena */
    for (uint32_t l = 0U; l < ctx->pp.ell; ++l) {
        st = pxp_csprng_scalar_nonzero(&sc->rho);
        if (st != PXP_OK) {
            pxp_secure_zero(slots, (size_t)ctx->pp.ell * PXP_SLOT_STRIDE);
            pxp_secure_zero(sc, sizeof(*sc));
            ka->status = st;
            return;
        }
        st = pxp_pub_h1(ctx->pp.ppid, l, &sc->s_h1);
        if (st != PXP_OK) {
            pxp_secure_zero(slots, (size_t)ctx->pp.ell * PXP_SLOT_STRIDE);
            pxp_secure_zero(sc, sizeof(*sc));
            ka->status = st;
            return;
        }

        /* D[l].0 = [rho_l] g2 */
        blst_p2_mult(&slots[l].d0, blst_p2_generator(), sc->rho.b, 255U);
        /* D[l].1 = [rho_l] h2 */
        blst_p1_mult(&slots[l].d1, &ctx->pp.h2, sc->rho.b, 255U);
        /* D[l].2 = [x]h + [rho_l] (h0 + [H1(l)] h1) */
        blst_p1_mult(&sc->tmp_g1_a, &ctx->pp.h1, sc->s_h1.b, 255U);
        blst_p1_add_or_double(&sc->tmp_g1_b, &ctx->pp.h0, &sc->tmp_g1_a);
        blst_p1_mult(&sc->tmp_g1_a, &sc->tmp_g1_b, sc->rho.b, 255U);
        blst_p1_add_or_double(&slots[l].d2, &sc->xh, &sc->tmp_g1_a);

        /* Erase per-slot rho_l immediately */
        pxp_secure_zero(&sc->rho, sizeof(sc->rho));

        if (blst_p2_is_inf(&slots[l].d0) || blst_p1_is_inf(&slots[l].d1) ||
            blst_p1_is_inf(&slots[l].d2)) {
            pxp_secure_zero(slots, (size_t)ctx->pp.ell * PXP_SLOT_STRIDE);
            pxp_secure_zero(sc, sizeof(*sc));
            ka->status = PXP_CRYPTO_FAULT;
            return;
        }
    }

    /* 6. Record public pk/pop & affine pk on context; erase xh and all scratch */
    memcpy(ctx->pk_comp, sc->reg_buf, PXP_PK_LEN);
    memcpy(ctx->pop_comp, sc->reg_buf + PXP_PK_LEN, PXP_POP_LEN);
    blst_p2_to_affine(&ctx->pk_aff, &sc->pk_proj);

    pxp_secure_zero(sc, sizeof(*sc));
    ka->status = PXP_OK;
}

/* Guarded-stack worker for Sign + CRYPTO-Q4 self-verification */
typedef struct {
    pxp_custody   *ctx;
    const uint8_t *message;
    size_t         message_len;
    uint32_t       pos_l;
    uint8_t        omega;
    uint8_t        share_out[PXP_SHARE_LEN];
    pxp_status     status;
} pxp_sign_args_t;

static void pxp_sign_on_stack(void *raw_arg) {
    pxp_sign_args_t *sa = (pxp_sign_args_t *)raw_arg;
    pxp_custody *ctx = sa->ctx;
    pxp_guarded_scratch_t *sc = (pxp_guarded_scratch_t *)ctx->arena->scratch.data_base;
    const pxp_secret_slot_t *slots = (const pxp_secret_slot_t *)ctx->arena->slots.data_base;
    const pxp_secret_slot_t *slot  = &slots[sa->pos_l];

    pxp_secure_zero(sc, sizeof(*sc));

    /* 1. Compute H3(m) and F = h0 + [H1(l)]h1 + [H3(m)]h2 */
    pxp_status st = pxp_pub_h3(sa->message, sa->message_len, &sc->s_h3);
    if (st != PXP_OK) {
        pxp_secure_zero(sc, sizeof(*sc));
        sa->status = st;
        return;
    }
    st = pxp_pub_compute_F(&ctx->pp, sa->pos_l, sa->message, sa->message_len, &sc->F_proj);
    if (st != PXP_OK || blst_p1_is_inf(&sc->F_proj)) {
        pxp_secure_zero(sc, sizeof(*sc));
        sa->status = PXP_CRYPTO_FAULT;
        return;
    }

    /* 2. Sample fresh nonzero signing randomness eta from system CSPRNG */
    st = pxp_csprng_scalar_nonzero(&sc->eta);
    if (st != PXP_OK) {
        pxp_secure_zero(sc, sizeof(*sc));
        sa->status = PXP_ENTROPY;
        return;
    }

    /* 3. S1 = D[l].2 + [H3(m)] D[l].1 + [eta] F ; S2 = D[l].0 + [eta] g2 */
    blst_p1_mult(&sc->tmp_g1_a, &slot->d1, sc->s_h3.b, 255U);
    blst_p1_add_or_double(&sc->s1_proj, &slot->d2, &sc->tmp_g1_a);
    blst_p1_mult(&sc->tmp_g1_b, &sc->F_proj, sc->eta.b, 255U);
    blst_p1_add_or_double(&sc->s1_proj, &sc->s1_proj, &sc->tmp_g1_b);

    blst_p2_mult(&sc->s2_proj, blst_p2_generator(), sc->eta.b, 255U);
    blst_p2_add_or_double(&sc->s2_proj, &slot->d0, &sc->s2_proj);

    /* Immediately erase signing randomness eta */
    pxp_secure_zero(&sc->eta, sizeof(sc->eta));

    /* Reject identities in S1, S2 */
    if (blst_p1_is_inf(&sc->s1_proj) || blst_p2_is_inf(&sc->s2_proj) ||
        !blst_p1_in_g1(&sc->s1_proj) || !blst_p2_in_g2(&sc->s2_proj)) {
        pxp_secure_zero(sc, sizeof(*sc));
        sa->status = PXP_CRYPTO_FAULT;
        return;
    }

    /* 4. CRYPTO-Q4 Mandatory Self-Verification before puncture/release (PXP-030) */
    blst_p1_to_affine(&sc->F_aff, &sc->F_proj);
    blst_p1_to_affine(&sc->s1_aff, &sc->s1_proj);
    blst_p2_to_affine(&sc->s2_aff, &sc->s2_proj);

    if (pxp_pub_verify_pairing(&ctx->pp, &ctx->pk_aff,
                               &sc->s1_aff, &sc->s2_aff, &sc->F_aff) != PXP_OK) {
        pxp_secure_zero(sc, sizeof(*sc));
        sa->status = PXP_CRYPTO_FAULT;
        return;
    }

    /* 5. Format canonical 183-byte share "PXS1" into guarded scratch then candidate buf */
    memcpy(sc->share_buf, "PXS1", 4U);
    memcpy(sc->share_buf + 4U, ctx->pp.ppid, 32U);
    sc->share_buf[36U] = (uint8_t)(ctx->member_index >> 8);
    sc->share_buf[37U] = (uint8_t)(ctx->member_index & 0xFFU);
    blst_p1_compress(sc->share_buf + 38U, &sc->s1_proj);
    blst_p2_compress(sc->share_buf + 86U, &sc->s2_proj);
    sc->share_buf[182U] = sa->omega;

    memcpy(sa->share_out, sc->share_buf, PXP_SHARE_LEN);
    pxp_secure_zero(sc, sizeof(*sc));
    sa->status = PXP_OK;
}

static pxp_status punc_positions_locked(pxp_custody *ctx,
                                        const uint32_t positions[PXP_MAX_K]) {
    uint32_t newly_marked = 0U;
    uint8_t seen_pos[PXP_MAX_K];
    memset(seen_pos, 0, sizeof(seen_pos));

    for (uint8_t j = 0U; j < ctx->pp.k; ++j) {
        uint32_t p = positions[j];
        if (p >= ctx->pp.ell) {
            ctx->fenced = 1;
            return PXP_CRYPTO_FAULT;
        }
        int dup = 0;
        for (uint8_t i = 0U; i < j; ++i) {
            if (positions[i] == p) {
                dup = 1;
                break;
            }
        }
        if (!dup && !bitmap_get(ctx->bitmap, p)) {
            newly_marked++;
        }
    }

    for (uint8_t j = 0U; j < ctx->pp.k; ++j) {
        uint32_t p = positions[j];
        bitmap_set(ctx->bitmap, p);
        pxp_status st = pxp_arena_wipe_slot(ctx->arena, p);
        if (st != PXP_OK) {
            ctx->fenced = 1;
            return PXP_CRYPTO_FAULT;
        }
    }

    ctx->occupied_count += newly_marked;
    ctx->burn_count += 1U;
    return PXP_OK;
}

/* -------------------------------------------------------------------------- */
/* Canonical C11 ABI Custody Entry Points                                     */
/* -------------------------------------------------------------------------- */

pxp_status pxp_custody_provision(const pxp_admission *setup,
                                 uint8_t *reg, size_t reg_len,
                                 pxp_custody **out) {
    if (out != NULL) {
        *out = NULL;
    }
    if (setup == NULL || reg == NULL || out == NULL ||
        setup->kind != PXP_ADMIT_SETUP || reg_len != PXP_REG_LEN ||
        setup->params == NULL || setup->params_len != PXP_PARAMS_LEN) {
        return PXP_INVALID;
    }

    pthread_once(&g_custody_init_once, pxp_custody_global_init);
    if (!g_custody_init_ok) {
        return PXP_RESOURCE;
    }

    pxp_pub_params_t pp;
    pxp_status st = setup->allow_profile_ell
                        ? pxp_pub_setup_profile(setup->params, setup->params_len, &pp)
                        : pxp_pub_setup(setup->params, setup->params_len, &pp);
    if (st != PXP_OK) {
        return st;
    }

    pxp_custody *ctx = (pxp_custody *)calloc(1U, sizeof(pxp_custody));
    if (ctx == NULL) {
        return PXP_RESOURCE;
    }
    pthread_mutex_init(&ctx->mu, NULL);
    ctx->pp                = pp;
    ctx->allow_profile_ell = setup->allow_profile_ell ? 1 : 0;
    memcpy(ctx->params_raw, setup->params, PXP_PARAMS_LEN);
    ctx->member_index      = setup->member_index;
    ctx->owner_pid         = (int64_t)getpid();
    ctx->bitmap_bytes      = ((size_t)pp.ell + 7U) >> 3;
    ctx->bitmap            = (uint8_t *)calloc(1U, ctx->bitmap_bytes);
    if (ctx->bitmap == NULL) {
        pthread_mutex_destroy(&ctx->mu);
        free(ctx);
        return PXP_RESOURCE;
    }

    st = pxp_arena_create(pp.ell, &ctx->arena);
    if (st != PXP_OK) {
        free(ctx->bitmap);
        pthread_mutex_destroy(&ctx->mu);
        free(ctx);
        return st;
    }

    pxp_keygen_args_t ka;
    ka.ctx    = ctx;
    ka.status = PXP_CRYPTO_FAULT;
    pxp_run_on_guarded_stack(ctx->arena, pxp_keygen_on_stack, &ka);
    if (ka.status != PXP_OK) {
        (void)pxp_arena_destroy(ctx->arena);
        free(ctx->bitmap);
        pthread_mutex_destroy(&ctx->mu);
        free(ctx);
        return ka.status;
    }

    /* Copy registration bytes ONLY after KeyGen & self-KeyVerify succeeded */
    memcpy(reg, ctx->pk_comp, PXP_PK_LEN);
    memcpy(reg + PXP_PK_LEN, ctx->pop_comp, PXP_POP_LEN);

    ctx->active = 0; /* Provisioning returns inactive handle until activation */
    *out = ctx;
    return PXP_OK;
}

/* -------------------------------------------------------------------------- */
/* Guarded-Arena Authenticated Sealing & Unsealing ("PXSS" v1)                */
/* -------------------------------------------------------------------------- */

static const uint8_t PXP_SEAL_MAGIC[4]  = { 'P', 'X', 'S', 'S' };
static const uint8_t PXP_DST_SEAL_ENC[] = "PXP-SEAL-ENC-v1";
static const uint8_t PXP_DST_SEAL_MAC[] = "PXP-SEAL-MAC-v1";
static const uint8_t PXP_DST_SEAL_CTR[] = "PXP-SEAL-CTR-v1";

static void pxp_hmac_init_sc(pxp_guarded_scratch_t *sc, const uint8_t key32[32]) {
    memset(sc->hmac_ipad, 0x36, 64U);
    memset(sc->hmac_opad, 0x5C, 64U);
    for (size_t i = 0U; i < 32U; ++i) {
        sc->hmac_ipad[i] ^= key32[i];
        sc->hmac_opad[i] ^= key32[i];
    }
    pxp_pub_sha256_init(&sc->hmac_ctx);
    pxp_pub_sha256_update(&sc->hmac_ctx, sc->hmac_ipad, 64U);
}

static void pxp_hmac_final_sc(pxp_guarded_scratch_t *sc, uint8_t out32[32]) {
    pxp_pub_sha256_final(&sc->hmac_ctx, sc->hmac_inner);
    pxp_pub_sha256_init(&sc->hmac_ctx);
    pxp_pub_sha256_update(&sc->hmac_ctx, sc->hmac_opad, 64U);
    pxp_pub_sha256_update(&sc->hmac_ctx, sc->hmac_inner, 32U);
    pxp_pub_sha256_final(&sc->hmac_ctx, out32);
}

static void pxp_seal_derive_keys_sc(pxp_guarded_scratch_t *sc, const uint8_t ppid[32]) {
    pxp_hmac_init_sc(sc, sc->seal_kek);
    pxp_pub_sha256_update(&sc->hmac_ctx, PXP_DST_SEAL_ENC, sizeof(PXP_DST_SEAL_ENC) - 1U);
    pxp_pub_sha256_update(&sc->hmac_ctx, sc->seal_nonce, PXP_SEAL_NONCE_LEN);
    pxp_pub_sha256_update(&sc->hmac_ctx, ppid, PXP_PPID_LEN);
    pxp_hmac_final_sc(sc, sc->seal_kenc);

    pxp_hmac_init_sc(sc, sc->seal_kek);
    pxp_pub_sha256_update(&sc->hmac_ctx, PXP_DST_SEAL_MAC, sizeof(PXP_DST_SEAL_MAC) - 1U);
    pxp_pub_sha256_update(&sc->hmac_ctx, sc->seal_nonce, PXP_SEAL_NONCE_LEN);
    pxp_pub_sha256_update(&sc->hmac_ctx, ppid, PXP_PPID_LEN);
    pxp_hmac_final_sc(sc, sc->seal_kmac);
}

static void pxp_seal_keystream_block_sc(pxp_guarded_scratch_t *sc,
                                        uint32_t slot_idx, uint32_t blk_idx) {
    uint8_t ctr[8];
    custody_write_be32(ctr, slot_idx);
    custody_write_be32(ctr + 4U, blk_idx);
    pxp_pub_sha256_init(&sc->hmac_ctx);
    pxp_pub_sha256_update(&sc->hmac_ctx, PXP_DST_SEAL_CTR, sizeof(PXP_DST_SEAL_CTR) - 1U);
    pxp_pub_sha256_update(&sc->hmac_ctx, sc->seal_kenc, 32U);
    pxp_pub_sha256_update(&sc->hmac_ctx, sc->seal_nonce, PXP_SEAL_NONCE_LEN);
    pxp_pub_sha256_update(&sc->hmac_ctx, ctr, sizeof(ctr));
    pxp_pub_sha256_final(&sc->hmac_ctx, sc->seal_ks);
}

typedef struct {
    pxp_custody   *ctx;
    const uint8_t *seal_key;
    const uint8_t *aad;
    size_t         aad_len;
    uint8_t       *out_blob;
    size_t         out_len;
    pxp_status     status;
} pxp_seal_args_t;

static void pxp_seal_on_stack(void *raw_arg) {
    pxp_seal_args_t *sa = (pxp_seal_args_t *)raw_arg;
    pxp_custody *ctx = sa->ctx;
    pxp_guarded_scratch_t *sc = (pxp_guarded_scratch_t *)ctx->arena->scratch.data_base;
    const pxp_secret_slot_t *slots = (const pxp_secret_slot_t *)ctx->arena->slots.data_base;

    pxp_secure_zero(sc, sizeof(*sc));
    if (sa->seal_key == NULL || sa->out_blob == NULL) {
        sa->status = PXP_INVALID;
        return;
    }
    memcpy(sc->seal_kek, sa->seal_key, PXP_SEAL_KEY_LEN);

    pxp_status st = pxp_csprng_bytes(sc->seal_nonce, PXP_SEAL_NONCE_LEN);
    if (st != PXP_OK) {
        pxp_secure_zero(sc, sizeof(*sc));
        sa->status = PXP_ENTROPY;
        return;
    }

    pxp_seal_derive_keys_sc(sc, ctx->pp.ppid);

    uint32_t live_count = ctx->pp.ell - ctx->occupied_count;
    uint8_t *p = sa->out_blob;
    memcpy(p + 0U, PXP_SEAL_MAGIC, 4U);
    p[4U] = 1U;
    p[5U] = ctx->allow_profile_ell ? 1U : 0U;
    custody_write_be16(p + 6U, ctx->member_index);
    custody_write_be32(p + 8U, ctx->pp.ell);
    custody_write_be32(p + 12U, ctx->burn_count);
    custody_write_be32(p + 16U, ctx->occupied_count);
    custody_write_be32(p + 20U, live_count);
    memcpy(p + 24U, ctx->params_raw, PXP_PARAMS_LEN);
    memcpy(p + 150U, ctx->pp.ppid, PXP_PPID_LEN);
    memcpy(p + 182U, ctx->pk_comp, PXP_PK_LEN);
    memcpy(p + 278U, ctx->pop_comp, PXP_POP_LEN);
    memcpy(p + 326U, sc->seal_nonce, PXP_SEAL_NONCE_LEN);
    custody_write_be32(p + 342U, (uint32_t)ctx->bitmap_bytes);
    memcpy(p + PXP_SEAL_HEADER_LEN, ctx->bitmap, ctx->bitmap_bytes);

    size_t ct_off = PXP_SEAL_HEADER_LEN + ctx->bitmap_bytes;
    uint32_t sealed_slots = 0U;
    for (uint32_t l = 0U; l < ctx->pp.ell; ++l) {
        if (bitmap_get(ctx->bitmap, l)) {
            if (!pxp_arena_verify_slot_zero(ctx->arena, l)) {
                pxp_secure_zero(sc, sizeof(*sc));
                sa->status = PXP_CRYPTO_FAULT;
                return;
            }
            continue;
        }
        if (sealed_slots >= live_count) {
            pxp_secure_zero(sc, sizeof(*sc));
            sa->status = PXP_CRYPTO_FAULT;
            return;
        }
        blst_p2_compress(sc->seal_slot_pt + 0U, &slots[l].d0);
        blst_p1_compress(sc->seal_slot_pt + 96U, &slots[l].d1);
        blst_p1_compress(sc->seal_slot_pt + 144U, &slots[l].d2);

        for (uint32_t blk = 0U; blk < 6U; ++blk) {
            pxp_seal_keystream_block_sc(sc, l, blk);
            size_t boff = (size_t)blk * 32U;
            for (size_t b = 0U; b < 32U; ++b) {
                p[ct_off + boff + b] = (uint8_t)(sc->seal_slot_pt[boff + b] ^ sc->seal_ks[b]);
            }
        }
        pxp_secure_zero(sc->seal_slot_pt, sizeof(sc->seal_slot_pt));
        ct_off += PXP_SEAL_SLOT_LEN;
        sealed_slots++;
    }

    if (sealed_slots != live_count || ct_off + PXP_SEAL_MAC_LEN != sa->out_len) {
        pxp_secure_zero(sc, sizeof(*sc));
        sa->status = PXP_CRYPTO_FAULT;
        return;
    }

    /* Encrypt-then-MAC over header || bitmap || ciphertext || be64(aad_len) || aad */
    uint8_t aad_len_be[8];
    custody_write_be64(aad_len_be, (uint64_t)sa->aad_len);
    pxp_hmac_init_sc(sc, sc->seal_kmac);
    pxp_pub_sha256_update(&sc->hmac_ctx, p, ct_off);
    pxp_pub_sha256_update(&sc->hmac_ctx, aad_len_be, sizeof(aad_len_be));
    if (sa->aad_len > 0U) {
        pxp_pub_sha256_update(&sc->hmac_ctx, sa->aad, sa->aad_len);
    }
    pxp_hmac_final_sc(sc, p + ct_off);

    pxp_secure_zero(sc, sizeof(*sc));
    sa->status = PXP_OK;
}

typedef struct {
    pxp_custody   *ctx;
    const uint8_t *blob;
    size_t         blob_len;
    const uint8_t *seal_key;
    const uint8_t *aad;
    size_t         aad_len;
    uint32_t       live_count;
    pxp_status     status;
} pxp_unseal_args_t;

static void pxp_unseal_on_stack(void *raw_arg) {
    pxp_unseal_args_t *ua = (pxp_unseal_args_t *)raw_arg;
    pxp_custody *ctx = ua->ctx;
    pxp_guarded_scratch_t *sc = (pxp_guarded_scratch_t *)ctx->arena->scratch.data_base;
    pxp_secret_slot_t *slots = (pxp_secret_slot_t *)ctx->arena->slots.data_base;

    pxp_secure_zero(sc, sizeof(*sc));
    memcpy(sc->seal_kek, ua->seal_key, PXP_SEAL_KEY_LEN);
    memcpy(sc->seal_nonce, ua->blob + 326U, PXP_SEAL_NONCE_LEN);

    pxp_seal_derive_keys_sc(sc, ctx->pp.ppid);

    size_t ct_end = ua->blob_len - PXP_SEAL_MAC_LEN;
    uint8_t aad_len_be[8];
    custody_write_be64(aad_len_be, (uint64_t)ua->aad_len);
    pxp_hmac_init_sc(sc, sc->seal_kmac);
    pxp_pub_sha256_update(&sc->hmac_ctx, ua->blob, ct_end);
    pxp_pub_sha256_update(&sc->hmac_ctx, aad_len_be, sizeof(aad_len_be));
    if (ua->aad_len > 0U) {
        pxp_pub_sha256_update(&sc->hmac_ctx, ua->aad, ua->aad_len);
    }
    pxp_hmac_final_sc(sc, sc->seal_mac_calc);

    if (!pxp_ct_eq32(sc->seal_mac_calc, ua->blob + ct_end)) {
        pxp_secure_zero(sc, sizeof(*sc));
        ua->status = PXP_INVALID;
        return;
    }

    size_t ct_off = PXP_SEAL_HEADER_LEN + ctx->bitmap_bytes;
    uint32_t unsealed_slots = 0U;
    for (uint32_t l = 0U; l < ctx->pp.ell; ++l) {
        if (bitmap_get(ctx->bitmap, l)) {
            if (pxp_arena_wipe_slot(ctx->arena, l) != PXP_OK) {
                pxp_secure_zero(slots, (size_t)ctx->pp.ell * PXP_SLOT_STRIDE);
                pxp_secure_zero(sc, sizeof(*sc));
                ua->status = PXP_CRYPTO_FAULT;
                return;
            }
            continue;
        }
        if (unsealed_slots >= ua->live_count) {
            pxp_secure_zero(slots, (size_t)ctx->pp.ell * PXP_SLOT_STRIDE);
            pxp_secure_zero(sc, sizeof(*sc));
            ua->status = PXP_INVALID;
            return;
        }
        for (uint32_t blk = 0U; blk < 6U; ++blk) {
            pxp_seal_keystream_block_sc(sc, l, blk);
            size_t boff = (size_t)blk * 32U;
            for (size_t b = 0U; b < 32U; ++b) {
                sc->seal_slot_pt[boff + b] = (uint8_t)(ua->blob[ct_off + boff + b] ^ sc->seal_ks[b]);
            }
        }
        if (pxp_pub_decode_g2(sc->seal_slot_pt + 0U, &sc->unseal_d0, NULL) != PXP_OK ||
            pxp_pub_decode_g1(sc->seal_slot_pt + 96U, &sc->unseal_d1, NULL) != PXP_OK ||
            pxp_pub_decode_g1(sc->seal_slot_pt + 144U, &sc->unseal_d2, NULL) != PXP_OK) {
            pxp_secure_zero(slots, (size_t)ctx->pp.ell * PXP_SLOT_STRIDE);
            pxp_secure_zero(sc, sizeof(*sc));
            ua->status = PXP_INVALID;
            return;
        }
        slots[l].d0 = sc->unseal_d0;
        slots[l].d1 = sc->unseal_d1;
        slots[l].d2 = sc->unseal_d2;
        pxp_secure_zero(sc->seal_slot_pt, sizeof(sc->seal_slot_pt));
        pxp_secure_zero(&sc->unseal_d0, sizeof(sc->unseal_d0));
        pxp_secure_zero(&sc->unseal_d1, sizeof(sc->unseal_d1));
        pxp_secure_zero(&sc->unseal_d2, sizeof(sc->unseal_d2));
        ct_off += PXP_SEAL_SLOT_LEN;
        unsealed_slots++;
    }

    if (unsealed_slots != ua->live_count || ct_off != ct_end) {
        pxp_secure_zero(slots, (size_t)ctx->pp.ell * PXP_SLOT_STRIDE);
        pxp_secure_zero(sc, sizeof(*sc));
        ua->status = PXP_INVALID;
        return;
    }

    pxp_secure_zero(sc, sizeof(*sc));
    ua->status = PXP_OK;
}

pxp_status pxp_custody_seal_survivors_guarded(const pxp_custody *ctx,
                                              const uint8_t *seal_key,
                                              const uint8_t *aad,
                                              size_t aad_len,
                                              uint8_t *out_blob,
                                              size_t out_cap,
                                              size_t *out_written) {
    if (out_written != NULL) {
        *out_written = 0U;
    }
    if (ctx == NULL || out_written == NULL || (aad_len > 0U && aad == NULL)) {
        return PXP_INVALID;
    }
    if (custody_is_forked(ctx)) {
        return PXP_FENCED;
    }

    pxp_custody *mctx = (pxp_custody *)ctx;
    pthread_mutex_lock(&mctx->mu);

    if (mctx->fenced || custody_is_forked(mctx)) {
        mctx->fenced = 1;
        pthread_mutex_unlock(&mctx->mu);
        return PXP_FENCED;
    }
    if (mctx->active == 2 || mctx->has_pending_sign) {
        pthread_mutex_unlock(&mctx->mu);
        return PXP_POLICY;
    }
    if (mctx->occupied_count > mctx->pp.ell) {
        mctx->fenced = 1;
        pthread_mutex_unlock(&mctx->mu);
        return PXP_CRYPTO_FAULT;
    }

    uint32_t live_count = mctx->pp.ell - mctx->occupied_count;
    size_t ct_bytes = (size_t)live_count * PXP_SEAL_SLOT_LEN;
    size_t needed = PXP_SEAL_HEADER_LEN + mctx->bitmap_bytes + ct_bytes + PXP_SEAL_MAC_LEN;
    *out_written = needed;

    if (out_blob == NULL && out_cap == 0U) {
        pthread_mutex_unlock(&mctx->mu);
        return PXP_OK;
    }
    if (seal_key == NULL || out_blob == NULL || out_cap < needed ||
        pxp_custody_ranges_overlap(seal_key, PXP_SEAL_KEY_LEN, out_blob, needed) ||
        pxp_custody_ranges_overlap(aad, aad_len, out_blob, needed)) {
        *out_written = 0U;
        pthread_mutex_unlock(&mctx->mu);
        return PXP_INVALID;
    }

    pxp_seal_args_t sa;
    sa.ctx      = mctx;
    sa.seal_key = seal_key;
    sa.aad      = aad;
    sa.aad_len  = aad_len;
    sa.out_blob = out_blob;
    sa.out_len  = needed;
    sa.status   = PXP_CRYPTO_FAULT;

    pxp_run_on_guarded_stack(mctx->arena, pxp_seal_on_stack, &sa);
    if (sa.status != PXP_OK) {
        pxp_secure_zero(out_blob, needed);
        *out_written = 0U;
        if (sa.status == PXP_CRYPTO_FAULT) {
            mctx->fenced = 1;
        }
    }

    pthread_mutex_unlock(&mctx->mu);
    return sa.status;
}

pxp_status pxp_custody_open(const pxp_admission *activation,
                            pxp_custody **out) {
    if (out != NULL) {
        *out = NULL;
    }
    if (activation == NULL || out == NULL || activation->kind != PXP_ADMIT_ACTIVATE) {
        return PXP_INVALID;
    }
    /* Unbacked open (no sealed survivor blob) fails closed with PXP_NOT_READY. */
    if (activation->sealed_blob == NULL || activation->sealed_blob_len == 0U) {
        return PXP_NOT_READY;
    }
    if (activation->seal_key == NULL || activation->seal_key_len != PXP_SEAL_KEY_LEN ||
        (activation->seal_aad_len > 0U && activation->seal_aad == NULL) ||
        activation->params == NULL || activation->params_len != PXP_PARAMS_LEN ||
        activation->roster == NULL || activation->roster_len == 0U) {
        return PXP_INVALID;
    }

    const uint8_t *blob = activation->sealed_blob;
    size_t blob_len = activation->sealed_blob_len;
    if (blob_len < PXP_SEAL_HEADER_LEN + PXP_SEAL_MAC_LEN) {
        return PXP_INVALID;
    }
    if (memcmp(blob, PXP_SEAL_MAGIC, 4U) != 0 || blob[4U] != 1U) {
        return PXP_INVALID;
    }
    int blob_profile = blob[5U] ? 1 : 0;
    if (blob[5U] > 1U || blob_profile != (activation->allow_profile_ell ? 1 : 0)) {
        return PXP_POLICY;
    }
    uint16_t blob_member   = custody_read_be16(blob + 6U);
    uint32_t blob_ell      = custody_read_be32(blob + 8U);
    uint32_t blob_burns    = custody_read_be32(blob + 12U);
    uint32_t blob_occupied = custody_read_be32(blob + 16U);
    uint32_t blob_live     = custody_read_be32(blob + 20U);
    const uint8_t *blob_params = blob + 24U;
    const uint8_t *blob_ppid   = blob + 150U;
    const uint8_t *blob_pk     = blob + 182U;
    const uint8_t *blob_pop    = blob + 278U;
    uint32_t blob_bm_len       = custody_read_be32(blob + 342U);

    if (blob_member != activation->member_index ||
        memcmp(blob_params, activation->params, PXP_PARAMS_LEN) != 0) {
        return PXP_POLICY;
    }

    pthread_once(&g_custody_init_once, pxp_custody_global_init);
    if (!g_custody_init_ok) {
        return PXP_RESOURCE;
    }

    pxp_pub_params_t pp;
    pxp_status st = activation->allow_profile_ell
                        ? pxp_pub_setup_profile(activation->params, activation->params_len, &pp)
                        : pxp_pub_setup(activation->params, activation->params_len, &pp);
    if (st != PXP_OK) {
        return st;
    }
    if (blob_ell != pp.ell || memcmp(blob_ppid, pp.ppid, PXP_PPID_LEN) != 0 ||
        blob_burns > pp.capacity || blob_occupied > pp.ell ||
        blob_live != (pp.ell - blob_occupied)) {
        return PXP_INVALID;
    }

    size_t expected_bm_len = ((size_t)pp.ell + 7U) >> 3;
    if ((size_t)blob_bm_len != expected_bm_len) {
        return PXP_INVALID;
    }
    size_t expected_total = PXP_SEAL_HEADER_LEN + expected_bm_len +
                            (size_t)blob_live * PXP_SEAL_SLOT_LEN + PXP_SEAL_MAC_LEN;
    if (blob_len != expected_total) {
        return PXP_INVALID;
    }

    /* Validate canonical bitmap popcount & zero trailing padding bits */
    const uint8_t *blob_bm = blob + PXP_SEAL_HEADER_LEN;
    uint32_t rem_bits = pp.ell & 7U;
    if (rem_bits != 0U) {
        uint8_t pad_mask = (uint8_t)(0xFFU << rem_bits);
        if ((blob_bm[expected_bm_len - 1U] & pad_mask) != 0U) {
            return PXP_INVALID;
        }
    }
    uint32_t popcnt = 0U;
    for (uint32_t l = 0U; l < pp.ell; ++l) {
        if (bitmap_get(blob_bm, l)) {
            popcnt++;
        }
    }
    if (popcnt != blob_occupied) {
        return PXP_INVALID;
    }

    /* Validate PoP and roster enrollment before allocating guarded arena */
    blst_p2_affine pk_aff;
    if (pxp_pub_decode_g2(blob_pk, NULL, &pk_aff) != PXP_OK ||
        pxp_pub_key_verify_raw(pp.ppid, blob_pk, blob_pop) != PXP_OK) {
        return PXP_INVALID;
    }

    pxp_public *pub = NULL;
    st = activation->allow_profile_ell
             ? pxp_public_open_profile(activation->params, activation->params_len,
                                       activation->roster, activation->roster_len, &pub)
             : pxp_public_open(activation->params, activation->params_len,
                               activation->roster, activation->roster_len, &pub);
    if (st != PXP_OK) {
        return st;
    }
    uint8_t pub_ppid[32];
    (void)pxp_public_get_ppid(pub, pub_ppid);
    if (memcmp(pub_ppid, pp.ppid, 32U) != 0 ||
        activation->member_index >= pxp_public_roster_len(pub)) {
        pxp_public_close(pub);
        return PXP_POLICY;
    }
    uint8_t sel[4];
    sel[0] = 0U; sel[1] = 1U;
    sel[2] = (uint8_t)(activation->member_index >> 8);
    sel[3] = (uint8_t)(activation->member_index & 0xFFU);
    uint8_t roster_pk[PXP_PK_LEN];
    if (pxp_key_agg(pub, sel, sizeof(sel), roster_pk, sizeof(roster_pk)) != PXP_OK ||
        memcmp(roster_pk, blob_pk, PXP_PK_LEN) != 0) {
        pxp_public_close(pub);
        return PXP_POLICY;
    }

    pxp_custody *ctx = (pxp_custody *)calloc(1U, sizeof(pxp_custody));
    if (ctx == NULL) {
        pxp_public_close(pub);
        return PXP_RESOURCE;
    }
    pthread_mutex_init(&ctx->mu, NULL);
    ctx->pp                = pp;
    ctx->allow_profile_ell = activation->allow_profile_ell ? 1 : 0;
    memcpy(ctx->params_raw, activation->params, PXP_PARAMS_LEN);
    ctx->pub_ctx           = pub;
    ctx->member_index      = activation->member_index;
    ctx->owner_pid         = (int64_t)getpid();
    memcpy(ctx->pk_comp, blob_pk, PXP_PK_LEN);
    memcpy(ctx->pop_comp, blob_pop, PXP_POP_LEN);
    ctx->pk_aff            = pk_aff;
    ctx->bitmap_bytes      = expected_bm_len;
    ctx->bitmap            = (uint8_t *)calloc(1U, ctx->bitmap_bytes);
    if (ctx->bitmap == NULL) {
        pxp_public_close(pub);
        pthread_mutex_destroy(&ctx->mu);
        free(ctx);
        return PXP_RESOURCE;
    }
    memcpy(ctx->bitmap, blob_bm, ctx->bitmap_bytes);
    ctx->burn_count     = blob_burns;
    ctx->occupied_count = blob_occupied;

    st = pxp_arena_create(pp.ell, &ctx->arena);
    if (st != PXP_OK) {
        pxp_secure_zero(ctx->bitmap, ctx->bitmap_bytes);
        free(ctx->bitmap);
        pxp_public_close(pub);
        pthread_mutex_destroy(&ctx->mu);
        pxp_secure_zero(ctx, sizeof(*ctx));
        free(ctx);
        return st;
    }

    pxp_unseal_args_t ua;
    ua.ctx        = ctx;
    ua.blob       = blob;
    ua.blob_len   = blob_len;
    ua.seal_key   = activation->seal_key;
    ua.aad        = activation->seal_aad;
    ua.aad_len    = activation->seal_aad_len;
    ua.live_count = blob_live;
    ua.status     = PXP_CRYPTO_FAULT;

    pxp_run_on_guarded_stack(ctx->arena, pxp_unseal_on_stack, &ua);
    if (ua.status != PXP_OK) {
        (void)pxp_arena_destroy(ctx->arena);
        pxp_secure_zero(ctx->bitmap, ctx->bitmap_bytes);
        free(ctx->bitmap);
        pxp_public_close(pub);
        pthread_mutex_destroy(&ctx->mu);
        pxp_secure_zero(ctx, sizeof(*ctx));
        free(ctx);
        return ua.status;
    }

    ctx->active = 1;
    *out = ctx;
    return PXP_OK;
}

pxp_status pxp_custody_apply(pxp_custody *ctx, const pxp_admission *event) {
    if (ctx == NULL || event == NULL) {
        return PXP_INVALID;
    }
    if (custody_is_forked(ctx)) {
        return PXP_FENCED;
    }

    pthread_mutex_lock(&ctx->mu);

    if (ctx->fenced || custody_is_forked(ctx)) {
        ctx->fenced = 1;
        pthread_mutex_unlock(&ctx->mu);
        return PXP_FENCED;
    }

    pxp_status st = PXP_INVALID;

    if (event->kind == PXP_ADMIT_ACTIVATE) {
        if (ctx->active != 0 || event->params == NULL || event->roster == NULL) {
            pthread_mutex_unlock(&ctx->mu);
            return PXP_POLICY;
        }
        pxp_public *pub = NULL;
        st = event->allow_profile_ell
                 ? pxp_public_open_profile(event->params, event->params_len,
                                           event->roster, event->roster_len, &pub)
                 : pxp_public_open(event->params, event->params_len,
                                   event->roster, event->roster_len, &pub);
        if (st != PXP_OK) {
            pthread_mutex_unlock(&ctx->mu);
            return st;
        }
        uint8_t pub_ppid[32];
        (void)pxp_public_get_ppid(pub, pub_ppid);
        if (memcmp(pub_ppid, ctx->pp.ppid, 32U) != 0 ||
            event->member_index >= pxp_public_roster_len(pub)) {
            pxp_public_close(pub);
            pthread_mutex_unlock(&ctx->mu);
            return PXP_POLICY;
        }
        /* Verify our provisioned pk matches the enrolled roster entry */
        uint8_t sel[4];
        sel[0] = 0U; sel[1] = 1U;
        sel[2] = (uint8_t)(event->member_index >> 8);
        sel[3] = (uint8_t)(event->member_index & 0xFFU);
        uint8_t roster_pk[PXP_PK_LEN];
        if (pxp_key_agg(pub, sel, sizeof(sel), roster_pk, sizeof(roster_pk)) != PXP_OK ||
            memcmp(roster_pk, ctx->pk_comp, PXP_PK_LEN) != 0) {
            pxp_public_close(pub);
            pthread_mutex_unlock(&ctx->mu);
            return PXP_POLICY;
        }
        ctx->pub_ctx      = pub;
        ctx->member_index = event->member_index;
        ctx->active       = 1;
        st                = PXP_OK;
    } else if (event->kind == PXP_ADMIT_PUNC) {
        if (ctx->active != 1) {
            pthread_mutex_unlock(&ctx->mu);
            return PXP_NOT_READY;
        }
        if (ctx->has_pending_sign) {
            pthread_mutex_unlock(&ctx->mu);
            return PXP_POLICY;
        }
        const uint8_t *tag = event->tag;
        size_t         tag_len = event->tag_len;
        uint8_t        slot_tag_buf[16];

        if (tag == NULL && event->message != NULL && ctx->pub_ctx != NULL) {
            st = pxp_pub_validate_message_and_tag(ctx->pub_ctx, event->message,
                                                  event->message_len, NULL,
                                                  &tag, &tag_len, slot_tag_buf);
            if (st != PXP_OK) {
                pthread_mutex_unlock(&ctx->mu);
                return st;
            }
        }
        if (tag == NULL || tag_len == 0U) {
            pthread_mutex_unlock(&ctx->mu);
            return PXP_INVALID;
        }

        uint32_t positions[PXP_MAX_K];
        st = pxp_pub_bloom_eval_all(ctx->pp.salt, ctx->pp.ell, ctx->pp.k,
                                    tag, tag_len, positions);
        if (st != PXP_OK) {
            pthread_mutex_unlock(&ctx->mu);
            return st;
        }

        /* Check if already punctured (idempotent) */
        int all_marked = 1;
        for (uint8_t j = 0U; j < ctx->pp.k; ++j) {
            if (!bitmap_get(ctx->bitmap, positions[j])) {
                all_marked = 0;
                break;
            }
        }
        if (!all_marked) {
            if (ctx->burn_count >= ctx->pp.capacity) {
                pthread_mutex_unlock(&ctx->mu);
                return PXP_LIMIT;
            }
            st = punc_positions_locked(ctx, positions);
        } else {
            /* Still ensure erased slots remain zero */
            for (uint8_t j = 0U; j < ctx->pp.k; ++j) {
                if (pxp_arena_wipe_slot(ctx->arena, positions[j]) != PXP_OK) {
                    ctx->fenced = 1;
                    pthread_mutex_unlock(&ctx->mu);
                    return PXP_CRYPTO_FAULT;
                }
            }
            st = PXP_OK;
        }
    } else if (event->kind == PXP_ADMIT_RETIRE) {
        /* Erase every remaining slot in the guarded arena and retire handle */
        for (uint32_t l = 0U; l < ctx->pp.ell; ++l) {
            bitmap_set(ctx->bitmap, l);
            if (pxp_arena_wipe_slot(ctx->arena, l) != PXP_OK) {
                ctx->fenced = 1;
                pthread_mutex_unlock(&ctx->mu);
                return PXP_CRYPTO_FAULT;
            }
        }
        ctx->occupied_count = ctx->pp.ell;
        ctx->has_pending_sign = 0;
        pxp_secure_zero(ctx->pending_positions, sizeof(ctx->pending_positions));
        pxp_secure_zero(ctx->pending_tag_digest, sizeof(ctx->pending_tag_digest));
        ctx->active = 2;
        st = PXP_OK;
    }

    pthread_mutex_unlock(&ctx->mu);
    return st;
}

#if defined(__GNUC__) || defined(__clang__)
__attribute__((noinline))
#endif
static pxp_status custody_sign_locked(pxp_custody *ctx,
                                      const uint8_t *message, size_t message_len,
                                      uint8_t *share, size_t share_len) {
    if (ctx->fenced || custody_is_forked(ctx)) {
        ctx->fenced = 1;
        return PXP_FENCED;
    }
    if (ctx->active != 1 || ctx->pub_ctx == NULL) {
        return PXP_NOT_READY;
    }
    if (ctx->has_pending_sign) {
        return PXP_POLICY;
    }
    if (message == NULL || share == NULL || share_len != PXP_SHARE_LEN ||
        pxp_custody_ranges_overlap(message, message_len, share, share_len)) {
        return PXP_INVALID;
    }

    /* Validate canonical message frame & derive puncture tag */
    const uint8_t *tag = NULL;
    size_t         tag_len = 0U;
    uint8_t        slot_tag_buf[16];
    pxp_status st = pxp_pub_validate_message_and_tag(ctx->pub_ctx, message, message_len,
                                                     NULL, &tag, &tag_len, slot_tag_buf);
    if (st != PXP_OK) {
        return st;
    }

    /* Evaluate all k independent Bloom positions */
    uint32_t positions[PXP_MAX_K];
    st = pxp_pub_bloom_eval_all(ctx->pp.salt, ctx->pp.ell, ctx->pp.k,
                                tag, tag_len, positions);
    if (st != PXP_OK) {
        return st;
    }

    /* Pick lexicographically least live (position, selector) */
    int      found_live = 0;
    uint32_t best_pos   = UINT32_MAX;
    uint8_t  best_omega = 0U;
    uint32_t newly_marked = 0U;

    for (uint8_t j = 0U; j < ctx->pp.k; ++j) {
        uint32_t p = positions[j];
        if (!bitmap_get(ctx->bitmap, p)) {
            if (!found_live || p < best_pos) {
                found_live = 1;
                best_pos   = p;
                best_omega = j;
            }
            int dup = 0;
            for (uint8_t i = 0U; i < j; ++i) {
                if (positions[i] == p) {
                    dup = 1;
                    break;
                }
            }
            if (!dup) {
                newly_marked++;
            }
        }
    }

    if (!found_live) {
        return PXP_PUNCTURED;
    }

    /* Enforce capacity & maximum occupancy ceiling k * capacity */
    uint32_t max_occupied = (uint32_t)ctx->pp.k * ctx->pp.capacity;
    if (ctx->burn_count >= ctx->pp.capacity ||
        ctx->occupied_count + newly_marked > max_occupied) {
        return PXP_LIMIT;
    }

    /* Compute signature candidate + CRYPTO-Q4 self-verify on 1 MiB guarded stack */
    pxp_sign_args_t sa;
    memset(&sa, 0, sizeof(sa));
    sa.ctx         = ctx;
    sa.message     = message;
    sa.message_len = message_len;
    sa.pos_l       = best_pos;
    sa.omega       = best_omega;
    sa.status      = PXP_CRYPTO_FAULT;

    pxp_run_on_guarded_stack(ctx->arena, pxp_sign_on_stack, &sa);
    if (sa.status != PXP_OK) {
        pxp_secure_zero(sa.share_out, sizeof(sa.share_out));
        if (sa.status == PXP_CRYPTO_FAULT || sa.status == PXP_ENTROPY) {
            ctx->fenced = 1;
        }
        return sa.status;
    }

    /* Puncture-before-return: erase ALL k slot strides + volatile readback */
    st = punc_positions_locked(ctx, positions);
    if (st != PXP_OK) {
        pxp_secure_zero(sa.share_out, sizeof(sa.share_out));
        ctx->fenced = 1;
        return st;
    }

    /* Release share ONLY after self-verification and confirmed slot zeroization */
    memcpy(share, sa.share_out, PXP_SHARE_LEN);
    pxp_secure_zero(sa.share_out, sizeof(sa.share_out));
    return PXP_OK;
}

pxp_status pxp_custody_sign(pxp_custody *ctx, const pxp_admission *request,
                            uint8_t *share, size_t share_len) {
    if (ctx == NULL || request == NULL || request->kind != PXP_ADMIT_SIGN) {
        return PXP_INVALID;
    }
    if (custody_is_forked(ctx)) {
        return PXP_FENCED;
    }
    pthread_mutex_lock(&ctx->mu);
    pxp_status st = custody_sign_locked(ctx, request->message, request->message_len,
                                        share, share_len);
    pthread_mutex_unlock(&ctx->mu);
    return st;
}

pxp_status pxp_custody_sign_candidate_guarded(pxp_custody *ctx,
                                              const uint8_t *message,
                                              size_t message_len,
                                              uint32_t positions_out[PXP_MAX_K],
                                              uint8_t *k_out,
                                              uint8_t share_out[PXP_SHARE_LEN]) {
    if (ctx == NULL || message == NULL || share_out == NULL ||
        pxp_custody_ranges_overlap(message, message_len, share_out, PXP_SHARE_LEN)) {
        return PXP_INVALID;
    }
    if (custody_is_forked(ctx)) {
        return PXP_FENCED;
    }

    pthread_mutex_lock(&ctx->mu);
    if (ctx->fenced || custody_is_forked(ctx)) {
        ctx->fenced = 1;
        pthread_mutex_unlock(&ctx->mu);
        return PXP_FENCED;
    }
    if (ctx->active != 1 || ctx->pub_ctx == NULL) {
        pthread_mutex_unlock(&ctx->mu);
        return PXP_NOT_READY;
    }
    if (ctx->has_pending_sign) {
        pthread_mutex_unlock(&ctx->mu);
        return PXP_POLICY;
    }

    const uint8_t *tag = NULL;
    size_t         tag_len = 0U;
    uint8_t        slot_tag_buf[16];
    pxp_status st = pxp_pub_validate_message_and_tag(ctx->pub_ctx, message, message_len,
                                                     NULL, &tag, &tag_len, slot_tag_buf);
    if (st != PXP_OK) {
        pthread_mutex_unlock(&ctx->mu);
        return st;
    }

    uint32_t positions[PXP_MAX_K];
    memset(positions, 0, sizeof(positions));
    st = pxp_pub_bloom_eval_all(ctx->pp.salt, ctx->pp.ell, ctx->pp.k,
                                tag, tag_len, positions);
    if (st != PXP_OK) {
        pthread_mutex_unlock(&ctx->mu);
        return st;
    }

    int      found_live = 0;
    uint32_t best_pos   = UINT32_MAX;
    uint8_t  best_omega = 0U;
    uint32_t newly_marked = 0U;

    for (uint8_t j = 0U; j < ctx->pp.k; ++j) {
        uint32_t p = positions[j];
        if (!bitmap_get(ctx->bitmap, p)) {
            if (!found_live || p < best_pos) {
                found_live = 1;
                best_pos   = p;
                best_omega = j;
            }
            int dup = 0;
            for (uint8_t i = 0U; i < j; ++i) {
                if (positions[i] == p) {
                    dup = 1;
                    break;
                }
            }
            if (!dup) {
                newly_marked++;
            }
        }
    }

    if (!found_live) {
        pthread_mutex_unlock(&ctx->mu);
        return PXP_PUNCTURED;
    }

    uint32_t max_occupied = (uint32_t)ctx->pp.k * ctx->pp.capacity;
    if (ctx->burn_count >= ctx->pp.capacity ||
        ctx->occupied_count + newly_marked > max_occupied) {
        pthread_mutex_unlock(&ctx->mu);
        return PXP_LIMIT;
    }

    pxp_sign_args_t sa;
    memset(&sa, 0, sizeof(sa));
    sa.ctx         = ctx;
    sa.message     = message;
    sa.message_len = message_len;
    sa.pos_l       = best_pos;
    sa.omega       = best_omega;
    sa.status      = PXP_CRYPTO_FAULT;

    pxp_run_on_guarded_stack(ctx->arena, pxp_sign_on_stack, &sa);
    if (sa.status != PXP_OK) {
        pxp_secure_zero(sa.share_out, sizeof(sa.share_out));
        if (sa.status == PXP_CRYPTO_FAULT || sa.status == PXP_ENTROPY) {
            ctx->fenced = 1;
        }
        pthread_mutex_unlock(&ctx->mu);
        return sa.status;
    }

    /* Reserve positions WITHOUT wiping/puncturing until caller commits durable anchor */
    ctx->has_pending_sign = 1;
    memcpy(ctx->pending_positions, positions, sizeof(positions));
    pxp_pub_sha256(ctx->pending_tag_digest, tag, tag_len);

    if (positions_out != NULL) {
        memcpy(positions_out, positions, sizeof(positions));
    }
    if (k_out != NULL) {
        *k_out = ctx->pp.k;
    }
    memcpy(share_out, sa.share_out, PXP_SHARE_LEN);
    pxp_secure_zero(sa.share_out, sizeof(sa.share_out));
    pthread_mutex_unlock(&ctx->mu);
    return PXP_OK;
}

pxp_status pxp_custody_puncture_commit_guarded(pxp_custody *ctx,
                                               const uint8_t *tag,
                                               size_t tag_len) {
    if (ctx == NULL) {
        return PXP_INVALID;
    }
    if (custody_is_forked(ctx)) {
        return PXP_FENCED;
    }

    pthread_mutex_lock(&ctx->mu);
    if (ctx->fenced || custody_is_forked(ctx)) {
        ctx->fenced = 1;
        pthread_mutex_unlock(&ctx->mu);
        return PXP_FENCED;
    }
    if (ctx->active != 1) {
        pthread_mutex_unlock(&ctx->mu);
        return PXP_NOT_READY;
    }

    pxp_status st = PXP_OK;
    if (ctx->has_pending_sign) {
        if (tag != NULL && tag_len > 0U) {
            uint8_t digest[32];
            pxp_pub_sha256(digest, tag, tag_len);
            int eq = pxp_ct_eq32(digest, ctx->pending_tag_digest);
            pxp_secure_zero(digest, sizeof(digest));
            if (!eq) {
                pthread_mutex_unlock(&ctx->mu);
                return PXP_POLICY;
            }
        }
        st = punc_positions_locked(ctx, ctx->pending_positions);
        ctx->has_pending_sign = 0;
        pxp_secure_zero(ctx->pending_positions, sizeof(ctx->pending_positions));
        pxp_secure_zero(ctx->pending_tag_digest, sizeof(ctx->pending_tag_digest));
        if (st != PXP_OK) {
            ctx->fenced = 1;
        }
        pthread_mutex_unlock(&ctx->mu);
        return st;
    }

    /* Idempotent post-anchor commit path (e.g. crash recovery replay) */
    if (tag == NULL || tag_len == 0U) {
        pthread_mutex_unlock(&ctx->mu);
        return PXP_INVALID;
    }
    uint32_t positions[PXP_MAX_K];
    st = pxp_pub_bloom_eval_all(ctx->pp.salt, ctx->pp.ell, ctx->pp.k,
                                tag, tag_len, positions);
    if (st != PXP_OK) {
        pthread_mutex_unlock(&ctx->mu);
        return st;
    }
    int all_marked = 1;
    for (uint8_t j = 0U; j < ctx->pp.k; ++j) {
        if (!bitmap_get(ctx->bitmap, positions[j])) {
            all_marked = 0;
            break;
        }
    }
    if (!all_marked) {
        if (ctx->burn_count >= ctx->pp.capacity) {
            pthread_mutex_unlock(&ctx->mu);
            return PXP_LIMIT;
        }
        st = punc_positions_locked(ctx, positions);
    } else {
        for (uint8_t j = 0U; j < ctx->pp.k; ++j) {
            if (pxp_arena_wipe_slot(ctx->arena, positions[j]) != PXP_OK) {
                ctx->fenced = 1;
                pthread_mutex_unlock(&ctx->mu);
                return PXP_CRYPTO_FAULT;
            }
        }
        st = PXP_OK;
    }
    pthread_mutex_unlock(&ctx->mu);
    return st;
}

void pxp_custody_close(pxp_custody *ctx) {
    if (ctx == NULL) {
        return;
    }
    int teardown_ok = 1;
    if (!custody_is_forked(ctx)) {
        pthread_mutex_lock(&ctx->mu);
        if (ctx->arena != NULL) {
            if (!pxp_arena_destroy(ctx->arena)) {
                teardown_ok = 0;
            }
            ctx->arena = NULL;
        }
        if (ctx->pub_ctx != NULL) {
            pxp_public_close(ctx->pub_ctx);
            ctx->pub_ctx = NULL;
        }
        if (ctx->bitmap != NULL) {
            pxp_secure_zero(ctx->bitmap, ctx->bitmap_bytes);
            if (!pxp_volatile_is_all_zero(ctx->bitmap, ctx->bitmap_bytes)) {
                teardown_ok = 0;
            }
            free(ctx->bitmap);
            ctx->bitmap = NULL;
        }
        ctx->fenced = 1;
        pthread_mutex_unlock(&ctx->mu);
        pthread_mutex_destroy(&ctx->mu);
    } else {
        /* Forked child: drop without touching parent MADV_DONTFORK pages */
        ctx->arena = NULL;
        if (ctx->pub_ctx != NULL) {
            pxp_public_close(ctx->pub_ctx);
            ctx->pub_ctx = NULL;
        }
        if (ctx->bitmap != NULL) {
            free(ctx->bitmap);
            ctx->bitmap = NULL;
        }
    }
    pxp_secure_zero(ctx, sizeof(*ctx));
    free(ctx);
    if (!teardown_ok) {
        /* Fail closed if secret zeroization readback, munlock, or munmap failed */
        abort();
    }
}

/* -------------------------------------------------------------------------- */
/* Inspection helpers                                                         */
/* -------------------------------------------------------------------------- */

pxp_status pxp_custody_get_registration(const pxp_custody *ctx,
                                        uint8_t reg_out[PXP_REG_LEN]) {
    if (ctx == NULL || reg_out == NULL) {
        return PXP_INVALID;
    }
    if (custody_is_forked(ctx)) {
        return PXP_FENCED;
    }
    pxp_custody *mctx = (pxp_custody *)ctx;
    pthread_mutex_lock(&mctx->mu);
    memcpy(reg_out, mctx->pk_comp, PXP_PK_LEN);
    memcpy(reg_out + PXP_PK_LEN, mctx->pop_comp, PXP_POP_LEN);
    pthread_mutex_unlock(&mctx->mu);
    return PXP_OK;
}

pxp_status pxp_custody_get_stats(const pxp_custody *ctx, pxp_custody_stats_t *out) {
    if (ctx == NULL || out == NULL) {
        return PXP_INVALID;
    }
    if (custody_is_forked(ctx)) {
        return PXP_FENCED;
    }
    uint64_t rcur = 0ULL, rmax = 0ULL;
    pthread_mutex_lock(&g_memlock_mu);
    (void)pxp_memlock_preflight_locked(0U, &rcur, &rmax, NULL);
    pthread_mutex_unlock(&g_memlock_mu);

    pxp_custody *mctx = (pxp_custody *)ctx;
    pthread_mutex_lock(&mctx->mu);
    if (mctx->arena == NULL) {
        pthread_mutex_unlock(&mctx->mu);
        return PXP_INVALID;
    }

    memset(out, 0, sizeof(*out));
    out->ell                  = mctx->pp.ell;
    out->page_size            = mctx->arena->slots.page_size;
    out->slots_raw_bytes      = (size_t)mctx->pp.ell * PXP_SLOT_STRIDE;
    out->slots_locked_bytes   = mctx->arena->slots.data_bytes;
    out->scratch_locked_bytes = mctx->arena->scratch.data_bytes;
    out->stack_locked_bytes   = mctx->arena->op_stack.data_bytes;
    out->total_locked_bytes   = out->slots_locked_bytes +
                                out->scratch_locked_bytes +
                                out->stack_locked_bytes;
    out->rlimit_memlock_cur   = rcur;
    out->rlimit_memlock_max   = rmax;
    out->policy_flags         = mctx->arena->policy_flags;
    out->burn_count           = mctx->burn_count;
    out->occupied_count       = mctx->occupied_count;
    out->live_count           = mctx->pp.ell - mctx->occupied_count;
    out->active               = mctx->active;
    out->fenced               = mctx->fenced;
    pthread_mutex_unlock(&mctx->mu);
    return PXP_OK;
}

pxp_status pxp_custody_is_punctured(const pxp_custody *ctx,
                                    const uint8_t *tag, size_t tag_len,
                                    int *out_punctured) {
    if (ctx == NULL || tag == NULL || tag_len == 0U || out_punctured == NULL) {
        return PXP_INVALID;
    }
    if (custody_is_forked(ctx)) {
        return PXP_FENCED;
    }
    pxp_custody *mctx = (pxp_custody *)ctx;
    pthread_mutex_lock(&mctx->mu);
    if (mctx->bitmap == NULL) {
        pthread_mutex_unlock(&mctx->mu);
        return PXP_INVALID;
    }
    uint32_t positions[PXP_MAX_K];
    pxp_status st = pxp_pub_bloom_eval_all(mctx->pp.salt, mctx->pp.ell, mctx->pp.k,
                                           tag, tag_len, positions);
    if (st != PXP_OK) {
        pthread_mutex_unlock(&mctx->mu);
        return st;
    }
    int all_marked = 1;
    for (uint8_t j = 0U; j < mctx->pp.k; ++j) {
        if (!bitmap_get(mctx->bitmap, positions[j])) {
            all_marked = 0;
            break;
        }
    }
    *out_punctured = all_marked;
    pthread_mutex_unlock(&mctx->mu);
    return PXP_OK;
}

pxp_status pxp_custody_is_slot_burned(const pxp_custody *ctx, uint32_t pos,
                                      int *out_burned) {
    if (ctx == NULL || out_burned == NULL) {
        return PXP_INVALID;
    }
    if (custody_is_forked(ctx)) {
        return PXP_FENCED;
    }
    pxp_custody *mctx = (pxp_custody *)ctx;
    pthread_mutex_lock(&mctx->mu);
    if (mctx->bitmap == NULL || pos >= mctx->pp.ell) {
        pthread_mutex_unlock(&mctx->mu);
        return PXP_INVALID;
    }
    *out_burned = bitmap_get(mctx->bitmap, pos);
    pthread_mutex_unlock(&mctx->mu);
    return PXP_OK;
}

int pxp_custody_is_fenced(const pxp_custody *ctx) {
    if (ctx == NULL || custody_is_forked(ctx)) {
        return 1;
    }
    pxp_custody *mctx = (pxp_custody *)ctx;
    pthread_mutex_lock(&mctx->mu);
    int f = mctx->fenced;
    pthread_mutex_unlock(&mctx->mu);
    return f;
}

#ifdef PXP_TEST_HOOKS
pxp_status pxp_custody_sign_direct(pxp_custody *ctx,
                                   const uint8_t *message, size_t message_len,
                                   uint8_t share_out[PXP_SHARE_LEN]) {
    if (ctx == NULL) {
        return PXP_INVALID;
    }
    if (custody_is_forked(ctx)) {
        return PXP_FENCED;
    }
    pthread_mutex_lock(&ctx->mu);
    pxp_status st = custody_sign_locked(ctx, message, message_len,
                                        share_out, PXP_SHARE_LEN);
    pthread_mutex_unlock(&ctx->mu);
    return st;
}

pxp_status pxp_custody_punc_tag(pxp_custody *ctx, const uint8_t *tag, size_t tag_len) {
    if (ctx == NULL || tag == NULL || tag_len == 0U) {
        return PXP_INVALID;
    }
    pxp_admission ev;
    memset(&ev, 0, sizeof(ev));
    ev.kind    = PXP_ADMIT_PUNC;
    ev.tag     = tag;
    ev.tag_len = tag_len;
    return pxp_custody_apply(ctx, &ev);
}
pxp_arena_t *pxp_custody_test_arena(pxp_custody *ctx) {
    return (ctx == NULL) ? NULL : ctx->arena;
}

pxp_status pxp_custody_test_corrupt_slot(pxp_custody *ctx, uint32_t pos) {
    if (ctx == NULL || ctx->arena == NULL || pos >= ctx->pp.ell) {
        return PXP_INVALID;
    }
    pxp_secret_slot_t *slots = (pxp_secret_slot_t *)ctx->arena->slots.data_base;
    /* Flip d2 by adding generator so pairing equation fails during Q4 self-verify */
    blst_p1_add_or_double(&slots[pos].d2, &slots[pos].d2, blst_p1_generator());
    return PXP_OK;
}

pxp_status pxp_custody_test_export_surviving_slot(const pxp_custody *ctx,
                                                  uint32_t pos,
                                                  pxp_secret_slot_t *out_slot) {
    if (ctx == NULL || ctx->arena == NULL || out_slot == NULL || pos >= ctx->pp.ell) {
        return PXP_INVALID;
    }
    if (bitmap_get(ctx->bitmap, pos)) {
        return PXP_PUNCTURED;
    }
    const pxp_secret_slot_t *slots = (const pxp_secret_slot_t *)ctx->arena->slots.data_base;
    *out_slot = slots[pos];
    return PXP_OK;
}
#endif
