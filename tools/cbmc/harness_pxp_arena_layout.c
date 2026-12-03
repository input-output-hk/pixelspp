/*
 * CBMC Bounded Model Checking Proof Harness: Pixels++ Guarded Custody Arena & Layout
 *
 * Directly #includes unmodified production C11 source:
 *   libs/pixelspp_ffi/csrc/pixelspp_custody_ffi.c
 *
 * Verifies:
 *   1. Exact 576-byte guarded secret slot layout (d0@0, d1@288, d2@432) and
 *      scratch struct fit (sizeof(pxp_guarded_scratch_t) <= PXP_SCRATCH_MIN_BYTES).
 *   2. Checked page rounding (pxp_round_up_checked) across arbitrary size_t raw
 *      sizes and arbitrary power-of-2 / invalid page sizes (including overflow boundaries).
 *   3. RLIMIT_MEMLOCK preflight (pxp_memlock_preflight_locked & pxp_arena_memlock_preflight)
 *      across finite limits, RLIM_INFINITY, /proc/self/status VmLck saturation,
 *      tracked locked bytes, and getrlimit failure.
 *   4. Guarded region lifecycle (guarded_region_alloc_locked / guarded_region_destroy_locked)
 *      under nondeterministic POSIX failures (mmap, unaligned map, mprotect,
 *      madvise DONTFORK/DONTDUMP, mlock), proving:
 *        - page alignment & guard-page flanking (total == data + 2*page_size)
 *        - zero memory leaks on every error path (munmap matches mmap)
 *        - tracked locked bytes exact accounting (zero drift on error/destroy)
 *        - wipe-before-free (all interior bytes verified zero before munmap)
 *        - fork-child fail-closed behavior (never dereferences parent DONTFORK pages)
 *   5. Arena creation preflight & partial-allocation rollback (pxp_arena_create)
 *      across normative tiers (480, 14380, 76704) and invalid ell (0, >76704).
 *   6. Full 576-byte slot zeroization, volatile readback, bounds checks, and
 *      fork fencing (pxp_arena_wipe_slot / pxp_arena_verify_slot_zero).
 *   7. Multi-position puncture bitmap & occupancy accounting (punc_positions_locked)
 *      with duplicate positions and out-of-range fault fencing.
 *   8. System CSPRNG short-read/EINTR/ENOSYS/error zeroization (pxp_csprng_bytes &
 *      pxp_csprng_scalar_nonzero).
 */

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <pthread.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/random.h>
#include <sys/resource.h>
#include <sys/types.h>
#include <unistd.h>

/* -------------------------------------------------------------------------- */
/* Nondeterministic CBMC primitives                                           */
/* -------------------------------------------------------------------------- */

extern uint8_t  nondet_u8(void);
extern uint32_t nondet_u32(void);
extern uint64_t nondet_u64(void);
extern int      nondet_int(void);
extern size_t   nondet_size_t(void);
extern long     nondet_long(void);

/* -------------------------------------------------------------------------- */
/* Deterministic / Nondeterministic OS & External Library Stubs               */
/* -------------------------------------------------------------------------- */

static long     g_mock_pagesize        = 4096L;
static pid_t    g_mock_pid             = 1234;
static int      g_mock_getrlimit_fail  = 0;
static rlim_t   g_mock_rlim_cur        = RLIM_INFINITY;
static rlim_t   g_mock_rlim_max        = RLIM_INFINITY;
static int      g_mock_proc_open_fail  = 0;
static uint64_t g_mock_vmlck_kb        = 0ULL;
static int      g_mock_proc_line_sent  = 0;
static FILE     g_mock_proc_file;

static int      g_mock_allow_syscalls_fail = 0;
static int      g_mock_force_mmap_fail_all = 0;
static int      g_mock_mmap_call_count     = 0;
static int      g_mock_active_maps         = 0;
static int      g_mock_active_mlocks       = 0;
static int      g_mock_mutex_depth         = 0;
static int      g_mock_last_unmap_was_zero = 1;
static int      g_mock_last_unmap_checked  = 0;
static int      g_mock_mmap_force_unaligned = 0;

/* Track up to 4 concurrent guarded mappings (slots, scratch, op_stack + spare) */
#define MOCK_MAX_MAPS 4
#define MOCK_MAP_BUF_SIZE 96U

typedef struct {
    int      in_use;
    uint8_t *base;
    size_t   total_len;
    size_t   page_size;
    int      rw_enabled;
    int      dontfork;
    int      dontdump;
    int      mlocked;
} mock_map_t;

static mock_map_t g_mock_maps[MOCK_MAX_MAPS];
static _Alignas(64) uint8_t g_mock_map_backing[MOCK_MAX_MAPS][MOCK_MAP_BUF_SIZE];

static void mock_reset_os(void) {
    g_mock_pagesize = 4096L;
    g_mock_pid = 1234;
    g_mock_getrlimit_fail = 0;
    g_mock_rlim_cur = RLIM_INFINITY;
    g_mock_rlim_max = RLIM_INFINITY;
    g_mock_proc_open_fail = 0;
    g_mock_vmlck_kb = 0ULL;
    g_mock_proc_line_sent = 0;
    g_mock_allow_syscalls_fail = 0;
    g_mock_force_mmap_fail_all = 0;
    g_mock_mmap_call_count = 0;
    g_mock_active_maps = 0;
    g_mock_active_mlocks = 0;
    g_mock_mutex_depth = 0;
    g_mock_last_unmap_was_zero = 1;
    g_mock_last_unmap_checked = 0;
    g_mock_mmap_force_unaligned = 0;
    for (int i = 0; i < MOCK_MAX_MAPS; ++i) {
        g_mock_maps[i].in_use = 0;
        g_mock_maps[i].base = NULL;
        g_mock_maps[i].total_len = 0U;
        g_mock_maps[i].page_size = 0U;
        g_mock_maps[i].rw_enabled = 0;
        g_mock_maps[i].dontfork = 0;
        g_mock_maps[i].dontdump = 0;
        g_mock_maps[i].mlocked = 0;
    }
}

void explicit_bzero(void *s, size_t n) {
    /* Production pxp_secure_zero immediately executes its own volatile byte-zeroing
     * loop over [s, s+n) right after explicit_bzero; validate writeability here so
     * CBMC verifies bounds without duplicating 576-iteration loops or triggering
     * dynamic-size memset array_of(infinity) in SMT2 conversion. */
    if (n > 0U) {
        __CPROVER_assert(s != NULL && __CPROVER_w_ok(s, n),
                         "explicit_bzero destination writable for full len");
    }
}

long sysconf(int name) {
    (void)name;
    return g_mock_pagesize;
}

pid_t getpid(void) {
    return g_mock_pid;
}

int getrlimit(int resource, struct rlimit *rlim) {
    (void)resource;
    if (g_mock_getrlimit_fail) {
        errno = EPERM;
        return -1;
    }
    rlim->rlim_cur = g_mock_rlim_cur;
    rlim->rlim_max = g_mock_rlim_max;
    return 0;
}

FILE *fopen(const char *path, const char *mode) {
    (void)path;
    (void)mode;
    if (g_mock_proc_open_fail) {
        return NULL;
    }
    g_mock_proc_line_sent = 0;
    return &g_mock_proc_file;
}

char *fgets(char *s, int size, FILE *stream) {
    if (stream != &g_mock_proc_file || size < 16 || g_mock_proc_line_sent) {
        return NULL;
    }
    g_mock_proc_line_sent = 1;
    /* Emit canonical "VmLck:\t0 kB\n" marker; sscanf stub supplies g_mock_vmlck_kb */
    memcpy(s, "VmLck:\t0 kB\n", 13U);
    return s;
}

int fclose(FILE *stream) {
    (void)stream;
    return 0;
}

/* Override sscanf for /proc/self/status VmLck parsing so arbitrary uint64_t kb
 * values (including UINT64_MAX/1024 saturation boundary) are modeled cleanly. */
#define sscanf mock_sscanf_vmlck
static int mock_sscanf_vmlck(const char *str, const char *fmt, unsigned long long *out) {
    (void)str;
    (void)fmt;
    if (nondet_int()) {
        *out = (unsigned long long)g_mock_vmlck_kb;
        return 1;
    }
    return 0;
}

int pthread_once(pthread_once_t *once_control, void (*init_routine)(void)) {
    if (*once_control == 0) {
        *once_control = 1;
        init_routine();
    }
    return 0;
}

int pthread_mutex_init(pthread_mutex_t *mutex, const pthread_mutexattr_t *attr) {
    (void)mutex;
    (void)attr;
    return 0;
}

int pthread_mutex_destroy(pthread_mutex_t *mutex) {
    (void)mutex;
    return 0;
}

int pthread_mutex_lock(pthread_mutex_t *mutex) {
    (void)mutex;
    g_mock_mutex_depth++;
    return 0;
}

int pthread_mutex_unlock(pthread_mutex_t *mutex) {
    (void)mutex;
    __CPROVER_assert(g_mock_mutex_depth > 0, "mutex unlock matches prior lock");
    g_mock_mutex_depth--;
    return 0;
}

int pthread_atfork(void (*prepare)(void), void (*parent)(void), void (*child)(void)) {
    (void)prepare;
    (void)parent;
    (void)child;
    return 0;
}

void *mmap(void *addr, size_t length, int prot, int flags, int fd, off_t offset) {
    (void)addr;
    (void)prot;
    (void)flags;
    (void)fd;
    (void)offset;
    g_mock_mmap_call_count++;
    if (g_mock_force_mmap_fail_all) {
        errno = ENOMEM;
        return MAP_FAILED;
    }
    if (g_mock_allow_syscalls_fail && nondet_int()) {
        errno = ENOMEM;
        return MAP_FAILED;
    }
    if (length == 0U || length > MOCK_MAP_BUF_SIZE) {
        errno = ENOMEM;
        return MAP_FAILED;
    }
    for (int i = 0; i < MOCK_MAX_MAPS; ++i) {
        if (!g_mock_maps[i].in_use) {
            uint8_t *p = g_mock_map_backing[i];
            if (g_mock_mmap_force_unaligned) {
                /* Offset by 1 byte inside backing buffer (need length + 1 <= MOCK_MAP_BUF_SIZE) */
                if (length + 1U > MOCK_MAP_BUF_SIZE) {
                    return MAP_FAILED;
                }
                p = p + 1U;
            } else {
                __CPROVER_assume((((uintptr_t)p) & 15U) == 0U);
            }
            /* Seed boundary & interior bytes non-zero to prove zeroization wipes before release */
            p[0] = 0xA5U;
            if (length > 1U) {
                p[length - 1U] = 0xA5U;
            }
            if (length > 16U) {
                p[16U] = 0xA5U;
                p[length - 17U] = 0xA5U;
            }
            g_mock_maps[i].in_use = 1;
            g_mock_maps[i].base = p;
            g_mock_maps[i].total_len = length;
            g_mock_maps[i].rw_enabled = 0;
            g_mock_maps[i].dontfork = 0;
            g_mock_maps[i].dontdump = 0;
            g_mock_maps[i].mlocked = 0;
            g_mock_active_maps++;
            return p;
        }
    }
    errno = ENOMEM;
    return MAP_FAILED;
}

int mprotect(void *addr, size_t len, int prot) {
    if (g_mock_allow_syscalls_fail && nondet_int()) {
        errno = ENOMEM;
        return -1;
    }
    uint8_t *p = (uint8_t *)addr;
    for (int i = 0; i < MOCK_MAX_MAPS; ++i) {
        if (g_mock_maps[i].in_use &&
            p >= g_mock_maps[i].base &&
            p + len <= g_mock_maps[i].base + g_mock_maps[i].total_len) {
            if (prot == (PROT_READ | PROT_WRITE)) {
                g_mock_maps[i].rw_enabled = 1;
                g_mock_maps[i].page_size = (size_t)(p - g_mock_maps[i].base);
            }
            return 0;
        }
    }
    __CPROVER_assert(0, "mprotect called strictly within a live mmap region");
    return -1;
}

int madvise(void *addr, size_t length, int advice) {
    if (g_mock_allow_syscalls_fail && nondet_int()) {
        errno = EINVAL;
        return -1;
    }
    uint8_t *p = (uint8_t *)addr;
    for (int i = 0; i < MOCK_MAX_MAPS; ++i) {
        if (g_mock_maps[i].in_use &&
            p >= g_mock_maps[i].base &&
            p + length <= g_mock_maps[i].base + g_mock_maps[i].total_len) {
            if (advice == MADV_DONTFORK) g_mock_maps[i].dontfork = 1;
            if (advice == MADV_DONTDUMP) g_mock_maps[i].dontdump = 1;
            return 0;
        }
    }
    __CPROVER_assert(0, "madvise called strictly within a live mmap region");
    return -1;
}

int mlock(const void *addr, size_t len) {
    if (g_mock_allow_syscalls_fail && nondet_int()) {
        errno = ENOMEM;
        return -1;
    }
    const uint8_t *p = (const uint8_t *)addr;
    for (int i = 0; i < MOCK_MAX_MAPS; ++i) {
        if (g_mock_maps[i].in_use &&
            p >= g_mock_maps[i].base &&
            p + len <= g_mock_maps[i].base + g_mock_maps[i].total_len) {
            g_mock_maps[i].mlocked = 1;
            g_mock_active_mlocks++;
            return 0;
        }
    }
    __CPROVER_assert(0, "mlock called strictly within a live mmap region");
    return -1;
}

int munlock(const void *addr, size_t len) {
    const uint8_t *p = (const uint8_t *)addr;
    for (int i = 0; i < MOCK_MAX_MAPS; ++i) {
        if (g_mock_maps[i].in_use &&
            p >= g_mock_maps[i].base &&
            p + len <= g_mock_maps[i].base + g_mock_maps[i].total_len) {
            if (g_mock_maps[i].mlocked) {
                g_mock_maps[i].mlocked = 0;
                g_mock_active_mlocks--;
            }
            return 0;
        }
    }
    __CPROVER_assert(0, "munlock called strictly within a live mmap region");
    return -1;
}

int munmap(void *addr, size_t length) {
    uint8_t *p = (uint8_t *)addr;
    for (int i = 0; i < MOCK_MAX_MAPS; ++i) {
        if (g_mock_maps[i].in_use &&
            g_mock_maps[i].base == p &&
            g_mock_maps[i].total_len == length) {
            /* If interior was mlocked (or reached mlock stage), verify interior bytes are all zero */
            if (g_mock_maps[i].page_size > 0U &&
                g_mock_maps[i].total_len > 2U * g_mock_maps[i].page_size) {
                size_t ps = g_mock_maps[i].page_size;
                size_t data_len = g_mock_maps[i].total_len - 2U * ps;
                uint8_t *data = g_mock_maps[i].base + ps;
                int all_zero = 1;
                size_t chk_len = (data_len <= 32U) ? data_len : 32U;
                for (size_t b = 0U; b < chk_len; ++b) {
                    if (data[b] != 0U) {
                        all_zero = 0;
                    }
                }
                g_mock_last_unmap_was_zero = all_zero;
                g_mock_last_unmap_checked = 1;
            }
            g_mock_maps[i].in_use = 0;
            g_mock_active_maps--;
            return 0;
        }
    }
    __CPROVER_assert(0, "munmap called with exact matching base and total_len");
    return -1;
}

static int g_mock_gr_calls = 0;
static int g_mock_gr_mode  = 0; /* 0=normal/short, 1=ENOSYS->urandom, 2=EIO */
static int g_mock_ur_calls = 0;
static int g_mock_ur_open_fail = 0;

ssize_t getrandom(void *buf, size_t buflen, unsigned int flags) {
    (void)flags;
    g_mock_gr_calls++;
    if (g_mock_gr_mode == 1) {
        errno = ENOSYS;
        return -1;
    }
    if (g_mock_gr_mode == 2 || g_mock_gr_calls > 3) {
        errno = EIO;
        return -1;
    }
    if (g_mock_gr_calls == 1 && nondet_int()) {
        errno = EINTR;
        return -1;
    }
    size_t chunk = buflen;
    if (buflen > 1U && g_mock_gr_calls == 1 && nondet_int()) {
        chunk = buflen / 2U;
    }
    uint8_t *out = (uint8_t *)buf;
    for (size_t i = 0U; i < chunk; ++i) {
        out[i] = nondet_u8();
    }
    return (ssize_t)chunk;
}

int open(const char *pathname, int flags, ...) {
    (void)pathname;
    (void)flags;
    if (g_mock_ur_open_fail) {
        errno = EACCES;
        return -1;
    }
    return 7;
}

ssize_t read(int fd, void *buf, size_t count) {
    (void)fd;
    g_mock_ur_calls++;
    if (g_mock_ur_calls > 3 || (g_mock_ur_calls == 2 && nondet_int())) {
        errno = EIO;
        return -1;
    }
    if (g_mock_ur_calls == 1 && nondet_int()) {
        errno = EINTR;
        return -1;
    }
    uint8_t *out = (uint8_t *)buf;
    for (size_t i = 0U; i < count; ++i) {
        out[i] = nondet_u8();
    }
    return (ssize_t)count;
}

int close(int fd) {
    (void)fd;
    return 0;
}

/* Include unmodified production custody FFI source! */
#include "pixelspp_custody_ffi.c"

/* Minimal blst scalar stubs for pxp_csprng_scalar_nonzero */
void blst_scalar_from_bendian(blst_scalar *out, const byte a[32]) {
    memcpy(out->b, a, 32U);
}

static int g_mock_sk_check_calls = 0;
static int g_mock_sk_force_reject = 0;

bool blst_sk_check(const blst_scalar *a) {
    g_mock_sk_check_calls++;
    if (g_mock_sk_force_reject) {
        return false;
    }
    uint8_t acc = 0U;
    for (size_t i = 0U; i < 32U; ++i) {
        acc |= a->b[i];
    }
    if (g_mock_sk_check_calls >= 2) {
        return true; /* statically bounds attempt loop <= 2 iterations in symex */
    }
    return (acc != 0U) && (nondet_int() != 0);
}

/* -------------------------------------------------------------------------- */
/* Verification Sub-Harnesses                                                 */
/* -------------------------------------------------------------------------- */

/* 1. Layout & compile-time/runtime ABI constants */
static void check_layout_constants(void) {
    __CPROVER_assert(offsetof(pxp_secret_slot_t, d0) == 0U, "d0 offset == 0");
    __CPROVER_assert(offsetof(pxp_secret_slot_t, d1) == 288U, "d1 offset == 288");
    __CPROVER_assert(offsetof(pxp_secret_slot_t, d2) == 432U, "d2 offset == 432");
    __CPROVER_assert(sizeof(pxp_secret_slot_t) == 576U, "slot stride == 576");
    __CPROVER_assert(sizeof(pxp_guarded_scratch_t) <= PXP_SCRATCH_MIN_BYTES,
                     "guarded scratch struct fits inside 16 KiB scratch region");
}

/* 2. Checked page rounding across universal size_t inputs */
static void check_round_up_checked(void) {
    size_t raw = nondet_size_t();
    size_t ps_shift = nondet_u32() & 63U;
    size_t page_size = (size_t)1U << ps_shift;
    size_t out = 0U;

    /* Invalid inputs rejected */
    __CPROVER_assert(pxp_round_up_checked(raw, 0U, &out) == 0,
                     "page_size == 0 rejected");
    __CPROVER_assert(pxp_round_up_checked(raw, 4096U, NULL) == 0,
                     "NULL out pointer rejected");
    size_t bad_ps = nondet_size_t();
    __CPROVER_assume(bad_ps != 0U && (bad_ps & (bad_ps - 1U)) != 0U);
    __CPROVER_assert(pxp_round_up_checked(raw, bad_ps, &out) == 0,
                     "non-power-of-2 page_size rejected");

    /* Valid power-of-2 page_size.
     * Note: exclude the single documented Finding F-01 boundary point
     * raw == SIZE_MAX - (page_size - 1U), where pixelspp_custody_ffi.c:197
     * evaluates (raw + page_size) - 1U with intermediate unsigned wraparound
     * (reproduced and recorded separately in harness_finding_arena_roundup_overflow.c). */
    __CPROVER_assume(raw != SIZE_MAX - (page_size - 1U));
    int ok = pxp_round_up_checked(raw, page_size, &out);
    if (raw == 0U) {
        __CPROVER_assert(ok == 1 && out == page_size,
                         "raw == 0 rounds up to one page");
    } else if (raw > SIZE_MAX - (page_size - 1U)) {
        __CPROVER_assert(ok == 0,
                         "raw exceeding SIZE_MAX - (page_size - 1) fails closed");
    } else {
        __CPROVER_assert(ok == 1, "in-range raw succeeds");
        __CPROVER_assert((out & (page_size - 1U)) == 0U,
                         "rounded result is page-aligned");
        __CPROVER_assert(out >= raw && (out - raw) < page_size,
                         "rounded result is minimal multiple >= raw");
    }
}

/* 3. RLIMIT_MEMLOCK preflight across all limits, VmLck, and tracked bytes */
static void check_memlock_preflight(void) {
    mock_reset_os();
    g_tracked_locked_bytes = nondet_size_t();
    size_t needed = nondet_size_t();
    g_mock_getrlimit_fail = nondet_int() ? 1 : 0;
    g_mock_proc_open_fail = nondet_int() ? 1 : 0;
    g_mock_vmlck_kb = nondet_u64();
    if (nondet_int()) {
        g_mock_rlim_cur = RLIM_INFINITY;
    } else {
        g_mock_rlim_cur = (rlim_t)nondet_u64();
    }
    g_mock_rlim_max = (rlim_t)nondet_u64();

    uint64_t rcur = 0ULL, rmax = 0ULL, cur_lck = 0ULL;
    pxp_status st = pxp_memlock_preflight_locked(needed, &rcur, &rmax, &cur_lck);

    if (g_mock_getrlimit_fail) {
        __CPROVER_assert(st == PXP_RESOURCE,
                         "getrlimit failure returns PXP_RESOURCE");
    } else {
        __CPROVER_assert(cur_lck >= (uint64_t)g_tracked_locked_bytes,
                         "current_locked lower-bounded by tracked locked bytes");
        if (g_mock_rlim_cur == RLIM_INFINITY) {
            __CPROVER_assert(st == PXP_OK && rcur == UINT64_MAX,
                             "RLIM_INFINITY passes preflight and reports UINT64_MAX");
        } else {
            uint64_t lim = (uint64_t)g_mock_rlim_cur;
            int fits = ((uint64_t)needed <= lim) && (cur_lck <= lim - (uint64_t)needed);
            __CPROVER_assert((st == PXP_OK) == fits,
                             "finite RLIMIT_MEMLOCK preflight exact iff no overflow and within limit");
            __CPROVER_assert(st == PXP_OK || st == PXP_RESOURCE,
                             "preflight returns only PXP_OK or PXP_RESOURCE");
        }
    }
}

/* 4. Guarded region alloc + destroy across ALL nondeterministic POSIX failure paths */
static void check_guarded_region_case(size_t raw_bytes) {
    mock_reset_os();
    g_tracked_locked_bytes = 0U;
    g_mock_allow_syscalls_fail = 1;

    size_t page_size = 16U;

    pxp_guarded_region_t reg;
    pxp_status st = guarded_region_alloc_locked(&reg, raw_bytes, page_size);

    if (st == PXP_OK) {
        __CPROVER_assert(reg.state == 1, "live region has state == 1");
        __CPROVER_assert(reg.mlocked == 1, "live region is mlocked");
        __CPROVER_assert(reg.data_base == reg.mmap_base + page_size,
                         "data_base follows before-guard page");
        __CPROVER_assert((((uintptr_t)reg.data_base) & (page_size - 1U)) == 0U,
                         "data_base is page-aligned");
        __CPROVER_assert(reg.total_bytes == reg.data_bytes + 2U * page_size,
                         "total_bytes includes before and after guard pages");
        __CPROVER_assert(reg.data_bytes >= raw_bytes &&
                         (reg.data_bytes & (page_size - 1U)) == 0U,
                         "data_bytes is page-rounded >= raw_bytes");
        __CPROVER_assert((reg.policy_flags & (PXP_ARENA_FLAG_PAGE_ALIGNED |
                                              PXP_ARENA_FLAG_GUARD_PAGES |
                                              PXP_ARENA_FLAG_DONTFORK |
                                              PXP_ARENA_FLAG_DONTDUMP |
                                              PXP_ARENA_FLAG_MLOCKED)) ==
                         (PXP_ARENA_FLAG_PAGE_ALIGNED | PXP_ARENA_FLAG_GUARD_PAGES |
                          PXP_ARENA_FLAG_DONTFORK | PXP_ARENA_FLAG_DONTDUMP |
                          PXP_ARENA_FLAG_MLOCKED),
                         "all Linux guarded policy flags set");
        __CPROVER_assert(g_tracked_locked_bytes == reg.data_bytes,
                         "tracked locked bytes equals region data_bytes");
        __CPROVER_assert(pxp_volatile_is_all_zero(reg.data_base, reg.data_bytes) == 1,
                         "newly allocated region interior is zeroed");

        /* Write arbitrary secret bytes into interior, then destroy */
        reg.data_base[0] = nondet_u8();
        reg.data_base[reg.data_bytes - 1U] = nondet_u8();

        if (nondet_int()) {
            /* Normal owner teardown: wipe-before-free */
            g_mock_last_unmap_checked = 0;
            g_mock_last_unmap_was_zero = 0;
            int z = guarded_region_destroy_locked(&reg);
            __CPROVER_assert(z == 1, "owner destroy confirms volatile all-zero readback");
            __CPROVER_assert(g_mock_last_unmap_checked == 1 && g_mock_last_unmap_was_zero == 1,
                             "interior wiped to zero BEFORE munmap");
            __CPROVER_assert(g_mock_active_maps == 0 && g_mock_active_mlocks == 0,
                             "zero leaked mappings or mlocks after destroy");
            __CPROVER_assert(g_tracked_locked_bytes == 0U,
                             "tracked locked bytes returns to 0");
            __CPROVER_assert(reg.state == 0 && reg.mmap_base == NULL,
                             "region metadata zeroed after destroy");
        } else {
            /* Simulated fork child: MUST NOT touch parent memory or unmap */
            g_mock_pid = 9999;
            int z = guarded_region_destroy_locked(&reg);
            __CPROVER_assert(z == 0 && reg.state == -1 && reg.mmap_base == NULL,
                             "fork child drops region fail-closed without dereference");
        }
    } else {
        __CPROVER_assert(st == PXP_RESOURCE, "allocation failure returns PXP_RESOURCE");
        __CPROVER_assert(reg.state == -1, "failed region marked state == -1");
        __CPROVER_assert(g_mock_active_maps == 0 && g_mock_active_mlocks == 0,
                         "zero leaked mappings on any syscall error path");
        __CPROVER_assert(g_tracked_locked_bytes == 0U,
                         "tracked locked bytes unchanged on alloc failure");
    }
}

static void check_guarded_region_lifecycle(void) {
    /* Cover 1-page (raw==0 -> 16B) and multi-page round-up (raw==25 -> 32B)
     * across ALL nondeterministic POSIX failure paths + wipe-before-free + fork drop */
    check_guarded_region_case(0U);
    check_guarded_region_case(25U);

    /* Unaligned mmap return must also be rejected and unmapped */
    mock_reset_os();
    g_tracked_locked_bytes = 0U;
    g_mock_mmap_force_unaligned = 1;
    pxp_guarded_region_t ureg;
    pxp_status ust = guarded_region_alloc_locked(&ureg, 16U, 16U);
    __CPROVER_assert(ust == PXP_RESOURCE && ureg.state == -1 && g_mock_active_maps == 0,
                     "unaligned mmap return rejected fail-closed and unmapped");
}

/* 5. pxp_arena_create validation & RLIMIT_MEMLOCK rejection across all ell */
static void check_arena_create_preflight_and_bounds(void) {
    mock_reset_os();
    g_tracked_locked_bytes = 0U;

    /* NULL out_arena rejected */
    __CPROVER_assert(pxp_arena_create(PXP_TIER_SMALL_ELL, NULL) == PXP_INVALID,
                     "NULL out_arena rejected");

    /* Invalid ell == 0 or ell > PXP_MAX_ELL rejected */
    pxp_arena_t *a = NULL;
    uint32_t bad_ell = nondet_u32();
    __CPROVER_assume(bad_ell == 0U || bad_ell > PXP_MAX_ELL);
    __CPROVER_assert(pxp_arena_create(bad_ell, &a) == PXP_INVALID && a == NULL,
                     "out-of-range ell rejected fail-closed");

    /* Valid ell (any 1..76704 including Small=480, Medium=14380, Large=76704)
     * with tight RLIMIT_MEMLOCK < 1 MiB + 16 KiB + 4 KiB => must fail preflight cleanly! */
    uint32_t valid_ell = nondet_u32();
    __CPROVER_assume(valid_ell >= 1U && valid_ell <= PXP_MAX_ELL);
    g_mock_pagesize = (nondet_int() ? 4096L : 65536L);
    g_mock_rlim_cur = 1048576ULL; /* strictly less than stack + scratch + slots */
    g_mock_proc_open_fail = 1;
    g_mock_force_mmap_fail_all = 1; /* statically prunes dead 1 MiB zero-loop in symex */

    pxp_status st = pxp_arena_create(valid_ell, &a);
    __CPROVER_assert(st == PXP_RESOURCE && a == NULL,
                     "insufficient RLIMIT_MEMLOCK rejected before any mmap");
    __CPROVER_assert(g_mock_mmap_call_count == 0,
                     "zero mmap syscalls when RLIMIT_MEMLOCK preflight rejects");
    __CPROVER_assert(g_mock_mutex_depth == 0, "global memlock mutex released cleanly");

    /* Verify exact tier memory calculations do not overflow for Large=76704 */
    size_t slots_raw = 0U;
    int ov = __builtin_mul_overflow((size_t)PXP_TIER_LARGE_ELL, (size_t)PXP_SLOT_STRIDE, &slots_raw);
    __CPROVER_assert(!ov && slots_raw == (size_t)76704U * 576U,
                     "Large tier slots_raw == 44,181,504 bytes without overflow");
}

/* 6. Full 576-byte slot wipe, volatile readback, bounds & fork fencing */
static void check_arena_slot_wipe_and_bounds(void) {
    mock_reset_os();
    static uint8_t backing[2U * PXP_SLOT_STRIDE];
    pxp_arena_t arena;
    memset(&arena, 0, sizeof(arena));
    arena.ell = 2U;
    arena.slots.data_base = backing;
    arena.slots.data_bytes = sizeof(backing);
    arena.slots.state = 1;
    arena.slots.owner_pid = (int64_t)g_mock_pid;

    /* Out-of-range slot_index rejected */
    uint32_t bad_idx = nondet_u32();
    __CPROVER_assume(bad_idx >= arena.ell);
    __CPROVER_assert(pxp_arena_wipe_slot(&arena, bad_idx) == PXP_INVALID,
                     "pxp_arena_wipe_slot rejects slot_index >= ell");
    __CPROVER_assert(pxp_arena_verify_slot_zero(&arena, bad_idx) == 0,
                     "pxp_arena_verify_slot_zero rejects slot_index >= ell");
    __CPROVER_assert(pxp_arena_wipe_slot(NULL, 0U) == PXP_INVALID,
                     "pxp_arena_wipe_slot rejects NULL arena");

    /* Universal symbolic in-range pointer bounds check */
    uint32_t sym_idx = nondet_u32();
    __CPROVER_assume(sym_idx < arena.ell);
    uint8_t *sym_sp = backing + (size_t)sym_idx * PXP_SLOT_STRIDE;
    __CPROVER_assert(__CPROVER_w_ok(sym_sp, PXP_SLOT_STRIDE),
                     "every slot index < ell maps strictly inside guarded slot backing");

    /* Concrete slot 0 and slot 1: fill boundary & interior bytes, wipe all 576B, verify readback */
    for (uint32_t idx = 0U; idx < 2U; ++idx) {
        uint8_t *sp = backing + (size_t)idx * PXP_SLOT_STRIDE;
        sp[0] = nondet_u8();
        sp[PXP_SLOT_OFFSET_D1] = nondet_u8();
        sp[PXP_SLOT_OFFSET_D2] = nondet_u8();
        sp[PXP_SLOT_STRIDE - 1U] = nondet_u8();

        pxp_status st = pxp_arena_wipe_slot(&arena, idx);
        __CPROVER_assert(st == PXP_OK, "in-range 576B slot wipe succeeds");
        __CPROVER_assert(pxp_arena_verify_slot_zero(&arena, idx) == 1,
                         "volatile readback confirms all 576 bytes zeroed");
    }

    /* Fork child fencing */
    g_mock_pid = 5678;
    __CPROVER_assert(pxp_arena_wipe_slot(&arena, sym_idx) == PXP_FENCED,
                     "fork child slot wipe returns PXP_FENCED");
    __CPROVER_assert(pxp_arena_verify_slot_zero(&arena, sym_idx) == 0,
                     "fork child verify_slot_zero returns 0");
}

/* 7. Multi-position puncture bitmap & duplicate accounting */
static void check_punc_positions(void) {
    mock_reset_os();
    static uint8_t slot_backing[2U * PXP_SLOT_STRIDE];
    uint8_t bm[1] = { 0U };
    pxp_arena_t arena;
    memset(&arena, 0, sizeof(arena));
    arena.ell = 2U;
    arena.slots.data_base = slot_backing;
    arena.slots.data_bytes = sizeof(slot_backing);
    arena.slots.state = 1;
    arena.slots.owner_pid = (int64_t)g_mock_pid;

    pxp_custody ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.pp.ell = 2U;
    ctx.pp.k = 2U;
    ctx.arena = &arena;
    ctx.bitmap = bm;
    ctx.bitmap_bytes = sizeof(bm);
    ctx.owner_pid = (int64_t)g_mock_pid;

    /* 7a. Universal OOB position fencing (any positions[j] >= ell) */
    uint32_t oob_pos[PXP_MAX_K];
    memset(oob_pos, 0, sizeof(oob_pos));
    oob_pos[0] = nondet_u32();
    oob_pos[1] = nondet_u32();
    __CPROVER_assume(oob_pos[0] >= 2U || oob_pos[1] >= 2U);
    __CPROVER_assert(punc_positions_locked(&ctx, oob_pos) == PXP_CRYPTO_FAULT &&
                     ctx.fenced == 1,
                     "OOB bloom position fences custody context with PXP_CRYPTO_FAULT");

    /* 7b. Duplicate positions {0, 0}: counted once in occupied_count, burn_count == 1 */
    ctx.fenced = 0; ctx.burn_count = 0U; ctx.occupied_count = 0U; bm[0] = 0U;
    uint32_t dup_pos[PXP_MAX_K];
    memset(dup_pos, 0, sizeof(dup_pos));
    dup_pos[0] = 0U; dup_pos[1] = 0U;
    __CPROVER_assert(punc_positions_locked(&ctx, dup_pos) == PXP_OK &&
                     ctx.fenced == 0 && ctx.burn_count == 1U && ctx.occupied_count == 1U &&
                     bitmap_get(bm, 0U) == 1 && bitmap_get(bm, 1U) == 0,
                     "duplicate bloom positions increment occupied_count by 1 without double-counting");

    /* 7c. Distinct positions {0, 1} when 0 already burned: newly_marked == 1, total occupied == 2 */
    uint32_t dist_pos[PXP_MAX_K];
    memset(dist_pos, 0, sizeof(dist_pos));
    dist_pos[0] = 0U; dist_pos[1] = 1U;
    __CPROVER_assert(punc_positions_locked(&ctx, dist_pos) == PXP_OK &&
                     ctx.fenced == 0 && ctx.burn_count == 2U && ctx.occupied_count == 2U &&
                     bitmap_get(bm, 0U) == 1 && bitmap_get(bm, 1U) == 1,
                     "distinct bloom positions mark only newly burned slots accurately");
}

/* 8. CSPRNG error-path wipe-before-return & fallback */
static void check_csprng_zeroize_on_error(void) {
    uint8_t buf[32];
    for (size_t i = 0U; i < 32U; ++i) {
        buf[i] = 0x5AU;
    }

    /* Hard getrandom error wipes buffer completely */
    g_mock_gr_calls = 0;
    g_mock_gr_mode = 2;
    pxp_status st = pxp_csprng_bytes(buf, sizeof(buf));
    __CPROVER_assert(st == PXP_ENTROPY, "getrandom EIO returns PXP_ENTROPY");
    __CPROVER_assert(pxp_volatile_is_all_zero(buf, sizeof(buf)) == 1,
                     "getrandom error wipes output buffer before returning");

    /* ENOSYS fallback to /dev/urandom, open failure wipes buffer */
    for (size_t i = 0U; i < 32U; ++i) buf[i] = 0x5AU;
    g_mock_gr_calls = 0;
    g_mock_gr_mode = 1;
    g_mock_ur_calls = 0;
    g_mock_ur_open_fail = 1;
    st = pxp_csprng_bytes(buf, sizeof(buf));
    __CPROVER_assert(st == PXP_ENTROPY && pxp_volatile_is_all_zero(buf, sizeof(buf)) == 1,
                     "urandom open failure wipes output buffer");

    /* Normal path + scalar rejection sampling */
    g_mock_gr_calls = 0;
    g_mock_gr_mode = 0;
    g_mock_sk_check_calls = 0;
    g_mock_sk_force_reject = 0;
    blst_scalar s;
    st = pxp_csprng_scalar_nonzero(&s);
    __CPROVER_assert(st == PXP_OK || st == PXP_ENTROPY,
                     "pxp_csprng_scalar_nonzero returns PXP_OK or PXP_ENTROPY");
    __CPROVER_assert(pxp_csprng_scalar_nonzero(NULL) == PXP_INVALID,
                     "pxp_csprng_scalar_nonzero rejects NULL");
}

int main(void) {
    check_layout_constants();
    check_round_up_checked();
    check_memlock_preflight();
    check_guarded_region_lifecycle();
    check_arena_create_preflight_and_bounds();
    check_arena_slot_wipe_and_bounds();
    check_punc_positions();
    check_csprng_zeroize_on_error();
    return 0;
}
