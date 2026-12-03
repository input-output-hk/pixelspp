/*
 * Pixels++ v0.1 Native Custody & Guarded Arena Closure Header
 *
 * Strictly isolated custody link closure (libpixelspp_custody.a):
 * - Multi-tier page-aligned mmap + PROT_NONE guard pages (before & after)
 *   + MADV_DONTFORK + MADV_DONTDUMP + mlock with checked RLIMIT_MEMLOCK preflight
 * - Supports Small (480), Medium (14380), Large (76704), and bounded profile sizes
 * - Dedicated 1 MiB guarded operation stack with target-specific stack trampoline
 * - System CSPRNG (getrandom) unbiased rejection scalar sampling
 * - Native KeyGen, Sign (with CRYPTO-Q4 self-verify + puncture-before-return),
 *   and Punc (per-slot explicit_bzero + volatile readback verification)
 * - ZERO raw fork() calls in shipped library (fork canary lives only in test harness)
 */

#ifndef PIXELSPP_CUSTODY_FFI_H
#define PIXELSPP_CUSTODY_FFI_H

#define PIXELSPP_ENABLE_CUSTODY_DECLS 1
#include "pixelspp_pub.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Guarded slot layout constants (design.md Guarded native arena) */
#define PXP_SLOT_OFFSET_D0     0U
#define PXP_SLOT_OFFSET_D1     288U
#define PXP_SLOT_OFFSET_D2     432U
#define PXP_SLOT_STRIDE        576U
#define PXP_SCRATCH_MIN_BYTES  16384U
#define PXP_OP_STACK_BYTES     1048576U /* 1 MiB dedicated guarded operation stack */

/* Guarded survivor sealing wire constants ("PXSS" v1) */
#define PXP_SEAL_KEY_LEN       32U
#define PXP_SEAL_NONCE_LEN     16U
#define PXP_SEAL_HEADER_LEN    346U
#define PXP_SEAL_SLOT_LEN      192U
#define PXP_SEAL_MAC_LEN       32U

/* Arena protection policy flags */
#define PXP_ARENA_FLAG_PAGE_ALIGNED (1U << 0)
#define PXP_ARENA_FLAG_GUARD_PAGES  (1U << 1)
#define PXP_ARENA_FLAG_DONTFORK     (1U << 2)
#define PXP_ARENA_FLAG_DONTDUMP     (1U << 3)
#define PXP_ARENA_FLAG_MLOCKED      (1U << 4)
#define PXP_ARENA_FLAG_STACK_GUARD  (1U << 5)

/* Exact 576-byte guarded secret slot triple */
typedef struct {
    blst_p2 d0; /* offset   0: [rho_l] g2 */
    blst_p1 d1; /* offset 288: [rho_l] h2 */
    blst_p1 d2; /* offset 432: [x] h + [rho_l] (h0 + [H1(l)] h1) */
} pxp_secret_slot_t;

_Static_assert(sizeof(pxp_secret_slot_t) == PXP_SLOT_STRIDE,
               "pxp_secret_slot_t stride must be exactly 576 bytes");

/* Guarded memory region metadata (opaque to callers outside custody) */
typedef struct {
    uint8_t *mmap_base;   /* start of before-guard PROT_NONE page */
    uint8_t *data_base;   /* start of RW + DONTFORK + DONTDUMP + mlock interior */
    size_t   data_bytes;  /* page-rounded interior size */
    size_t   total_bytes; /* data_bytes + 2 * page_size */
    size_t   page_size;
    uint32_t policy_flags;
    int      mlocked;
    int      state;       /* 0=uninit, 1=live, -1=failed_or_forked */
    int64_t  owner_pid;
} pxp_guarded_region_t;

/* Multi-tier guarded custody arena (slots + scratch + 1 MiB operation stack) */
typedef struct {
    uint32_t             ell;
    pxp_guarded_region_t slots;
    pxp_guarded_region_t scratch;
    pxp_guarded_region_t op_stack;
    uint32_t             policy_flags;
} pxp_arena_t;

/* Arena diagnostic & memory budget statistics */
typedef struct {
    uint32_t ell;
    size_t   page_size;
    size_t   slots_raw_bytes;
    size_t   slots_locked_bytes;
    size_t   scratch_locked_bytes;
    size_t   stack_locked_bytes;
    size_t   total_locked_bytes;
    uint64_t rlimit_memlock_cur;
    uint64_t rlimit_memlock_max;
    uint32_t policy_flags;
    uint32_t burn_count;
    uint32_t occupied_count;
    uint32_t live_count;
    int      active;
    int      fenced;
} pxp_custody_stats_t;

/* Admission event kinds for design.md C11 ABI */
typedef enum {
    PXP_ADMIT_SETUP    = 1,
    PXP_ADMIT_ACTIVATE = 2,
    PXP_ADMIT_SIGN     = 3,
    PXP_ADMIT_PUNC     = 4,
    PXP_ADMIT_RETIRE   = 5
} pxp_admission_kind_t;

struct pxp_admission {
    pxp_admission_kind_t kind;
    int                  allow_profile_ell; /* 0 = strict {480,14380,76704}, 1 = 1..76704 */
    const uint8_t       *params;
    size_t               params_len;
    const uint8_t       *roster;
    size_t               roster_len;
    uint16_t             member_index;
    const uint8_t       *message;
    size_t               message_len;
    const uint8_t       *tag;
    size_t               tag_len;
    uint64_t             slot;
    const uint8_t       *sealed_blob;
    size_t               sealed_blob_len;
    const uint8_t       *seal_key;
    size_t               seal_key_len;
    const uint8_t       *seal_aad;
    size_t               seal_aad_len;
};

/* Explicit secure zeroization & volatile readback verification */
void pxp_secure_zero(void *ptr, size_t len);
int  pxp_volatile_is_all_zero(const void *ptr, size_t len);

/* Guarded arena lifecycle & RLIMIT_MEMLOCK preflight */
pxp_status pxp_arena_memlock_preflight(size_t needed_bytes,
                                       uint64_t *out_rlim_cur,
                                       uint64_t *out_current_locked);
pxp_status pxp_arena_create(uint32_t ell, pxp_arena_t **out_arena);
pxp_status pxp_arena_wipe_slot(pxp_arena_t *arena, uint32_t slot_index);
int        pxp_arena_verify_slot_zero(const pxp_arena_t *arena, uint32_t slot_index);
int        pxp_arena_destroy(pxp_arena_t *arena); /* returns 1 iff volatile readback verified zero */

/* System CSPRNG unbiased scalar sampling (0 < s < r, max 128 draws) */
pxp_status pxp_csprng_bytes(uint8_t *out, size_t len);
pxp_status pxp_csprng_scalar_nonzero(blst_scalar *out);

/* Custody handle inspection helpers */
pxp_status pxp_custody_get_registration(const pxp_custody *ctx, uint8_t reg_out[PXP_REG_LEN]);
pxp_status pxp_custody_get_stats(const pxp_custody *ctx, pxp_custody_stats_t *out);
pxp_status pxp_custody_is_punctured(const pxp_custody *ctx,
                                    const uint8_t *tag, size_t tag_len,
                                    int *out_punctured);
pxp_status pxp_custody_is_slot_burned(const pxp_custody *ctx, uint32_t pos,
                                      int *out_burned);
int        pxp_custody_is_fenced(const pxp_custody *ctx);

/*
 * Two-phase durable custody signing in guarded arena:
 * Phase 1: runs guarded-stack Sign + CRYPTO-Q4 3-pairing self-verify and
 * reserves the k Bloom positions, writing the 183-byte candidate share WITHOUT
 * wiping/puncturing yet. Caller MUST commit the durable puncture anchor BEFORE
 * calling Phase 2 and BEFORE releasing the candidate share.
 */
pxp_status pxp_custody_sign_candidate_guarded(pxp_custody *ctx,
                                              const uint8_t *message,
                                              size_t message_len,
                                              uint32_t positions_out[PXP_MAX_K],
                                              uint8_t *k_out,
                                              uint8_t share_out[PXP_SHARE_LEN]);

/*
 * Phase 2: runs explicit_bzero + volatile readback verification on all k
 * derived Bloom positions AFTER durable anchor commit.
 */
pxp_status pxp_custody_puncture_commit_guarded(pxp_custody *ctx,
                                               const uint8_t *tag,
                                               size_t tag_len);

/*
 * Guarded-arena authenticated sealing of surviving (non-punctured) slots.
 * Encrypts surviving slots strictly inside arena->scratch on arena->op_stack
 * (HMAC-SHA256 KDF + SHA-256-CTR + HMAC-SHA256 Encrypt-then-MAC over header,
 * bitmap, ciphertext, and AAD). Burned slots are verified zero and NEVER sealed.
 * Passing out_blob == NULL && out_cap == 0 queries exact required byte length
 * into *out_written.
 */
pxp_status pxp_custody_seal_survivors_guarded(const pxp_custody *ctx,
                                              const uint8_t *seal_key,
                                              const uint8_t *aad,
                                              size_t aad_len,
                                              uint8_t *out_blob,
                                              size_t out_cap,
                                              size_t *out_written);

/*
 * Test-only hooks (EXCLUDED from production libpixelspp_custody.a; compiled
 * ONLY with -DPXP_TEST_HOOKS for conformance tests and benchmarks).
 */
#ifdef PXP_TEST_HOOKS
pxp_status   pxp_custody_sign_direct(pxp_custody *ctx,
                                     const uint8_t *message, size_t message_len,
                                     uint8_t share_out[PXP_SHARE_LEN]);
pxp_status   pxp_custody_punc_tag(pxp_custody *ctx, const uint8_t *tag, size_t tag_len);
pxp_arena_t *pxp_custody_test_arena(pxp_custody *ctx);
pxp_status   pxp_custody_test_corrupt_slot(pxp_custody *ctx, uint32_t pos);
pxp_status   pxp_custody_test_export_surviving_slot(const pxp_custody *ctx,
                                                    uint32_t pos,
                                                    pxp_secret_slot_t *out_slot);
#endif

#ifdef __cplusplus
}
#endif

#endif /* PIXELSPP_CUSTODY_FFI_H */
