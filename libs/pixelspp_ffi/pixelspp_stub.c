/*
 * MoonBit 1.0 RC1 native C-FFI stub for hoskinson/pixelspp_ffi.
 *
 * Security boundary:
 * - Secrets NEVER leave the guarded C11 mlock/PROT_NONE/MADV_DONTFORK arena.
 * - MoonBit receives ONLY opaque generation-counted UInt64 handles.
 * - Stale, closed, or forged handles fail closed with PXP_INVALID.
 */

#define _GNU_SOURCE
#include <moonbit.h>
#include <pthread.h>
#include <stdint.h>
#include <string.h>

#include "csrc/pixelspp_pub.c"
#include "csrc/pixelspp_custody_ffi.c"

/* -------------------------------------------------------------------------- */
/* Generation-counted opaque handle registries (never expose raw pointers)    */
/* -------------------------------------------------------------------------- */

#define MBT_MAX_PUB_HANDLES     64U
#define MBT_MAX_CUSTODY_HANDLES 32U

typedef struct {
    pxp_public *ptr;
    uint32_t    gen;
    int         in_use;
} mbt_pub_slot_t;

typedef struct {
    pxp_custody *ptr;
    uint32_t     gen;
    int          in_use;
} mbt_custody_slot_t;

static pthread_mutex_t    g_mbt_reg_mu = PTHREAD_MUTEX_INITIALIZER;
static mbt_pub_slot_t     g_pub_slots[MBT_MAX_PUB_HANDLES];
static mbt_custody_slot_t g_custody_slots[MBT_MAX_CUSTODY_HANDLES];
static uint32_t           g_next_gen = 1U;

static uint64_t pack_handle(uint32_t idx, uint32_t gen) {
    return (((uint64_t)gen) << 32) | (uint64_t)(idx + 1U);
}

static int unpack_handle(uint64_t h, uint32_t max_slots, uint32_t *out_idx, uint32_t *out_gen) {
    uint32_t raw_idx = (uint32_t)(h & 0xFFFFFFFFULL);
    uint32_t gen     = (uint32_t)(h >> 32);
    if (raw_idx == 0U || raw_idx > max_slots || gen == 0U) {
        return 0;
    }
    *out_idx = raw_idx - 1U;
    *out_gen = gen;
    return 1;
}

static uint64_t register_pub(pxp_public *p) {
    pthread_mutex_lock(&g_mbt_reg_mu);
    for (uint32_t i = 0U; i < MBT_MAX_PUB_HANDLES; ++i) {
        if (!g_pub_slots[i].in_use) {
            uint32_t gen = g_next_gen++;
            if (g_next_gen == 0U) g_next_gen = 1U;
            g_pub_slots[i].ptr    = p;
            g_pub_slots[i].gen    = gen;
            g_pub_slots[i].in_use = 1;
            pthread_mutex_unlock(&g_mbt_reg_mu);
            return pack_handle(i, gen);
        }
    }
    pthread_mutex_unlock(&g_mbt_reg_mu);
    return 0ULL;
}

static pxp_public *lookup_pub_locked(uint64_t h) {
    uint32_t idx = 0U, gen = 0U;
    if (!unpack_handle(h, MBT_MAX_PUB_HANDLES, &idx, &gen)) {
        return NULL;
    }
    if (!g_pub_slots[idx].in_use || g_pub_slots[idx].gen != gen) {
        return NULL;
    }
    return g_pub_slots[idx].ptr;
}

static uint64_t register_custody(pxp_custody *c) {
    pthread_mutex_lock(&g_mbt_reg_mu);
    for (uint32_t i = 0U; i < MBT_MAX_CUSTODY_HANDLES; ++i) {
        if (!g_custody_slots[i].in_use) {
            uint32_t gen = g_next_gen++;
            if (g_next_gen == 0U) g_next_gen = 1U;
            g_custody_slots[i].ptr    = c;
            g_custody_slots[i].gen    = gen;
            g_custody_slots[i].in_use = 1;
            pthread_mutex_unlock(&g_mbt_reg_mu);
            return pack_handle(i, gen);
        }
    }
    pthread_mutex_unlock(&g_mbt_reg_mu);
    return 0ULL;
}

static pxp_custody *lookup_custody_locked(uint64_t h) {
    uint32_t idx = 0U, gen = 0U;
    if (!unpack_handle(h, MBT_MAX_CUSTODY_HANDLES, &idx, &gen)) {
        return NULL;
    }
    if (!g_custody_slots[idx].in_use || g_custody_slots[idx].gen != gen) {
        return NULL;
    }
    return g_custody_slots[idx].ptr;
}

/* -------------------------------------------------------------------------- */
/* Exported MoonBit FFI Functions                                             */
/* -------------------------------------------------------------------------- */

MOONBIT_FFI_EXPORT
void moonbit_pxp_sha256(const uint8_t *data, int32_t len, uint8_t *out32) {
    if (len < 0 || out32 == NULL) return;
    pxp_pub_sha256(out32, data, (size_t)len);
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_decode_g1_check(const uint8_t *bytes, int32_t len) {
    if (bytes == NULL || len != 48) return PXP_INVALID;
    return pxp_pub_decode_g1(bytes, NULL, NULL);
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_decode_g2_check(const uint8_t *bytes, int32_t len) {
    if (bytes == NULL || len != 96) return PXP_INVALID;
    return pxp_pub_decode_g2(bytes, NULL, NULL);
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_compute_membership_digest(const uint8_t *roster, int32_t roster_len,
                                              uint8_t *out32) {
    if (roster == NULL || roster_len < 2 || out32 == NULL) return PXP_INVALID;
    return pxp_pub_compute_membership_digest(roster, (size_t)roster_len, out32);
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_memlock_preflight(uint64_t needed_bytes) {
    if (needed_bytes > (uint64_t)SIZE_MAX) {
        return PXP_RESOURCE;
    }
    return pxp_arena_memlock_preflight((size_t)needed_bytes, NULL, NULL);
}

MOONBIT_FFI_EXPORT
uint64_t moonbit_pxp_public_open(const uint8_t *params, int32_t params_len,
                                 const uint8_t *roster, int32_t roster_len,
                                 int32_t allow_profile, int32_t *out_status) {
    if (out_status == NULL) return 0ULL;
    if (params_len < 0 || roster_len < 0) {
        *out_status = PXP_INVALID;
        return 0ULL;
    }
    pxp_public *ctx = NULL;
    pxp_status st = allow_profile
                        ? pxp_public_open_profile(params, (size_t)params_len,
                                                  roster, (size_t)roster_len, &ctx)
                        : pxp_public_open(params, (size_t)params_len,
                                          roster, (size_t)roster_len, &ctx);
    if (st != PXP_OK) {
        *out_status = st;
        return 0ULL;
    }
    uint64_t h = register_pub(ctx);
    if (h == 0ULL) {
        pxp_public_close(ctx);
        *out_status = PXP_RESOURCE;
        return 0ULL;
    }
    *out_status = PXP_OK;
    return h;
}

MOONBIT_FFI_EXPORT
void moonbit_pxp_public_close(uint64_t handle) {
    pxp_public *ptr = NULL;
    pthread_mutex_lock(&g_mbt_reg_mu);
    uint32_t idx = 0U, gen = 0U;
    if (unpack_handle(handle, MBT_MAX_PUB_HANDLES, &idx, &gen) &&
        g_pub_slots[idx].in_use && g_pub_slots[idx].gen == gen) {
        ptr = g_pub_slots[idx].ptr;
        g_pub_slots[idx].ptr    = NULL;
        g_pub_slots[idx].in_use = 0;
    }
    pthread_mutex_unlock(&g_mbt_reg_mu);
    if (ptr != NULL) {
        pxp_public_close(ptr);
    }
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_public_ppid(uint64_t handle, uint8_t *out32) {
    pthread_mutex_lock(&g_mbt_reg_mu);
    pxp_public *ctx = lookup_pub_locked(handle);
    pxp_status st = (ctx == NULL) ? PXP_INVALID : pxp_public_get_ppid(ctx, out32);
    pthread_mutex_unlock(&g_mbt_reg_mu);
    return st;
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_public_roster_digest(uint64_t handle, uint8_t *out32) {
    pthread_mutex_lock(&g_mbt_reg_mu);
    pxp_public *ctx = lookup_pub_locked(handle);
    pxp_status st = (ctx == NULL) ? PXP_INVALID : pxp_public_get_roster_digest(ctx, out32);
    pthread_mutex_unlock(&g_mbt_reg_mu);
    return st;
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_key_verify(uint64_t handle, const uint8_t *reg, int32_t reg_len) {
    if (reg_len < 0) return PXP_INVALID;
    pthread_mutex_lock(&g_mbt_reg_mu);
    pxp_public *ctx = lookup_pub_locked(handle);
    pxp_status st = (ctx == NULL) ? PXP_INVALID : pxp_key_verify(ctx, reg, (size_t)reg_len);
    pthread_mutex_unlock(&g_mbt_reg_mu);
    return st;
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_key_agg(uint64_t handle, const uint8_t *sel, int32_t sel_len,
                            uint8_t *out96) {
    if (sel_len < 0 || out96 == NULL) return PXP_INVALID;
    pthread_mutex_lock(&g_mbt_reg_mu);
    pxp_public *ctx = lookup_pub_locked(handle);
    pxp_status st = (ctx == NULL) ? PXP_INVALID
                                  : pxp_key_agg(ctx, sel, (size_t)sel_len, out96, PXP_PK_LEN);
    pthread_mutex_unlock(&g_mbt_reg_mu);
    return st;
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_sig_agg(uint64_t handle,
                            const uint8_t *msg, int32_t msg_len,
                            const uint8_t *shares, int32_t shares_len,
                            uint8_t *out_cert, int32_t out_cap,
                            int32_t *out_written) {
    if (out_written != NULL) *out_written = 0;
    if (msg_len < 0 || shares_len < 0 || out_cap < 0 || out_written == NULL) {
        return PXP_INVALID;
    }
    pthread_mutex_lock(&g_mbt_reg_mu);
    pxp_public *ctx = lookup_pub_locked(handle);
    size_t written = 0U;
    pxp_status st = (ctx == NULL)
                        ? PXP_INVALID
                        : pxp_sig_agg(ctx, msg, (size_t)msg_len,
                                      shares, (size_t)shares_len,
                                      out_cert, (size_t)out_cap, &written);
    pthread_mutex_unlock(&g_mbt_reg_mu);
    if (st == PXP_OK) {
        if (written > (size_t)INT32_MAX) {
            return PXP_RESOURCE;
        }
        *out_written = (int32_t)written;
    }
    return st;
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_verify(uint64_t handle,
                           const uint8_t *msg, int32_t msg_len,
                           const uint8_t *cert, int32_t cert_len) {
    if (msg_len < 0 || cert_len < 0) return PXP_INVALID;
    pthread_mutex_lock(&g_mbt_reg_mu);
    pxp_public *ctx = lookup_pub_locked(handle);
    pxp_status st = (ctx == NULL)
                        ? PXP_INVALID
                        : pxp_verify(ctx, msg, (size_t)msg_len, cert, (size_t)cert_len);
    pthread_mutex_unlock(&g_mbt_reg_mu);
    return st;
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_verify_share(uint64_t handle,
                                 const uint8_t *msg, int32_t msg_len,
                                 const uint8_t *share, int32_t share_len) {
    if (msg_len < 0 || share_len != (int32_t)PXP_SHARE_LEN) return PXP_INVALID;
    pthread_mutex_lock(&g_mbt_reg_mu);
    pxp_public *ctx = lookup_pub_locked(handle);
    pxp_status st = (ctx == NULL)
                        ? PXP_INVALID
                        : pxp_pub_verify_share(ctx, msg, (size_t)msg_len, share);
    pthread_mutex_unlock(&g_mbt_reg_mu);
    return st;
}

/*
 * Packed batch format: u32(n) || (u32(msg_len) || msg || u32(cert_len) || cert)[n].
 * If use_randomized != 0, runs non-consensus pxp_verify_batch_randomized (with
 * internally generated CSPRNG + transcript-bound weights, never caller weights);
 * otherwise runs independent per-equation pxp_verify_batch (PXP-034).
 */
MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_verify_batch_packed(uint64_t handle,
                                        const uint8_t *packed, int32_t packed_len,
                                        int32_t use_randomized,
                                        uint8_t *verdicts_out, int32_t verdicts_cap,
                                        uint32_t *first_invalid_out,
                                        uint8_t *digest_out32) {
    if (packed == NULL || packed_len < 4 || verdicts_out == NULL ||
        verdicts_cap <= 0 || first_invalid_out == NULL || digest_out32 == NULL) {
        return PXP_INVALID;
    }
    uint32_t n = read_be32(packed);
    if (n == 0U || n > PXP_MAX_BATCH_N || (uint64_t)n > (uint64_t)(size_t)verdicts_cap) {
        return PXP_INVALID;
    }

    pxp_verify_item_t *items = (pxp_verify_item_t *)calloc(n, sizeof(pxp_verify_item_t));
    if (items == NULL) {
        return PXP_RESOURCE;
    }

    uint64_t off = 4ULL;
    uint64_t total = (uint64_t)(size_t)packed_len;
    for (uint32_t i = 0U; i < n; ++i) {
        if (total - off < 4ULL) { free(items); return PXP_INVALID; }
        uint32_t mlen = read_be32(packed + (size_t)off);
        off += 4ULL;
        if ((uint64_t)mlen > total - off) { free(items); return PXP_INVALID; }
        items[i].message     = packed + (size_t)off;
        items[i].message_len = (size_t)mlen;
        off += (uint64_t)mlen;

        if (total - off < 4ULL) { free(items); return PXP_INVALID; }
        uint32_t clen = read_be32(packed + (size_t)off);
        off += 4ULL;
        if ((uint64_t)clen > total - off) { free(items); return PXP_INVALID; }
        items[i].certificate     = packed + (size_t)off;
        items[i].certificate_len = (size_t)clen;
        off += (uint64_t)clen;
    }
    if (off != total) {
        free(items);
        return PXP_INVALID;
    }

    pthread_mutex_lock(&g_mbt_reg_mu);
    pxp_public *ctx = lookup_pub_locked(handle);
    pxp_status st = PXP_INVALID;
    if (ctx != NULL) {
        if (use_randomized != 0) {
            st = pxp_verify_batch_randomized(ctx, items, (size_t)n,
                                             verdicts_out, first_invalid_out, digest_out32);
        } else {
            st = pxp_verify_batch(ctx, items, (size_t)n,
                                  verdicts_out, first_invalid_out, digest_out32);
        }
    }
    pthread_mutex_unlock(&g_mbt_reg_mu);
    free(items);
    return st;
}

MOONBIT_FFI_EXPORT
uint64_t moonbit_pxp_custody_provision(const uint8_t *params, int32_t params_len,
                                       int32_t member_index, int32_t allow_profile,
                                       uint8_t *reg_out144, int32_t *out_status) {
    if (out_status == NULL) return 0ULL;
    if (params_len != (int32_t)PXP_PARAMS_LEN || member_index < 0 ||
        member_index >= (int32_t)PXP_MAX_ROSTER_N || reg_out144 == NULL) {
        *out_status = PXP_INVALID;
        return 0ULL;
    }
    struct pxp_admission setup;
    memset(&setup, 0, sizeof(setup));
    setup.kind              = PXP_ADMIT_SETUP;
    setup.allow_profile_ell = allow_profile ? 1 : 0;
    setup.params            = params;
    setup.params_len        = (size_t)params_len;
    setup.member_index      = (uint16_t)member_index;

    pxp_custody *ctx = NULL;
    pxp_status st = pxp_custody_provision(&setup, reg_out144, PXP_REG_LEN, &ctx);
    if (st != PXP_OK) {
        *out_status = st;
        return 0ULL;
    }
    uint64_t h = register_custody(ctx);
    if (h == 0ULL) {
        pxp_custody_close(ctx);
        *out_status = PXP_RESOURCE;
        return 0ULL;
    }
    *out_status = PXP_OK;
    return h;
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_custody_activate(uint64_t handle,
                                     const uint8_t *params, int32_t params_len,
                                     const uint8_t *roster, int32_t roster_len,
                                     int32_t member_index, int32_t allow_profile) {
    if (params_len < 0 || roster_len < 0 || member_index < 0 ||
        member_index >= (int32_t)PXP_MAX_ROSTER_N) {
        return PXP_INVALID;
    }
    pthread_mutex_lock(&g_mbt_reg_mu);
    pxp_custody *ctx = lookup_custody_locked(handle);
    if (ctx == NULL) {
        pthread_mutex_unlock(&g_mbt_reg_mu);
        return PXP_INVALID;
    }
    struct pxp_admission act;
    memset(&act, 0, sizeof(act));
    act.kind              = PXP_ADMIT_ACTIVATE;
    act.allow_profile_ell = allow_profile ? 1 : 0;
    act.params            = params;
    act.params_len        = (size_t)params_len;
    act.roster            = roster;
    act.roster_len        = (size_t)roster_len;
    act.member_index      = (uint16_t)member_index;
    pxp_status st = pxp_custody_apply(ctx, &act);
    pthread_mutex_unlock(&g_mbt_reg_mu);
    return st;
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_custody_sign(uint64_t handle,
                                 const uint8_t *msg, int32_t msg_len,
                                 uint8_t *share_out183) {
    if (msg == NULL || msg_len < 0 || share_out183 == NULL) return PXP_INVALID;
    pthread_mutex_lock(&g_mbt_reg_mu);
    pxp_custody *ctx = lookup_custody_locked(handle);
    pxp_status st = PXP_INVALID;
    if (ctx != NULL) {
        struct pxp_admission req;
        memset(&req, 0, sizeof(req));
        req.kind        = PXP_ADMIT_SIGN;
        req.message     = msg;
        req.message_len = (size_t)msg_len;
        st = pxp_custody_sign(ctx, &req, share_out183, PXP_SHARE_LEN);
    }
    pthread_mutex_unlock(&g_mbt_reg_mu);
    return st;
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_custody_sign_candidate(uint64_t handle,
                                           const uint8_t *msg, int32_t msg_len,
                                           uint8_t *share_out183) {
    if (msg == NULL || msg_len < 0 || share_out183 == NULL) return PXP_INVALID;
    pthread_mutex_lock(&g_mbt_reg_mu);
    pxp_custody *ctx = lookup_custody_locked(handle);
    pxp_status st = (ctx == NULL)
                        ? PXP_INVALID
                        : pxp_custody_sign_candidate_guarded(ctx, msg, (size_t)msg_len,
                                                             NULL, NULL, share_out183);
    pthread_mutex_unlock(&g_mbt_reg_mu);
    return st;
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_custody_puncture_commit(uint64_t handle,
                                            const uint8_t *tag, int32_t tag_len) {
    if (tag_len < 0) return PXP_INVALID;
    pthread_mutex_lock(&g_mbt_reg_mu);
    pxp_custody *ctx = lookup_custody_locked(handle);
    pxp_status st = (ctx == NULL)
                        ? PXP_INVALID
                        : pxp_custody_puncture_commit_guarded(ctx,
                                                              tag_len > 0 ? tag : NULL,
                                                              (size_t)tag_len);
    pthread_mutex_unlock(&g_mbt_reg_mu);
    return st;
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_custody_seal_size(uint64_t handle, int32_t *out_size) {
    if (out_size == NULL) return PXP_INVALID;
    *out_size = 0;
    pthread_mutex_lock(&g_mbt_reg_mu);
    pxp_custody *ctx = lookup_custody_locked(handle);
    size_t needed = 0U;
    pxp_status st = (ctx == NULL)
                        ? PXP_INVALID
                        : pxp_custody_seal_survivors_guarded(ctx, NULL, NULL, 0U,
                                                             NULL, 0U, &needed);
    pthread_mutex_unlock(&g_mbt_reg_mu);
    if (st == PXP_OK) {
        if (needed > (size_t)INT32_MAX) return PXP_RESOURCE;
        *out_size = (int32_t)needed;
    }
    return st;
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_custody_seal_survivors(uint64_t handle,
                                           const uint8_t *seal_key, int32_t seal_key_len,
                                           const uint8_t *aad, int32_t aad_len,
                                           uint8_t *out_blob, int32_t out_cap,
                                           int32_t *out_written) {
    if (out_written != NULL) *out_written = 0;
    if (seal_key == NULL || seal_key_len != (int32_t)PXP_SEAL_KEY_LEN ||
        aad_len < 0 || out_blob == NULL || out_cap <= 0 || out_written == NULL) {
        return PXP_INVALID;
    }
    pthread_mutex_lock(&g_mbt_reg_mu);
    pxp_custody *ctx = lookup_custody_locked(handle);
    size_t written = 0U;
    pxp_status st = (ctx == NULL)
                        ? PXP_INVALID
                        : pxp_custody_seal_survivors_guarded(ctx, seal_key,
                                                             aad_len > 0 ? aad : NULL,
                                                             (size_t)aad_len,
                                                             out_blob, (size_t)out_cap,
                                                             &written);
    pthread_mutex_unlock(&g_mbt_reg_mu);
    if (st == PXP_OK) {
        if (written > (size_t)INT32_MAX) return PXP_RESOURCE;
        *out_written = (int32_t)written;
    }
    return st;
}

MOONBIT_FFI_EXPORT
uint64_t moonbit_pxp_custody_open_sealed(const uint8_t *params, int32_t params_len,
                                         const uint8_t *roster, int32_t roster_len,
                                         int32_t member_index, int32_t allow_profile,
                                         const uint8_t *sealed_blob, int32_t sealed_blob_len,
                                         const uint8_t *seal_key, int32_t seal_key_len,
                                         const uint8_t *aad, int32_t aad_len,
                                         int32_t *out_status) {
    if (out_status == NULL) return 0ULL;
    if (params == NULL || params_len != (int32_t)PXP_PARAMS_LEN ||
        roster == NULL || roster_len <= 0 ||
        member_index < 0 || member_index >= (int32_t)PXP_MAX_ROSTER_N ||
        sealed_blob == NULL || sealed_blob_len <= 0 ||
        seal_key == NULL || seal_key_len != (int32_t)PXP_SEAL_KEY_LEN ||
        aad_len < 0) {
        *out_status = PXP_INVALID;
        return 0ULL;
    }
    struct pxp_admission act;
    memset(&act, 0, sizeof(act));
    act.kind              = PXP_ADMIT_ACTIVATE;
    act.allow_profile_ell = allow_profile ? 1 : 0;
    act.params            = params;
    act.params_len        = (size_t)params_len;
    act.roster            = roster;
    act.roster_len        = (size_t)roster_len;
    act.member_index      = (uint16_t)member_index;
    act.sealed_blob       = sealed_blob;
    act.sealed_blob_len   = (size_t)sealed_blob_len;
    act.seal_key          = seal_key;
    act.seal_key_len      = (size_t)seal_key_len;
    act.seal_aad          = aad_len > 0 ? aad : NULL;
    act.seal_aad_len      = (size_t)aad_len;

    pxp_custody *ctx = NULL;
    pxp_status st = pxp_custody_open(&act, &ctx);
    if (st != PXP_OK) {
        *out_status = st;
        return 0ULL;
    }
    uint64_t h = register_custody(ctx);
    if (h == 0ULL) {
        pxp_custody_close(ctx);
        *out_status = PXP_RESOURCE;
        return 0ULL;
    }
    *out_status = PXP_OK;
    return h;
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_custody_punc_tag(uint64_t handle,
                                     const uint8_t *tag, int32_t tag_len) {
    if (tag == NULL || tag_len <= 0) return PXP_INVALID;
    pthread_mutex_lock(&g_mbt_reg_mu);
    pxp_custody *ctx = lookup_custody_locked(handle);
    pxp_status st = PXP_INVALID;
    if (ctx != NULL) {
        struct pxp_admission ev;
        memset(&ev, 0, sizeof(ev));
        ev.kind    = PXP_ADMIT_PUNC;
        ev.tag     = tag;
        ev.tag_len = (size_t)tag_len;
        st = pxp_custody_apply(ctx, &ev);
    }
    pthread_mutex_unlock(&g_mbt_reg_mu);
    return st;
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_custody_retire(uint64_t handle) {
    pthread_mutex_lock(&g_mbt_reg_mu);
    pxp_custody *ctx = lookup_custody_locked(handle);
    pxp_status st = PXP_INVALID;
    if (ctx != NULL) {
        struct pxp_admission ev;
        memset(&ev, 0, sizeof(ev));
        ev.kind = PXP_ADMIT_RETIRE;
        st = pxp_custody_apply(ctx, &ev);
    }
    pthread_mutex_unlock(&g_mbt_reg_mu);
    return st;
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_custody_is_punctured(uint64_t handle,
                                         const uint8_t *tag, int32_t tag_len,
                                         int32_t *out_flag) {
    if (tag_len <= 0 || out_flag == NULL) return PXP_INVALID;
    pthread_mutex_lock(&g_mbt_reg_mu);
    pxp_custody *ctx = lookup_custody_locked(handle);
    int p = 0;
    pxp_status st = (ctx == NULL)
                        ? PXP_INVALID
                        : pxp_custody_is_punctured(ctx, tag, (size_t)tag_len, &p);
    pthread_mutex_unlock(&g_mbt_reg_mu);
    if (st == PXP_OK) *out_flag = p;
    return st;
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_custody_is_fenced(uint64_t handle) {
    pthread_mutex_lock(&g_mbt_reg_mu);
    pxp_custody *ctx = lookup_custody_locked(handle);
    int f = (ctx == NULL) ? 1 : pxp_custody_is_fenced(ctx);
    pthread_mutex_unlock(&g_mbt_reg_mu);
    return f;
}

MOONBIT_FFI_EXPORT
int32_t moonbit_pxp_custody_stats(uint64_t handle, uint64_t *out_fields9) {
    if (out_fields9 == NULL) return PXP_INVALID;
    pthread_mutex_lock(&g_mbt_reg_mu);
    pxp_custody *ctx = lookup_custody_locked(handle);
    pxp_custody_stats_t s;
    pxp_status st = (ctx == NULL) ? PXP_INVALID : pxp_custody_get_stats(ctx, &s);
    pthread_mutex_unlock(&g_mbt_reg_mu);
    if (st != PXP_OK) return st;
    out_fields9[0] = (uint64_t)s.ell;
    out_fields9[1] = (uint64_t)s.slots_locked_bytes;
    out_fields9[2] = (uint64_t)s.total_locked_bytes;
    out_fields9[3] = (uint64_t)s.policy_flags;
    out_fields9[4] = (uint64_t)s.burn_count;
    out_fields9[5] = (uint64_t)s.occupied_count;
    out_fields9[6] = (uint64_t)s.live_count;
    out_fields9[7] = (uint64_t)(s.active > 0 ? s.active : 0);
    out_fields9[8] = (uint64_t)(s.fenced ? 1 : 0);
    return PXP_OK;
}

MOONBIT_FFI_EXPORT
void moonbit_pxp_custody_close(uint64_t handle) {
    pxp_custody *ptr = NULL;
    pthread_mutex_lock(&g_mbt_reg_mu);
    uint32_t idx = 0U, gen = 0U;
    if (unpack_handle(handle, MBT_MAX_CUSTODY_HANDLES, &idx, &gen) &&
        g_custody_slots[idx].in_use && g_custody_slots[idx].gen == gen) {
        ptr = g_custody_slots[idx].ptr;
        g_custody_slots[idx].ptr    = NULL;
        g_custody_slots[idx].in_use = 0;
    }
    pthread_mutex_unlock(&g_mbt_reg_mu);
    if (ptr != NULL) {
        pxp_custody_close(ptr);
    }
}
