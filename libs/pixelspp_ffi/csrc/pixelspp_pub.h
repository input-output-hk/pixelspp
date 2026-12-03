/*
 * Pixels++ v0.1 Public Verification & Aggregation Closure Header
 *
 * Strictly public-only operations: transparent Setup, canonical BLS12-381 G1/G2
 * decoding with mandatory blst_p1_in_g1 / blst_p2_in_g2 prime-order subgroup
 * and non-identity checks, RFC 9380 hashing, independent Bloom evaluation,
 * KeyVerify, pairwise-distinct non-empty KeyAgg, SigAgg, serial pairing Verify,
 * independent batch verification (PXP-034), and randomized multi-pairing batch
 * verification.
 *
 * ZERO secret, arena, custody, keygen, sign, or unchecked Fp12 inversion symbols.
 */

#ifndef PIXELSPP_PUB_H
#define PIXELSPP_PUB_H

#include "pixelspp.h"
#include "blst.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Parsed & validated public parameters + transparently derived G1 bases */
typedef struct {
    uint8_t  mode;
    uint8_t  network_id[32];
    uint64_t epoch;
    uint32_t ell;
    uint8_t  k;
    uint32_t capacity;
    uint64_t first_slot;
    uint8_t  membership_digest[32];
    uint8_t  beacon[32];
    uint8_t  ppid[32];
    uint8_t  salt[32];
    blst_p1  h;
    blst_p1  h0;
    blst_p1  h1;
    blst_p1  h2;
    blst_p1_affine neg_h_aff;
} pxp_pub_params_t;

/* Batch verification item for pxp_verify_batch / pxp_verify_batch_randomized */
typedef struct {
    const uint8_t *message;
    size_t         message_len;
    const uint8_t *certificate;
    size_t         certificate_len;
} pxp_verify_item_t;

/* Public SHA-256 helpers (FIPS 180-4) */
typedef struct {
    uint32_t state[8];
    uint64_t bit_len;
    uint8_t  buf[64];
    size_t   buf_len;
} pxp_sha256_ctx_t;

void pxp_pub_sha256_init(pxp_sha256_ctx_t *ctx);
void pxp_pub_sha256_update(pxp_sha256_ctx_t *ctx, const uint8_t *data, size_t len);
void pxp_pub_sha256_final(pxp_sha256_ctx_t *ctx, uint8_t out32[32]);
void pxp_pub_sha256(uint8_t out32[32], const uint8_t *data, size_t len);

/* Canonical BLS12-381 decoders with mandatory subgroup + non-identity + re-encode checks */
pxp_status pxp_pub_decode_g1(const uint8_t in[48], blst_p1 *out_proj,
                             blst_p1_affine *out_aff);
pxp_status pxp_pub_decode_g2(const uint8_t in[96], blst_p2 *out_proj,
                             blst_p2_affine *out_aff);

/* Parameter parsing & transparent Setup (strict normative tiers: 480, 14380, 76704) */
pxp_status pxp_pub_setup(const uint8_t *params, size_t params_len,
                         pxp_pub_params_t *out);

/* Parameter parsing & transparent Setup allowing any 1 <= ell <= 76704 (for profile benchmarks) */
pxp_status pxp_pub_setup_profile(const uint8_t *params, size_t params_len,
                                 pxp_pub_params_t *out);

/* Open public context allowing any 1 <= ell <= 76704 (for profile benchmarks) */
pxp_status pxp_public_open_profile(const uint8_t *params, size_t params_len,
                                   const uint8_t *roster, size_t roster_len,
                                   pxp_public **out);

/* Inspect derived public identifiers from an opened context */
pxp_status pxp_public_get_ppid(const pxp_public *ctx, uint8_t out32[32]);
pxp_status pxp_public_get_roster_digest(const pxp_public *ctx, uint8_t out32[32]);
pxp_status pxp_public_get_params(const pxp_public *ctx, pxp_pub_params_t *out);
uint16_t   pxp_public_roster_len(const pxp_public *ctx);

/* RFC 9380 scalar/point hashes & independent Bloom filter evaluation */
pxp_status pxp_pub_h1(const uint8_t ppid[32], uint32_t position, blst_scalar *out);
pxp_status pxp_pub_h2(const uint8_t ppid[32], const uint8_t pk_comp[96], blst_p1 *out);
pxp_status pxp_pub_h3(const uint8_t *message, size_t message_len, blst_scalar *out);
pxp_status pxp_pub_bloom_eval_one(const uint8_t salt[32], uint32_t ell,
                                  uint8_t selector,
                                  const uint8_t *tag, size_t tag_len,
                                  uint32_t *out_pos);
pxp_status pxp_pub_bloom_eval_all(const uint8_t salt[32], uint32_t ell, uint8_t k,
                                  const uint8_t *tag, size_t tag_len,
                                  uint32_t out_pos[PXP_MAX_K]);

/* Compute F = h0 + [H1(l)]h1 + [H3(m)]h2 (rejects identity F) */
pxp_status pxp_pub_compute_F(const pxp_pub_params_t *pp, uint32_t pos_l,
                             const uint8_t *message, size_t message_len,
                             blst_p1 *out_F);

/* Frame validation & tag derivation */
pxp_status pxp_pub_validate_message_and_tag(const pxp_public *ctx,
                                            const uint8_t *message,
                                            size_t message_len,
                                            uint64_t *out_slot,
                                            const uint8_t **out_tag,
                                            size_t *out_tag_len,
                                            uint8_t slot_tag_buf[16]);

/* Raw standalone KeyVerify / KeyAgg / pairing equation helpers */
pxp_status pxp_pub_key_verify_raw(const uint8_t ppid[32],
                                  const uint8_t pk_comp[96],
                                  const uint8_t pop_comp[48]);
pxp_status pxp_pub_key_agg_raw(const uint8_t ppid[32],
                               const uint8_t *regs, size_t n_keys,
                               uint8_t out_apk[96]);
pxp_status pxp_pub_verify_pairing(const pxp_pub_params_t *pp,
                                  const blst_p2_affine *apk_aff,
                                  const blst_p1_affine *s1_aff,
                                  const blst_p2_affine *s2_aff,
                                  const blst_p1_affine *F_aff);

/* Verify a single raw share (183 bytes) against its roster member */
pxp_status pxp_pub_verify_share(const pxp_public *ctx,
                                const uint8_t *message, size_t message_len,
                                const uint8_t share[PXP_SHARE_LEN]);

/*
 * Independent per-equation batch verification (PXP-034 / design.md).
 * Each equation executes its own blst_miller_loop_n + blst_final_exp.
 * Writes verdict bytes (0=valid, 1=invalid), first_invalid (0xFFFFFFFF if none),
 * and batch_digest = SHA256("PXP-BATCH-v1" || u32(n) || verdicts || u32(first_invalid)).
 */
pxp_status pxp_verify_batch(const pxp_public *ctx,
                            const pxp_verify_item_t *items, size_t n,
                            uint8_t *verdicts_out,
                            uint32_t *first_invalid_out,
                            uint8_t batch_digest_out[32]);

/*
 * NON-CONSENSUS fast randomized batched multi-pairing verification.
 * Caller-supplied weights are NOT accepted: generates a fresh 256-bit OS
 * CSPRNG seed internally mixed via SHA-256 with the complete batch transcript
 * (ppid, roster_digest, n, and every message/certificate pair) to derive
 * independent non-zero 128-bit scalar weights per item.
 * If entropy acquisition fails, any pre-check fails, or the combined equation
 * fails, automatically falls back to independent per-equation pxp_verify_batch
 * (PXP-034) so exact failing verdicts are returned with zero cross-equation
 * cancellation risk.
 * Consensus verifiers MUST use pxp_verify_batch (PXP-034).
 */
pxp_status pxp_verify_batch_randomized(const pxp_public *ctx,
                                       const pxp_verify_item_t *items, size_t n,
                                       uint8_t *verdicts_out,
                                       uint32_t *first_invalid_out,
                                       uint8_t batch_digest_out[32]);

/* Canonical roster/membership digest helpers (useful for callers & tests) */
pxp_status pxp_pub_compute_membership_digest(const uint8_t *roster,
                                             size_t roster_len,
                                             uint8_t out32[32]);
pxp_status pxp_pub_compute_roster_digest(const uint8_t ppid[32],
                                         const uint8_t *roster,
                                         size_t roster_len,
                                         uint8_t out32[32]);

#ifdef __cplusplus
}
#endif

#endif /* PIXELSPP_PUB_H */
