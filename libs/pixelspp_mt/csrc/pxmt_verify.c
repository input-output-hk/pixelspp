#include "pxmt_verify.h"
#include "pxmt_sha256.h"

#include "blst.h"
#include "blst_aux.h"

#include <limits.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>

/* Pin blst ABI sizes per design.md */
_Static_assert(sizeof(blst_p2) == 288, "pinned blst_p2 ABI size mismatch");
_Static_assert(sizeof(blst_p1) == 144, "pinned blst_p1 ABI size mismatch");
_Static_assert(sizeof(blst_p1_affine) == 96,
               "pinned blst_p1_affine ABI size mismatch");
_Static_assert(sizeof(blst_p2_affine) == 192,
               "pinned blst_p2_affine ABI size mismatch");

struct pxmt_public {
  uint8_t mode;
  uint8_t k;
  uint32_t ell;
  uint32_t capacity;
  uint64_t epoch;
  uint64_t first_slot;
  uint8_t ppid[32];
  uint8_t salt[32];
  uint8_t roster_digest[32];
  blst_p1 h;
  blst_p1 h0;
  blst_p1 h1;
  blst_p1 h2;
  blst_p1_affine neg_h_aff;
  uint16_t roster_n;
  blst_p2 *roster_pk_proj; /* length roster_n, all validated in G2, non-inf */
};

static inline uint16_t rd_be16(const uint8_t *p) {
  return (uint16_t)(((uint16_t)p[0] << 8) | (uint16_t)p[1]);
}

static inline uint32_t rd_be32(const uint8_t *p) {
  return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
         ((uint32_t)p[2] << 8) | (uint32_t)p[3];
}

static inline uint64_t rd_be64(const uint8_t *p) {
  return ((uint64_t)rd_be32(p) << 32) | (uint64_t)rd_be32(p + 4);
}

static inline void wr_be16(uint8_t *p, uint16_t v) {
  p[0] = (uint8_t)(v >> 8);
  p[1] = (uint8_t)v;
}

static inline void wr_be32(uint8_t *p, uint32_t v) {
  p[0] = (uint8_t)(v >> 24);
  p[1] = (uint8_t)(v >> 16);
  p[2] = (uint8_t)(v >> 8);
  p[3] = (uint8_t)v;
}

static inline void wr_be64(uint8_t *p, uint64_t v) {
  wr_be32(p, (uint32_t)(v >> 32));
  wr_be32(p + 4, (uint32_t)v);
}

static int pxmt_ranges_overlap(const void *a, size_t alen, const void *b,
                               size_t blen) {
  if (alen == 0 || blen == 0 || !a || !b) return 0;
  uintptr_t a0 = (uintptr_t)a;
  uintptr_t b0 = (uintptr_t)b;
  if (a0 > UINTPTR_MAX - alen || b0 > UINTPTR_MAX - blen) return 1;
  uintptr_t a1 = a0 + alen;
  uintptr_t b1 = b0 + blen;
  return (a0 < b1) && (b0 < a1);
}

/* Canonical compressed G1 decoder: uncompress, on-curve, projective,
 * blst_p1_in_g1, non-infinity, recompress byte identity. No cofactor clearing. */
static int pxmt_decode_g1_canonical(const uint8_t in[48], blst_p1_affine *aff,
                                    blst_p1 *proj) {
  blst_p1_affine a;
  blst_p1 p;
  uint8_t recomp[48];
  if (blst_p1_uncompress(&a, in) != BLST_SUCCESS) return 0;
  if (!blst_p1_affine_on_curve(&a)) return 0;
  if (blst_p1_affine_is_inf(&a)) return 0;
  blst_p1_from_affine(&p, &a);
  if (blst_p1_is_inf(&p)) return 0;
  if (!blst_p1_in_g1(&p)) return 0;
  blst_p1_compress(recomp, &p);
  if (memcmp(recomp, in, 48) != 0) return 0;
  if (aff) *aff = a;
  if (proj) *proj = p;
  return 1;
}

/* Canonical compressed G2 decoder: uncompress, on-curve, projective,
 * blst_p2_in_g2, non-infinity, recompress byte identity. No cofactor clearing. */
static int pxmt_decode_g2_canonical(const uint8_t in[96], blst_p2_affine *aff,
                                    blst_p2 *proj) {
  blst_p2_affine a;
  blst_p2 p;
  uint8_t recomp[96];
  if (blst_p2_uncompress(&a, in) != BLST_SUCCESS) return 0;
  if (!blst_p2_affine_on_curve(&a)) return 0;
  if (blst_p2_affine_is_inf(&a)) return 0;
  blst_p2_from_affine(&p, &a);
  if (blst_p2_is_inf(&p)) return 0;
  if (!blst_p2_in_g2(&p)) return 0;
  blst_p2_compress(recomp, &p);
  if (memcmp(recomp, in, 96) != 0) return 0;
  if (aff) *aff = a;
  if (proj) *proj = p;
  return 1;
}

/* KeyVerify: validate canonical pk[96] || pop[48] and check independent
 * two-term pairing equation e(pop, g2) * e(-H_2(pk), pk) == 1_GT. */
static pxp_status pxmt_verify_key_pop_pair(const uint8_t ppid[32],
                                           const uint8_t pk_bytes[96],
                                           const uint8_t pop_bytes[48],
                                           blst_p2 *out_pk_proj) {
  static const uint8_t k_dst_h2[] =
      "PXP-V1-H2-BLS12381G1_XMD:SHA-256_SSWU_RO_";
  blst_p2_affine pk_aff;
  blst_p2 pk_proj;
  blst_p1_affine pop_aff;
  blst_p1 pop_proj;
  blst_p1 h2_proj;
  blst_p1_affine neg_h2_aff;
  uint8_t h2_msg[32 + 96];

  if (!pxmt_decode_g2_canonical(pk_bytes, &pk_aff, &pk_proj)) {
    return PXP_INVALID;
  }
  if (!pxmt_decode_g1_canonical(pop_bytes, &pop_aff, &pop_proj)) {
    return PXP_INVALID;
  }

  memcpy(h2_msg, ppid, 32);
  memcpy(h2_msg + 32, pk_bytes, 96);
  blst_hash_to_g1(&h2_proj, h2_msg, sizeof(h2_msg), k_dst_h2,
                  sizeof(k_dst_h2) - 1U, NULL, 0);
  if (blst_p1_is_inf(&h2_proj) || !blst_p1_in_g1(&h2_proj)) {
    return PXP_INVALID;
  }

  blst_p1_cneg(&h2_proj, true);
  blst_p1_to_affine(&neg_h2_aff, &h2_proj);
  const blst_p2_affine *g2_aff = blst_p2_affine_generator();

  if (blst_p1_affine_is_inf(&pop_aff) || blst_p1_affine_is_inf(&neg_h2_aff) ||
      blst_p2_affine_is_inf(g2_aff) || blst_p2_affine_is_inf(&pk_aff)) {
    return PXP_INVALID;
  }

  /* Two-term independent pairing equation: e(pop, g2) * e(-H_2(pk), pk) == 1 */
  const blst_p2_affine *Qs[2] = {g2_aff, &pk_aff};
  const blst_p1_affine *Ps[2] = {&pop_aff, &neg_h2_aff};
  blst_fp12 ml, gt;
  blst_miller_loop_n(&ml, Qs, Ps, 2);
  blst_final_exp(&gt, &ml);
  if (!blst_fp12_is_one(&gt)) {
    return PXP_INVALID;
  }

  if (out_pk_proj) *out_pk_proj = pk_proj;
  return PXP_OK;
}

typedef struct {
  const uint8_t *pk;
} pxmt_pk_ref;

static int cmp_pk_ref(const void *a, const void *b) {
  const pxmt_pk_ref *ra = (const pxmt_pk_ref *)a;
  const pxmt_pk_ref *rb = (const pxmt_pk_ref *)b;
  return memcmp(ra->pk, rb->pk, 96);
}

/* Transparent base derivation: h, h0, h1, h2 from ppid with distinctness &
 * subgroup checks. */
static pxp_status pxmt_derive_bases(const uint8_t ppid[32], blst_p1 bases[4]) {
  uint8_t dst[46] = "PXP-V1-BASE-0-BLS12381G1_XMD:SHA-256_SSWU_RO_";
  for (int i = 0; i < 4; i++) {
    dst[12] = (uint8_t)('0' + i);
    blst_hash_to_g1(&bases[i], ppid, 32, dst, 45, NULL, 0);
    if (blst_p1_is_inf(&bases[i]) || !blst_p1_in_g1(&bases[i])) {
      return PXP_INVALID;
    }
  }
  for (int i = 0; i < 4; i++) {
    for (int j = i + 1; j < 4; j++) {
      if (blst_p1_is_equal(&bases[i], &bases[j])) {
        return PXP_INVALID;
      }
    }
  }
  return PXP_OK;
}

/* RFC 9380 count-1, degree-1 hash-to-field scalar via expand_message_xmd(48)
 * reduced modulo r. Zero is a valid scalar hash per design.md. */
static void pxmt_hash_to_scalar(const uint8_t *msg, size_t msg_len,
                                const uint8_t *dst, size_t dst_len,
                                blst_scalar *out) {
  uint8_t uniform[48];
  blst_expand_message_xmd(uniform, sizeof(uniform), msg, msg_len, dst, dst_len);
  /* Zero scalar is legal per design.md; ignore nonzero-indicator return. */
  (void)blst_scalar_from_be_bytes(out, uniform, sizeof(uniform));
}

/* Bloom selector hash H_BF_j(tag) with exact unbiased rejection sampling
 * ceiling = 2^256 - (2^256 mod ell), max 128 draws. */
static pxp_status pxmt_bloom_eval(const uint8_t salt[32], uint32_t ell,
                                  uint8_t j, const uint8_t *tag,
                                  size_t tag_len, uint32_t *out_pos) {
  if (ell == 0 || tag_len > UINT32_MAX || !out_pos) return PXP_INVALID;

  /* Compute rem256 = 2^256 mod ell using 8 steps of 32-bit shifts.
   * Since ell <= 76704 < 2^17, (rem << 32) < 2^49 < 2^64. */
  uint64_t rem = 1ULL % (uint64_t)ell;
  for (int i = 0; i < 8; i++) {
    rem = (rem << 32) % (uint64_t)ell;
  }
  uint64_t rem256 = rem;
  uint64_t max_w3 = (rem256 == 0) ? UINT64_MAX : (UINT64_MAX - rem256);

  uint8_t hdr[11 + 32 + 1 + 4 + 4];
  memcpy(hdr, "PXP-V1-H_BF", 11);
  memcpy(hdr + 11, salt, 32);
  hdr[43] = j;
  wr_be32(hdr + 48, (uint32_t)tag_len);

  for (uint32_t a = 0; a < PXMT_HBF_MAX_DRAWS; a++) {
    wr_be32(hdr + 44, a);
    pxmt_sha256_ctx sc;
    uint8_t digest[32];
    pxmt_sha256_init(&sc);
    pxmt_sha256_update(&sc, hdr, sizeof(hdr));
    pxmt_sha256_update(&sc, tag, tag_len);
    pxmt_sha256_final(&sc, digest);

    uint64_t w0 = rd_be64(digest);
    uint64_t w1 = rd_be64(digest + 8);
    uint64_t w2 = rd_be64(digest + 16);
    uint64_t w3 = rd_be64(digest + 24);
    if (rem256 != 0 && w0 == UINT64_MAX && w1 == UINT64_MAX &&
        w2 == UINT64_MAX && w3 > max_w3) {
      continue;
    }

    uint64_t acc = 0;
    for (int i = 0; i < 8; i++) {
      uint32_t limb = rd_be32(digest + (size_t)i * 4U);
      acc = ((acc << 32) | (uint64_t)limb) % (uint64_t)ell;
    }
    *out_pos = (uint32_t)acc;
    return PXP_OK;
  }
  return PXP_HASH_FAILURE;
}

pxp_status pxmt_public_open(const uint8_t *params, size_t params_len,
                            const uint8_t *roster, size_t roster_len,
                            pxmt_public **out) {
  if (!out) return PXP_INVALID;
  *out = NULL;
  if (!params || !roster) return PXP_INVALID;
  if (params_len != PXMT_PARAMS_LEN) return PXP_INVALID;
  if (roster_len < 2U + PXMT_ROSTER_ENTRY_LEN ||
      roster_len > PXMT_MAX_ROSTER_LEN) {
    return PXP_INVALID;
  }

  /* 1. Validate params wire format */
  if (memcmp(params, "PXP1", 4) != 0) return PXP_INVALID;
  uint8_t mode = params[4];
  if (mode != 0U && mode != 1U) return PXP_INVALID;
  uint64_t epoch = rd_be64(params + 37);
  uint32_t ell = rd_be32(params + 45);
  if (ell != 480U && ell != 14380U && ell != 76704U) return PXP_INVALID;
  uint8_t k = params[49];
  if (k < 1U || k > 16U) return PXP_INVALID;
  uint32_t capacity = rd_be32(params + 50);
  uint32_t max_cap = ell / (2U * (uint32_t)k);
  if (capacity < 1U || capacity > max_cap) return PXP_INVALID;
  uint64_t first_slot = rd_be64(params + 54);
  if (mode == 0U) {
    if (first_slot != 0U) return PXP_INVALID;
  } else {
    if ((uint64_t)(capacity - 1U) > UINT64_MAX - first_slot) {
      return PXP_INVALID;
    }
  }
  const uint8_t *expected_mem_digest = params + 62;

  /* 2. Derive ppid and salt */
  uint8_t ppid[32];
  {
    pxmt_sha256_ctx sc;
    pxmt_sha256_init(&sc);
    pxmt_sha256_update(&sc, (const uint8_t *)"PXP-PP-v1", 9);
    pxmt_sha256_update(&sc, params, params_len);
    pxmt_sha256_final(&sc, ppid);
  }
  uint8_t salt[32];
  {
    pxmt_sha256_ctx sc;
    pxmt_sha256_init(&sc);
    pxmt_sha256_update(&sc, (const uint8_t *)"PXP-BLOOM-SALT-v1", 17);
    pxmt_sha256_update(&sc, ppid, 32);
    pxmt_sha256_final(&sc, salt);
  }

  /* 3. Validate roster length, strict member_id order, weights, commitment */
  uint16_t n = rd_be16(roster);
  if (n < 1U || n > PXMT_MAX_ROSTER_N) return PXP_INVALID;
  size_t expected_roster_len = 2U + (size_t)n * PXMT_ROSTER_ENTRY_LEN;
  if (roster_len != expected_roster_len) return PXP_INVALID;

  pxmt_sha256_ctx mem_sc;
  pxmt_sha256_init(&mem_sc);
  pxmt_sha256_update(&mem_sc, (const uint8_t *)"PXP-MEMBERS-v1", 14);
  pxmt_sha256_update(&mem_sc, roster, 2);

  uint64_t total_weight = 0;
  for (uint16_t i = 0; i < n; i++) {
    const uint8_t *ent = roster + 2U + (size_t)i * PXMT_ROSTER_ENTRY_LEN;
    if (i > 0) {
      const uint8_t *prev =
          roster + 2U + (size_t)(i - 1U) * PXMT_ROSTER_ENTRY_LEN;
      if (memcmp(prev, ent, 32) >= 0) return PXP_INVALID;
    }
    uint64_t weight = rd_be64(ent + 32);
    if (weight == 0U || weight > UINT64_MAX - total_weight) return PXP_INVALID;
    total_weight += weight;
    pxmt_sha256_update(&mem_sc, ent, 40);
  }
  uint8_t mem_digest[32];
  pxmt_sha256_final(&mem_sc, mem_digest);
  if (memcmp(mem_digest, expected_mem_digest, 32) != 0) return PXP_INVALID;

  /* 4. Check distinct canonical public keys across roster before pairing work */
  pxmt_pk_ref *pk_refs = (pxmt_pk_ref *)calloc((size_t)n, sizeof(pxmt_pk_ref));
  if (!pk_refs) return PXP_RESOURCE;
  for (uint16_t i = 0; i < n; i++) {
    pk_refs[i].pk = roster + 2U + (size_t)i * PXMT_ROSTER_ENTRY_LEN + 40U;
  }
  qsort(pk_refs, (size_t)n, sizeof(pxmt_pk_ref), cmp_pk_ref);
  for (uint16_t i = 1; i < n; i++) {
    if (memcmp(pk_refs[i - 1U].pk, pk_refs[i].pk, 96) == 0) {
      free(pk_refs);
      return PXP_INVALID;
    }
  }
  free(pk_refs);

  /* 5. Derive transparent public G1 bases */
  blst_p1 bases[4];
  pxp_status st = pxmt_derive_bases(ppid, bases);
  if (st != PXP_OK) return st;

  /* 6. Allocate context and verify every member's canonical key & PoP */
  pxmt_public *ctx = (pxmt_public *)calloc(1U, sizeof(pxmt_public));
  if (!ctx) return PXP_RESOURCE;
  ctx->roster_pk_proj = (blst_p2 *)calloc((size_t)n, sizeof(blst_p2));
  if (!ctx->roster_pk_proj) {
    free(ctx);
    return PXP_RESOURCE;
  }

  for (uint16_t i = 0; i < n; i++) {
    const uint8_t *ent = roster + 2U + (size_t)i * PXMT_ROSTER_ENTRY_LEN;
    st = pxmt_verify_key_pop_pair(ppid, ent + 40U, ent + 136U,
                                  &ctx->roster_pk_proj[i]);
    if (st != PXP_OK) {
      pxmt_public_close(ctx);
      return st;
    }
  }

  /* 7. Compute roster_digest = SHA256("PXP-ROSTER-v1" || ppid || roster) */
  {
    pxmt_sha256_ctx rsc;
    pxmt_sha256_init(&rsc);
    pxmt_sha256_update(&rsc, (const uint8_t *)"PXP-ROSTER-v1", 13);
    pxmt_sha256_update(&rsc, ppid, 32);
    pxmt_sha256_update(&rsc, roster, roster_len);
    pxmt_sha256_final(&rsc, ctx->roster_digest);
  }

  ctx->mode = mode;
  ctx->k = k;
  ctx->ell = ell;
  ctx->capacity = capacity;
  ctx->epoch = epoch;
  ctx->first_slot = first_slot;
  memcpy(ctx->ppid, ppid, 32);
  memcpy(ctx->salt, salt, 32);
  ctx->h = bases[0];
  ctx->h0 = bases[1];
  ctx->h1 = bases[2];
  ctx->h2 = bases[3];

  blst_p1 neg_h = ctx->h;
  blst_p1_cneg(&neg_h, true);
  blst_p1_to_affine(&ctx->neg_h_aff, &neg_h);
  if (blst_p1_affine_is_inf(&ctx->neg_h_aff)) {
    pxmt_public_close(ctx);
    return PXP_INVALID;
  }

  ctx->roster_n = n;
  *out = ctx;
  return PXP_OK;
}

void pxmt_public_close(pxmt_public *ctx) {
  if (!ctx) return;
  free(ctx->roster_pk_proj);
  free(ctx);
}

pxp_status pxmt_key_verify(const pxmt_public *ctx, const uint8_t *reg,
                           size_t reg_len) {
  if (!ctx || !reg || reg_len != 144U) return PXP_INVALID;
  return pxmt_verify_key_pop_pair(ctx->ppid, reg, reg + 96U, NULL);
}

pxp_status pxmt_key_agg(const pxmt_public *ctx, const uint8_t *selection,
                        size_t selection_len, uint8_t *out, size_t out_len) {
  if (!ctx || !selection || !out || out_len != 96U) return PXP_INVALID;
  if (selection_len < 4U) return PXP_INVALID;
  if (pxmt_ranges_overlap(selection, selection_len, out, out_len)) {
    return PXP_INVALID;
  }

  uint16_t n = rd_be16(selection);
  if (n < 1U || n > ctx->roster_n) return PXP_INVALID;
  if (selection_len != 2U + (size_t)n * 2U) return PXP_INVALID;

  blst_p2 apk;
  uint16_t prev = 0;
  for (uint16_t i = 0; i < n; i++) {
    uint16_t idx = rd_be16(selection + 2U + (size_t)i * 2U);
    if (idx >= ctx->roster_n) return PXP_INVALID;
    if (i > 0 && idx <= prev) return PXP_INVALID;
    prev = idx;
    if (i == 0) {
      apk = ctx->roster_pk_proj[idx];
    } else {
      blst_p2_add_or_double(&apk, &apk, &ctx->roster_pk_proj[idx]);
    }
  }
  if (blst_p2_is_inf(&apk)) return PXP_INVALID;
  blst_p2_compress(out, &apk);
  return PXP_OK;
}

pxp_status pxmt_verify(const pxmt_public *ctx, const uint8_t *message,
                       size_t message_len, const uint8_t *certificate,
                       size_t certificate_len) {
  static const uint8_t k_dst_h1[] = "PXP-V1-H1-BLS12381FR-XMD:SHA-256";
  static const uint8_t k_dst_h3[] = "PXP-V1-H3-BLS12381FR-XMD:SHA-256";

  if (!ctx || !message || !certificate) return PXP_INVALID;
  if (message_len < PXMT_MIN_MSG_LEN || message_len > PXMT_MAX_MSG_LEN) {
    return PXP_INVALID;
  }
  if (certificate_len < PXMT_MIN_CERT_LEN ||
      certificate_len > PXMT_MAX_CERT_LEN) {
    return PXP_INVALID;
  }

  /* 1. Validate framed message m */
  if (memcmp(message, ctx->ppid, 32) != 0) return PXP_INVALID;
  if (memcmp(message + 32, ctx->roster_digest, 32) != 0) return PXP_INVALID;
  uint64_t slot = rd_be64(message + 64);
  uint32_t payload_len = rd_be32(message + 72);
  if (payload_len < 1U || payload_len > PXMT_MAX_PAYLOAD_LEN) {
    return PXP_INVALID;
  }
  if (message_len != PXMT_MSG_HEADER_LEN + (size_t)payload_len) {
    return PXP_INVALID;
  }
  if (ctx->mode == 0U) {
    if (slot != 0U) return PXP_INVALID;
  } else {
    if (slot < ctx->first_slot ||
        slot > ctx->first_slot + (uint64_t)(ctx->capacity - 1U)) {
      return PXP_INVALID;
    }
  }

  /* 2. Validate certificate framing and aggregate public key */
  if (memcmp(certificate, "PXC1", 4) != 0) return PXP_INVALID;
  if (memcmp(certificate + 4, ctx->ppid, 32) != 0) return PXP_INVALID;
  uint16_t n = rd_be16(certificate + 36);
  if (n < 1U || n > ctx->roster_n) return PXP_INVALID;
  size_t expected_cert_len = 183U + 2U * (size_t)n;
  if (certificate_len != expected_cert_len) return PXP_INVALID;

  blst_p2 apk;
  uint16_t prev = 0;
  for (uint16_t i = 0; i < n; i++) {
    uint16_t idx = rd_be16(certificate + 38U + (size_t)i * 2U);
    if (idx >= ctx->roster_n) return PXP_INVALID;
    if (i > 0 && idx <= prev) return PXP_INVALID;
    prev = idx;
    if (i == 0) {
      apk = ctx->roster_pk_proj[idx];
    } else {
      blst_p2_add_or_double(&apk, &apk, &ctx->roster_pk_proj[idx]);
    }
  }
  if (blst_p2_is_inf(&apk)) return PXP_INVALID;
  blst_p2_affine apk_aff;
  blst_p2_to_affine(&apk_aff, &apk);
  if (blst_p2_affine_is_inf(&apk_aff)) return PXP_INVALID;

  size_t sig_off = 38U + 2U * (size_t)n;
  const uint8_t *s1_bytes = certificate + sig_off;
  const uint8_t *s2_bytes = certificate + sig_off + 48U;
  uint8_t omega = certificate[sig_off + 144U];
  if (omega >= ctx->k) return PXP_INVALID;

  /* 3. Canonical G1/G2 decoding with subgroup and non-infinity checks */
  blst_p1_affine s1_aff;
  blst_p2_affine s2_aff;
  if (!pxmt_decode_g1_canonical(s1_bytes, &s1_aff, NULL)) return PXP_INVALID;
  if (!pxmt_decode_g2_canonical(s2_bytes, &s2_aff, NULL)) return PXP_INVALID;

  /* 4. Recompute tag and Bloom position l = H_BF_omega(tag) */
  uint8_t slot_tag[16];
  const uint8_t *tag_ptr = message;
  size_t tag_len = message_len;
  if (ctx->mode == 1U) {
    wr_be64(slot_tag, ctx->epoch);
    wr_be64(slot_tag + 8, slot);
    tag_ptr = slot_tag;
    tag_len = 16U;
  }

  uint32_t pos_l = 0;
  pxp_status st =
      pxmt_bloom_eval(ctx->salt, ctx->ell, omega, tag_ptr, tag_len, &pos_l);
  if (st != PXP_OK) return st;

  /* 5. Compute F = h0 + [H_1(l)]h1 + [H_3(m)]h2 */
  uint8_t h1_in[36];
  memcpy(h1_in, ctx->ppid, 32);
  wr_be32(h1_in + 32, pos_l);

  blst_scalar s_h1, s_h3;
  pxmt_hash_to_scalar(h1_in, sizeof(h1_in), k_dst_h1, sizeof(k_dst_h1) - 1U,
                      &s_h1);
  pxmt_hash_to_scalar(message, message_len, k_dst_h3, sizeof(k_dst_h3) - 1U,
                      &s_h3);

  blst_p1 t1, t2, f_proj;
  blst_p1_mult(&t1, &ctx->h1, s_h1.b, 255);
  blst_p1_mult(&t2, &ctx->h2, s_h3.b, 255);
  blst_p1_add_or_double(&f_proj, &ctx->h0, &t1);
  blst_p1_add_or_double(&f_proj, &f_proj, &t2);
  if (blst_p1_is_inf(&f_proj)) return PXP_INVALID;

  blst_p1_cneg(&f_proj, true);
  blst_p1_affine neg_f_aff;
  blst_p1_to_affine(&neg_f_aff, &f_proj);

  const blst_p2_affine *g2_aff = blst_p2_affine_generator();

  /* 6. Reject any infinity point before Miller evaluation */
  if (blst_p1_affine_is_inf(&s1_aff) ||
      blst_p1_affine_is_inf(&ctx->neg_h_aff) ||
      blst_p1_affine_is_inf(&neg_f_aff) || blst_p2_affine_is_inf(g2_aff) ||
      blst_p2_affine_is_inf(&apk_aff) || blst_p2_affine_is_inf(&s2_aff)) {
    return PXP_INVALID;
  }

  /* 7. Evaluate independent 3-term Repaired Pixel++ equation with its own
   * blst_final_exp: e(S1, g2) * e(-h, apk) * e(-F, S2) == 1_GT. */
  const blst_p2_affine *Qs[3] = {g2_aff, &apk_aff, &s2_aff};
  const blst_p1_affine *Ps[3] = {&s1_aff, &ctx->neg_h_aff, &neg_f_aff};
  blst_fp12 ml, gt;
  blst_miller_loop_n(&ml, Qs, Ps, 3);
  blst_final_exp(&gt, &ml);

  return blst_fp12_is_one(&gt) ? PXP_OK : PXP_INVALID;
}

void pxmt_cache_init(pxmt_verify_cache *cache) {
  if (!cache) return;
  memset(cache, 0, sizeof(*cache));
}

void pxmt_cache_destroy(pxmt_verify_cache *cache) {
  if (!cache) return;
  for (size_t i = 0; i < PXMT_CACHE_SLOTS; i++) {
    pxmt_public_close(cache->entries[i]);
    free(cache->params_copy[i]);
    free(cache->roster_copy[i]);
  }
  memset(cache, 0, sizeof(*cache));
}

static pxp_status pxmt_cache_get_or_open(pxmt_verify_cache *cache,
                                         const uint8_t *params,
                                         size_t params_len,
                                         const uint8_t *roster,
                                         size_t roster_len,
                                         pxmt_public **out) {
  if (!out) return PXP_INVALID;
  *out = NULL;
  if (!params || !roster || params_len != PXMT_PARAMS_LEN ||
      roster_len < 2U + PXMT_ROSTER_ENTRY_LEN ||
      roster_len > PXMT_MAX_ROSTER_LEN) {
    return PXP_INVALID;
  }

  uint8_t key[32];
  uint8_t len_hdr[8];
  wr_be32(len_hdr, (uint32_t)params_len);
  wr_be32(len_hdr + 4, (uint32_t)roster_len);
  pxmt_sha256_ctx sc;
  pxmt_sha256_init(&sc);
  pxmt_sha256_update(&sc, len_hdr, 8);
  pxmt_sha256_update(&sc, params, params_len);
  pxmt_sha256_update(&sc, roster, roster_len);
  pxmt_sha256_final(&sc, key);

  if (cache) {
    for (size_t i = 0; i < PXMT_CACHE_SLOTS; i++) {
      if (cache->entries[i] && memcmp(cache->keys[i], key, 32) == 0 &&
          cache->params_len[i] == params_len &&
          cache->roster_len[i] == roster_len &&
          memcmp(cache->params_copy[i], params, params_len) == 0 &&
          memcmp(cache->roster_copy[i], roster, roster_len) == 0) {
        cache->lru[i] = ++cache->clock;
        *out = cache->entries[i];
        return PXP_OK;
      }
    }
  }

  pxmt_public *opened = NULL;
  pxp_status open_st =
      pxmt_public_open(params, params_len, roster, roster_len, &opened);
  if (open_st != PXP_OK) {
    return open_st;
  }

  if (!cache) {
    *out = opened;
    return PXP_OK;
  }

  size_t victim = 0;
  uint64_t best_lru = UINT64_MAX;
  for (size_t i = 0; i < PXMT_CACHE_SLOTS; i++) {
    if (!cache->entries[i]) {
      victim = i;
      break;
    }
    if (cache->lru[i] < best_lru) {
      best_lru = cache->lru[i];
      victim = i;
    }
  }

  uint8_t *pc = (uint8_t *)malloc(params_len);
  uint8_t *rc = (uint8_t *)malloc(roster_len);
  if (!pc || !rc) {
    free(pc);
    free(rc);
    pxmt_public_close(opened);
    return PXP_RESOURCE;
  }
  memcpy(pc, params, params_len);
  memcpy(rc, roster, roster_len);

  pxmt_public_close(cache->entries[victim]);
  free(cache->params_copy[victim]);
  free(cache->roster_copy[victim]);

  cache->entries[victim] = opened;
  memcpy(cache->keys[victim], key, 32);
  cache->params_copy[victim] = pc;
  cache->params_len[victim] = params_len;
  cache->roster_copy[victim] = rc;
  cache->roster_len[victim] = roster_len;
  cache->lru[victim] = ++cache->clock;
  *out = opened;
  return PXP_OK;
}

uint8_t pxmt_verify_single_job(pxmt_verify_cache *cache, const uint8_t *params,
                               size_t params_len, const uint8_t *roster,
                               size_t roster_len, const uint8_t *message,
                               size_t message_len, const uint8_t *cert,
                               size_t cert_len) {
  if (!params || !roster || !message || !cert) return PXMT_VERDICT_INVALID;
  if (params_len != PXMT_PARAMS_LEN || roster_len > PXMT_MAX_ROSTER_LEN ||
      message_len > PXMT_MAX_MSG_LEN || cert_len > PXMT_MAX_CERT_LEN) {
    return PXMT_VERDICT_INVALID;
  }

  pxmt_public *ctx = NULL;
  pxp_status open_st = pxmt_cache_get_or_open(cache, params, params_len, roster,
                                              roster_len, &ctx);
  if (open_st == PXP_RESOURCE || open_st == PXP_CRYPTO_FAULT) {
    return PXMT_VERDICT_FAULT;
  }
  if (open_st != PXP_OK || !ctx) return PXMT_VERDICT_INVALID;

  pxp_status st = pxmt_verify(ctx, message, message_len, cert, cert_len);
  if (!cache) pxmt_public_close(ctx);
  if (st == PXP_RESOURCE || st == PXP_CRYPTO_FAULT) {
    return PXMT_VERDICT_FAULT;
  }
  return (st == PXP_OK) ? PXMT_VERDICT_VALID : PXMT_VERDICT_INVALID;
}

int pxmt_verify_ipc_body(pxmt_verify_cache *cache, const uint8_t *body,
                         size_t body_len, uint8_t *out_verdict) {
  if (!body || !out_verdict || body_len < 16U || body_len > PXMT_MAX_BODY_LEN) {
    return -1;
  }
  size_t off = 0;
  uint32_t lens[4];
  const uint8_t *ptrs[4];
  static const uint32_t k_max_lens[4] = {
      PXMT_PARAMS_LEN,
      PXMT_MAX_ROSTER_LEN,
      PXMT_MAX_MSG_LEN,
      PXMT_MAX_CERT_LEN,
  };

  for (int i = 0; i < 4; i++) {
    if (off + 4U > body_len) return -1;
    uint32_t flen = rd_be32(body + off);
    off += 4U;
    if (flen > k_max_lens[i]) return -1;
    if ((size_t)flen > body_len - off) return -1;
    lens[i] = flen;
    ptrs[i] = body + off;
    off += (size_t)flen;
  }
  if (off != body_len) return -1;

  uint8_t verdict = pxmt_verify_single_job(cache, ptrs[0], lens[0], ptrs[1],
                                           lens[1], ptrs[2], lens[2], ptrs[3],
                                           lens[3]);
  *out_verdict = verdict;
  if (verdict == PXMT_VERDICT_FAULT) {
    return -2;
  }
  return 0;
}

void pxmt_compute_batch_digest(uint32_t n, const uint8_t *verdicts,
                               uint32_t *out_first_invalid,
                               uint8_t out_digest[32]) {
  uint32_t first_inv = PXMT_FIRST_INVALID_NONE;
  for (uint32_t i = 0; i < n; i++) {
    if (verdicts[i] != PXMT_VERDICT_VALID) {
      first_inv = i;
      break;
    }
  }
  if (out_first_invalid) *out_first_invalid = first_inv;

  uint8_t n_be[4], fi_be[4];
  wr_be32(n_be, n);
  wr_be32(fi_be, first_inv);

  pxmt_sha256_ctx sc;
  pxmt_sha256_init(&sc);
  pxmt_sha256_update(&sc, (const uint8_t *)"PXP-BATCH-v1", 12);
  pxmt_sha256_update(&sc, n_be, 4);
  if (n > 0 && verdicts) {
    pxmt_sha256_update(&sc, verdicts, (size_t)n);
  }
  pxmt_sha256_update(&sc, fi_be, 4);
  pxmt_sha256_final(&sc, out_digest);
}
