/*
 * Pixels++ v0.1 Public Verification & Aggregation Closure Implementation
 *
 * Strictly public-only C11 translation unit:
 * - Zero secret memory, zero arena/mmap/mlock/madvise/fork/getrandom
 * - Zero blst_keygen / blst_sk_to_pk_* / blst_sign_* / blst_fp12_inverse calls
 * - Mandatory blst_p1_in_g1 / blst_p2_in_g2 prime-order subgroup checks on all
 *   untrusted points without cofactor clearing
 */

#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include "pixelspp_pub.h"

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/syscall.h>
#endif

/* -------------------------------------------------------------------------- */
/* Pinned blst ABI size assertions (design.md Guarded native arena)           */
/* -------------------------------------------------------------------------- */

_Static_assert(sizeof(blst_p2) == 288, "blst_p2 ABI size mismatch (expected 288)");
_Static_assert(sizeof(blst_p1) == 144, "blst_p1 ABI size mismatch (expected 144)");
_Static_assert(sizeof(blst_p1_affine) == 96, "blst_p1_affine ABI size mismatch (expected 96)");
_Static_assert(sizeof(blst_p2_affine) == 192, "blst_p2_affine ABI size mismatch (expected 192)");
_Static_assert(sizeof(blst_scalar) == 32, "blst_scalar ABI size mismatch (expected 32)");

/* -------------------------------------------------------------------------- */
/* Domain separation tags (design.md Curve, hash and Bloom functions)         */
/* -------------------------------------------------------------------------- */

static const uint8_t DST_PP[]         = "PXP-PP-v1";
static const uint8_t DST_BLOOM_SALT[] = "PXP-BLOOM-SALT-v1";
static const uint8_t DST_MEMBERS[]    = "PXP-MEMBERS-v1";
static const uint8_t DST_ROSTER[]     = "PXP-ROSTER-v1";
static const uint8_t DST_HBF[]           = "PXP-V1-H_BF";
static const uint8_t DST_BATCH[]         = "PXP-BATCH-v1";
static const uint8_t DST_BATCH_RAND_TX[] = "PXP-BATCH-RAND-TX-v1";
static const uint8_t DST_BATCH_RAND_W[]  = "PXP-BATCH-RAND-W-v1";

static const uint8_t DST_H1[] = "PXP-V1-H1-BLS12381FR-XMD:SHA-256";
static const uint8_t DST_H2[] = "PXP-V1-H2-BLS12381G1_XMD:SHA-256_SSWU_RO_";
static const uint8_t DST_H3[] = "PXP-V1-H3-BLS12381FR-XMD:SHA-256";

static const uint8_t DST_BASE_0[] = "PXP-V1-BASE-0-BLS12381G1_XMD:SHA-256_SSWU_RO_";
static const uint8_t DST_BASE_1[] = "PXP-V1-BASE-1-BLS12381G1_XMD:SHA-256_SSWU_RO_";
static const uint8_t DST_BASE_2[] = "PXP-V1-BASE-2-BLS12381G1_XMD:SHA-256_SSWU_RO_";
static const uint8_t DST_BASE_3[] = "PXP-V1-BASE-3-BLS12381G1_XMD:SHA-256_SSWU_RO_";

/* -------------------------------------------------------------------------- */
/* Big-endian integer helpers & buffer safety                                 */
/* -------------------------------------------------------------------------- */

static uint16_t read_be16(const uint8_t *p) {
    return (uint16_t)(((uint16_t)p[0] << 8) | (uint16_t)p[1]);
}

static uint32_t read_be32(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
           ((uint32_t)p[2] << 8)  | (uint32_t)p[3];
}

static uint64_t read_be64(const uint8_t *p) {
    return ((uint64_t)p[0] << 56) | ((uint64_t)p[1] << 48) |
           ((uint64_t)p[2] << 40) | ((uint64_t)p[3] << 32) |
           ((uint64_t)p[4] << 24) | ((uint64_t)p[5] << 16) |
           ((uint64_t)p[6] << 8)  | (uint64_t)p[7];
}

static void write_be16(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v >> 8);
    p[1] = (uint8_t)(v & 0xFFU);
}

static void write_be32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v >> 24);
    p[1] = (uint8_t)((v >> 16) & 0xFFU);
    p[2] = (uint8_t)((v >> 8) & 0xFFU);
    p[3] = (uint8_t)(v & 0xFFU);
}

static void write_be64(uint8_t *p, uint64_t v) {
    p[0] = (uint8_t)(v >> 56);
    p[1] = (uint8_t)((v >> 48) & 0xFFU);
    p[2] = (uint8_t)((v >> 40) & 0xFFU);
    p[3] = (uint8_t)((v >> 32) & 0xFFU);
    p[4] = (uint8_t)((v >> 24) & 0xFFU);
    p[5] = (uint8_t)((v >> 16) & 0xFFU);
    p[6] = (uint8_t)((v >> 8) & 0xFFU);
    p[7] = (uint8_t)(v & 0xFFU);
}

static int ranges_overlap(const void *a, size_t alen, const void *b, size_t blen) {
    if (a == NULL || b == NULL || alen == 0U || blen == 0U) {
        return 0;
    }
    uintptr_t a0 = (uintptr_t)a;
    uintptr_t b0 = (uintptr_t)b;
    uintptr_t a1 = (a0 <= UINTPTR_MAX - alen) ? (a0 + alen) : UINTPTR_MAX;
    uintptr_t b1 = (b0 <= UINTPTR_MAX - blen) ? (b0 + blen) : UINTPTR_MAX;
    return (a0 < b1) && (b0 < a1);
}

/* -------------------------------------------------------------------------- */
/* Streaming FIPS 180-4 SHA-256 (avoids large heap allocations on 1 MiB msgs) */
/* -------------------------------------------------------------------------- */

static const uint32_t PXP_SHA256_K[64] = {
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U,
    0x3956c25bU, 0x59f111f1U, 0x923f82a4U, 0xab1c5ed5U,
    0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U,
    0x72be5d74U, 0x80deb1feU, 0x9bdc06a7U, 0xc19bf174U,
    0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU,
    0x2de92c6fU, 0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU,
    0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U,
    0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U,
    0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU, 0x53380d13U,
    0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U,
    0xa2bfe8a1U, 0xa81a664bU, 0xc24b8b70U, 0xc76c51a3U,
    0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U,
    0x19a4c116U, 0x1e376c08U, 0x2748774cU, 0x34b0bcb5U,
    0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
    0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U,
    0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U
};

static inline uint32_t rotr32(uint32_t x, unsigned int n) {
    return (x >> n) | (x << (32U - n));
}

static void sha256_transform(pxp_sha256_ctx_t *ctx, const uint8_t block[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        w[i] = read_be32(block + (size_t)i * 4U);
    }
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = rotr32(w[i - 15], 7U) ^ rotr32(w[i - 15], 18U) ^ (w[i - 15] >> 3U);
        uint32_t s1 = rotr32(w[i - 2], 17U) ^ rotr32(w[i - 2], 19U) ^ (w[i - 2] >> 10U);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }

    uint32_t a = ctx->state[0];
    uint32_t b = ctx->state[1];
    uint32_t c = ctx->state[2];
    uint32_t d = ctx->state[3];
    uint32_t e = ctx->state[4];
    uint32_t f = ctx->state[5];
    uint32_t g = ctx->state[6];
    uint32_t h = ctx->state[7];

    for (int i = 0; i < 64; ++i) {
        uint32_t S1    = rotr32(e, 6U) ^ rotr32(e, 11U) ^ rotr32(e, 25U);
        uint32_t ch    = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + S1 + ch + PXP_SHA256_K[i] + w[i];
        uint32_t S0    = rotr32(a, 2U) ^ rotr32(a, 13U) ^ rotr32(a, 22U);
        uint32_t maj   = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = S0 + maj;

        h = g;
        g = f;
        f = e;
        e = d + temp1;
        d = c;
        c = b;
        b = a;
        a = temp1 + temp2;
    }

    ctx->state[0] += a;
    ctx->state[1] += b;
    ctx->state[2] += c;
    ctx->state[3] += d;
    ctx->state[4] += e;
    ctx->state[5] += f;
    ctx->state[6] += g;
    ctx->state[7] += h;
}

static void sha256_init(pxp_sha256_ctx_t *ctx) {
    ctx->state[0] = 0x6a09e667U;
    ctx->state[1] = 0xbb67ae85U;
    ctx->state[2] = 0x3c6ef372U;
    ctx->state[3] = 0xa54ff53aU;
    ctx->state[4] = 0x510e527fU;
    ctx->state[5] = 0x9b05688cU;
    ctx->state[6] = 0x1f83d9abU;
    ctx->state[7] = 0x5be0cd19U;
    ctx->bit_len  = 0ULL;
    ctx->buf_len  = 0U;
}

static void sha256_update(pxp_sha256_ctx_t *ctx, const uint8_t *data, size_t len) {
    if (len == 0U || data == NULL) {
        return;
    }
    ctx->bit_len += (uint64_t)len * 8ULL;

    if (ctx->buf_len > 0U) {
        size_t take = 64U - ctx->buf_len;
        if (take > len) {
            take = len;
        }
        memcpy(ctx->buf + ctx->buf_len, data, take);
        ctx->buf_len += take;
        data += take;
        len -= take;
        if (ctx->buf_len == 64U) {
            sha256_transform(ctx, ctx->buf);
            ctx->buf_len = 0U;
        }
    }

    while (len >= 64U) {
        sha256_transform(ctx, data);
        data += 64U;
        len -= 64U;
    }

    if (len > 0U) {
        memcpy(ctx->buf, data, len);
        ctx->buf_len = len;
    }
}

static void sha256_final(pxp_sha256_ctx_t *ctx, uint8_t out32[32]) {
    uint64_t total_bits = ctx->bit_len;
    ctx->buf[ctx->buf_len++] = 0x80U;
    if (ctx->buf_len > 56U) {
        memset(ctx->buf + ctx->buf_len, 0, 64U - ctx->buf_len);
        sha256_transform(ctx, ctx->buf);
        ctx->buf_len = 0U;
    }
    memset(ctx->buf + ctx->buf_len, 0, 56U - ctx->buf_len);
    write_be64(ctx->buf + 56U, total_bits);
    sha256_transform(ctx, ctx->buf);
    for (int i = 0; i < 8; ++i) {
        write_be32(out32 + (size_t)i * 4U, ctx->state[i]);
    }
}

void pxp_pub_sha256_init(pxp_sha256_ctx_t *ctx) {
    if (ctx == NULL) {
        return;
    }
    sha256_init(ctx);
}

void pxp_pub_sha256_update(pxp_sha256_ctx_t *ctx, const uint8_t *data, size_t len) {
    if (ctx == NULL) {
        return;
    }
    sha256_update(ctx, data, len);
}

void pxp_pub_sha256_final(pxp_sha256_ctx_t *ctx, uint8_t out32[32]) {
    if (ctx == NULL || out32 == NULL) {
        return;
    }
    sha256_final(ctx, out32);
}

void pxp_pub_sha256(uint8_t out32[32], const uint8_t *data, size_t len) {
    pxp_sha256_ctx_t ctx;
    sha256_init(&ctx);
    sha256_update(&ctx, data, len);
    sha256_final(&ctx, out32);
}

/* -------------------------------------------------------------------------- */
/* Canonical BLS12-381 decoding with mandatory subgroup & non-identity checks */
/* -------------------------------------------------------------------------- */

pxp_status pxp_pub_decode_g1(const uint8_t in[48], blst_p1 *out_proj,
                             blst_p1_affine *out_aff) {
    if (in == NULL) {
        return PXP_INVALID;
    }
    /* Must be compressed (bit 7 = 1) and not infinity (bit 6 = 0) */
    if ((in[0] & 0x80U) == 0U || (in[0] & 0x40U) != 0U) {
        return PXP_INVALID;
    }

    blst_p1_affine aff;
    if (blst_p1_uncompress(&aff, in) != BLST_SUCCESS) {
        return PXP_INVALID;
    }

    blst_p1 proj;
    blst_p1_from_affine(&proj, &aff);

    /* Explicit on-curve, prime-order subgroup (NEVER clear cofactor), non-inf */
    if (!blst_p1_on_curve(&proj) || !blst_p1_in_g1(&proj) || blst_p1_is_inf(&proj)) {
        return PXP_INVALID;
    }

    /* Require exact canonical re-compression byte identity */
    uint8_t reenc[48];
    blst_p1_compress(reenc, &proj);
    if (memcmp(reenc, in, 48U) != 0) {
        return PXP_INVALID;
    }

    if (out_proj != NULL) {
        *out_proj = proj;
    }
    if (out_aff != NULL) {
        *out_aff = aff;
    }
    return PXP_OK;
}

pxp_status pxp_pub_decode_g2(const uint8_t in[96], blst_p2 *out_proj,
                             blst_p2_affine *out_aff) {
    if (in == NULL) {
        return PXP_INVALID;
    }
    /* Must be compressed (bit 7 = 1) and not infinity (bit 6 = 0) */
    if ((in[0] & 0x80U) == 0U || (in[0] & 0x40U) != 0U) {
        return PXP_INVALID;
    }

    blst_p2_affine aff;
    if (blst_p2_uncompress(&aff, in) != BLST_SUCCESS) {
        return PXP_INVALID;
    }

    blst_p2 proj;
    blst_p2_from_affine(&proj, &aff);

    /* Explicit on-curve, prime-order subgroup (NEVER clear cofactor), non-inf */
    if (!blst_p2_on_curve(&proj) || !blst_p2_in_g2(&proj) || blst_p2_is_inf(&proj)) {
        return PXP_INVALID;
    }

    /* Require exact canonical re-compression byte identity */
    uint8_t reenc[96];
    blst_p2_compress(reenc, &proj);
    if (memcmp(reenc, in, 96U) != 0) {
        return PXP_INVALID;
    }

    if (out_proj != NULL) {
        *out_proj = proj;
    }
    if (out_aff != NULL) {
        *out_aff = aff;
    }
    return PXP_OK;
}

/* -------------------------------------------------------------------------- */
/* RFC 9380 Hashing & Independent Bloom Filter Evaluation                     */
/* -------------------------------------------------------------------------- */

static pxp_status hash_to_fr_xmd(const uint8_t *msg, size_t msg_len,
                                 const uint8_t *dst, size_t dst_len,
                                 blst_scalar *out) {
    if ((msg_len > 0U && msg == NULL) || dst == NULL || dst_len == 0U || out == NULL) {
        return PXP_INVALID;
    }
    uint8_t uniform_bytes[48];
    blst_expand_message_xmd(uniform_bytes, sizeof(uniform_bytes),
                            msg, msg_len, dst, dst_len);
    /*
     * Reduce 48-byte unsigned big-endian integer modulo r.
     * Note: zero is a valid scalar hash (design.md), so ignore boolean return.
     */
    (void)blst_scalar_from_be_bytes(out, uniform_bytes, sizeof(uniform_bytes));
    return PXP_OK;
}

pxp_status pxp_pub_h1(const uint8_t ppid[32], uint32_t position, blst_scalar *out) {
    if (ppid == NULL || out == NULL) {
        return PXP_INVALID;
    }
    uint8_t input[36];
    memcpy(input, ppid, 32U);
    write_be32(input + 32U, position);
    return hash_to_fr_xmd(input, sizeof(input), DST_H1, sizeof(DST_H1) - 1U, out);
}

pxp_status pxp_pub_h2(const uint8_t ppid[32], const uint8_t pk_comp[96], blst_p1 *out) {
    if (ppid == NULL || pk_comp == NULL || out == NULL) {
        return PXP_INVALID;
    }
    uint8_t input[128];
    memcpy(input, ppid, 32U);
    memcpy(input + 32U, pk_comp, 96U);

    blst_p1 pt;
    blst_hash_to_g1(&pt, input, sizeof(input),
                    DST_H2, sizeof(DST_H2) - 1U, NULL, 0U);
    if (!blst_p1_on_curve(&pt) || !blst_p1_in_g1(&pt) || blst_p1_is_inf(&pt)) {
        return PXP_CRYPTO_FAULT;
    }
    *out = pt;
    return PXP_OK;
}

pxp_status pxp_pub_h3(const uint8_t *message, size_t message_len, blst_scalar *out) {
    if (message == NULL || message_len == 0U || out == NULL) {
        return PXP_INVALID;
    }
    return hash_to_fr_xmd(message, message_len, DST_H3, sizeof(DST_H3) - 1U, out);
}

static uint64_t mod_2_256(uint32_t ell) {
    /* Computes (2^256) mod ell accurately for 1 <= ell <= 76704 */
    uint64_t r = 1ULL % (uint64_t)ell;
    for (int i = 0; i < 8; ++i) {
        r = (r << 32) % (uint64_t)ell;
    }
    return r;
}

pxp_status pxp_pub_bloom_eval_one(const uint8_t salt[32], uint32_t ell,
                                  uint8_t selector,
                                  const uint8_t *tag, size_t tag_len,
                                  uint32_t *out_pos) {
    if (salt == NULL || ell == 0U || ell > PXP_MAX_ELL || out_pos == NULL) {
        return PXP_INVALID;
    }
    if (tag_len > 0U && tag == NULL) {
        return PXP_INVALID;
    }
    if (tag_len > UINT32_MAX) {
        return PXP_INVALID;
    }

    uint64_t rem = mod_2_256(ell);
    /* ceiling = 2^256 - rem; if rem == 0, every 256-bit v < 2^256 is accepted */
    uint64_t low_limit = (rem == 0ULL) ? 0ULL : (uint64_t)(0ULL - rem);

    uint8_t len_be[4];
    write_be32(len_be, (uint32_t)tag_len);

    for (uint32_t attempt = 0U; attempt < PXP_MAX_HASH_DRAWS; ++attempt) {
        uint8_t a_be[4];
        write_be32(a_be, attempt);

        pxp_sha256_ctx_t hctx;
        uint8_t digest[32];
        sha256_init(&hctx);
        sha256_update(&hctx, DST_HBF, sizeof(DST_HBF) - 1U);
        sha256_update(&hctx, salt, 32U);
        sha256_update(&hctx, &selector, 1U);
        sha256_update(&hctx, a_be, 4U);
        sha256_update(&hctx, len_be, 4U);
        if (tag_len > 0U) {
            sha256_update(&hctx, tag, tag_len);
        }
        sha256_final(&hctx, digest);

        int accept = 1;
        if (rem != 0ULL) {
            uint64_t w0 = read_be64(digest + 0U);
            uint64_t w1 = read_be64(digest + 8U);
            uint64_t w2 = read_be64(digest + 16U);
            uint64_t w3 = read_be64(digest + 24U);
            if (w0 == UINT64_MAX && w1 == UINT64_MAX && w2 == UINT64_MAX && w3 >= low_limit) {
                accept = 0;
            }
        }

        if (accept) {
            uint64_t acc = 0ULL;
            for (int i = 0; i < 8; ++i) {
                uint32_t word = read_be32(digest + (size_t)i * 4U);
                acc = ((acc << 32) | (uint64_t)word) % (uint64_t)ell;
            }
            *out_pos = (uint32_t)acc;
            return PXP_OK;
        }
    }
    return PXP_HASH_FAILURE;
}

pxp_status pxp_pub_bloom_eval_all(const uint8_t salt[32], uint32_t ell, uint8_t k,
                                  const uint8_t *tag, size_t tag_len,
                                  uint32_t out_pos[PXP_MAX_K]) {
    if (k == 0U || k > PXP_MAX_K || out_pos == NULL) {
        return PXP_INVALID;
    }
    for (uint8_t j = 0U; j < k; ++j) {
        pxp_status st = pxp_pub_bloom_eval_one(salt, ell, j, tag, tag_len, &out_pos[j]);
        if (st != PXP_OK) {
            return st;
        }
    }
    return PXP_OK;
}

/* -------------------------------------------------------------------------- */
/* Transparent Setup (design.md Parameters & Curve sections)                  */
/* -------------------------------------------------------------------------- */

static pxp_status derive_base_g1(const uint8_t ppid[32], const uint8_t *dst,
                                 size_t dst_len, blst_p1 *out) {
    blst_p1 pt;
    blst_hash_to_g1(&pt, ppid, 32U, dst, dst_len, NULL, 0U);
    if (!blst_p1_on_curve(&pt) || !blst_p1_in_g1(&pt) || blst_p1_is_inf(&pt)) {
        return PXP_CRYPTO_FAULT;
    }
    *out = pt;
    return PXP_OK;
}

static pxp_status setup_internal(const uint8_t *params, size_t params_len,
                                 int strict_tiers, pxp_pub_params_t *out) {
    if (params == NULL || params_len != PXP_PARAMS_LEN || out == NULL) {
        return PXP_INVALID;
    }
    if (memcmp(params, "PXP1", 4U) != 0) {
        return PXP_INVALID;
    }

    uint8_t  mode       = params[4];
    uint64_t epoch      = read_be64(params + 37U);
    uint32_t ell        = read_be32(params + 45U);
    uint8_t  k          = params[49];
    uint32_t capacity   = read_be32(params + 50U);
    uint64_t first_slot = read_be64(params + 54U);

    if (mode != PXP_MODE_MESSAGE && mode != PXP_MODE_SLOT_TAG) {
        return PXP_INVALID;
    }
    if (strict_tiers) {
        if (ell != PXP_TIER_SMALL_ELL && ell != PXP_TIER_MEDIUM_ELL &&
            ell != PXP_TIER_LARGE_ELL) {
            return PXP_INVALID;
        }
    } else {
        if (ell == 0U || ell > PXP_MAX_ELL) {
            return PXP_INVALID;
        }
    }
    if (k < 1U || k > PXP_MAX_K) {
        return PXP_INVALID;
    }
    uint32_t max_cap = ell / (2U * (uint32_t)k);
    if (capacity < 1U || capacity > max_cap) {
        return PXP_INVALID;
    }
    if (mode == PXP_MODE_MESSAGE) {
        if (first_slot != 0ULL) {
            return PXP_INVALID;
        }
    } else {
        /* Reject overflow in first_slot + (capacity - 1) */
        if (first_slot > UINT64_MAX - (uint64_t)(capacity - 1U)) {
            return PXP_INVALID;
        }
    }

    pxp_pub_params_t tmp;
    memset(&tmp, 0, sizeof(tmp));
    tmp.mode       = mode;
    tmp.epoch      = epoch;
    tmp.ell        = ell;
    tmp.k          = k;
    tmp.capacity   = capacity;
    tmp.first_slot = first_slot;
    memcpy(tmp.network_id,        params + 5U,  32U);
    memcpy(tmp.membership_digest, params + 62U, 32U);
    memcpy(tmp.beacon,            params + 94U, 32U);

    /* ppid = SHA256("PXP-PP-v1" || params) */
    {
        pxp_sha256_ctx_t hctx;
        sha256_init(&hctx);
        sha256_update(&hctx, DST_PP, sizeof(DST_PP) - 1U);
        sha256_update(&hctx, params, PXP_PARAMS_LEN);
        sha256_final(&hctx, tmp.ppid);
    }

    /* salt = SHA256("PXP-BLOOM-SALT-v1" || ppid) */
    {
        pxp_sha256_ctx_t hctx;
        sha256_init(&hctx);
        sha256_update(&hctx, DST_BLOOM_SALT, sizeof(DST_BLOOM_SALT) - 1U);
        sha256_update(&hctx, tmp.ppid, 32U);
        sha256_final(&hctx, tmp.salt);
    }

    /* Transparently derive bases h, h0, h1, h2 and enforce pairwise distinctness */
    pxp_status st;
    if ((st = derive_base_g1(tmp.ppid, DST_BASE_0, sizeof(DST_BASE_0) - 1U, &tmp.h))  != PXP_OK ||
        (st = derive_base_g1(tmp.ppid, DST_BASE_1, sizeof(DST_BASE_1) - 1U, &tmp.h0)) != PXP_OK ||
        (st = derive_base_g1(tmp.ppid, DST_BASE_2, sizeof(DST_BASE_2) - 1U, &tmp.h1)) != PXP_OK ||
        (st = derive_base_g1(tmp.ppid, DST_BASE_3, sizeof(DST_BASE_3) - 1U, &tmp.h2)) != PXP_OK) {
        return st;
    }

    const blst_p1 *bases[4] = { &tmp.h, &tmp.h0, &tmp.h1, &tmp.h2 };
    for (int i = 0; i < 4; ++i) {
        for (int j = i + 1; j < 4; ++j) {
            if (blst_p1_is_equal(bases[i], bases[j])) {
                return PXP_CRYPTO_FAULT;
            }
        }
    }

    blst_p1 neg_h = tmp.h;
    blst_p1_cneg(&neg_h, true);
    blst_p1_to_affine(&tmp.neg_h_aff, &neg_h);
    if (blst_p1_affine_is_inf(&tmp.neg_h_aff)) {
        return PXP_CRYPTO_FAULT;
    }

    *out = tmp;
    return PXP_OK;
}

pxp_status pxp_pub_setup(const uint8_t *params, size_t params_len,
                         pxp_pub_params_t *out) {
    return setup_internal(params, params_len, 1, out);
}

pxp_status pxp_pub_setup_profile(const uint8_t *params, size_t params_len,
                                 pxp_pub_params_t *out) {
    return setup_internal(params, params_len, 0, out);
}

/* -------------------------------------------------------------------------- */
/* Pairing equations & standalone KeyVerify / KeyAgg                          */
/* -------------------------------------------------------------------------- */

pxp_status pxp_pub_compute_F(const pxp_pub_params_t *pp, uint32_t pos_l,
                             const uint8_t *message, size_t message_len,
                             blst_p1 *out_F) {
    if (pp == NULL || message == NULL || message_len == 0U || out_F == NULL ||
        pos_l >= pp->ell) {
        return PXP_INVALID;
    }

    blst_scalar s_h1;
    blst_scalar s_h3;
    pxp_status st = pxp_pub_h1(pp->ppid, pos_l, &s_h1);
    if (st != PXP_OK) {
        return st;
    }
    st = pxp_pub_h3(message, message_len, &s_h3);
    if (st != PXP_OK) {
        return st;
    }

    /* F = h0 + [H1(l)]h1 + [H3(m)]h2 */
    blst_p1 t1, t2, acc;
    blst_p1_mult(&t1, &pp->h1, s_h1.b, 255U);
    blst_p1_mult(&t2, &pp->h2, s_h3.b, 255U);
    blst_p1_add_or_double(&acc, &pp->h0, &t1);
    blst_p1_add_or_double(&acc, &acc, &t2);

    if (blst_p1_is_inf(&acc)) {
        return PXP_INVALID;
    }
    *out_F = acc;
    return PXP_OK;
}

pxp_status pxp_pub_verify_pairing(const pxp_pub_params_t *pp,
                                  const blst_p2_affine *apk_aff,
                                  const blst_p1_affine *s1_aff,
                                  const blst_p2_affine *s2_aff,
                                  const blst_p1_affine *F_aff) {
    if (pp == NULL || apk_aff == NULL || s1_aff == NULL || s2_aff == NULL || F_aff == NULL) {
        return PXP_INVALID;
    }
    if (blst_p2_affine_is_inf(apk_aff) || blst_p1_affine_is_inf(s1_aff) ||
        blst_p2_affine_is_inf(s2_aff)  || blst_p1_affine_is_inf(F_aff)  ||
        blst_p1_affine_is_inf(&pp->neg_h_aff)) {
        return PXP_INVALID;
    }

    /* Negate F for e(S1, g2) * e(-h, apk) * e(-F, S2) == 1_GT */
    blst_p1 neg_F_proj;
    blst_p1_affine neg_F_aff;
    blst_p1_from_affine(&neg_F_proj, F_aff);
    blst_p1_cneg(&neg_F_proj, true);
    blst_p1_to_affine(&neg_F_aff, &neg_F_proj);
    if (blst_p1_affine_is_inf(&neg_F_aff)) {
        return PXP_INVALID;
    }

    const blst_p2_affine *Qs[3] = { &BLS12_381_G2, apk_aff, s2_aff };
    const blst_p1_affine *Ps[3] = { s1_aff, &pp->neg_h_aff, &neg_F_aff };

    blst_fp12 miller, gt;
    blst_miller_loop_n(&miller, Qs, Ps, 3U);
    blst_final_exp(&gt, &miller);
    return blst_fp12_is_one(&gt) ? PXP_OK : PXP_INVALID;
}

pxp_status pxp_pub_key_verify_raw(const uint8_t ppid[32],
                                  const uint8_t pk_comp[96],
                                  const uint8_t pop_comp[48]) {
    if (ppid == NULL || pk_comp == NULL || pop_comp == NULL) {
        return PXP_INVALID;
    }

    blst_p2_affine pk_aff;
    blst_p1_affine pop_aff;
    if (pxp_pub_decode_g2(pk_comp, NULL, &pk_aff) != PXP_OK) {
        return PXP_INVALID;
    }
    if (pxp_pub_decode_g1(pop_comp, NULL, &pop_aff) != PXP_OK) {
        return PXP_INVALID;
    }

    blst_p1 h2_proj;
    pxp_status st = pxp_pub_h2(ppid, pk_comp, &h2_proj);
    if (st != PXP_OK) {
        return st;
    }
    blst_p1_cneg(&h2_proj, true);
    blst_p1_affine neg_h2_aff;
    blst_p1_to_affine(&neg_h2_aff, &h2_proj);
    if (blst_p1_affine_is_inf(&neg_h2_aff)) {
        return PXP_INVALID;
    }

    /* Check e(pop, g2) * e(-H2(pk), pk) == 1_GT */
    const blst_p2_affine *Qs[2] = { &BLS12_381_G2, &pk_aff };
    const blst_p1_affine *Ps[2] = { &pop_aff, &neg_h2_aff };

    blst_fp12 miller, gt;
    blst_miller_loop_n(&miller, Qs, Ps, 2U);
    blst_final_exp(&gt, &miller);
    return blst_fp12_is_one(&gt) ? PXP_OK : PXP_INVALID;
}

pxp_status pxp_pub_key_agg_raw(const uint8_t ppid[32],
                               const uint8_t *regs, size_t n_keys,
                               uint8_t out_apk[96]) {
    if (ppid == NULL || regs == NULL || out_apk == NULL ||
        n_keys == 0U || n_keys > PXP_MAX_ROSTER_N) {
        return PXP_INVALID;
    }
    if (ranges_overlap(regs, n_keys * PXP_REG_LEN, out_apk, PXP_PK_LEN)) {
        return PXP_INVALID;
    }

    blst_p2 acc;
    memset(&acc, 0, sizeof(acc));

    for (size_t i = 0U; i < n_keys; ++i) {
        const uint8_t *pk_i  = regs + i * PXP_REG_LEN;
        const uint8_t *pop_i = pk_i + PXP_PK_LEN;

        /* Reject duplicate canonical public keys (pairwise distinctness) */
        for (size_t j = 0U; j < i; ++j) {
            const uint8_t *pk_j = regs + j * PXP_REG_LEN;
            if (memcmp(pk_i, pk_j, PXP_PK_LEN) == 0) {
                return PXP_INVALID;
            }
        }

        if (pxp_pub_key_verify_raw(ppid, pk_i, pop_i) != PXP_OK) {
            return PXP_INVALID;
        }

        blst_p2 pk_proj;
        if (pxp_pub_decode_g2(pk_i, &pk_proj, NULL) != PXP_OK) {
            return PXP_INVALID;
        }

        if (i == 0U) {
            acc = pk_proj;
        } else {
            blst_p2_add_or_double(&acc, &acc, &pk_proj);
        }
    }

    if (blst_p2_is_inf(&acc) || !blst_p2_in_g2(&acc)) {
        return PXP_INVALID;
    }

    uint8_t tmp_apk[PXP_PK_LEN];
    blst_p2_compress(tmp_apk, &acc);
    memcpy(out_apk, tmp_apk, PXP_PK_LEN);
    return PXP_OK;
}

/* -------------------------------------------------------------------------- */
/* Public context (`pxp_public`) with authenticated roster                    */
/* -------------------------------------------------------------------------- */

typedef struct {
    uint8_t        member_id[PXP_MEMBER_ID_LEN];
    uint64_t       weight;
    uint8_t        pk_comp[PXP_PK_LEN];
    blst_p2        pk_proj;
    blst_p2_affine pk_aff;
} pxp_roster_member_t;

struct pxp_public {
    pxp_pub_params_t     pp;
    uint8_t              roster_digest[32];
    uint16_t             roster_n;
    uint64_t             total_weight;
    pxp_roster_member_t *members;
};

pxp_status pxp_pub_compute_membership_digest(const uint8_t *roster,
                                             size_t roster_len,
                                             uint8_t out32[32]) {
    if (roster == NULL || roster_len < 2U || out32 == NULL) {
        return PXP_INVALID;
    }
    uint16_t n = read_be16(roster);
    if (n < 1U || n > PXP_MAX_ROSTER_N) {
        return PXP_INVALID;
    }
    if (roster_len != 2U + (size_t)n * PXP_ROSTER_ENTRY_LEN) {
        return PXP_INVALID;
    }

    pxp_sha256_ctx_t hctx;
    sha256_init(&hctx);
    sha256_update(&hctx, DST_MEMBERS, sizeof(DST_MEMBERS) - 1U);
    sha256_update(&hctx, roster, 2U);
    for (uint16_t i = 0U; i < n; ++i) {
        const uint8_t *entry = roster + 2U + (size_t)i * PXP_ROSTER_ENTRY_LEN;
        sha256_update(&hctx, entry, PXP_MEMBER_ID_LEN + 8U);
    }
    sha256_final(&hctx, out32);
    return PXP_OK;
}

pxp_status pxp_pub_compute_roster_digest(const uint8_t ppid[32],
                                         const uint8_t *roster,
                                         size_t roster_len,
                                         uint8_t out32[32]) {
    if (ppid == NULL || roster == NULL || roster_len < 2U || out32 == NULL) {
        return PXP_INVALID;
    }
    pxp_sha256_ctx_t hctx;
    sha256_init(&hctx);
    sha256_update(&hctx, DST_ROSTER, sizeof(DST_ROSTER) - 1U);
    sha256_update(&hctx, ppid, 32U);
    sha256_update(&hctx, roster, roster_len);
    sha256_final(&hctx, out32);
    return PXP_OK;
}

static pxp_status public_open_internal(const uint8_t *params, size_t params_len,
                                       const uint8_t *roster, size_t roster_len,
                                       int strict_tiers, pxp_public **out) {
    if (out == NULL) {
        return PXP_INVALID;
    }
    *out = NULL;
    if (params == NULL || roster == NULL || roster_len < 2U) {
        return PXP_INVALID;
    }

    pxp_pub_params_t pp;
    pxp_status st = setup_internal(params, params_len, strict_tiers, &pp);
    if (st != PXP_OK) {
        return st;
    }

    uint16_t n = read_be16(roster);
    if (n < 1U || n > PXP_MAX_ROSTER_N) {
        return PXP_INVALID;
    }
    size_t expected_len = 2U + (size_t)n * PXP_ROSTER_ENTRY_LEN;
    if (roster_len != expected_len) {
        return PXP_INVALID;
    }

    /* Validate membership digest */
    uint8_t calc_members_digest[32];
    st = pxp_pub_compute_membership_digest(roster, roster_len, calc_members_digest);
    if (st != PXP_OK) {
        return st;
    }
    if (memcmp(calc_members_digest, pp.membership_digest, 32U) != 0) {
        return PXP_INVALID;
    }

    pxp_public *ctx = (pxp_public *)calloc(1U, sizeof(pxp_public));
    if (ctx == NULL) {
        return PXP_RESOURCE;
    }
    ctx->members = (pxp_roster_member_t *)calloc((size_t)n, sizeof(pxp_roster_member_t));
    if (ctx->members == NULL) {
        free(ctx);
        return PXP_RESOURCE;
    }
    ctx->pp       = pp;
    ctx->roster_n = n;

    uint64_t total_weight = 0ULL;
    for (uint16_t i = 0U; i < n; ++i) {
        const uint8_t *entry = roster + 2U + (size_t)i * PXP_ROSTER_ENTRY_LEN;
        const uint8_t *mid   = entry;
        uint64_t       w     = read_be64(entry + 32U);
        const uint8_t *pk    = entry + 40U;
        const uint8_t *pop   = entry + 136U;

        /* Strictly ascending unsigned member_id order */
        if (i > 0U && memcmp(ctx->members[i - 1U].member_id, mid, PXP_MEMBER_ID_LEN) >= 0) {
            pxp_public_close(ctx);
            return PXP_INVALID;
        }
        /* Positive weight & checked u64 sum */
        if (w == 0ULL || total_weight > UINT64_MAX - w) {
            pxp_public_close(ctx);
            return PXP_INVALID;
        }
        total_weight += w;

        /* Pairwise distinct canonical public keys across roster */
        for (uint16_t j = 0U; j < i; ++j) {
            if (memcmp(ctx->members[j].pk_comp, pk, PXP_PK_LEN) == 0) {
                pxp_public_close(ctx);
                return PXP_INVALID;
            }
        }

        /* Decode pk + verify proof of possession */
        if (pxp_pub_decode_g2(pk, &ctx->members[i].pk_proj, &ctx->members[i].pk_aff) != PXP_OK) {
            pxp_public_close(ctx);
            return PXP_INVALID;
        }
        if (pxp_pub_key_verify_raw(pp.ppid, pk, pop) != PXP_OK) {
            pxp_public_close(ctx);
            return PXP_INVALID;
        }

        memcpy(ctx->members[i].member_id, mid, PXP_MEMBER_ID_LEN);
        ctx->members[i].weight = w;
        memcpy(ctx->members[i].pk_comp, pk, PXP_PK_LEN);
    }

    ctx->total_weight = total_weight;
    st = pxp_pub_compute_roster_digest(pp.ppid, roster, roster_len, ctx->roster_digest);
    if (st != PXP_OK) {
        pxp_public_close(ctx);
        return st;
    }

    *out = ctx;
    return PXP_OK;
}

pxp_status pxp_public_open(const uint8_t *params, size_t params_len,
                           const uint8_t *roster, size_t roster_len,
                           pxp_public **out) {
    return public_open_internal(params, params_len, roster, roster_len, 1, out);
}

pxp_status pxp_public_open_profile(const uint8_t *params, size_t params_len,
                                   const uint8_t *roster, size_t roster_len,
                                   pxp_public **out) {
    return public_open_internal(params, params_len, roster, roster_len, 0, out);
}

void pxp_public_close(pxp_public *ctx) {
    if (ctx == NULL) {
        return;
    }
    if (ctx->members != NULL) {
        free(ctx->members);
        ctx->members = NULL;
    }
    free(ctx);
}

pxp_status pxp_public_get_ppid(const pxp_public *ctx, uint8_t out32[32]) {
    if (ctx == NULL || out32 == NULL) {
        return PXP_INVALID;
    }
    memcpy(out32, ctx->pp.ppid, 32U);
    return PXP_OK;
}

pxp_status pxp_public_get_roster_digest(const pxp_public *ctx, uint8_t out32[32]) {
    if (ctx == NULL || out32 == NULL) {
        return PXP_INVALID;
    }
    memcpy(out32, ctx->roster_digest, 32U);
    return PXP_OK;
}

pxp_status pxp_public_get_params(const pxp_public *ctx, pxp_pub_params_t *out) {
    if (ctx == NULL || out == NULL) {
        return PXP_INVALID;
    }
    *out = ctx->pp;
    return PXP_OK;
}

uint16_t pxp_public_roster_len(const pxp_public *ctx) {
    return ctx == NULL ? 0U : ctx->roster_n;
}

/* -------------------------------------------------------------------------- */
/* Message framing validation & tag derivation                                */
/* -------------------------------------------------------------------------- */

pxp_status pxp_pub_validate_message_and_tag(const pxp_public *ctx,
                                            const uint8_t *message,
                                            size_t message_len,
                                            uint64_t *out_slot,
                                            const uint8_t **out_tag,
                                            size_t *out_tag_len,
                                            uint8_t slot_tag_buf[16]) {
    if (ctx == NULL || message == NULL || message_len < PXP_MSG_HEADER_LEN ||
        out_tag == NULL || out_tag_len == NULL || slot_tag_buf == NULL) {
        return PXP_INVALID;
    }
    if (memcmp(message, ctx->pp.ppid, 32U) != 0) {
        return PXP_INVALID;
    }
    if (memcmp(message + 32U, ctx->roster_digest, 32U) != 0) {
        return PXP_INVALID;
    }

    uint64_t slot        = read_be64(message + 64U);
    uint32_t payload_len = read_be32(message + 72U);
    if (payload_len < 1U || payload_len > PXP_MAX_PAYLOAD_LEN) {
        return PXP_INVALID;
    }
    if (message_len != PXP_MSG_HEADER_LEN + (size_t)payload_len) {
        return PXP_INVALID;
    }

    if (ctx->pp.mode == PXP_MODE_MESSAGE) {
        if (slot != 0ULL) {
            return PXP_INVALID;
        }
        *out_tag     = message;
        *out_tag_len = message_len;
    } else {
        uint64_t last_slot = ctx->pp.first_slot + (uint64_t)(ctx->pp.capacity - 1U);
        if (slot < ctx->pp.first_slot || slot > last_slot) {
            return PXP_INVALID;
        }
        write_be64(slot_tag_buf, ctx->pp.epoch);
        write_be64(slot_tag_buf + 8U, slot);
        *out_tag     = slot_tag_buf;
        *out_tag_len = 16U;
    }

    if (out_slot != NULL) {
        *out_slot = slot;
    }
    return PXP_OK;
}

/* -------------------------------------------------------------------------- */
/* Canonical C11 ABI Public Operations                                        */
/* -------------------------------------------------------------------------- */

pxp_status pxp_key_verify(const pxp_public *ctx, const uint8_t *reg,
                          size_t reg_len) {
    if (ctx == NULL || reg == NULL || reg_len != PXP_REG_LEN) {
        return PXP_INVALID;
    }
    return pxp_pub_key_verify_raw(ctx->pp.ppid, reg, reg + PXP_PK_LEN);
}

pxp_status pxp_key_agg(const pxp_public *ctx, const uint8_t *selection,
                       size_t selection_len, uint8_t *out, size_t out_len) {
    if (ctx == NULL || selection == NULL || out == NULL ||
        selection_len < 4U || out_len != PXP_PK_LEN) {
        return PXP_INVALID;
    }
    if (ranges_overlap(selection, selection_len, out, out_len)) {
        return PXP_INVALID;
    }

    uint16_t n = read_be16(selection);
    if (n < 1U || n > ctx->roster_n) {
        return PXP_INVALID;
    }
    if (selection_len != 2U + (size_t)n * 2U) {
        return PXP_INVALID;
    }

    blst_p2 acc;
    memset(&acc, 0, sizeof(acc));
    uint16_t prev_idx = 0U;

    for (uint16_t i = 0U; i < n; ++i) {
        uint16_t idx = read_be16(selection + 2U + (size_t)i * 2U);
        if (idx >= ctx->roster_n) {
            return PXP_INVALID;
        }
        /* Strictly increasing indices => canonical roster order & pairwise distinct */
        if (i > 0U && idx <= prev_idx) {
            return PXP_INVALID;
        }
        prev_idx = idx;

        if (i == 0U) {
            acc = ctx->members[idx].pk_proj;
        } else {
            blst_p2_add_or_double(&acc, &acc, &ctx->members[idx].pk_proj);
        }
    }

    if (blst_p2_is_inf(&acc) || !blst_p2_in_g2(&acc)) {
        return PXP_INVALID;
    }

    uint8_t tmp[PXP_PK_LEN];
    blst_p2_compress(tmp, &acc);
    memcpy(out, tmp, PXP_PK_LEN);
    return PXP_OK;
}

pxp_status pxp_pub_verify_share(const pxp_public *ctx,
                                const uint8_t *message, size_t message_len,
                                const uint8_t share[PXP_SHARE_LEN]) {
    if (ctx == NULL || message == NULL || share == NULL) {
        return PXP_INVALID;
    }
    if (memcmp(share, "PXS1", 4U) != 0) {
        return PXP_INVALID;
    }
    if (memcmp(share + 4U, ctx->pp.ppid, 32U) != 0) {
        return PXP_INVALID;
    }

    uint16_t member_idx = read_be16(share + 36U);
    uint8_t  omega      = share[182U];
    if (member_idx >= ctx->roster_n || omega >= ctx->pp.k) {
        return PXP_INVALID;
    }

    const uint8_t *tag = NULL;
    size_t         tag_len = 0U;
    uint8_t        slot_tag_buf[16];
    pxp_status st = pxp_pub_validate_message_and_tag(ctx, message, message_len,
                                                     NULL, &tag, &tag_len, slot_tag_buf);
    if (st != PXP_OK) {
        return st;
    }

    uint32_t pos_l = 0U;
    st = pxp_pub_bloom_eval_one(ctx->pp.salt, ctx->pp.ell, omega, tag, tag_len, &pos_l);
    if (st != PXP_OK) {
        return st;
    }

    blst_p1 F_proj;
    st = pxp_pub_compute_F(&ctx->pp, pos_l, message, message_len, &F_proj);
    if (st != PXP_OK) {
        return st;
    }
    blst_p1_affine F_aff;
    blst_p1_to_affine(&F_aff, &F_proj);

    blst_p1_affine s1_aff;
    blst_p2_affine s2_aff;
    if (pxp_pub_decode_g1(share + 38U, NULL, &s1_aff) != PXP_OK ||
        pxp_pub_decode_g2(share + 86U, NULL, &s2_aff) != PXP_OK) {
        return PXP_INVALID;
    }

    return pxp_pub_verify_pairing(&ctx->pp, &ctx->members[member_idx].pk_aff,
                                  &s1_aff, &s2_aff, &F_aff);
}

pxp_status pxp_sig_agg(const pxp_public *ctx, const uint8_t *message,
                       size_t message_len, const uint8_t *shares,
                       size_t shares_len, uint8_t *out, size_t out_len,
                       size_t *written) {
    if (written != NULL) {
        *written = 0U;
    }
    if (ctx == NULL || message == NULL || shares == NULL || out == NULL ||
        written == NULL || shares_len < 2U + PXP_SHARE_LEN) {
        return PXP_INVALID;
    }
    if (ranges_overlap(message, message_len, out, out_len) ||
        ranges_overlap(shares, shares_len, out, out_len)) {
        return PXP_INVALID;
    }

    const uint8_t *tag = NULL;
    size_t         tag_len = 0U;
    uint8_t        slot_tag_buf[16];
    pxp_status st = pxp_pub_validate_message_and_tag(ctx, message, message_len,
                                                     NULL, &tag, &tag_len, slot_tag_buf);
    if (st != PXP_OK) {
        return st;
    }

    uint16_t n = read_be16(shares);
    if (n < 1U || n > ctx->roster_n) {
        return PXP_INVALID;
    }
    if (shares_len != 2U + (size_t)n * PXP_SHARE_LEN) {
        return PXP_INVALID;
    }

    size_t cert_len = PXP_CERT_FIXED_LEN + (size_t)n * 2U;
    if (out_len < cert_len) {
        return PXP_INVALID;
    }

    uint8_t seen[PXP_MAX_ROSTER_N];
    memset(seen, 0, sizeof(seen));
    uint16_t sorted_indices[PXP_MAX_ROSTER_N];

    uint8_t common_omega = 0U;
    blst_p1 F_proj;
    blst_p1_affine F_aff;
    blst_p1 acc_s1;
    blst_p2 acc_s2;
    memset(&acc_s1, 0, sizeof(acc_s1));
    memset(&acc_s2, 0, sizeof(acc_s2));

    for (uint16_t i = 0U; i < n; ++i) {
        const uint8_t *sh = shares + 2U + (size_t)i * PXP_SHARE_LEN;
        if (memcmp(sh, "PXS1", 4U) != 0 ||
            memcmp(sh + 4U, ctx->pp.ppid, 32U) != 0) {
            return PXP_INVALID;
        }
        uint16_t member_idx = read_be16(sh + 36U);
        uint8_t  omega      = sh[182U];
        if (member_idx >= ctx->roster_n || omega >= ctx->pp.k) {
            return PXP_INVALID;
        }
        if (seen[member_idx] != 0U) {
            return PXP_INVALID; /* Duplicate signer */
        }
        seen[member_idx] = 1U;

        if (i == 0U) {
            common_omega = omega;
            uint32_t pos_l = 0U;
            st = pxp_pub_bloom_eval_one(ctx->pp.salt, ctx->pp.ell, common_omega,
                                        tag, tag_len, &pos_l);
            if (st != PXP_OK) {
                return st;
            }
            st = pxp_pub_compute_F(&ctx->pp, pos_l, message, message_len, &F_proj);
            if (st != PXP_OK) {
                return st;
            }
            blst_p1_to_affine(&F_aff, &F_proj);
        } else if (omega != common_omega) {
            return PXP_INVALID; /* Mismatched selector across shares */
        }

        blst_p1        s1_proj;
        blst_p1_affine s1_aff;
        blst_p2        s2_proj;
        blst_p2_affine s2_aff;
        if (pxp_pub_decode_g1(sh + 38U, &s1_proj, &s1_aff) != PXP_OK ||
            pxp_pub_decode_g2(sh + 86U, &s2_proj, &s2_aff) != PXP_OK) {
            return PXP_INVALID;
        }

        /* Verify each share individually against its distinct roster member */
        if (pxp_pub_verify_pairing(&ctx->pp, &ctx->members[member_idx].pk_aff,
                                   &s1_aff, &s2_aff, &F_aff) != PXP_OK) {
            return PXP_INVALID;
        }

        if (i == 0U) {
            acc_s1 = s1_proj;
            acc_s2 = s2_proj;
        } else {
            blst_p1_add_or_double(&acc_s1, &acc_s1, &s1_proj);
            blst_p2_add_or_double(&acc_s2, &acc_s2, &s2_proj);
        }
    }

    /* Reject aggregate cancellation to identity */
    if (blst_p1_is_inf(&acc_s1) || blst_p2_is_inf(&acc_s2) ||
        !blst_p1_in_g1(&acc_s1) || !blst_p2_in_g2(&acc_s2)) {
        return PXP_INVALID;
    }

    /* Emit strictly increasing canonical member indices */
    uint16_t out_count = 0U;
    for (uint16_t idx = 0U; idx < ctx->roster_n; ++idx) {
        if (seen[idx]) {
            sorted_indices[out_count++] = idx;
        }
    }
    if (out_count != n) {
        return PXP_CRYPTO_FAULT;
    }

    uint8_t s1_comp[48];
    uint8_t s2_comp[96];
    blst_p1_compress(s1_comp, &acc_s1);
    blst_p2_compress(s2_comp, &acc_s2);

    /* Write output buffer only after all checks pass */
    size_t off = 0U;
    memcpy(out + off, "PXC1", 4U);              off += 4U;
    memcpy(out + off, ctx->pp.ppid, 32U);       off += 32U;
    write_be16(out + off, n);                   off += 2U;
    for (uint16_t i = 0U; i < n; ++i) {
        write_be16(out + off, sorted_indices[i]);
        off += 2U;
    }
    memcpy(out + off, s1_comp, 48U);            off += 48U;
    memcpy(out + off, s2_comp, 96U);            off += 96U;
    out[off++] = common_omega;

    *written = off;
    return PXP_OK;
}

typedef struct {
    blst_p2_affine apk_aff;
    blst_p1_affine s1_aff;
    blst_p2_affine s2_aff;
    blst_p1_affine F_aff;
} pxp_prepared_eq_t;

static pxp_status prepare_verify_eq(const pxp_public *ctx,
                                    const uint8_t *message, size_t message_len,
                                    const uint8_t *cert, size_t cert_len,
                                    pxp_prepared_eq_t *eq) {
    if (ctx == NULL || message == NULL || cert == NULL || eq == NULL ||
        cert_len < PXP_CERT_FIXED_LEN + 2U) {
        return PXP_INVALID;
    }
    if (memcmp(cert, "PXC1", 4U) != 0 ||
        memcmp(cert + 4U, ctx->pp.ppid, 32U) != 0) {
        return PXP_INVALID;
    }

    uint16_t n = read_be16(cert + 36U);
    if (n < 1U || n > ctx->roster_n) {
        return PXP_INVALID;
    }
    if (cert_len != PXP_CERT_FIXED_LEN + (size_t)n * 2U) {
        return PXP_INVALID;
    }

    size_t idx_off   = 38U;
    size_t s1_off    = idx_off + (size_t)n * 2U;
    size_t s2_off    = s1_off + 48U;
    size_t omega_off = s2_off + 96U;

    uint8_t omega = cert[omega_off];
    if (omega >= ctx->pp.k) {
        return PXP_INVALID;
    }

    /* Validate framed message & derive puncture tag */
    const uint8_t *tag = NULL;
    size_t         tag_len = 0U;
    uint8_t        slot_tag_buf[16];
    pxp_status st = pxp_pub_validate_message_and_tag(ctx, message, message_len,
                                                     NULL, &tag, &tag_len, slot_tag_buf);
    if (st != PXP_OK) {
        return st;
    }

    /* Recompute apk from strictly increasing roster member indices */
    blst_p2 apk_proj;
    memset(&apk_proj, 0, sizeof(apk_proj));
    uint16_t prev_idx = 0U;
    for (uint16_t i = 0U; i < n; ++i) {
        uint16_t idx = read_be16(cert + idx_off + (size_t)i * 2U);
        if (idx >= ctx->roster_n) {
            return PXP_INVALID;
        }
        if (i > 0U && idx <= prev_idx) {
            return PXP_INVALID;
        }
        prev_idx = idx;
        if (i == 0U) {
            apk_proj = ctx->members[idx].pk_proj;
        } else {
            blst_p2_add_or_double(&apk_proj, &apk_proj, &ctx->members[idx].pk_proj);
        }
    }
    if (blst_p2_is_inf(&apk_proj)) {
        return PXP_INVALID;
    }

    /* Decode S1 (G1) and S2 (G2) canonically with subgroup checks */
    if (pxp_pub_decode_g1(cert + s1_off, NULL, &eq->s1_aff) != PXP_OK ||
        pxp_pub_decode_g2(cert + s2_off, NULL, &eq->s2_aff) != PXP_OK) {
        return PXP_INVALID;
    }

    /* Recompute l = H_BF_omega(tag) and F = h0 + [H1(l)]h1 + [H3(m)]h2 */
    uint32_t pos_l = 0U;
    st = pxp_pub_bloom_eval_one(ctx->pp.salt, ctx->pp.ell, omega, tag, tag_len, &pos_l);
    if (st != PXP_OK) {
        return st;
    }
    blst_p1 F_proj;
    st = pxp_pub_compute_F(&ctx->pp, pos_l, message, message_len, &F_proj);
    if (st != PXP_OK) {
        return st;
    }

    blst_p2_to_affine(&eq->apk_aff, &apk_proj);
    blst_p1_to_affine(&eq->F_aff, &F_proj);
    if (blst_p2_affine_is_inf(&eq->apk_aff) || blst_p1_affine_is_inf(&eq->F_aff)) {
        return PXP_INVALID;
    }
    return PXP_OK;
}

pxp_status pxp_verify(const pxp_public *ctx, const uint8_t *message,
                      size_t message_len, const uint8_t *certificate,
                      size_t certificate_len) {
    pxp_prepared_eq_t eq;
    pxp_status st = prepare_verify_eq(ctx, message, message_len,
                                      certificate, certificate_len, &eq);
    if (st != PXP_OK) {
        return st;
    }
    return pxp_pub_verify_pairing(&ctx->pp, &eq.apk_aff, &eq.s1_aff,
                                  &eq.s2_aff, &eq.F_aff);
}

/* -------------------------------------------------------------------------- */
/* Batch verification: Independent (PXP-034) & Randomized Multi-Pairing       */
/* -------------------------------------------------------------------------- */

static void compute_batch_digest(size_t n, const uint8_t *verdicts,
                                 uint32_t first_invalid, uint8_t out32[32]) {
    uint8_t n_be[4];
    uint8_t fi_be[4];
    write_be32(n_be, (uint32_t)n);
    write_be32(fi_be, first_invalid);

    pxp_sha256_ctx_t hctx;
    sha256_init(&hctx);
    sha256_update(&hctx, DST_BATCH, sizeof(DST_BATCH) - 1U);
    sha256_update(&hctx, n_be, 4U);
    sha256_update(&hctx, verdicts, n);
    sha256_update(&hctx, fi_be, 4U);
    sha256_final(&hctx, out32);
}

pxp_status pxp_verify_batch(const pxp_public *ctx,
                            const pxp_verify_item_t *items, size_t n,
                            uint8_t *verdicts_out,
                            uint32_t *first_invalid_out,
                            uint8_t batch_digest_out[32]) {
    if (ctx == NULL || items == NULL || verdicts_out == NULL ||
        first_invalid_out == NULL || batch_digest_out == NULL ||
        n == 0U || n > PXP_MAX_BATCH_N) {
        return PXP_INVALID;
    }

    uint32_t first_invalid = 0xFFFFFFFFU;
    for (size_t i = 0U; i < n; ++i) {
        pxp_status st = pxp_verify(ctx, items[i].message, items[i].message_len,
                                   items[i].certificate, items[i].certificate_len);
        if (st == PXP_OK) {
            verdicts_out[i] = 0U;
        } else {
            verdicts_out[i] = 1U;
            if (first_invalid == 0xFFFFFFFFU) {
                first_invalid = (uint32_t)i;
            }
        }
    }

    *first_invalid_out = first_invalid;
    compute_batch_digest(n, verdicts_out, first_invalid, batch_digest_out);
    return PXP_OK;
}

static int pxp_pub_batch_entropy_32(uint8_t out32[32]) {
    size_t got = 0U;
    while (got < 32U) {
#if defined(__linux__) && defined(SYS_getrandom) && !defined(__CPROVER__)
        long r = syscall(SYS_getrandom, out32 + got, 32U - got, 0U);
        if (r > 0) {
            got += (size_t)r;
            continue;
        }
        if (r < 0 && errno == EINTR) {
            continue;
        }
        if (r < 0 && errno != ENOSYS) {
            return 0;
        }
#endif
        int fd = open("/dev/urandom", O_RDONLY | O_CLOEXEC);
        if (fd < 0) {
            return 0;
        }
        while (got < 32U) {
            ssize_t n = read(fd, out32 + got, 32U - got);
            if (n > 0) {
                got += (size_t)n;
                continue;
            }
            if (n < 0 && errno == EINTR) {
                continue;
            }
            close(fd);
            return 0;
        }
        close(fd);
    }
    return 1;
}

pxp_status pxp_verify_batch_randomized(const pxp_public *ctx,
                                       const pxp_verify_item_t *items, size_t n,
                                       uint8_t *verdicts_out,
                                       uint32_t *first_invalid_out,
                                       uint8_t batch_digest_out[32]) {
    if (ctx == NULL || items == NULL ||
        verdicts_out == NULL || first_invalid_out == NULL ||
        batch_digest_out == NULL || n == 0U || n > PXP_MAX_BATCH_N) {
        return PXP_INVALID;
    }

    if (n == 1U) {
        return pxp_verify_batch(ctx, items, n, verdicts_out,
                                first_invalid_out, batch_digest_out);
    }

    /* Obtain fresh 256-bit OS CSPRNG seed internally (never trust caller weights).
     * Fail closed to independent per-equation verification if OS entropy fails. */
    uint8_t seed[32];
    if (!pxp_pub_batch_entropy_32(seed)) {
        return pxp_verify_batch(ctx, items, n, verdicts_out,
                                first_invalid_out, batch_digest_out);
    }

    pxp_prepared_eq_t *eqs = (pxp_prepared_eq_t *)calloc(n, sizeof(pxp_prepared_eq_t));
    if (eqs == NULL) {
        return PXP_RESOURCE;
    }

    int all_prepared = 1;
    for (size_t i = 0U; i < n; ++i) {
        if (prepare_verify_eq(ctx, items[i].message, items[i].message_len,
                              items[i].certificate, items[i].certificate_len,
                              &eqs[i]) != PXP_OK) {
            all_prepared = 0;
            break;
        }
    }

    if (!all_prepared) {
        free(eqs);
        return pxp_verify_batch(ctx, items, n, verdicts_out,
                                first_invalid_out, batch_digest_out);
    }

    /* Bind fresh CSPRNG seed to SHA-256 transcript of ALL batch inputs */
    uint8_t transcript[32];
    {
        pxp_sha256_ctx_t tx;
        uint8_t n_be[4];
        write_be32(n_be, (uint32_t)n);
        sha256_init(&tx);
        sha256_update(&tx, DST_BATCH_RAND_TX, sizeof(DST_BATCH_RAND_TX) - 1U);
        sha256_update(&tx, ctx->pp.ppid, 32U);
        sha256_update(&tx, ctx->roster_digest, 32U);
        sha256_update(&tx, n_be, 4U);
        for (size_t i = 0U; i < n; ++i) {
            uint8_t lens_be[8];
            write_be32(lens_be, (uint32_t)items[i].message_len);
            write_be32(lens_be + 4U, (uint32_t)items[i].certificate_len);
            sha256_update(&tx, lens_be, 8U);
            sha256_update(&tx, items[i].message, items[i].message_len);
            sha256_update(&tx, items[i].certificate, items[i].certificate_len);
        }
        sha256_final(&tx, transcript);
    }

    /*
     * Combined randomized multi-pairing equation:
     *   e(sum_i [z_i] S1_i, g2) * e(-h, sum_i [z_i] apk_i)
     *     * prod_i e([-z_i] F_i, S2_i) == 1_GT
     * Uses internally generated 128-bit scalar weights z_i = H(seed || transcript || i).
     */
    blst_p1 sum_s1;
    blst_p2 sum_apk;
    memset(&sum_s1, 0, sizeof(sum_s1));
    memset(&sum_apk, 0, sizeof(sum_apk));

    blst_p1_affine *scaled_neg_F = (blst_p1_affine *)calloc(n, sizeof(blst_p1_affine));
    const blst_p2_affine **Qs    = (const blst_p2_affine **)calloc(n + 2U, sizeof(blst_p2_affine *));
    const blst_p1_affine **Ps    = (const blst_p1_affine **)calloc(n + 2U, sizeof(blst_p1_affine *));
    if (scaled_neg_F == NULL || Qs == NULL || Ps == NULL) {
        free(scaled_neg_F);
        free(Qs);
        free(Ps);
        free(eqs);
        return PXP_RESOURCE;
    }

    for (size_t i = 0U; i < n; ++i) {
        uint8_t idx_be[4];
        uint8_t wdig[32];
        uint8_t z_le[16];
        pxp_sha256_ctx_t wh;
        write_be32(idx_be, (uint32_t)i);
        sha256_init(&wh);
        sha256_update(&wh, DST_BATCH_RAND_W, sizeof(DST_BATCH_RAND_W) - 1U);
        sha256_update(&wh, seed, 32U);
        sha256_update(&wh, transcript, 32U);
        sha256_update(&wh, idx_be, 4U);
        sha256_final(&wh, wdig);
        memcpy(z_le, wdig, 16U);
        uint8_t acc = 0U;
        for (size_t b = 0U; b < 16U; ++b) {
            acc |= z_le[b];
        }
        if (acc == 0U) {
            z_le[0] = 1U;
        }

        blst_p1 s1_proj, s1_scaled;
        blst_p1_from_affine(&s1_proj, &eqs[i].s1_aff);
        blst_p1_mult(&s1_scaled, &s1_proj, z_le, 128U);
        if (i == 0U) {
            sum_s1 = s1_scaled;
        } else {
            blst_p1_add_or_double(&sum_s1, &sum_s1, &s1_scaled);
        }

        blst_p2 apk_proj, apk_scaled;
        blst_p2_from_affine(&apk_proj, &eqs[i].apk_aff);
        blst_p2_mult(&apk_scaled, &apk_proj, z_le, 128U);
        if (i == 0U) {
            sum_apk = apk_scaled;
        } else {
            blst_p2_add_or_double(&sum_apk, &sum_apk, &apk_scaled);
        }

        blst_p1 F_proj, F_scaled;
        blst_p1_from_affine(&F_proj, &eqs[i].F_aff);
        blst_p1_mult(&F_scaled, &F_proj, z_le, 128U);
        blst_p1_cneg(&F_scaled, true);
        blst_p1_to_affine(&scaled_neg_F[i], &F_scaled);
    }

    int batch_valid = 0;
    if (!blst_p1_is_inf(&sum_s1) && !blst_p2_is_inf(&sum_apk)) {
        blst_p1_affine sum_s1_aff;
        blst_p2_affine sum_apk_aff;
        blst_p1_to_affine(&sum_s1_aff, &sum_s1);
        blst_p2_to_affine(&sum_apk_aff, &sum_apk);

        int any_inf = blst_p1_affine_is_inf(&sum_s1_aff) ||
                      blst_p2_affine_is_inf(&sum_apk_aff);
        for (size_t i = 0U; i < n && !any_inf; ++i) {
            if (blst_p1_affine_is_inf(&scaled_neg_F[i]) ||
                blst_p2_affine_is_inf(&eqs[i].s2_aff)) {
                any_inf = 1;
            }
        }

        if (!any_inf) {
            Qs[0] = &BLS12_381_G2;
            Ps[0] = &sum_s1_aff;
            Qs[1] = &sum_apk_aff;
            Ps[1] = &ctx->pp.neg_h_aff;
            for (size_t i = 0U; i < n; ++i) {
                Qs[2U + i] = &eqs[i].s2_aff;
                Ps[2U + i] = &scaled_neg_F[i];
            }

            blst_fp12 miller, gt;
            blst_miller_loop_n(&miller, Qs, Ps, n + 2U);
            blst_final_exp(&gt, &miller);
            batch_valid = blst_fp12_is_one(&gt) ? 1 : 0;
        }
    }

    free(scaled_neg_F);
    free(Qs);
    free(Ps);
    free(eqs);

    if (batch_valid) {
        memset(verdicts_out, 0, n);
        *first_invalid_out = 0xFFFFFFFFU;
        compute_batch_digest(n, verdicts_out, 0xFFFFFFFFU, batch_digest_out);
        return PXP_OK;
    }

    /* Fall back to independent per-equation adjudication on any failure */
    return pxp_verify_batch(ctx, items, n, verdicts_out,
                            first_invalid_out, batch_digest_out);
}
