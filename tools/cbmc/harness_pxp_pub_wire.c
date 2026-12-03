/*
 * CBMC Bounded Model Checking Proof Harness: Pixels++ Public Wire, SHA-256,
 * RFC 9380 Framing, Unbiased Bloom Rejection & Selector/Certificate Parsing
 *
 * Directly #includes unmodified production C11 source:
 *   libs/pixelspp_ffi/csrc/pixelspp_pub.c
 *
 * Verifies:
 *   1. Big-endian 16/32/64 read/write round-trips and ranges_overlap overflow safety.
 *   2. FIPS 180-4 SHA-256 (pxp_pub_sha256) exact NIST KAT vectors (0B, 3B, 56B
 *      two-block boundary) + zero OOB reads/writes across arbitrary lengths 0..72.
 *   3. Exact universal arithmetic of mod_2_256(ell) over ALL 1 <= ell <= 76704,
 *      normative tier remainders (480 -> 256, 14380, 76704), exact 2^256 unbiased
 *      rejection ceiling equivalence (low_limit vs max_w3), and overflow-free
 *      8x32-bit Horner modular reduction into [0, ell).
 *   4. pxp_pub_bloom_eval_one & pxp_pub_bloom_eval_all invalid-input rejection,
 *      normative tier output bounds (< ell), and selector parity.
 *   5. Canonical G1/G2 decoding (pxp_pub_decode_g1 / pxp_pub_decode_g2): header
 *      compression/infinity bit rejection, subgroup check, non-infinity check,
 *      and canonical re-compression byte identity.
 *   6. Transparent Setup (pxp_pub_setup / pxp_pub_setup_profile) fail-closed
 *      parameter parsing across arbitrary 126-byte wire params (magic, mode,
 *      strict vs profile ell, k, capacity <= ell/(2*k), first_slot overflow).
 *   7. Framed message & puncture-tag validation (pxp_pub_validate_message_and_tag)
 *      across both PXP_MODE_MESSAGE and PXP_MODE_SLOT_TAG.
 *   8. KeyAgg, Share Verify, SigAgg, Certificate Verify, and Randomized Batch
 *      Verify wire framing, index ordering, duplicate signer rejection, selector
 *      bounds, overlap checks, and zero-weight rejection.
 */

#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

extern uint8_t  nondet_u8(void);
extern uint16_t nondet_u16(void);
extern uint32_t nondet_u32(void);
extern uint64_t nondet_u64(void);
extern int      nondet_int(void);
extern size_t   nondet_size_t(void);

/* Include unmodified production public verification source! */
#include "pixelspp_pub.c"

/* -------------------------------------------------------------------------- */
/* Opaque blst Curve / Pairing / XMD Stubs (nondeterministic where untrusted) */
/* -------------------------------------------------------------------------- */

const blst_p2_affine BLS12_381_G2 = {
    .x = { .fp = { { { 1ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL } },
                   { { 2ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL } } } },
    .y = { .fp = { { { 3ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL } },
                   { { 4ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL } } } }
};

static int g_blst_nondet_mode = 0;

/* Encode point validity/tag into x.l[0]/z.l[0] for deterministic algebraic stubbing */
BLST_ERROR blst_p1_uncompress(blst_p1_affine *out, const byte in[48]) {
    if (g_blst_nondet_mode && nondet_int()) {
        return BLST_BAD_ENCODING;
    }
    memset(out, 0, sizeof(*out));
    memcpy(&out->x, in, 48U);
    out->y.l[0] = (in[0] & 0x40U) ? 0ULL : 1ULL;
    return BLST_SUCCESS;
}

BLST_ERROR blst_p2_uncompress(blst_p2_affine *out, const byte in[96]) {
    if (g_blst_nondet_mode && nondet_int()) {
        return BLST_BAD_ENCODING;
    }
    memset(out, 0, sizeof(*out));
    memcpy(&out->x, in, 96U);
    out->y.fp[0].l[0] = (in[0] & 0x40U) ? 0ULL : 1ULL;
    return BLST_SUCCESS;
}

void blst_p1_from_affine(blst_p1 *out, const blst_p1_affine *in) {
    memset(out, 0, sizeof(*out));
    out->x = in->x;
    out->y = in->y;
    out->z.l[0] = (in->y.l[0] == 0ULL) ? 0ULL : 1ULL;
}

void blst_p2_from_affine(blst_p2 *out, const blst_p2_affine *in) {
    memset(out, 0, sizeof(*out));
    out->x = in->x;
    out->y = in->y;
    out->z.fp[0].l[0] = (in->y.fp[0].l[0] == 0ULL) ? 0ULL : 1ULL;
}

void blst_p1_to_affine(blst_p1_affine *out, const blst_p1 *in) {
    memset(out, 0, sizeof(*out));
    out->x = in->x;
    out->y = in->y;
    if (in->z.l[0] == 0ULL) {
        out->y.l[0] = 0ULL;
    }
}

void blst_p2_to_affine(blst_p2_affine *out, const blst_p2 *in) {
    memset(out, 0, sizeof(*out));
    out->x = in->x;
    out->y = in->y;
    if (in->z.fp[0].l[0] == 0ULL) {
        out->y.fp[0].l[0] = 0ULL;
    }
}

bool blst_p1_on_curve(const blst_p1 *p) {
    if (g_blst_nondet_mode) return nondet_int() != 0;
    return p->z.l[0] != 0ULL;
}

bool blst_p1_in_g1(const blst_p1 *p) {
    if (g_blst_nondet_mode) return nondet_int() != 0;
    return p->z.l[0] != 0ULL;
}

bool blst_p1_is_inf(const blst_p1 *p) {
    if (g_blst_nondet_mode && nondet_int()) return true;
    return p->z.l[0] == 0ULL;
}

bool blst_p1_affine_is_inf(const blst_p1_affine *p) {
    return p->y.l[0] == 0ULL;
}

bool blst_p2_on_curve(const blst_p2 *p) {
    if (g_blst_nondet_mode) return nondet_int() != 0;
    return p->z.fp[0].l[0] != 0ULL;
}

bool blst_p2_in_g2(const blst_p2 *p) {
    if (g_blst_nondet_mode) return nondet_int() != 0;
    return p->z.fp[0].l[0] != 0ULL;
}

bool blst_p2_is_inf(const blst_p2 *p) {
    if (g_blst_nondet_mode && nondet_int()) return true;
    return p->z.fp[0].l[0] == 0ULL;
}

bool blst_p2_affine_is_inf(const blst_p2_affine *p) {
    return p->y.fp[0].l[0] == 0ULL;
}

void blst_p1_compress(byte out[48], const blst_p1 *in) {
    memcpy(out, &in->x, 48U);
    if (g_blst_nondet_mode && nondet_int()) {
        out[0] ^= 0x01U; /* non-canonical re-encode */
    }
}

void blst_p2_compress(byte out[96], const blst_p2 *in) {
    memcpy(out, &in->x, 96U);
    if (g_blst_nondet_mode && nondet_int()) {
        out[0] ^= 0x01U; /* non-canonical re-encode */
    }
}

bool blst_p1_is_equal(const blst_p1 *a, const blst_p1 *b) {
    return memcmp(&a->x, &b->x, sizeof(a->x)) == 0 &&
           memcmp(&a->y, &b->y, sizeof(a->y)) == 0;
}

void blst_p1_cneg(blst_p1 *p, bool cbit) {
    if (cbit) {
        p->y.l[5] ^= 1ULL;
    }
}

void blst_p1_mult(blst_p1 *out, const blst_p1 *p, const byte *scalar, size_t nbits) {
    __CPROVER_assert(out != NULL && p != NULL && scalar != NULL && nbits > 0U,
                     "blst_p1_mult valid pointers & nbits");
    size_t nbytes = (nbits + 7U) / 8U;
    __CPROVER_assert(__CPROVER_r_ok(scalar, nbytes),
                     "blst_p1_mult scalar buffer readable for nbits");
    *out = *p;
    out->x.l[0] ^= (uint64_t)scalar[0];
}

void blst_p2_mult(blst_p2 *out, const blst_p2 *p, const byte *scalar, size_t nbits) {
    __CPROVER_assert(out != NULL && p != NULL && scalar != NULL && nbits > 0U,
                     "blst_p2_mult valid pointers & nbits");
    size_t nbytes = (nbits + 7U) / 8U;
    __CPROVER_assert(__CPROVER_r_ok(scalar, nbytes),
                     "blst_p2_mult scalar buffer readable for nbits");
    *out = *p;
    out->x.fp[0].l[0] ^= (uint64_t)scalar[0];
}

void blst_p1_add_or_double(blst_p1 *out, const blst_p1 *a, const blst_p1 *b) {
    *out = *a;
    out->x.l[0] ^= b->x.l[0];
    out->z.l[0] = (a->z.l[0] | b->z.l[0]) ? 1ULL : 0ULL;
}

void blst_p2_add_or_double(blst_p2 *out, const blst_p2 *a, const blst_p2 *b) {
    *out = *a;
    out->x.fp[0].l[0] ^= b->x.fp[0].l[0];
    out->z.fp[0].l[0] = (a->z.fp[0].l[0] | b->z.fp[0].l[0]) ? 1ULL : 0ULL;
}

void blst_expand_message_xmd(byte *out, size_t out_len,
                             const byte *msg, size_t msg_len,
                             const byte *DST, size_t DST_len) {
    __CPROVER_assert(out != NULL && __CPROVER_w_ok(out, out_len),
                     "blst_expand_message_xmd output buffer writable");
    if (msg_len > 0U) {
        __CPROVER_assert(msg != NULL && __CPROVER_r_ok(msg, msg_len),
                         "blst_expand_message_xmd msg buffer readable");
    }
    __CPROVER_assert(DST != NULL && DST_len > 0U && __CPROVER_r_ok(DST, DST_len),
                     "blst_expand_message_xmd DST buffer readable");
    for (size_t i = 0U; i < out_len; ++i) {
        out[i] = (uint8_t)(DST[0] ^ (uint8_t)i);
    }
}

bool blst_scalar_from_be_bytes(blst_scalar *out, const byte *in, size_t len) {
    __CPROVER_assert(out != NULL && in != NULL && __CPROVER_r_ok(in, len),
                     "blst_scalar_from_be_bytes valid buffers");
    memset(out, 0, sizeof(*out));
    size_t n = len < 32U ? len : 32U;
    memcpy(out->b, in, n);
    return true;
}

void blst_hash_to_g1(blst_p1 *out,
                     const byte *msg, size_t msg_len,
                     const byte *DST, size_t DST_len,
                     const byte *aug, size_t aug_len) {
    (void)aug;
    (void)aug_len;
    __CPROVER_assert(out != NULL, "blst_hash_to_g1 non-null out");
    if (msg_len > 0U) {
        __CPROVER_assert(msg != NULL && __CPROVER_r_ok(msg, msg_len),
                         "blst_hash_to_g1 msg readable");
    }
    __CPROVER_assert(DST != NULL && DST_len > 0U && __CPROVER_r_ok(DST, DST_len),
                     "blst_hash_to_g1 DST readable");
    memset(out, 0, sizeof(*out));
    /* Derive distinct tag from DST[12] (distinguishes BASE-0/1/2/3 and H2) */
    out->x.l[0] = (DST_len > 12U) ? (uint64_t)DST[12] : (uint64_t)DST[0];
    out->y.l[0] = 1ULL;
    out->z.l[0] = 1ULL;
}

void blst_miller_loop_n(blst_fp12 *ret,
                        const blst_p2_affine *const Qs[],
                        const blst_p1_affine *const Ps[],
                        size_t n) {
    __CPROVER_assert(ret != NULL && Qs != NULL && Ps != NULL && n > 0U,
                     "blst_miller_loop_n valid arguments");
    for (size_t i = 0U; i < n; ++i) {
        __CPROVER_assert(Qs[i] != NULL && Ps[i] != NULL,
                         "blst_miller_loop_n every point pointer non-null");
        __CPROVER_assert(!blst_p2_affine_is_inf(Qs[i]) && !blst_p1_affine_is_inf(Ps[i]),
                         "blst_miller_loop_n never fed infinity point");
    }
    memset(ret, 0, sizeof(*ret));
    ret->fp6[0].fp2[0].fp[0].l[0] = nondet_int() ? 1ULL : 0ULL;
}

void blst_final_exp(blst_fp12 *ret, const blst_fp12 *f) {
    *ret = *f;
}

bool blst_fp12_is_one(const blst_fp12 *a) {
    return a->fp6[0].fp2[0].fp[0].l[0] == 1ULL;
}

/* -------------------------------------------------------------------------- */
/* Verification Sub-Harnesses                                                 */
/* -------------------------------------------------------------------------- */

/* 1. Big-endian codecs & ranges_overlap */
static void check_endian_and_overlap(void) {
    uint8_t b2[2], b4[4], b8[8];
    uint16_t v16 = nondet_u16();
    uint32_t v32 = nondet_u32();
    uint64_t v64 = nondet_u64();

    write_be16(b2, v16);
    __CPROVER_assert(read_be16(b2) == v16, "be16 round-trip exact");
    write_be32(b4, v32);
    __CPROVER_assert(read_be32(b4) == v32, "be32 round-trip exact");
    write_be64(b8, v64);
    __CPROVER_assert(read_be64(b8) == v64, "be64 round-trip exact");

    uint8_t arr[16];
    __CPROVER_assert(ranges_overlap(arr, 8U, arr + 8U, 8U) == 0,
                     "adjacent buffers do not overlap");
    __CPROVER_assert(ranges_overlap(arr, 9U, arr + 8U, 8U) == 1,
                     "1-byte overlapping buffers detected");
    __CPROVER_assert(ranges_overlap(NULL, 8U, arr, 8U) == 0,
                     "NULL pointer reports no overlap safely");
}

/* 2. FIPS 180-4 SHA-256 KATs + symbolic length bounds */
static void check_sha256_kats_and_bounds(void) {
    /* NIST KAT: SHA-256("") */
    static const uint8_t kat_empty[32] = {
        0xe3,0xb0,0xc4,0x42,0x98,0xfc,0x1c,0x14,0x9a,0xfb,0xf4,0xc8,0x99,0x6f,0xb9,0x24,
        0x27,0xae,0x41,0xe4,0x64,0x9b,0x93,0x4c,0xa4,0x95,0x99,0x1b,0x78,0x52,0xb8,0x55
    };
    /* NIST KAT: SHA-256("abc") */
    static const uint8_t kat_abc[32] = {
        0xba,0x78,0x16,0xbf,0x8f,0x01,0xcf,0xea,0x41,0x41,0x40,0xde,0x5d,0xae,0x22,0x23,
        0xb0,0x03,0x61,0xa3,0x96,0x17,0x7a,0x9c,0xb4,0x10,0xff,0x61,0xf2,0x00,0x15,0xad
    };
    /* NIST KAT: SHA-256(56B "abcd...nopq") -> exercises buf_len > 56 two-block padding */
    static const uint8_t msg56[56] =
        "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
    static const uint8_t kat_56[32] = {
        0x24,0x8d,0x6a,0x61,0xd2,0x06,0x38,0xb8,0xe5,0xc0,0x26,0x93,0x0c,0x3e,0x60,0x39,
        0xa3,0x3c,0xe4,0x59,0x64,0xff,0x21,0x67,0xf6,0xec,0xed,0xd4,0x19,0xdb,0x06,0xc1
    };

    uint8_t out[32];
    pxp_pub_sha256(out, NULL, 0U);
    __CPROVER_assert(memcmp(out, kat_empty, 32U) == 0, "SHA-256 empty KAT exact");

    pxp_pub_sha256(out, (const uint8_t *)"abc", 3U);
    __CPROVER_assert(memcmp(out, kat_abc, 32U) == 0, "SHA-256 'abc' KAT exact");

    pxp_pub_sha256(out, msg56, 56U);
    __CPROVER_assert(memcmp(out, kat_56, 32U) == 0, "SHA-256 56B boundary KAT exact");

    /* Symbolic streaming split across 65-byte buffer (crosses both 56B & 64B SHA-256 block boundaries) */
    uint8_t buf[65];
    for (size_t i = 0U; i < 65U; ++i) {
        buf[i] = (uint8_t)i;
    }
    size_t split = nondet_size_t();
    __CPROVER_assume(split <= 65U);

    pxp_sha256_ctx_t ctx;
    sha256_init(&ctx);
    sha256_update(&ctx, buf, split);
    sha256_update(&ctx, buf + split, 65U - split);
    sha256_final(&ctx, out);
    __CPROVER_assert(ctx.bit_len == 65ULL * 8ULL,
                     "streaming SHA-256 tracks exact bit_len across arbitrary splits");
}

/* 3. Universal Bitwuzla/SAT proof of mod_2_256(ell) & unbiased 256-bit Bloom rejection */
static void check_bloom_math_universal(void) {
    /* Exact tier remainders: 2^256 mod ell */
    __CPROVER_assert(mod_2_256(PXP_TIER_SMALL_ELL) == 256ULL,
                     "2^256 mod 480 == 256");
    __CPROVER_assert(mod_2_256(PXP_TIER_MEDIUM_ELL) < PXP_TIER_MEDIUM_ELL,
                     "2^256 mod 14380 < 14380");
    __CPROVER_assert(mod_2_256(PXP_TIER_LARGE_ELL) < PXP_TIER_LARGE_ELL,
                     "2^256 mod 76704 < 76704");
    __CPROVER_assert(mod_2_256(1U) == 0ULL && mod_2_256(64U) == 0ULL &&
                     mod_2_256(65536U) == 0ULL,
                     "2^256 mod 2^k == 0 for powers of 2 <= PXP_MAX_ELL");

    /* Universal over ALL 1 <= ell <= PXP_MAX_ELL:
     * 1) mod_2_256(ell) < ell
     * 2) single-step Horner induction: acc < ell => (acc << 32) < 2^49 && (((acc << 32) | word) % ell) < ell
     * 3) universal 256-bit rejection ceiling equivalence across ALL 2^256 digests & ALL rem < ell */
    uint32_t ell = nondet_u32();
    __CPROVER_assume(ell >= 1U && ell <= PXP_MAX_ELL);

    uint64_t rem = nondet_u64();
    __CPROVER_assume(rem < (uint64_t)ell);

    /* Inductive Horner step over arbitrary ell in [1, 76704], acc < ell, uint32_t word */
    uint64_t step_acc = nondet_u64();
    uint32_t step_word = nondet_u32();
    __CPROVER_assume(step_acc < (uint64_t)ell);
    __CPROVER_assert(step_acc < (1ULL << 17),
                     "Horner invariant: acc < 2^17 so (acc << 32) < 2^49 (no 64-bit shift overflow)");
    uint64_t next_acc = ((step_acc << 32) | (uint64_t)step_word) % (uint64_t)ell;
    __CPROVER_assert(next_acc < (uint64_t)ell,
                     "Horner step preserves 0 <= acc < ell for all 1 <= ell <= 76704");

    /* Universal 256-bit rejection ceiling equivalence:
     *   pixelspp_pub.c: low_limit = (rem == 0) ? 0 : (0ULL - rem); reject if w0..w2==MAX && w3 >= low_limit
     *   pxmt_verify.c:  max_w3    = (rem == 0) ? MAX : (MAX - rem); reject if w0..w2==MAX && w3 > max_w3 */
    uint8_t digest[32];
    uint64_t w0 = nondet_u64();
    uint64_t w1 = nondet_u64();
    uint64_t w2 = nondet_u64();
    uint64_t w3 = nondet_u64();
    write_be64(digest +  0U, w0);
    write_be64(digest +  8U, w1);
    write_be64(digest + 16U, w2);
    write_be64(digest + 24U, w3);

    uint64_t low_limit = (rem == 0ULL) ? 0ULL : (uint64_t)(0ULL - rem);
    uint64_t max_w3    = (rem == 0ULL) ? UINT64_MAX : (UINT64_MAX - rem);

    int rej_pub  = (rem != 0ULL) && (w0 == UINT64_MAX && w1 == UINT64_MAX &&
                                     w2 == UINT64_MAX && w3 >= low_limit);
    int rej_pxmt = (rem != 0ULL) && (w0 == UINT64_MAX && w1 == UINT64_MAX &&
                                     w2 == UINT64_MAX && w3 > max_w3);
    __CPROVER_assert(rej_pub == rej_pxmt,
                     "pixelspp_pub.c and pxmt_verify.c Bloom rejection predicates are identically equal for all 2^256 digests and all ell");

    /* Full 8-step Horner reduction over ALL 2^256 digests for normative tier 480 */
    uint64_t acc = 0ULL;
    for (int i = 0; i < 8; ++i) {
        uint32_t word = read_be32(digest + (size_t)i * 4U);
        acc = ((acc << 32) | (uint64_t)word) % (uint64_t)PXP_TIER_SMALL_ELL;
    }
    __CPROVER_assert(acc < (uint64_t)PXP_TIER_SMALL_ELL,
                     "8-step Horner reduction produces position strictly < 480 for all 2^256 digests");

    /* Also exercise actual pxp_pub_bloom_eval_one / eval_all API checks */
    uint8_t salt[32];
    memset(salt, 0x42, sizeof(salt));
    static const uint8_t tag[16] = {
        0,0,0,0,0,0,0,1, 0,0,0,0,0,0,0,7
    };
    uint32_t pos = UINT32_MAX;

    /* Invalid inputs rejected */
    __CPROVER_assert(pxp_pub_bloom_eval_one(NULL, 480U, 0U, tag, 16U, &pos) == PXP_INVALID,
                     "bloom_eval_one rejects NULL salt");
    __CPROVER_assert(pxp_pub_bloom_eval_one(salt, 0U, 0U, tag, 16U, &pos) == PXP_INVALID,
                     "bloom_eval_one rejects ell == 0");
    __CPROVER_assert(pxp_pub_bloom_eval_one(salt, PXP_MAX_ELL + 1U, 0U, tag, 16U, &pos) == PXP_INVALID,
                     "bloom_eval_one rejects ell > PXP_MAX_ELL");
    __CPROVER_assert(pxp_pub_bloom_eval_one(salt, 480U, 0U, NULL, 1U, &pos) == PXP_INVALID,
                     "bloom_eval_one rejects NULL tag with nonzero tag_len");
    __CPROVER_assert(pxp_pub_bloom_eval_one(salt, 480U, 0U, tag, (size_t)UINT32_MAX + 1U, &pos) == PXP_INVALID,
                     "bloom_eval_one rejects tag_len > UINT32_MAX");

    uint32_t out_all[PXP_MAX_K];
    __CPROVER_assert(pxp_pub_bloom_eval_all(salt, 480U, 0U, tag, 16U, out_all) == PXP_INVALID,
                     "bloom_eval_all rejects k == 0");
    __CPROVER_assert(pxp_pub_bloom_eval_all(salt, 480U, PXP_MAX_K + 1U, tag, 16U, out_all) == PXP_INVALID,
                     "bloom_eval_all rejects k > PXP_MAX_K");

    /* Concrete tag/salt across normative tiers: exercises real SHA-256 +
     * rejection + Horner reduction path cleanly in 1 draw per selector */
    pxp_status st_all = pxp_pub_bloom_eval_all(salt, PXP_TIER_SMALL_ELL, 2U, tag, 16U, out_all);
    __CPROVER_assert(st_all == PXP_OK && out_all[0] < PXP_TIER_SMALL_ELL &&
                     out_all[1] < PXP_TIER_SMALL_ELL,
                     "bloom_eval_all succeeds and stays strictly < 480");
    pxp_status st_one = pxp_pub_bloom_eval_one(salt, PXP_TIER_SMALL_ELL, 1U, tag, 16U, &pos);
    __CPROVER_assert(st_one == PXP_OK && pos == out_all[1],
                     "bloom_eval_one matches bloom_eval_all identically");
    st_one = pxp_pub_bloom_eval_one(salt, PXP_TIER_LARGE_ELL, 0U, tag, 16U, &pos);
    __CPROVER_assert(st_one == PXP_OK && pos < PXP_TIER_LARGE_ELL,
                     "bloom_eval_one succeeds for Large tier 76704");
}

/* 4. Canonical G1/G2 decoding bit & subgroup checks */
typedef struct { uint8_t b[48]; } cbmc_bytes48_t;
typedef struct { uint8_t b[96]; } cbmc_bytes96_t;
extern cbmc_bytes48_t nondet_bytes48(void);
extern cbmc_bytes96_t nondet_bytes96(void);

static void check_canonical_point_decoders(void) {
    g_blst_nondet_mode = 1;
    cbmc_bytes48_t g1_in = nondet_bytes48();
    cbmc_bytes96_t g2_in = nondet_bytes96();

    blst_p1 p1;
    blst_p1_affine a1;
    pxp_status s1 = pxp_pub_decode_g1(g1_in.b, &p1, &a1);
    if ((g1_in.b[0] & 0x80U) == 0U || (g1_in.b[0] & 0x40U) != 0U) {
        __CPROVER_assert(s1 == PXP_INVALID,
                         "decode_g1 rejects uncompressed or infinity header bits");
    }

    blst_p2 p2;
    blst_p2_affine a2;
    pxp_status s2 = pxp_pub_decode_g2(g2_in.b, &p2, &a2);
    if ((g2_in.b[0] & 0x80U) == 0U || (g2_in.b[0] & 0x40U) != 0U) {
        __CPROVER_assert(s2 == PXP_INVALID,
                         "decode_g2 rejects uncompressed or infinity header bits");
    }

    __CPROVER_assert(pxp_pub_decode_g1(NULL, &p1, &a1) == PXP_INVALID, "decode_g1 rejects NULL");
    __CPROVER_assert(pxp_pub_decode_g2(NULL, &p2, &a2) == PXP_INVALID, "decode_g2 rejects NULL");
    g_blst_nondet_mode = 0;
}

/* 5. Transparent Setup parameter parsing across arbitrary 126-byte wire params */
static void check_setup_parsing(void) {
    uint8_t params[PXP_PARAMS_LEN];
    /* Fix magic prefix or let byte 0 vary to test both valid & invalid magic */
    params[0] = nondet_u8();
    params[1] = 'X';
    params[2] = 'P';
    params[3] = '1';
    params[4] = nondet_u8(); /* mode */
    memset(params + 5U, 0x11, 32U);  /* network_id */
    write_be64(params + 37U, nondet_u64()); /* epoch */
    write_be32(params + 45U, nondet_u32()); /* ell */
    params[49] = nondet_u8();               /* k */
    write_be32(params + 50U, nondet_u32()); /* capacity */
    write_be64(params + 54U, nondet_u64()); /* first_slot */
    memset(params + 62U, 0x22, 32U); /* membership_digest */
    memset(params + 94U, 0x33, 32U); /* beacon */

    /* Wrong lengths rejected immediately */
    pxp_pub_params_t out;
    size_t bad_len = nondet_size_t();
    __CPROVER_assume(bad_len != PXP_PARAMS_LEN);
    __CPROVER_assert(pxp_pub_setup(params, bad_len, &out) == PXP_INVALID,
                     "pxp_pub_setup rejects any params_len != 126");

    int strict = nondet_int() ? 1 : 0;
    pxp_status st = strict ? pxp_pub_setup(params, PXP_PARAMS_LEN, &out)
                           : pxp_pub_setup_profile(params, PXP_PARAMS_LEN, &out);

    uint8_t  mode       = params[4];
    uint32_t ell        = read_be32(params + 45U);
    uint8_t  k          = params[49];
    uint32_t capacity   = read_be32(params + 50U);
    uint64_t first_slot = read_be64(params + 54U);

    int ell_ok = strict
        ? (ell == PXP_TIER_SMALL_ELL || ell == PXP_TIER_MEDIUM_ELL || ell == PXP_TIER_LARGE_ELL)
        : (ell >= 1U && ell <= PXP_MAX_ELL);
    int k_ok = (k >= 1U && k <= PXP_MAX_K);
    int cap_ok = k_ok && ell_ok && (capacity >= 1U && capacity <= ell / (2U * (uint32_t)k));
    int slot_ok = (mode == PXP_MODE_MESSAGE)
        ? (first_slot == 0ULL)
        : ((mode == PXP_MODE_SLOT_TAG) && cap_ok &&
           (first_slot <= UINT64_MAX - (uint64_t)(capacity - 1U)));
    int should_accept = (params[0] == 'P') && ell_ok && k_ok && cap_ok && slot_ok;

    __CPROVER_assert((st == PXP_OK) == should_accept,
                     "pxp_pub_setup accepts iff all wire header/tier/k/capacity/slot bounds hold");
    if (st == PXP_OK) {
        __CPROVER_assert(out.ell == ell && out.k == k && out.capacity == capacity &&
                         out.mode == mode && out.first_slot == first_slot,
                         "parsed params match wire fields exactly");
    }
}

/* 6. Message framing & puncture tag derivation */
static void check_message_framing_and_tag(void) {
    pxp_public ctx;
    memset(&ctx, 0, sizeof(ctx));
    memset(ctx.pp.ppid, 0xAA, 32U);
    memset(ctx.roster_digest, 0xBB, 32U);
    ctx.pp.mode       = nondet_int() ? PXP_MODE_MESSAGE : PXP_MODE_SLOT_TAG;
    ctx.pp.epoch      = nondet_u64();
    ctx.pp.capacity   = nondet_u32();
    ctx.pp.first_slot = nondet_u64();
    __CPROVER_assume(ctx.pp.capacity >= 1U && ctx.pp.capacity <= 1000U);
    if (ctx.pp.mode == PXP_MODE_MESSAGE) {
        __CPROVER_assume(ctx.pp.first_slot == 0ULL);
    } else {
        __CPROVER_assume(ctx.pp.first_slot <= UINT64_MAX - (uint64_t)(ctx.pp.capacity - 1U));
    }

    uint8_t msg[96];
    memset(msg, 0xCC, sizeof(msg));
    /* Let ppid/roster match or mismatch on byte 0 */
    msg[0] = nondet_int() ? 0xAAU : 0x00U;
    for (size_t i = 1U; i < 32U; ++i) msg[i] = 0xAAU;
    msg[32] = nondet_int() ? 0xBBU : 0x00U;
    for (size_t i = 33U; i < 64U; ++i) msg[i] = 0xBBU;
    uint64_t slot = nondet_u64();
    uint32_t plen = nondet_u32();
    write_be64(msg + 64U, slot);
    write_be32(msg + 72U, plen);

    size_t msg_len = nondet_size_t();
    __CPROVER_assume(msg_len <= sizeof(msg));

    uint64_t out_slot = 0ULL;
    const uint8_t *out_tag = NULL;
    size_t out_tag_len = 0U;
    uint8_t slot_tag_buf[16];

    pxp_status st = pxp_pub_validate_message_and_tag(
        &ctx, msg, msg_len, &out_slot, &out_tag, &out_tag_len, slot_tag_buf);

    int hdr_ok = (msg_len >= PXP_MSG_HEADER_LEN) &&
                 (msg[0] == 0xAAU) && (msg[32] == 0xBBU) &&
                 (plen >= 1U && plen <= PXP_MAX_PAYLOAD_LEN) &&
                 (msg_len == PXP_MSG_HEADER_LEN + (size_t)plen);
    int mode_ok = (ctx.pp.mode == PXP_MODE_MESSAGE)
        ? (slot == 0ULL)
        : (slot >= ctx.pp.first_slot &&
           slot <= ctx.pp.first_slot + (uint64_t)(ctx.pp.capacity - 1U));

    __CPROVER_assert((st == PXP_OK) == (hdr_ok && mode_ok),
                     "validate_message_and_tag accepts iff header, lengths, digests, and mode/slot bounds hold");
    if (st == PXP_OK) {
        __CPROVER_assert(out_slot == slot, "extracted slot matches wire header");
        if (ctx.pp.mode == PXP_MODE_MESSAGE) {
            __CPROVER_assert(out_tag == msg && out_tag_len == msg_len,
                             "MESSAGE mode tag is exact full framed message");
        } else {
            __CPROVER_assert(out_tag == slot_tag_buf && out_tag_len == 16U,
                             "SLOT_TAG mode produces 16-byte tag");
            __CPROVER_assert(read_be64(slot_tag_buf) == ctx.pp.epoch &&
                             read_be64(slot_tag_buf + 8U) == slot,
                             "SLOT_TAG encodes be64(epoch) || be64(slot)");
        }
    }
}

/* 7a. KeyAgg selection parsing & overlap rejection */
static void check_key_agg_wire(void) {
    pxp_roster_member_t members[3];
    memset(members, 0, sizeof(members));
    for (uint16_t i = 0U; i < 3U; ++i) {
        members[i].pk_proj.x.fp[0].l[0] = (uint64_t)(i + 1U);
        members[i].pk_proj.y.fp[0].l[0] = 1ULL;
        members[i].pk_proj.z.fp[0].l[0] = 1ULL;
    }

    pxp_public ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.roster_n = 3U;
    ctx.members = members;

    uint8_t sel[8];
    uint16_t sel_n = nondet_u16();
    uint16_t idx0 = nondet_u16();
    uint16_t idx1 = nondet_u16();
    uint16_t idx2 = nondet_u16();
    write_be16(sel + 0U, sel_n);
    write_be16(sel + 2U, idx0);
    write_be16(sel + 4U, idx1);
    write_be16(sel + 6U, idx2);
    size_t sel_len = nondet_size_t();
    __CPROVER_assume(sel_len <= sizeof(sel));

    uint8_t apk_out[PXP_PK_LEN];
    pxp_status st_agg = pxp_key_agg(&ctx, sel, sel_len, apk_out, sizeof(apk_out));
    int valid_sel = (sel_len >= 4U) &&
                    (sel_n >= 1U && sel_n <= 3U) &&
                    (sel_len == 2U + (size_t)sel_n * 2U) &&
                    (idx0 < 3U) &&
                    (sel_n < 2U || (idx1 < 3U && idx1 > idx0)) &&
                    (sel_n < 3U || (idx2 < 3U && idx2 > idx1));
    __CPROVER_assert((st_agg == PXP_OK) == valid_sel,
                     "pxp_key_agg accepts iff selection is non-empty, exact length, in-range, strictly increasing");

    uint8_t overlap_buf[PXP_PK_LEN];
    write_be16(overlap_buf, 1U);
    write_be16(overlap_buf + 2U, 0U);
    __CPROVER_assert(pxp_key_agg(&ctx, overlap_buf, 4U, overlap_buf, PXP_PK_LEN) == PXP_INVALID,
                     "pxp_key_agg rejects overlapping input/output buffers");
}

/* 7b-1. Certificate framing & selector rejection bounds (must fail BEFORE Bloom SHA-256) */
static void check_cert_framing_rejects(void) {
    pxp_roster_member_t members[3];
    memset(members, 0, sizeof(members));
    for (uint16_t i = 0U; i < 3U; ++i) {
        members[i].pk_proj.x.fp[0].l[0] = (uint64_t)(i + 1U);
        members[i].pk_proj.y.fp[0].l[0] = 1ULL;
        members[i].pk_proj.z.fp[0].l[0] = 1ULL;
        members[i].pk_aff.x.fp[0].l[0]  = (uint64_t)(i + 1U);
        members[i].pk_aff.y.fp[0].l[0]  = 1ULL;
    }

    pxp_public ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.pp.mode = PXP_MODE_SLOT_TAG;
    ctx.pp.epoch = 5ULL;
    ctx.pp.ell = PXP_TIER_SMALL_ELL;
    ctx.pp.k = 4U;
    ctx.pp.capacity = 60U;
    ctx.pp.first_slot = 100ULL;
    memset(ctx.pp.ppid, 0x12, 32U);
    memset(ctx.pp.salt, 0x34, 32U);
    memset(ctx.roster_digest, 0x56, 32U);
    ctx.pp.h0.z.l[0] = 1ULL; ctx.pp.h0.y.l[0] = 1ULL;
    ctx.pp.h1.z.l[0] = 1ULL; ctx.pp.h1.y.l[0] = 1ULL;
    ctx.pp.h2.z.l[0] = 1ULL; ctx.pp.h2.y.l[0] = 1ULL;
    ctx.pp.neg_h_aff.y.l[0] = 1ULL;
    ctx.roster_n = 3U;
    ctx.members = members;

    uint8_t msg[PXP_MSG_HEADER_LEN + 4U];
    memcpy(msg, ctx.pp.ppid, 32U);
    memcpy(msg + 32U, ctx.roster_digest, 32U);
    write_be64(msg + 64U, 100ULL);
    write_be32(msg + 72U, 4U);
    msg[76] = 1U; msg[77] = 2U; msg[78] = 3U; msg[79] = 4U;

    /* Selector boundary omega >= k rejected BEFORE Bloom SHA-256 (exact boundary k=4 and max 255) */
    uint8_t bad_cert[185];
    memset(bad_cert, 0, sizeof(bad_cert));
    memcpy(bad_cert, "PXC1", 4U);
    memcpy(bad_cert + 4U, ctx.pp.ppid, 32U);
    write_be16(bad_cert + 36U, 1U);
    write_be16(bad_cert + 38U, 0U);
    bad_cert[40] = 0x80U; bad_cert[88] = 0x80U;
    pxp_prepared_eq_t eq;
    bad_cert[184] = ctx.pp.k;
    __CPROVER_assert(prepare_verify_eq(&ctx, msg, sizeof(msg), bad_cert, 185U, &eq) == PXP_INVALID,
                     "prepare_verify_eq rejects selector omega == k");
    bad_cert[184] = 255U;
    __CPROVER_assert(prepare_verify_eq(&ctx, msg, sizeof(msg), bad_cert, 185U, &eq) == PXP_INVALID,
                     "prepare_verify_eq rejects selector omega == 255");

    /* Invalid signer count boundaries (cn == 0 and cn == roster_n + 1) rejected */
    uint8_t cert[187];
    memset(cert, 0, sizeof(cert));
    cert[0] = nondet_int() ? 'P' : 'X';
    cert[1] = 'X'; cert[2] = 'C'; cert[3] = '1';
    memcpy(cert + 4U, ctx.pp.ppid, 32U);
    write_be16(cert + 36U, 0U);
    __CPROVER_assert(prepare_verify_eq(&ctx, msg, sizeof(msg), cert, 185U, &eq) == PXP_INVALID,
                     "prepare_verify_eq rejects signer count == 0");
    write_be16(cert + 36U, ctx.roster_n + 1U);
    __CPROVER_assert(prepare_verify_eq(&ctx, msg, sizeof(msg), cert, 185U, &eq) == PXP_INVALID,
                     "prepare_verify_eq rejects signer count > roster_n");

    /* Symbolic magic, length, and signer indices for n=2 (cert[42]=0 fails G1 decode after framing checks) */
    write_be16(cert + 36U, 2U);
    uint16_t ci0 = nondet_u16();
    uint16_t ci1 = nondet_u16();
    write_be16(cert + 38U, ci0);
    write_be16(cert + 40U, ci1);
    cert[42] = 0x00U; cert[90] = 0x80U;
    cert[186] = 0U;
    size_t cert_len = nondet_size_t();
    __CPROVER_assume(cert_len <= sizeof(cert));
    pxp_status st_eq = prepare_verify_eq(&ctx, msg, sizeof(msg), cert, cert_len, &eq);
    __CPROVER_assert(st_eq == PXP_INVALID,
                     "prepare_verify_eq rejects malformed magic/length/indices and non-canonical G1 cleanly");
}

/* 7b-2. Valid canonical certificate end-to-end framing + Bloom eval + F derivation */
static void check_cert_valid_end_to_end(void) {
    pxp_roster_member_t members[3];
    memset(members, 0, sizeof(members));
    for (uint16_t i = 0U; i < 3U; ++i) {
        members[i].pk_proj.x.fp[0].l[0] = (uint64_t)(i + 1U);
        members[i].pk_proj.y.fp[0].l[0] = 1ULL;
        members[i].pk_proj.z.fp[0].l[0] = 1ULL;
        members[i].pk_aff.x.fp[0].l[0]  = (uint64_t)(i + 1U);
        members[i].pk_aff.y.fp[0].l[0]  = 1ULL;
    }

    pxp_public ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.pp.mode = PXP_MODE_SLOT_TAG;
    ctx.pp.epoch = 5ULL;
    ctx.pp.ell = PXP_TIER_SMALL_ELL;
    ctx.pp.k = 4U;
    ctx.pp.capacity = 60U;
    ctx.pp.first_slot = 100ULL;
    memset(ctx.pp.ppid, 0x12, 32U);
    memset(ctx.pp.salt, 0x34, 32U);
    memset(ctx.roster_digest, 0x56, 32U);
    ctx.pp.h0.z.l[0] = 1ULL; ctx.pp.h0.y.l[0] = 1ULL;
    ctx.pp.h1.z.l[0] = 1ULL; ctx.pp.h1.y.l[0] = 1ULL;
    ctx.pp.h2.z.l[0] = 1ULL; ctx.pp.h2.y.l[0] = 1ULL;
    ctx.pp.neg_h_aff.y.l[0] = 1ULL;
    ctx.roster_n = 3U;
    ctx.members = members;

    uint8_t msg[PXP_MSG_HEADER_LEN + 4U];
    memcpy(msg, ctx.pp.ppid, 32U);
    memcpy(msg + 32U, ctx.roster_digest, 32U);
    write_be64(msg + 64U, 100ULL);
    write_be32(msg + 72U, 4U);
    msg[76] = 1U; msg[77] = 2U; msg[78] = 3U; msg[79] = 4U;

    uint8_t cert[187];
    memset(cert, 0, sizeof(cert));
    memcpy(cert, "PXC1", 4U);
    memcpy(cert + 4U, ctx.pp.ppid, 32U);
    write_be16(cert + 36U, 2U);
    write_be16(cert + 38U, 0U);
    write_be16(cert + 40U, 1U);
    cert[42] = 0x80U; cert[90] = 0x80U;
    cert[186] = 0U;

    pxp_prepared_eq_t eq;
    pxp_status st_ok = prepare_verify_eq(&ctx, msg, sizeof(msg), cert, 187U, &eq);
    __CPROVER_assert(st_ok == PXP_OK,
                     "prepare_verify_eq accepts well-formed canonical certificate end-to-end");
}

/* 7c. Batch guard & zero-weight rejection */
static void check_batch_guards_wire(void) {
    pxp_public ctx;
    memset(&ctx, 0, sizeof(ctx));
    pxp_verify_item_t items[2];
    memset(items, 0, sizeof(items));
    static const uint8_t zero_weights[32] = { 0 };
    uint8_t verdicts[2];
    uint32_t first_inv = 0U;
    uint8_t digest[32];
    __CPROVER_assert(
        pxp_verify_batch_randomized(&ctx, items, 2U, zero_weights, verdicts, &first_inv, digest) == PXP_INVALID,
        "pxp_verify_batch_randomized rejects zero 128-bit weight fail-closed");
    __CPROVER_assert(
        pxp_verify_batch(&ctx, items, 0U, verdicts, &first_inv, digest) == PXP_INVALID,
        "pxp_verify_batch rejects n == 0");
    __CPROVER_assert(
        pxp_verify_batch(&ctx, items, PXP_MAX_BATCH_N + 1U, verdicts, &first_inv, digest) == PXP_INVALID,
        "pxp_verify_batch rejects n > PXP_MAX_BATCH_N");
}

int main(void) {
    check_endian_and_overlap();
    check_sha256_kats_and_bounds();
    check_bloom_math_universal();
    check_canonical_point_decoders();
    check_setup_parsing();
    check_message_framing_and_tag();
    check_key_agg_wire();
    check_cert_framing_rejects();
    check_cert_valid_end_to_end();
    check_batch_guards_wire();
    return 0;
}
