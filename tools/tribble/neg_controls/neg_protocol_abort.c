/*
 * Tribble Negative Control 3: neg_protocol_abort
 *
 * Fail-closed verification that protocol/cryptographic security oracle
 * assertions genuinely trap and abort when a verifier defect violates
 * Pixels++ invariants (here: a buggy verifier shim that fails to enforce
 * strict duplicate-index rejection in pxp_key_agg / canonical PXC1 selection).
 *
 * Also cross-checks against unmodified production pixelspp_pub.c to prove
 * the real library rejects the exact input that trips the buggy shim.
 */

#include "pixelspp_pub.h"

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static void wr_be16(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v >> 8);
    p[1] = (uint8_t)(v & 0xFFU);
}

static void wr_be32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v >> 24);
    p[1] = (uint8_t)((v >> 16) & 0xFFU);
    p[2] = (uint8_t)((v >> 8) & 0xFFU);
    p[3] = (uint8_t)(v & 0xFFU);
}

static void wr_be64(uint8_t *p, uint64_t v) {
    wr_be32(p, (uint32_t)(v >> 32));
    wr_be32(p + 4U, (uint32_t)v);
}

static pxp_public *g_pub = NULL;

static void cleanup_pub(void) {
    if (g_pub != NULL) {
        pxp_public_close(g_pub);
        g_pub = NULL;
    }
}

int LLVMFuzzerInitialize(int *argc, char ***argv) {
    (void)argc;
    (void)argv;
    if (g_pub != NULL) return 0;

    uint8_t roster[2U + 2U * PXP_ROSTER_ENTRY_LEN];
    memset(roster, 0, sizeof(roster));
    wr_be16(roster, 2U);
    for (uint16_t i = 0U; i < 2U; ++i) {
        uint8_t *e = roster + 2U + (size_t)i * PXP_ROSTER_ENTRY_LEN;
        e[31] = (uint8_t)(i + 1U);
        wr_be64(e + 32U, 100ULL);
    }

    uint8_t mdig[32];
    if (pxp_pub_compute_membership_digest(roster, sizeof(roster), mdig) != PXP_OK) {
        abort();
    }

    uint8_t params[PXP_PARAMS_LEN];
    memset(params, 0, sizeof(params));
    memcpy(params, "PXP1", 4U);
    params[4] = PXP_MODE_MESSAGE;
    wr_be64(params + 37U, 1ULL);
    wr_be32(params + 45U, PXP_TIER_SMALL_ELL);
    params[49] = 4U;
    wr_be32(params + 50U, 60U);
    wr_be64(params + 54U, 0ULL);
    memcpy(params + 62U, mdig, 32U);

    pxp_pub_params_t pp;
    if (pxp_pub_setup(params, sizeof(params), &pp) != PXP_OK) {
        abort();
    }

    for (uint16_t i = 0U; i < 2U; ++i) {
        uint8_t ikm[32];
        for (int b = 0; b < 32; ++b) ikm[b] = (uint8_t)(0x10U + i * 31U + b);
        blst_scalar sk;
        blst_keygen(&sk, ikm, sizeof(ikm), NULL, 0U);
        blst_p2 pk;
        blst_p2_mult(&pk, blst_p2_generator(), sk.b, 255U);
        uint8_t *e = roster + 2U + (size_t)i * PXP_ROSTER_ENTRY_LEN;
        blst_p2_compress(e + 40U, &pk);
        blst_p1 h2_pt, pop;
        if (pxp_pub_h2(pp.ppid, e + 40U, &h2_pt) != PXP_OK) abort();
        blst_p1_mult(&pop, &h2_pt, sk.b, 255U);
        blst_p1_compress(e + 136U, &pop);
    }

    if (pxp_public_open(params, sizeof(params), roster, sizeof(roster), &g_pub) != PXP_OK) {
        abort();
    }
    atexit(cleanup_pub);
    return 0;
}

/* Buggy mutant selector validator that forgets duplicate-index rejection */
static int buggy_accept_selection(const uint8_t *sel, size_t len, uint16_t roster_n) {
    if (len < 4U) return 0;
    uint16_t n = (uint16_t)(((uint16_t)sel[0] << 8) | sel[1]);
    if (n < 1U || n > roster_n || len != 2U + (size_t)n * 2U) return 0;
    for (uint16_t i = 0U; i < n; ++i) {
        uint16_t idx = (uint16_t)(((uint16_t)sel[2U + i * 2U] << 8) | sel[3U + i * 2U]);
        if (idx >= roster_n) return 0;
        /* BUG: intentionally omits `if (i > 0 && idx <= prev_idx) return 0;` */
    }
    return 1;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (g_pub == NULL) {
        int a = 0;
        char **v = NULL;
        LLVMFuzzerInitialize(&a, &v);
    }
    if (size < 6U) {
        return 0;
    }

    /* Construct a selection slice from fuzzer input (seeded/mutated toward duplicate [0, 0]) */
    uint8_t sel[6];
    wr_be16(sel, 2U);
    wr_be16(sel + 2U, (uint16_t)(data[0] & 1U));
    wr_be16(sel + 4U, (uint16_t)(data[1] & 1U));

    uint8_t apk[PXP_PK_LEN];
    pxp_status prod_st = pxp_key_agg(g_pub, sel, sizeof(sel), apk, sizeof(apk));
    int mutant_ok = buggy_accept_selection(sel, sizeof(sel), pxp_public_roster_len(g_pub));

    /* Protocol security oracle: mutant MUST agree with strict production pxp_key_agg */
    if (mutant_ok && prod_st != PXP_OK) {
        /* Fail closed: security oracle caught duplicate/unsorted selection bypass! */
        abort();
    }
    return 0;
}
