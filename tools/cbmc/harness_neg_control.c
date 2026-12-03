/*
 * CBMC Negative Control Harness (MUST BE REFUTED BY CBMC)
 *
 * Directly #includes unmodified production C11 source:
 *   libs/pixelspp_ffi/csrc/pixelspp_pub.c
 *
 * Injects a deliberate 1-bit off-by-one boundary defect into the Bloom filter
 * unbiased rejection predicate (mod_2_256 + 256-bit ceiling check):
 *   Production pixelspp_pub.c rejects when `w3 >= low_limit` (where low_limit = 2^64 - rem).
 *   1-bit mutant rejects only when `w3 > low_limit` (accepting v == 2^256 - rem).
 *
 * Against the exact unbiased rejection postcondition, CBMC MUST exit 10
 * (VERIFICATION FAILED) with 0 unwinding failures and synthesize the exact
 * 256-bit counterexample `v = 2^256 - 256` (w0=w1=w2=UINT64_MAX, w3=0xFFFFFFFFFFFFFF00)
 * for normative tier ell = 480.
 *
 * Purpose: proves the CBMC verification harness, Bitwuzla/CaDiCaL solver backend,
 * and assertion pipeline are non-vacuous and catch 1-bit cryptographic regressions.
 */

#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

extern uint64_t nondet_u64(void);

#include "pixelspp_pub.c"

/* Deliberately defective 1-bit mutant of the Bloom rejection predicate in
 * pixelspp_pub.c:438-446 (uses strict `w3 > low_limit` instead of `w3 >= low_limit`). */
static int buggy_bloom_accept_off_by_one(uint32_t ell,
                                         uint64_t w0, uint64_t w1,
                                         uint64_t w2, uint64_t w3) {
    uint64_t rem = mod_2_256(ell);
    uint64_t low_limit = (rem == 0ULL) ? 0ULL : (uint64_t)(0ULL - rem);
    int accept = 1;
    if (rem != 0ULL) {
        /* INJECTED 1-BIT OFF-BY-ONE DEFECT: '>' instead of '>=' */
        if (w0 == UINT64_MAX && w1 == UINT64_MAX && w2 == UINT64_MAX && w3 > low_limit) {
            accept = 0;
        }
    }
    return accept;
}

int main(void) {
    uint32_t ell = PXP_TIER_SMALL_ELL; /* 480 -> rem = 256 != 0 */
    uint64_t rem = mod_2_256(ell);
    uint64_t low_limit = (uint64_t)(0ULL - rem);

    uint64_t w0 = nondet_u64();
    uint64_t w1 = nondet_u64();
    uint64_t w2 = nondet_u64();
    uint64_t w3 = nondet_u64();

    /* Production rejection spec: reject iff v >= 2^256 - rem */
    int spec_accept = !(w0 == UINT64_MAX && w1 == UINT64_MAX &&
                        w2 == UINT64_MAX && w3 >= low_limit);
    int mutant_accept = buggy_bloom_accept_off_by_one(ell, w0, w1, w2, w3);

    __CPROVER_assert(
        mutant_accept == spec_accept,
        "NEG_CONTROL_EXPECTED_FAILURE: 1-bit off-by-one accepts v == 2^256 - rem");
    return 0;
}
