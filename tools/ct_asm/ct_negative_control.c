/*
 * Pixels++ Stage 10 Mandatory Negative Control Unit
 *
 * Intentionally embeds three constant-time / zeroization defects to prove
 * check_pixelspp_ct_asm.sh fails closed across all 3 compiler lanes
 * (gcc -O2 -S, clang-17 -O2 -S, clang-17 -O2 -S -emit-llvm):
 *   1. neg_ctrl_leaky_branch_zero_check: secret-dependent early-exit branch on loaded bytes
 *   2. neg_ctrl_eliminated_wipe: plain memset() on local secret buffer dead-store eliminated at -O2
 *   3. neg_ctrl_secret_div: variable-time hardware integer division (divq / udiv)
 */

#include <stddef.h>
#include <stdint.h>
#include <string.h>

extern uint8_t neg_ctrl_use_secret(const uint8_t *buf, size_t len);

/* Defect 1: secret-dependent early-exit branch in zero-readback helper */
int neg_ctrl_leaky_branch_zero_check(const uint8_t *buf, size_t len) {
    if (buf == NULL) {
        return 0;
    }
    const volatile uint8_t *vp = (const volatile uint8_t *)buf;
    for (size_t i = 0U; i < len; ++i) {
        if (vp[i] != 0U) {
            return 0;
        }
    }
    return 1;
}

/* Defect 2: dead-store-eliminable plain memset() wipe of stack secret array */
uint8_t neg_ctrl_eliminated_wipe(uint8_t seed) {
    uint8_t secret_buf[64];
    for (size_t i = 0U; i < sizeof(secret_buf); ++i) {
        secret_buf[i] = (uint8_t)(seed ^ (uint8_t)(i * 13U + 7U));
    }
    uint8_t out = neg_ctrl_use_secret(secret_buf, sizeof(secret_buf));
    /* Compiler eliminates this dead store at -O2! */
    memset(secret_buf, 0, sizeof(secret_buf));
    return out;
}

/* Defect 3: variable-time division on secret operands */
uint64_t neg_ctrl_secret_div(uint64_t secret_a, uint64_t secret_b) {
    return secret_a / (secret_b | 1ULL);
}
