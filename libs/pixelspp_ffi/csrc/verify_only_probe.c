/*
 * Minimal verify-only link-closure probe executable.
 * Includes ONLY pixelspp_pub.h and links ONLY libpixelspp_pub.a + libblst.a
 * with -Wl,--gc-sections to prove via `nm -a` that zero secret, custody, arena,
 * keygen, sign, or fork symbols enter verify-only binaries.
 */

#include "pixelspp_pub.h"
#include <stdio.h>
#include <string.h>

int main(void) {
    uint8_t dummy_params[PXP_PARAMS_LEN];
    memset(dummy_params, 0, sizeof(dummy_params));
    pxp_public *ctx = NULL;
    pxp_status st = pxp_public_open(dummy_params, sizeof(dummy_params),
                                    dummy_params, 2U, &ctx);
    if (st == PXP_OK && ctx != NULL) {
        uint8_t dummy_reg[PXP_REG_LEN];
        uint8_t dummy_sel[4] = {0, 1, 0, 0};
        uint8_t dummy_apk[PXP_PK_LEN];
        uint8_t dummy_cert[PXP_CERT_FIXED_LEN + 2U];
        size_t written = 0U;
        memset(dummy_reg, 0, sizeof(dummy_reg));
        (void)pxp_key_verify(ctx, dummy_reg, sizeof(dummy_reg));
        (void)pxp_key_agg(ctx, dummy_sel, sizeof(dummy_sel), dummy_apk, sizeof(dummy_apk));
        (void)pxp_sig_agg(ctx, dummy_params, sizeof(dummy_params),
                          dummy_reg, sizeof(dummy_reg), dummy_cert, sizeof(dummy_cert), &written);
        (void)pxp_verify(ctx, dummy_params, sizeof(dummy_params),
                         dummy_cert, sizeof(dummy_cert));
        pxp_verify_item_t item = { dummy_params, sizeof(dummy_params),
                                   dummy_cert, sizeof(dummy_cert) };
        uint8_t verdict = 0U;
        uint32_t fi = 0U;
        uint8_t digest[32];
        (void)pxp_verify_batch(ctx, &item, 1U, &verdict, &fi, digest);
        (void)pxp_verify_batch_randomized(ctx, &item, 1U, &verdict, &fi, digest);
        pxp_public_close(ctx);
    }
    return 0;
}
