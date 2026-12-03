/*
 * Pixels++ v0.1 Canonical C11 ABI Header
 *
 * Declares the shared opaque types, status codes, wire sizes, and
 * public/custody entry points per openspec/changes/selune-pixelspp/design.md.
 *
 * Public verify-only link closures MUST include pixelspp_pub.h and link ONLY
 * libpixelspp_pub.a + libblst.a (with --gc-sections).
 * Custody signers additionally include pixelspp_custody_ffi.h and link
 * libpixelspp_custody.a.
 */

#ifndef PIXELSPP_H
#define PIXELSPP_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct pxp_public pxp_public;
typedef struct pxp_custody pxp_custody;
typedef struct pxp_admission pxp_admission;
typedef int32_t pxp_status;

enum {
    PXP_OK           = 0,
    PXP_INVALID      = 1,
    PXP_PUNCTURED    = 2,
    PXP_LIMIT        = 3,
    PXP_NOT_READY    = 4,
    PXP_POLICY       = 5,
    PXP_RESOURCE     = 6,
    PXP_ENTROPY      = 7,
    PXP_STORAGE      = 8,
    PXP_FENCED       = 9,
    PXP_CRYPTO_FAULT = 10,
    PXP_HASH_FAILURE = 11
};

/* Protocol modes */
enum {
    PXP_MODE_MESSAGE  = 0,
    PXP_MODE_SLOT_TAG = 1
};

/* Normative protocol constants (design.md) */
#define PXP_PARAMS_LEN        126U
#define PXP_PPID_LEN          32U
#define PXP_SALT_LEN          32U
#define PXP_DIGEST_LEN        32U
#define PXP_PK_LEN            96U
#define PXP_POP_LEN           48U
#define PXP_REG_LEN           144U
#define PXP_MEMBER_ID_LEN     32U
#define PXP_ROSTER_ENTRY_LEN  184U
#define PXP_SHARE_LEN         183U
#define PXP_CERT_FIXED_LEN    183U
#define PXP_MSG_HEADER_LEN    76U
#define PXP_MAX_PAYLOAD_LEN   1048576U
#define PXP_MAX_ROSTER_N      1024U
#define PXP_MAX_K             16U
#define PXP_TIER_SMALL_ELL    480U
#define PXP_TIER_MEDIUM_ELL   14380U
#define PXP_TIER_LARGE_ELL    76704U
#define PXP_MAX_ELL           76704U
#define PXP_MAX_BATCH_N       4096U
#define PXP_MAX_HASH_DRAWS    128U

/* Public verification closure (libpixelspp_pub.a) */
pxp_status pxp_public_open(const uint8_t *params, size_t params_len,
                           const uint8_t *roster, size_t roster_len,
                           pxp_public **out);
void pxp_public_close(pxp_public *ctx);
pxp_status pxp_key_verify(const pxp_public *ctx, const uint8_t *reg,
                          size_t reg_len);
pxp_status pxp_key_agg(const pxp_public *ctx, const uint8_t *selection,
                       size_t selection_len, uint8_t *out, size_t out_len);
pxp_status pxp_sig_agg(const pxp_public *ctx, const uint8_t *message,
                       size_t message_len, const uint8_t *shares,
                       size_t shares_len, uint8_t *out, size_t out_len,
                       size_t *written);
pxp_status pxp_verify(const pxp_public *ctx, const uint8_t *message,
                      size_t message_len, const uint8_t *certificate,
                      size_t certificate_len);

#ifdef PIXELSPP_ENABLE_CUSTODY_DECLS
/* Custody closure (libpixelspp_custody.a) */
pxp_status pxp_custody_provision(const pxp_admission *setup,
                                 uint8_t *reg, size_t reg_len,
                                 pxp_custody **out);
pxp_status pxp_custody_open(const pxp_admission *activation,
                            pxp_custody **out);
pxp_status pxp_custody_apply(pxp_custody *ctx, const pxp_admission *event);
pxp_status pxp_custody_sign(pxp_custody *ctx, const pxp_admission *request,
                            uint8_t *share, size_t share_len);
void pxp_custody_close(pxp_custody *ctx);
#endif

#ifdef __cplusplus
}
#endif

#endif /* PIXELSPP_H */
