#ifndef PXMT_VERIFY_H
#define PXMT_VERIFY_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Status codes aligned with design.md C11 ABI */
typedef int32_t pxp_status;

enum {
  PXP_OK = 0,
  PXP_INVALID = 1,
  PXP_PUNCTURED = 2,
  PXP_LIMIT = 3,
  PXP_NOT_READY = 4,
  PXP_POLICY = 5,
  PXP_RESOURCE = 6,
  PXP_ENTROPY = 7,
  PXP_STORAGE = 8,
  PXP_FENCED = 9,
  PXP_CRYPTO_FAULT = 10,
  PXP_HASH_FAILURE = 11
};

/* Protocol bounds (design.md) */
#define PXMT_PARAMS_LEN 126U
#define PXMT_MAX_ROSTER_N 1024U
#define PXMT_ROSTER_ENTRY_LEN 184U
#define PXMT_MAX_ROSTER_LEN (2U + PXMT_MAX_ROSTER_N * PXMT_ROSTER_ENTRY_LEN)
#define PXMT_MSG_HEADER_LEN 76U
#define PXMT_MAX_PAYLOAD_LEN 1048576U
#define PXMT_MIN_MSG_LEN (PXMT_MSG_HEADER_LEN + 1U)
#define PXMT_MAX_MSG_LEN (PXMT_MSG_HEADER_LEN + PXMT_MAX_PAYLOAD_LEN)
#define PXMT_MIN_CERT_LEN 185U
#define PXMT_MAX_CERT_LEN (183U + 2U * PXMT_MAX_ROSTER_N)
#define PXMT_MAX_BODY_LEN (2U * 1024U * 1024U)
#define PXMT_MAX_WORKERS 16U
#define PXMT_MAX_BATCH_SIZE 4096U
#define PXMT_HBF_MAX_DRAWS 128U

/* IPC wire frame sizes & magic */
#define PXMT_REQ_HDR_LEN 20U
#define PXMT_REP_FRAME_LEN 17U
#define PXMT_VERDICT_VALID 0U
#define PXMT_VERDICT_INVALID 1U
#define PXMT_VERDICT_FAULT 0xFEU
#define PXMT_FIRST_INVALID_NONE 0xFFFFFFFFU

typedef struct pxmt_public pxmt_public;

/* Validated public context cache (strictly public data only) */
#define PXMT_CACHE_SLOTS 4U

typedef struct {
  pxmt_public *entries[PXMT_CACHE_SLOTS];
  uint8_t keys[PXMT_CACHE_SLOTS][32];
  uint8_t *params_copy[PXMT_CACHE_SLOTS];
  size_t params_len[PXMT_CACHE_SLOTS];
  uint8_t *roster_copy[PXMT_CACHE_SLOTS];
  size_t roster_len[PXMT_CACHE_SLOTS];
  uint64_t lru[PXMT_CACHE_SLOTS];
  uint64_t clock;
} pxmt_verify_cache;

/* Strictly public Pixels++ verification operations */
pxp_status pxmt_public_open(const uint8_t *params, size_t params_len,
                            const uint8_t *roster, size_t roster_len,
                            pxmt_public **out);
void pxmt_public_close(pxmt_public *ctx);

pxp_status pxmt_key_verify(const pxmt_public *ctx, const uint8_t *reg,
                           size_t reg_len);
pxp_status pxmt_key_agg(const pxmt_public *ctx, const uint8_t *selection,
                        size_t selection_len, uint8_t *out, size_t out_len);
pxp_status pxmt_verify(const pxmt_public *ctx, const uint8_t *message,
                       size_t message_len, const uint8_t *certificate,
                       size_t certificate_len);

/* Validated context cache helpers */
void pxmt_cache_init(pxmt_verify_cache *cache);
void pxmt_cache_destroy(pxmt_verify_cache *cache);

/* Verify a single framed IPC body (four u32-prefixed fields: params, roster,
 * message, certificate). Returns 0 for valid/invalid verdict, -1 if the IPC
 * body framing itself violates protocol/length bounds, or -2 on an internal
 * resource/allocation fault (setting *out_verdict = PXMT_VERDICT_FAULT). */
int pxmt_verify_ipc_body(pxmt_verify_cache *cache, const uint8_t *body,
                         size_t body_len, uint8_t *out_verdict);

/* Verify a single job directly from four byte slices. Returns
 * PXMT_VERDICT_VALID (0), PXMT_VERDICT_INVALID (1), or PXMT_VERDICT_FAULT
 * (0xFE) on internal allocation/resource failure. */
uint8_t pxmt_verify_single_job(pxmt_verify_cache *cache,
                               const uint8_t *params, size_t params_len,
                               const uint8_t *roster, size_t roster_len,
                               const uint8_t *message, size_t message_len,
                               const uint8_t *cert, size_t cert_len);

/* Canonical batch digest:
 * SHA256("PXP-BATCH-v1" || u32_be(n) || verdicts[0..n-1] || u32_be(first_invalid)) */
void pxmt_compute_batch_digest(uint32_t n, const uint8_t *verdicts,
                               uint32_t *out_first_invalid,
                               uint8_t out_digest[32]);

#ifdef __cplusplus
}
#endif

#endif /* PXMT_VERIFY_H */
