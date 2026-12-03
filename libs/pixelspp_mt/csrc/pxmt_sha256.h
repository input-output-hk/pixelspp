#ifndef PXMT_SHA256_H
#define PXMT_SHA256_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct {
  uint32_t state[8];
  uint64_t bitlen;
  uint8_t buf[64];
  size_t buf_len;
} pxmt_sha256_ctx;

void pxmt_sha256_init(pxmt_sha256_ctx *ctx);
void pxmt_sha256_update(pxmt_sha256_ctx *ctx, const uint8_t *data, size_t len);
void pxmt_sha256_final(pxmt_sha256_ctx *ctx, uint8_t out[32]);
void pxmt_sha256_oneshot(const uint8_t *data, size_t len, uint8_t out[32]);
int pxmt_sha256_fd(int fd, uint8_t out[32]);

#ifdef __cplusplus
}
#endif

#endif /* PXMT_SHA256_H */
