#define _POSIX_C_SOURCE 200809L

#include "pxmt_sha256.h"

#include <errno.h>
#include <string.h>
#include <unistd.h>

static const uint32_t k_sha256[64] = {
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
    0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U,
};

static inline uint32_t rotr32(uint32_t x, unsigned int n) {
  return (x >> n) | (x << (32U - n));
}

static inline uint32_t load_be32(const uint8_t p[4]) {
  return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
         ((uint32_t)p[2] << 8) | (uint32_t)p[3];
}

static inline void store_be32(uint8_t p[4], uint32_t v) {
  p[0] = (uint8_t)(v >> 24);
  p[1] = (uint8_t)(v >> 16);
  p[2] = (uint8_t)(v >> 8);
  p[3] = (uint8_t)v;
}

static void pxmt_sha256_compress(pxmt_sha256_ctx *ctx, const uint8_t block[64]) {
  uint32_t w[64];
  for (int i = 0; i < 16; i++) {
    w[i] = load_be32(block + (size_t)i * 4U);
  }
  for (int i = 16; i < 64; i++) {
    uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
    uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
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

  for (int i = 0; i < 64; i++) {
    uint32_t s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
    uint32_t ch = (e & f) ^ ((~e) & g);
    uint32_t t1 = h + s1 + ch + k_sha256[i] + w[i];
    uint32_t s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
    uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
    uint32_t t2 = s0 + maj;

    h = g;
    g = f;
    f = e;
    e = d + t1;
    d = c;
    c = b;
    b = a;
    a = t1 + t2;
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

void pxmt_sha256_init(pxmt_sha256_ctx *ctx) {
  ctx->state[0] = 0x6a09e667U;
  ctx->state[1] = 0xbb67ae85U;
  ctx->state[2] = 0x3c6ef372U;
  ctx->state[3] = 0xa54ff53aU;
  ctx->state[4] = 0x510e527fU;
  ctx->state[5] = 0x9b05688cU;
  ctx->state[6] = 0x1f83d9abU;
  ctx->state[7] = 0x5be0cd19U;
  ctx->bitlen = 0;
  ctx->buf_len = 0;
}

void pxmt_sha256_update(pxmt_sha256_ctx *ctx, const uint8_t *data, size_t len) {
  if (!data || len == 0) return;
  ctx->bitlen += (uint64_t)len * 8U;
  size_t off = 0;
  if (ctx->buf_len > 0) {
    size_t need = 64U - ctx->buf_len;
    size_t take = len < need ? len : need;
    memcpy(ctx->buf + ctx->buf_len, data, take);
    ctx->buf_len += take;
    off += take;
    if (ctx->buf_len == 64U) {
      pxmt_sha256_compress(ctx, ctx->buf);
      ctx->buf_len = 0;
    }
  }
  while (off + 64U <= len) {
    pxmt_sha256_compress(ctx, data + off);
    off += 64U;
  }
  if (off < len) {
    ctx->buf_len = len - off;
    memcpy(ctx->buf, data + off, ctx->buf_len);
  }
}

void pxmt_sha256_final(pxmt_sha256_ctx *ctx, uint8_t out[32]) {
  size_t i = ctx->buf_len;
  ctx->buf[i++] = 0x80U;
  if (i > 56U) {
    memset(ctx->buf + i, 0, 64U - i);
    pxmt_sha256_compress(ctx, ctx->buf);
    i = 0;
  }
  memset(ctx->buf + i, 0, 56U - i);
  uint64_t bl = ctx->bitlen;
  ctx->buf[56] = (uint8_t)(bl >> 56);
  ctx->buf[57] = (uint8_t)(bl >> 48);
  ctx->buf[58] = (uint8_t)(bl >> 40);
  ctx->buf[59] = (uint8_t)(bl >> 32);
  ctx->buf[60] = (uint8_t)(bl >> 24);
  ctx->buf[61] = (uint8_t)(bl >> 16);
  ctx->buf[62] = (uint8_t)(bl >> 8);
  ctx->buf[63] = (uint8_t)bl;
  pxmt_sha256_compress(ctx, ctx->buf);

  for (int j = 0; j < 8; j++) {
    store_be32(out + (size_t)j * 4U, ctx->state[j]);
  }
}

void pxmt_sha256_oneshot(const uint8_t *data, size_t len, uint8_t out[32]) {
  pxmt_sha256_ctx ctx;
  pxmt_sha256_init(&ctx);
  pxmt_sha256_update(&ctx, data, len);
  pxmt_sha256_final(&ctx, out);
}

int pxmt_sha256_fd(int fd, uint8_t out[32]) {
  uint8_t buf[16384];
  pxmt_sha256_ctx ctx;
  off_t off = 0;
  if (fd < 0 || !out) return -1;
  pxmt_sha256_init(&ctx);
  for (;;) {
    ssize_t n;
    do {
      n = pread(fd, buf, sizeof(buf), off);
    } while (n < 0 && errno == EINTR);
    if (n < 0) return -1;
    if (n == 0) break;
    pxmt_sha256_update(&ctx, buf, (size_t)n);
    off += n;
  }
  pxmt_sha256_final(&ctx, out);
  return 0;
}
