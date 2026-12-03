#ifndef PXMT_POOL_H
#define PXMT_POOL_H

#include "pxmt_verify.h"

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Coordinator error codes (worker/IPC failures NEVER become cryptographic
 * invalid verdicts). */
enum {
  PXMT_OK = 0,
  PXMT_ERR_INVALID_ARG = -1,
  PXMT_ERR_BAD_BIN_PATH = -2,
  PXMT_ERR_BAD_BIN_HASH = -3,
  PXMT_ERR_SIGCHLD_POLICY = -4,
  PXMT_ERR_SPAWN = -5,
  PXMT_ERR_POOL_CLOSED = -6,
  PXMT_ERR_BAD_BATCH_SIZE = -7,
  PXMT_ERR_BATCH_ID_EXHAUSTED = -8,
  PXMT_ERR_BAD_JOB_LEN = -9,
  PXMT_ERR_TIMEOUT = -10,
  PXMT_ERR_CANCELLED = -11,
  PXMT_ERR_WORKER_DEAD = -12,
  PXMT_ERR_PROTOCOL = -13,
  PXMT_ERR_IO = -14,
  PXMT_ERR_OOM = -15
};

typedef struct {
  const uint8_t *params;
  size_t params_len;
  const uint8_t *roster;
  size_t roster_len;
  const uint8_t *message;
  size_t message_len;
  const uint8_t *certificate;
  size_t certificate_len;
} pxmt_job_view;

typedef struct pxmt_pool pxmt_pool;

/* Open a process-isolated worker pool (1 <= W <= 16) pinning the exact
 * executable inode via SHA-256 before posix_spawn + exec. */
int32_t pxmt_pool_open(const char *bin_path, const uint8_t expected_sha256[32],
                       uint32_t worker_count, pxmt_pool **out);

/* Verify a batch of 1..4096 jobs across the pool with an absolute monotonic
 * deadline. Revokes whole batch and reaps all workers on any fault. */
int32_t pxmt_pool_verify_batch(pxmt_pool *pool, const pxmt_job_view *jobs,
                               uint32_t count, int64_t timeout_ms,
                               uint8_t *out_verdicts,
                               uint32_t *out_first_invalid,
                               uint8_t out_digest[32]);

/* Serial reference batch verifier (exact byte-for-byte parity oracle). */
int32_t pxmt_verify_batch_serial(const pxmt_job_view *jobs, uint32_t count,
                                 uint8_t *out_verdicts,
                                 uint32_t *out_first_invalid,
                                 uint8_t out_digest[32]);

/* Request cancellation of an active or next batch on the pool. */
int32_t pxmt_pool_cancel(pxmt_pool *pool);

/* Gracefully close sockets, terminate remaining workers, and confirm waitpid
 * reaping of all worker PIDs. Safe to call after revocation. */
void pxmt_pool_close(pxmt_pool *pool);

/* Inspection helpers for testing & diagnostics */
int32_t pxmt_pool_is_alive(const pxmt_pool *pool);
uint32_t pxmt_pool_worker_count(const pxmt_pool *pool);
int32_t pxmt_pool_worker_pid(const pxmt_pool *pool, uint32_t worker_idx);
int32_t pxmt_pool_reaped_count(const pxmt_pool *pool);
uint64_t pxmt_pool_stale_discarded(const pxmt_pool *pool);
#ifdef PXMT_TEST_HOOKS
void pxmt_pool_force_next_batch_id_for_test(pxmt_pool *pool, uint64_t next_id);
#endif

/* Timing & OS inspection utilities */
int64_t pxmt_monotonic_ms(void);
int64_t pxmt_monotonic_us(void);
int32_t pxmt_count_open_fds(void);
int32_t pxmt_pid_is_alive(int32_t pid);
int32_t pxmt_sha256_file_path(const char *path, uint8_t out[32]);

#ifdef __cplusplus
}
#endif

#endif /* PXMT_POOL_H */
