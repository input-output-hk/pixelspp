#define _GNU_SOURCE

#include "pxmt_pool.h"
#include "pxmt_sha256.h"

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <signal.h>
#include <spawn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define PXMT_MAX_PATH 1024U
#define PXMT_WORKER_FD 3
#define PXMT_EXEC_STAGE_FD 4
#define PXMT_RX_BUF_CAP 4096U
#define PXMT_MAX_STALE_PER_BATCH 4096U
#define PXMT_REAP_GRACE_MS 50

enum {
  SLOT_POISON = 0,
  SLOT_ASSIGNED = 1,
  SLOT_COMPLETE = 2
};

struct pxmt_pool {
  int alive;
  uint32_t worker_count;
  uint64_t next_batch_id;
  uint64_t stale_discarded_total;
  pid_t pgid;
  int fds[PXMT_MAX_WORKERS];
  pid_t pids[PXMT_MAX_WORKERS];
  int32_t reaped_count;
  uint8_t bin_sha256[32];
  volatile sig_atomic_t cancel_flag;
  int cancel_rfd;
  int cancel_wfd;
  uint8_t rx_buf[PXMT_MAX_WORKERS][PXMT_RX_BUF_CAP];
  size_t rx_len[PXMT_MAX_WORKERS];
};

static inline uint32_t rd_be32(const uint8_t *p) {
  return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
         ((uint32_t)p[2] << 8) | (uint32_t)p[3];
}

static inline uint64_t rd_be64(const uint8_t *p) {
  return ((uint64_t)rd_be32(p) << 32) | (uint64_t)rd_be32(p + 4);
}

static inline void wr_be32(uint8_t *p, uint32_t v) {
  p[0] = (uint8_t)(v >> 24);
  p[1] = (uint8_t)(v >> 16);
  p[2] = (uint8_t)(v >> 8);
  p[3] = (uint8_t)v;
}

static inline void wr_be64(uint8_t *p, uint64_t v) {
  wr_be32(p, (uint32_t)(v >> 32));
  wr_be32(p + 4, (uint32_t)v);
}

int64_t pxmt_monotonic_ms(void) {
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return -1;
  int64_t ms = (int64_t)ts.tv_sec * 1000 + (int64_t)(ts.tv_nsec / 1000000);
  return ms > 0 ? ms : 1;
}

int64_t pxmt_monotonic_us(void) {
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return -1;
  int64_t us = (int64_t)ts.tv_sec * 1000000 + (int64_t)(ts.tv_nsec / 1000);
  return us > 0 ? us : 1;
}

int32_t pxmt_count_open_fds(void) {
  DIR *d = opendir("/proc/self/fd");
  if (!d) return -1;
  int dir_fd = dirfd(d);
  int count = 0;
  struct dirent *ent;
  while ((ent = readdir(d)) != NULL) {
    if (ent->d_name[0] != '.' && atoi(ent->d_name) != dir_fd) count++;
  }
  closedir(d);
  return (int32_t)count;
}

int32_t pxmt_pid_is_alive(int32_t pid) {
  if (pid <= 0) return 0;
  return (kill((pid_t)pid, 0) == 0 || errno == EPERM) ? 1 : 0;
}

static int pxmt_validate_abs_path(const char *path, size_t *out_len) {
  if (!path || path[0] != '/') return -1;
  size_t len = strnlen(path, PXMT_MAX_PATH);
  if (len <= 1 || len >= PXMT_MAX_PATH) return -1;
  if (out_len) *out_len = len;
  return 0;
}

static int pxmt_ct_eq32(const uint8_t a[32], const uint8_t b[32]) {
  uint8_t diff = 0;
  for (int i = 0; i < 32; i++) diff |= (uint8_t)(a[i] ^ b[i]);
  return diff == 0;
}

int32_t pxmt_sha256_file_path(const char *path, uint8_t out[32]) {
  if (!out || pxmt_validate_abs_path(path, NULL) != 0) {
    return PXMT_ERR_BAD_BIN_PATH;
  }
  int fd;
  do {
    fd = open(path, O_RDONLY | O_CLOEXEC);
  } while (fd < 0 && errno == EINTR);
  if (fd < 0) return PXMT_ERR_IO;
  struct stat st;
  if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_size <= 0) {
    close(fd);
    return PXMT_ERR_BAD_BIN_PATH;
  }
  int rc = pxmt_sha256_fd(fd, out);
  close(fd);
  return rc == 0 ? PXMT_OK : PXMT_ERR_IO;
}

static void pxmt_deliver_group(const pid_t *pids, const int *done,
                               uint32_t count, pid_t pgid, int sig) {
  if (pgid > 0) (void)kill(-pgid, sig);
  for (uint32_t i = 0; i < count; i++) {
    if (!done[i] && pids[i] > 0) (void)kill(pids[i], sig);
  }
}

static void pxmt_reap_nonblock_pass(const pid_t *pids, int *done,
                                    uint32_t count, uint32_t *remaining,
                                    int32_t *reaped) {
  for (uint32_t i = 0; i < count; i++) {
    if (done[i]) continue;
    int status = 0;
    pid_t w = waitpid(pids[i], &status, WNOHANG);
    if (w == pids[i]) {
      done[i] = 1;
      (*remaining)--;
      (*reaped)++;
    } else if (w < 0 && errno == ECHILD) {
      done[i] = 1;
      (*remaining)--;
    }
  }
}

static int32_t pxmt_kill_and_reap_all(pxmt_pool *pool) {
  int done[PXMT_MAX_WORKERS];
  uint32_t remaining = 0;
  int32_t reaped = 0;

  for (uint32_t i = 0; i < pool->worker_count; i++) {
    if (pool->fds[i] >= 0) {
      (void)close(pool->fds[i]);
      pool->fds[i] = -1;
    }
    done[i] = (pool->pids[i] <= 0);
    if (!done[i]) remaining++;
  }

  if (remaining > 0) {
    pxmt_reap_nonblock_pass(pool->pids, done, pool->worker_count, &remaining,
                            &reaped);
  }
  if (remaining > 0) {
    pxmt_deliver_group(pool->pids, done, pool->worker_count, pool->pgid,
                       SIGTERM);
    int64_t grace_end = pxmt_monotonic_ms() + PXMT_REAP_GRACE_MS;
    while (remaining > 0) {
      pxmt_reap_nonblock_pass(pool->pids, done, pool->worker_count, &remaining,
                              &reaped);
      if (remaining == 0 || pxmt_monotonic_ms() >= grace_end) break;
      struct timespec sl = {0, 1000000}; /* 1 ms */
      (void)nanosleep(&sl, NULL);
    }
  }
  if (remaining > 0) {
    pxmt_deliver_group(pool->pids, done, pool->worker_count, pool->pgid,
                       SIGKILL);
    for (uint32_t i = 0; i < pool->worker_count; i++) {
      if (done[i]) continue;
      for (;;) {
        int status = 0;
        pid_t w = waitpid(pool->pids[i], &status, 0);
        if (w == pool->pids[i]) {
          done[i] = 1;
          reaped++;
          break;
        }
        if (w < 0 && errno == EINTR) continue;
        done[i] = 1;
        break;
      }
    }
  }

  for (uint32_t i = 0; i < pool->worker_count; i++) {
    pool->pids[i] = -1;
    pool->rx_len[i] = 0;
  }
  pool->reaped_count += reaped;
  pool->alive = 0;
  return reaped;
}

static int32_t pxmt_spawn_one(int exec_fd, const char *path, uint32_t worker_id,
                              pid_t pgid_hint, int *out_fd, pid_t *out_pid) {
  int sv[2] = {-1, -1};
  int dup_exec = -1;
  int fa_init = 0;
  int attr_init = 0;
  posix_spawn_file_actions_t fa;
  posix_spawnattr_t attr;
  sigset_t empty_mask, def_sigs;
  pid_t child = -1;
  char wid_buf[32], ppid_buf[32], fd_buf[16];
  char *argv[8];
  char *envp[2];

  *out_fd = -1;
  *out_pid = -1;

  if (socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC | SOCK_NONBLOCK, 0, sv) !=
      0) {
    return PXMT_ERR_SPAWN;
  }

#ifdef __linux__
  const int min_stage_fd = PXMT_EXEC_STAGE_FD + 1;
#else
  const int min_stage_fd = PXMT_WORKER_FD + 1;
#endif

  if (sv[1] < min_stage_fd) {
    int moved = fcntl(sv[1], F_DUPFD_CLOEXEC, min_stage_fd);
    if (moved < 0) goto fail;
    close(sv[1]);
    sv[1] = moved;
  }

#ifdef __linux__
  int use_exec_fd = exec_fd;
  if (use_exec_fd < min_stage_fd) {
    dup_exec = fcntl(exec_fd, F_DUPFD_CLOEXEC, min_stage_fd);
    if (dup_exec < 0) goto fail;
    use_exec_fd = dup_exec;
  }
  char proc_src[64], proc_stage[64];
  snprintf(proc_src, sizeof(proc_src), "/proc/self/fd/%d", use_exec_fd);
  snprintf(proc_stage, sizeof(proc_stage), "/proc/self/fd/%d",
           PXMT_EXEC_STAGE_FD);
#endif

  if (posix_spawn_file_actions_init(&fa) != 0) goto fail;
  fa_init = 1;
  if (posix_spawn_file_actions_addopen(&fa, 0, "/dev/null", O_RDONLY, 0) != 0 ||
      posix_spawn_file_actions_addopen(&fa, 1, "/dev/null", O_WRONLY, 0) != 0 ||
      posix_spawn_file_actions_addopen(&fa, 2, "/dev/null", O_WRONLY, 0) != 0 ||
      posix_spawn_file_actions_adddup2(&fa, sv[1], PXMT_WORKER_FD) != 0 ||
#ifdef __linux__
      posix_spawn_file_actions_addopen(&fa, PXMT_EXEC_STAGE_FD, proc_src,
                                       O_RDONLY | O_CLOEXEC, 0) != 0 ||
      posix_spawn_file_actions_addclosefrom_np(&fa, PXMT_EXEC_STAGE_FD + 1) != 0
#else
      posix_spawn_file_actions_addclosefrom_np(&fa, PXMT_WORKER_FD + 1) != 0
#endif
  ) {
    goto fail;
  }

  if (posix_spawnattr_init(&attr) != 0) goto fail;
  attr_init = 1;
  sigemptyset(&empty_mask);
  sigemptyset(&def_sigs);
  sigaddset(&def_sigs, SIGTERM);
  sigaddset(&def_sigs, SIGINT);
  sigaddset(&def_sigs, SIGPIPE);
  sigaddset(&def_sigs, SIGCHLD);
  if (posix_spawnattr_setflags(&attr, POSIX_SPAWN_SETPGROUP |
                                          POSIX_SPAWN_SETSIGMASK |
                                          POSIX_SPAWN_SETSIGDEF) != 0 ||
      posix_spawnattr_setpgroup(&attr, pgid_hint > 0 ? pgid_hint : 0) != 0 ||
      posix_spawnattr_setsigmask(&attr, &empty_mask) != 0 ||
      posix_spawnattr_setsigdefault(&attr, &def_sigs) != 0) {
    goto fail;
  }

  snprintf(fd_buf, sizeof(fd_buf), "%d", PXMT_WORKER_FD);
  snprintf(wid_buf, sizeof(wid_buf), "%u", worker_id);
  snprintf(ppid_buf, sizeof(ppid_buf), "%d", (int)getpid());
  argv[0] = (char *)path;
  argv[1] = (char *)"--pxmt-fd";
  argv[2] = fd_buf;
  argv[3] = (char *)"--worker-id";
  argv[4] = wid_buf;
  argv[5] = (char *)"--ppid";
  argv[6] = ppid_buf;
  argv[7] = NULL;
  envp[0] = (char *)"LC_ALL=C";
  envp[1] = NULL;

#ifdef __linux__
  int rc = posix_spawn(&child, proc_stage, &fa, &attr, argv, envp);
#else
  int rc = posix_spawn(&child, path, &fa, &attr, argv, envp);
#endif
  if (rc != 0) goto fail;

  posix_spawnattr_destroy(&attr);
  posix_spawn_file_actions_destroy(&fa);
  if (dup_exec >= 0) close(dup_exec);
  close(sv[1]);
  *out_fd = sv[0];
  *out_pid = child;
  return PXMT_OK;

fail:
  if (attr_init) posix_spawnattr_destroy(&attr);
  if (fa_init) posix_spawn_file_actions_destroy(&fa);
  if (dup_exec >= 0) close(dup_exec);
  if (sv[0] >= 0) close(sv[0]);
  if (sv[1] >= 0) close(sv[1]);
  return PXMT_ERR_SPAWN;
}

int32_t pxmt_pool_open(const char *bin_path, const uint8_t expected_sha256[32],
                       uint32_t worker_count, pxmt_pool **out) {
  if (!out) return PXMT_ERR_INVALID_ARG;
  *out = NULL;
  if (!expected_sha256 || worker_count < 1U ||
      worker_count > PXMT_MAX_WORKERS) {
    return PXMT_ERR_INVALID_ARG;
  }
  if (pxmt_validate_abs_path(bin_path, NULL) != 0) {
    return PXMT_ERR_BAD_BIN_PATH;
  }

  /* Refuse spawn if SIGCHLD is ignored or SA_NOCLDWAIT (PID reuse hazard). */
  struct sigaction chld_act;
  if (sigaction(SIGCHLD, NULL, &chld_act) == 0 &&
      (chld_act.sa_handler == SIG_IGN || (chld_act.sa_flags & SA_NOCLDWAIT))) {
    return PXMT_ERR_SIGCHLD_POLICY;
  }

  int exec_fd;
  do {
    exec_fd = open(bin_path, O_RDONLY | O_CLOEXEC);
  } while (exec_fd < 0 && errno == EINTR);
  if (exec_fd < 0) return PXMT_ERR_BAD_BIN_PATH;

  struct stat st;
  if (fstat(exec_fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_size <= 0 ||
      (st.st_mode & (S_IXUSR | S_IXGRP | S_IXOTH)) == 0) {
    close(exec_fd);
    return PXMT_ERR_BAD_BIN_PATH;
  }

  uint8_t actual_sha256[32];
  if (pxmt_sha256_fd(exec_fd, actual_sha256) != 0) {
    close(exec_fd);
    return PXMT_ERR_IO;
  }
  if (!pxmt_ct_eq32(actual_sha256, expected_sha256)) {
    close(exec_fd);
    return PXMT_ERR_BAD_BIN_HASH;
  }

  pxmt_pool *pool = (pxmt_pool *)calloc(1U, sizeof(pxmt_pool));
  if (!pool) {
    close(exec_fd);
    return PXMT_ERR_OOM;
  }
  pool->worker_count = worker_count;
  pool->next_batch_id = 1U;
  pool->cancel_rfd = -1;
  pool->cancel_wfd = -1;
  memcpy(pool->bin_sha256, actual_sha256, 32);
  for (uint32_t i = 0; i < PXMT_MAX_WORKERS; i++) {
    pool->fds[i] = -1;
    pool->pids[i] = -1;
  }

  int cpipe[2] = {-1, -1};
  if (pipe2(cpipe, O_CLOEXEC | O_NONBLOCK) != 0) {
    close(exec_fd);
    free(pool);
    return PXMT_ERR_SPAWN;
  }
  pool->cancel_rfd = cpipe[0];
  pool->cancel_wfd = cpipe[1];

  for (uint32_t w = 0; w < worker_count; w++) {
    int fd = -1;
    pid_t pid = -1;
    int32_t rc = pxmt_spawn_one(exec_fd, bin_path, w,
                                (w == 0) ? 0 : pool->pgid, &fd, &pid);
    if (rc != PXMT_OK) {
      pxmt_kill_and_reap_all(pool);
      close(pool->cancel_rfd);
      close(pool->cancel_wfd);
      close(exec_fd);
      free(pool);
      return rc;
    }
    if (w == 0) pool->pgid = pid;
    pool->fds[w] = fd;
    pool->pids[w] = pid;
  }

  close(exec_fd);
  pool->alive = 1;
  *out = pool;
  return PXMT_OK;
}

static int pxmt_validate_job_bounds(const pxmt_job_view *j,
                                    uint32_t *out_body_len) {
  if (!j) return -1;
  if (j->params_len > PXMT_PARAMS_LEN || j->roster_len > PXMT_MAX_ROSTER_LEN ||
      j->message_len > PXMT_MAX_MSG_LEN ||
      j->certificate_len > PXMT_MAX_CERT_LEN) {
    return -1;
  }
  if ((j->params_len > 0 && !j->params) || (j->roster_len > 0 && !j->roster) ||
      (j->message_len > 0 && !j->message) ||
      (j->certificate_len > 0 && !j->certificate)) {
    return -1;
  }
  size_t body = 16U + j->params_len + j->roster_len + j->message_len +
                j->certificate_len;
  if (body > PXMT_MAX_BODY_LEN) return -1;
  if (out_body_len) *out_body_len = (uint32_t)body;
  return 0;
}

static size_t pxmt_serialize_request(uint8_t *dst, uint64_t batch_id,
                                     uint32_t slot_index,
                                     const pxmt_job_view *j,
                                     uint32_t body_len) {
  size_t off = 0;
  memcpy(dst + off, "PXMR", 4);
  off += 4;
  wr_be32(dst + off, body_len);
  off += 4;
  wr_be64(dst + off, batch_id);
  off += 8;
  wr_be32(dst + off, slot_index);
  off += 4;

  wr_be32(dst + off, (uint32_t)j->params_len);
  off += 4;
  if (j->params_len > 0) {
    memcpy(dst + off, j->params, j->params_len);
    off += j->params_len;
  }
  wr_be32(dst + off, (uint32_t)j->roster_len);
  off += 4;
  if (j->roster_len > 0) {
    memcpy(dst + off, j->roster, j->roster_len);
    off += j->roster_len;
  }
  wr_be32(dst + off, (uint32_t)j->message_len);
  off += 4;
  if (j->message_len > 0) {
    memcpy(dst + off, j->message, j->message_len);
    off += j->message_len;
  }
  wr_be32(dst + off, (uint32_t)j->certificate_len);
  off += 4;
  if (j->certificate_len > 0) {
    memcpy(dst + off, j->certificate, j->certificate_len);
    off += j->certificate_len;
  }
  return off;
}

typedef struct {
  uint32_t *slots;
  uint32_t total;
  uint32_t next_idx;
  uint8_t *tx_buf;
  size_t tx_cap;
  size_t tx_len;
  size_t tx_off;
} pxmt_worker_tx;

static void pxmt_poison_outputs(uint8_t *out_verdicts, uint32_t count,
                                uint32_t *out_first_invalid,
                                uint8_t out_digest[32]) {
  if (out_verdicts && count > 0) memset(out_verdicts, 0xFF, count);
  if (out_first_invalid) *out_first_invalid = PXMT_FIRST_INVALID_NONE;
  if (out_digest) memset(out_digest, 0, 32);
}

int32_t pxmt_pool_verify_batch(pxmt_pool *pool, const pxmt_job_view *jobs,
                               uint32_t count, int64_t timeout_ms,
                               uint8_t *out_verdicts,
                               uint32_t *out_first_invalid,
                               uint8_t out_digest[32]) {
  if (count < 1U || count > PXMT_MAX_BATCH_SIZE) {
    if (out_first_invalid) *out_first_invalid = PXMT_FIRST_INVALID_NONE;
    if (out_digest) memset(out_digest, 0, 32);
    return PXMT_ERR_BAD_BATCH_SIZE;
  }
  if (!pool || !jobs || !out_verdicts || !out_first_invalid || !out_digest ||
      timeout_ms <= 0) {
    if (out_first_invalid) *out_first_invalid = PXMT_FIRST_INVALID_NONE;
    if (out_digest) memset(out_digest, 0, 32);
    return PXMT_ERR_INVALID_ARG;
  }
  pxmt_poison_outputs(out_verdicts, count, out_first_invalid, out_digest);

  if (!pool->alive) return PXMT_ERR_POOL_CLOSED;
  if (pool->next_batch_id == UINT64_MAX) {
    return PXMT_ERR_BATCH_ID_EXHAUSTED;
  }

  /* Pre-validate every job body length against protocol maxima. */
  uint32_t body_lens[PXMT_MAX_BATCH_SIZE];
  for (uint32_t i = 0; i < count; i++) {
    if (pxmt_validate_job_bounds(&jobs[i], &body_lens[i]) != 0) {
      return PXMT_ERR_BAD_JOB_LEN;
    }
  }

  uint64_t batch_id = pool->next_batch_id++;
  uint32_t W = pool->worker_count;

  /* Poison-initialize slot table & staging verdict array. */
  uint8_t slot_state[PXMT_MAX_BATCH_SIZE];
  uint8_t expected_worker[PXMT_MAX_BATCH_SIZE];
  uint8_t verdicts_tmp[PXMT_MAX_BATCH_SIZE];
  memset(slot_state, SLOT_POISON, count);
  memset(verdicts_tmp, 0xFF, count);

  pxmt_worker_tx tx[PXMT_MAX_WORKERS];
  memset(tx, 0, sizeof(tx));

  uint32_t w_counts[PXMT_MAX_WORKERS];
  memset(w_counts, 0, sizeof(w_counts));
  for (uint32_t i = 0; i < count; i++) {
    w_counts[i % W]++;
  }

  int32_t err = PXMT_OK;
  for (uint32_t w = 0; w < W; w++) {
    if (w_counts[w] > 0) {
      tx[w].slots = (uint32_t *)malloc((size_t)w_counts[w] * sizeof(uint32_t));
      if (!tx[w].slots) {
        err = PXMT_ERR_OOM;
        goto fail_revoke;
      }
    }
  }

  /* Deterministic assignment: input index i -> worker i mod W. */
  for (uint32_t i = 0; i < count; i++) {
    uint32_t w = i % W;
    if (slot_state[i] != SLOT_POISON) {
      err = PXMT_ERR_PROTOCOL;
      goto fail_revoke;
    }
    expected_worker[i] = (uint8_t)w;
    slot_state[i] = SLOT_ASSIGNED;
    tx[w].slots[tx[w].total++] = i;
  }

  int64_t now_ms = pxmt_monotonic_ms();
  if (now_ms <= 0) {
    err = PXMT_ERR_IO;
    goto fail_revoke;
  }
  int64_t abs_deadline_ms =
      (timeout_ms > INT64_MAX - now_ms) ? INT64_MAX : (now_ms + timeout_ms);

  uint32_t completed = 0;
  uint32_t stale_this_batch = 0;

  while (completed < count) {
    if (pool->cancel_flag) {
      err = PXMT_ERR_CANCELLED;
      goto fail_revoke;
    }

    now_ms = pxmt_monotonic_ms();
    if (now_ms <= 0) {
      err = PXMT_ERR_IO;
      goto fail_revoke;
    }
    int64_t rem_ms = abs_deadline_ms - now_ms;
    if (rem_ms <= 0) {
      err = PXMT_ERR_TIMEOUT;
      goto fail_revoke;
    }

    struct pollfd pfds[PXMT_MAX_WORKERS + 1];
    for (uint32_t w = 0; w < W; w++) {
      pfds[w].fd = pool->fds[w];
      short ev = POLLIN;
      if (tx[w].tx_off < tx[w].tx_len || tx[w].next_idx < tx[w].total) {
        ev |= POLLOUT;
      }
      pfds[w].events = ev;
      pfds[w].revents = 0;
    }
    nfds_t nfds = (nfds_t)W;
    if (pool->cancel_rfd >= 0) {
      pfds[W].fd = pool->cancel_rfd;
      pfds[W].events = POLLIN;
      pfds[W].revents = 0;
      nfds = (nfds_t)(W + 1U);
    }

    int poll_timeout = (rem_ms > INT_MAX) ? INT_MAX : (int)rem_ms;
    int prc = poll(pfds, nfds, poll_timeout);
    if (prc < 0) {
      if (errno == EINTR) continue;
      err = PXMT_ERR_IO;
      goto fail_revoke;
    }
    if (prc == 0) {
      err = PXMT_ERR_TIMEOUT;
      goto fail_revoke;
    }

    if (pool->cancel_flag ||
        (pool->cancel_rfd >= 0 && (pfds[W].revents & POLLIN))) {
      err = PXMT_ERR_CANCELLED;
      goto fail_revoke;
    }

    /* 1. Service nonblocking writes (POLLOUT). */
    for (uint32_t w = 0; w < W; w++) {
      if (!(pfds[w].revents & POLLOUT)) continue;
      for (;;) {
        if (tx[w].tx_off == tx[w].tx_len) {
          if (tx[w].next_idx >= tx[w].total) break;
          uint32_t slot = tx[w].slots[tx[w].next_idx++];
          size_t frame_len = PXMT_REQ_HDR_LEN + (size_t)body_lens[slot];
          if (frame_len > tx[w].tx_cap) {
            uint8_t *nb = (uint8_t *)realloc(tx[w].tx_buf, frame_len);
            if (!nb) {
              err = PXMT_ERR_OOM;
              goto fail_revoke;
            }
            tx[w].tx_buf = nb;
            tx[w].tx_cap = frame_len;
          }
          tx[w].tx_len = pxmt_serialize_request(tx[w].tx_buf, batch_id, slot,
                                                &jobs[slot], body_lens[slot]);
          tx[w].tx_off = 0;
        }
        ssize_t sent = send(pool->fds[w], tx[w].tx_buf + tx[w].tx_off,
                            tx[w].tx_len - tx[w].tx_off, MSG_NOSIGNAL);
        if (sent > 0) {
          tx[w].tx_off += (size_t)sent;
          continue;
        }
        if (sent < 0 && errno == EINTR) continue;
        if (sent < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) break;
        err = PXMT_ERR_WORKER_DEAD;
        goto fail_revoke;
      }
    }

    /* 2. Service nonblocking reads (POLLIN / POLLHUP / POLLERR). */
    for (uint32_t w = 0; w < W; w++) {
      if (pfds[w].revents & (POLLERR | POLLNVAL)) {
        err = PXMT_ERR_WORKER_DEAD;
        goto fail_revoke;
      }
      if (!(pfds[w].revents & (POLLIN | POLLHUP))) continue;

      for (;;) {
        size_t avail = PXMT_RX_BUF_CAP - pool->rx_len[w];
        if (avail == 0) {
          err = PXMT_ERR_PROTOCOL;
          goto fail_revoke;
        }
        ssize_t got = recv(pool->fds[w], pool->rx_buf[w] + pool->rx_len[w],
                           avail, 0);
        if (got > 0) {
          pool->rx_len[w] += (size_t)got;

          /* Parse all complete 17-byte PXMS reply frames in rx_buf[w]. */
          size_t off = 0;
          while (pool->rx_len[w] - off >= PXMT_REP_FRAME_LEN) {
            const uint8_t *f = pool->rx_buf[w] + off;
            off += PXMT_REP_FRAME_LEN;

            if (memcmp(f, "PXMS", 4) != 0) {
              err = PXMT_ERR_PROTOCOL;
              goto fail_revoke;
            }
            uint64_t rep_batch = rd_be64(f + 4);
            uint32_t rep_slot = rd_be32(f + 12);
            uint8_t verdict = f[16];

            if (verdict == PXMT_VERDICT_FAULT) {
              err = PXMT_ERR_OOM;
              goto fail_revoke;
            }
            if (verdict != PXMT_VERDICT_VALID &&
                verdict != PXMT_VERDICT_INVALID) {
              err = PXMT_ERR_PROTOCOL;
              goto fail_revoke;
            }
            if (rep_batch == 0U) {
              err = PXMT_ERR_PROTOCOL;
              goto fail_revoke;
            }
            if (rep_batch < batch_id) {
              /* Complete old-epoch stale reply: discard safely. */
              stale_this_batch++;
              pool->stale_discarded_total++;
              if (stale_this_batch > PXMT_MAX_STALE_PER_BATCH) {
                err = PXMT_ERR_PROTOCOL;
                goto fail_revoke;
              }
              continue;
            }
            if (rep_batch > batch_id) {
              /* Future reply: protocol violation. */
              err = PXMT_ERR_PROTOCOL;
              goto fail_revoke;
            }
            if (rep_slot >= count) {
              /* Out-of-range slot index. */
              err = PXMT_ERR_PROTOCOL;
              goto fail_revoke;
            }
            if (expected_worker[rep_slot] != (uint8_t)w) {
              /* Reply from wrong worker. */
              err = PXMT_ERR_PROTOCOL;
              goto fail_revoke;
            }
            if (slot_state[rep_slot] != SLOT_ASSIGNED) {
              /* Duplicate reply or invalid state transition. */
              err = PXMT_ERR_PROTOCOL;
              goto fail_revoke;
            }
            verdicts_tmp[rep_slot] = verdict;
            slot_state[rep_slot] = SLOT_COMPLETE;
            completed++;
          }
          if (off > 0) {
            size_t rem = pool->rx_len[w] - off;
            if (rem > 0) memmove(pool->rx_buf[w], pool->rx_buf[w] + off, rem);
            pool->rx_len[w] = rem;
          }
          continue;
        }
        if (got == 0) {
          /* Persistent worker closed socket / died. */
          err = PXMT_ERR_WORKER_DEAD;
          goto fail_revoke;
        }
        if (errno == EINTR) continue;
        if (errno == EAGAIN || errno == EWOULDBLOCK) break;
        err = PXMT_ERR_WORKER_DEAD;
        goto fail_revoke;
      }
    }
  }

  /* Verify every slot transitioned cleanly to SLOT_COMPLETE and no partial
   * garbage bytes remain on any worker channel. */
  for (uint32_t i = 0; i < count; i++) {
    if (slot_state[i] != SLOT_COMPLETE ||
        (verdicts_tmp[i] != PXMT_VERDICT_VALID &&
         verdicts_tmp[i] != PXMT_VERDICT_INVALID)) {
      err = PXMT_ERR_PROTOCOL;
      goto fail_revoke;
    }
  }
  for (uint32_t w = 0; w < W; w++) {
    if (pool->rx_len[w] != 0) {
      err = PXMT_ERR_PROTOCOL;
      goto fail_revoke;
    }
  }

  /* Commit ordered results atomically. */
  memcpy(out_verdicts, verdicts_tmp, count);
  pxmt_compute_batch_digest(count, out_verdicts, out_first_invalid, out_digest);

  for (uint32_t w = 0; w < W; w++) {
    free(tx[w].slots);
    free(tx[w].tx_buf);
  }
  return PXMT_OK;

fail_revoke:
  pxmt_poison_outputs(out_verdicts, count, out_first_invalid, out_digest);
  (void)pxmt_kill_and_reap_all(pool);
  for (uint32_t w = 0; w < W; w++) {
    free(tx[w].slots);
    free(tx[w].tx_buf);
  }
  return err;
}

int32_t pxmt_verify_batch_serial(const pxmt_job_view *jobs, uint32_t count,
                                 uint8_t *out_verdicts,
                                 uint32_t *out_first_invalid,
                                 uint8_t out_digest[32]) {
  if (count < 1U || count > PXMT_MAX_BATCH_SIZE) {
    if (out_first_invalid) *out_first_invalid = PXMT_FIRST_INVALID_NONE;
    if (out_digest) memset(out_digest, 0, 32);
    return PXMT_ERR_BAD_BATCH_SIZE;
  }
  if (!jobs || !out_verdicts || !out_first_invalid || !out_digest) {
    if (out_first_invalid) *out_first_invalid = PXMT_FIRST_INVALID_NONE;
    if (out_digest) memset(out_digest, 0, 32);
    return PXMT_ERR_INVALID_ARG;
  }
  pxmt_poison_outputs(out_verdicts, count, out_first_invalid, out_digest);
  for (uint32_t i = 0; i < count; i++) {
    if (pxmt_validate_job_bounds(&jobs[i], NULL) != 0) {
      return PXMT_ERR_BAD_JOB_LEN;
    }
  }

  pxmt_verify_cache cache;
  pxmt_cache_init(&cache);
  for (uint32_t i = 0; i < count; i++) {
    uint8_t v = pxmt_verify_single_job(
        &cache, jobs[i].params, jobs[i].params_len, jobs[i].roster,
        jobs[i].roster_len, jobs[i].message, jobs[i].message_len,
        jobs[i].certificate, jobs[i].certificate_len);
    if (v == PXMT_VERDICT_FAULT) {
      pxmt_cache_destroy(&cache);
      pxmt_poison_outputs(out_verdicts, count, out_first_invalid, out_digest);
      return PXMT_ERR_OOM;
    }
    out_verdicts[i] = v;
  }
  pxmt_cache_destroy(&cache);
  pxmt_compute_batch_digest(count, out_verdicts, out_first_invalid, out_digest);
  return PXMT_OK;
}

int32_t pxmt_pool_cancel(pxmt_pool *pool) {
  if (!pool) return PXMT_ERR_INVALID_ARG;
  pool->cancel_flag = 1;
  if (pool->cancel_wfd >= 0) {
    uint8_t b = 1;
    ssize_t n;
    do {
      n = write(pool->cancel_wfd, &b, 1);
    } while (n < 0 && errno == EINTR);
    (void)n;
  }
  return PXMT_OK;
}

void pxmt_pool_close(pxmt_pool *pool) {
  if (!pool) return;
  (void)pxmt_kill_and_reap_all(pool);
  if (pool->cancel_rfd >= 0) {
    close(pool->cancel_rfd);
    pool->cancel_rfd = -1;
  }
  if (pool->cancel_wfd >= 0) {
    close(pool->cancel_wfd);
    pool->cancel_wfd = -1;
  }
  free(pool);
}

int32_t pxmt_pool_is_alive(const pxmt_pool *pool) {
  return (pool && pool->alive) ? 1 : 0;
}

uint32_t pxmt_pool_worker_count(const pxmt_pool *pool) {
  return pool ? pool->worker_count : 0U;
}

int32_t pxmt_pool_worker_pid(const pxmt_pool *pool, uint32_t worker_idx) {
  if (!pool || worker_idx >= pool->worker_count) return -1;
  return (int32_t)pool->pids[worker_idx];
}

int32_t pxmt_pool_reaped_count(const pxmt_pool *pool) {
  return pool ? pool->reaped_count : 0;
}

uint64_t pxmt_pool_stale_discarded(const pxmt_pool *pool) {
  return pool ? pool->stale_discarded_total : 0U;
}

#ifdef PXMT_TEST_HOOKS
void pxmt_pool_force_next_batch_id_for_test(pxmt_pool *pool, uint64_t next_id) {
  if (pool) pool->next_batch_id = next_id;
}
#endif

/* =========================================================================
 * MoonBit Native FFI Handle Table & Packed-Batch Bridge
 * Format of packed_jobs:
 *   u32_be(count) || (u32_be(params_len) || params ||
 *                     u32_be(roster_len) || roster ||
 *                     u32_be(msg_len)    || msg    ||
 *                     u32_be(cert_len)   || cert)[count]
 * ========================================================================= */
#define PXMT_MAX_HANDLES 64

static pxmt_pool *g_pool_handles[PXMT_MAX_HANDLES];

static pxmt_pool *pxmt_handle_get(int32_t handle) {
  if (handle < 1 || handle > PXMT_MAX_HANDLES) return NULL;
  return g_pool_handles[handle - 1];
}

static int32_t pxmt_unpack_jobs(const uint8_t *buf, int32_t buf_len,
                                pxmt_job_view *jobs, uint32_t *out_count) {
  if (!buf || buf_len < 4 || !jobs || !out_count) return PXMT_ERR_INVALID_ARG;
  size_t total = (size_t)buf_len;
  uint32_t count = rd_be32(buf);
  if (count < 1U || count > PXMT_MAX_BATCH_SIZE) {
    return PXMT_ERR_BAD_BATCH_SIZE;
  }
  size_t off = 4U;
  for (uint32_t i = 0; i < count; i++) {
    uint32_t flens[4];
    const uint8_t *fptrs[4];
    for (int f = 0; f < 4; f++) {
      if (off + 4U > total) return PXMT_ERR_BAD_JOB_LEN;
      uint32_t flen = rd_be32(buf + off);
      off += 4U;
      if ((size_t)flen > total - off) return PXMT_ERR_BAD_JOB_LEN;
      flens[f] = flen;
      fptrs[f] = buf + off;
      off += (size_t)flen;
    }
    jobs[i].params = fptrs[0];
    jobs[i].params_len = flens[0];
    jobs[i].roster = fptrs[1];
    jobs[i].roster_len = flens[1];
    jobs[i].message = fptrs[2];
    jobs[i].message_len = flens[2];
    jobs[i].certificate = fptrs[3];
    jobs[i].certificate_len = flens[3];
  }
  if (off != total) return PXMT_ERR_BAD_JOB_LEN;
  *out_count = count;
  return PXMT_OK;
}

int32_t pxmt_ffi_pool_open(const uint8_t *bin_path, int32_t bin_len,
                           const uint8_t *expected_sha256,
                           int32_t worker_count) {
  if (!bin_path || !expected_sha256 || bin_len <= 1 ||
      (size_t)bin_len >= PXMT_MAX_PATH || worker_count < 1 ||
      worker_count > (int32_t)PXMT_MAX_WORKERS) {
    return PXMT_ERR_INVALID_ARG;
  }
  char path[PXMT_MAX_PATH];
  for (int32_t i = 0; i < bin_len; i++) {
    if (bin_path[i] == 0) return PXMT_ERR_BAD_BIN_PATH;
    path[i] = (char)bin_path[i];
  }
  path[bin_len] = '\0';

  int slot = -1;
  for (int i = 0; i < PXMT_MAX_HANDLES; i++) {
    if (!g_pool_handles[i]) {
      slot = i;
      break;
    }
  }
  if (slot < 0) return PXMT_ERR_OOM;

  pxmt_pool *pool = NULL;
  int32_t rc =
      pxmt_pool_open(path, expected_sha256, (uint32_t)worker_count, &pool);
  if (rc != PXMT_OK) return rc;
  g_pool_handles[slot] = pool;
  return slot + 1;
}

int32_t pxmt_ffi_pool_verify_packed(int32_t handle, const uint8_t *packed,
                                    int32_t packed_len, int64_t timeout_ms,
                                    uint8_t *out_verdicts,
                                    int32_t out_verdicts_cap,
                                    int32_t *out_first_invalid_arr,
                                    uint8_t *out_digest32) {
  pxmt_pool *pool = pxmt_handle_get(handle);
  if (!pool) return PXMT_ERR_POOL_CLOSED;
  if (!out_verdicts || !out_first_invalid_arr || !out_digest32 ||
      out_verdicts_cap <= 0) {
    return PXMT_ERR_INVALID_ARG;
  }

  pxmt_job_view *jobs =
      (pxmt_job_view *)calloc(PXMT_MAX_BATCH_SIZE, sizeof(pxmt_job_view));
  if (!jobs) return PXMT_ERR_OOM;
  uint32_t count = 0;
  int32_t rc = pxmt_unpack_jobs(packed, packed_len, jobs, &count);
  if (rc != PXMT_OK) {
    free(jobs);
    return rc;
  }
  if ((int32_t)count > out_verdicts_cap) {
    free(jobs);
    return PXMT_ERR_INVALID_ARG;
  }
  uint32_t first_inv = PXMT_FIRST_INVALID_NONE;
  rc = pxmt_pool_verify_batch(pool, jobs, count, timeout_ms, out_verdicts,
                              &first_inv, out_digest32);
  out_first_invalid_arr[0] = (int32_t)first_inv;
  free(jobs);
  return rc;
}

int32_t pxmt_ffi_verify_serial_packed(const uint8_t *packed, int32_t packed_len,
                                      uint8_t *out_verdicts,
                                      int32_t out_verdicts_cap,
                                      int32_t *out_first_invalid_arr,
                                      uint8_t *out_digest32) {
  if (!out_verdicts || !out_first_invalid_arr || !out_digest32 ||
      out_verdicts_cap <= 0) {
    return PXMT_ERR_INVALID_ARG;
  }
  pxmt_job_view *jobs =
      (pxmt_job_view *)calloc(PXMT_MAX_BATCH_SIZE, sizeof(pxmt_job_view));
  if (!jobs) return PXMT_ERR_OOM;
  uint32_t count = 0;
  int32_t rc = pxmt_unpack_jobs(packed, packed_len, jobs, &count);
  if (rc != PXMT_OK) {
    free(jobs);
    return rc;
  }
  if ((int32_t)count > out_verdicts_cap) {
    free(jobs);
    return PXMT_ERR_INVALID_ARG;
  }
  uint32_t first_inv = PXMT_FIRST_INVALID_NONE;
  rc = pxmt_verify_batch_serial(jobs, count, out_verdicts, &first_inv,
                                out_digest32);
  out_first_invalid_arr[0] = (int32_t)first_inv;
  free(jobs);
  return rc;
}

int32_t pxmt_ffi_pool_cancel(int32_t handle) {
  pxmt_pool *pool = pxmt_handle_get(handle);
  if (!pool) return PXMT_ERR_POOL_CLOSED;
  return pxmt_pool_cancel(pool);
}

int32_t pxmt_ffi_pool_close(int32_t handle) {
  if (handle < 1 || handle > PXMT_MAX_HANDLES) return PXMT_ERR_INVALID_ARG;
  pxmt_pool *pool = g_pool_handles[handle - 1];
  if (!pool) return PXMT_OK;
  g_pool_handles[handle - 1] = NULL;
  pxmt_pool_close(pool);
  return PXMT_OK;
}

int32_t pxmt_ffi_pool_is_alive(int32_t handle) {
  return pxmt_pool_is_alive(pxmt_handle_get(handle));
}

int32_t pxmt_ffi_pool_worker_pid(int32_t handle, int32_t worker_idx) {
  if (worker_idx < 0) return -1;
  return pxmt_pool_worker_pid(pxmt_handle_get(handle), (uint32_t)worker_idx);
}

int32_t pxmt_ffi_pool_reaped_count(int32_t handle) {
  return pxmt_pool_reaped_count(pxmt_handle_get(handle));
}

int64_t pxmt_ffi_pool_stale_discarded(int32_t handle) {
  return (int64_t)pxmt_pool_stale_discarded(pxmt_handle_get(handle));
}

int32_t pxmt_ffi_sha256_file(const uint8_t *path_bytes, int32_t path_len,
                             uint8_t *out32) {
  if (!path_bytes || !out32 || path_len <= 1 ||
      (size_t)path_len >= PXMT_MAX_PATH) {
    return PXMT_ERR_BAD_BIN_PATH;
  }
  char path[PXMT_MAX_PATH];
  for (int32_t i = 0; i < path_len; i++) {
    if (path_bytes[i] == 0) return PXMT_ERR_BAD_BIN_PATH;
    path[i] = (char)path_bytes[i];
  }
  path[path_len] = '\0';
  return pxmt_sha256_file_path(path, out32);
}

#ifdef PXMT_TEST_HOOKS
int32_t pxmt_ffi_terminate_pid(int32_t pid, int32_t sig) {
  if (pid <= 0 || sig <= 0) return -EINVAL;
  return kill((pid_t)pid, sig) == 0 ? 0 : -(errno ? errno : EIO);
}
#endif

/* Resolve a relative path (or optional environment override) to a canonical
 * absolute path via realpath(3) so callers and tests need not embed absolute
 * host paths. */
int32_t pxmt_ffi_resolve_path(const uint8_t *env_name, int32_t env_len,
                              const uint8_t *rel_path, int32_t rel_len,
                              uint8_t *out_buf, int32_t out_cap) {
  if (!out_buf || out_cap <= 1) return PXMT_ERR_INVALID_ARG;
  const char *candidate = NULL;
  char env_key[128];
  char rel_str[PXMT_MAX_PATH];

  if (env_name && env_len > 0 && (size_t)env_len < sizeof(env_key)) {
    for (int32_t i = 0; i < env_len; i++) {
      if (env_name[i] == 0) return PXMT_ERR_BAD_BIN_PATH;
      env_key[i] = (char)env_name[i];
    }
    env_key[env_len] = '\0';
    const char *v = getenv(env_key);
    if (v && v[0] != '\0') {
      candidate = v;
    }
  }
  if (!candidate) {
    if (!rel_path || rel_len <= 0 || (size_t)rel_len >= sizeof(rel_str)) {
      return PXMT_ERR_BAD_BIN_PATH;
    }
    for (int32_t i = 0; i < rel_len; i++) {
      if (rel_path[i] == 0) return PXMT_ERR_BAD_BIN_PATH;
      rel_str[i] = (char)rel_path[i];
    }
    rel_str[rel_len] = '\0';
    candidate = rel_str;
  }

  char resolved[PATH_MAX];
  if (!realpath(candidate, resolved)) {
    return PXMT_ERR_IO;
  }
  size_t rlen = strnlen(resolved, sizeof(resolved));
  if (rlen == 0 || rlen >= (size_t)out_cap || rlen >= PXMT_MAX_PATH) {
    return PXMT_ERR_BAD_BIN_PATH;
  }
  memcpy(out_buf, resolved, rlen);
  return (int32_t)rlen;
}

int32_t pxmt_ffi_pid_is_alive(int32_t pid) { return pxmt_pid_is_alive(pid); }
int32_t pxmt_ffi_count_open_fds(void) { return pxmt_count_open_fds(); }
int64_t pxmt_ffi_monotonic_us(void) { return pxmt_monotonic_us(); }
