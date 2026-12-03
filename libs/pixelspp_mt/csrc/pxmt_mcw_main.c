#define _GNU_SOURCE

#include "pxmt_verify.h"

#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <unistd.h>

#ifdef __linux__
#include <sys/prctl.h>
#endif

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

/* Read exact length over nonblocking AF_UNIX stream socket.
 * Returns: 1 on success, 0 on clean EOF at offset 0, -1 on error/partial EOF. */
static int worker_read_exact(int fd, uint8_t *buf, size_t len) {
  size_t off = 0;
  while (off < len) {
    ssize_t n = recv(fd, buf + off, len - off, 0);
    if (n > 0) {
      off += (size_t)n;
      continue;
    }
    if (n == 0) {
      return (off == 0) ? 0 : -1;
    }
    if (errno == EINTR) continue;
    if (errno == EAGAIN || errno == EWOULDBLOCK) {
      struct pollfd pfd;
      pfd.fd = fd;
      pfd.events = POLLIN;
      pfd.revents = 0;
      int rc = poll(&pfd, 1, -1);
      if (rc < 0) {
        if (errno == EINTR) continue;
        return -1;
      }
      if (pfd.revents & (POLLERR | POLLNVAL)) return -1;
      continue;
    }
    return -1;
  }
  return 1;
}

/* Write exact length over nonblocking AF_UNIX stream socket with MSG_NOSIGNAL. */
static int worker_write_exact(int fd, const uint8_t *buf, size_t len) {
  size_t off = 0;
  while (off < len) {
    ssize_t n = send(fd, buf + off, len - off, MSG_NOSIGNAL);
    if (n > 0) {
      off += (size_t)n;
      continue;
    }
    if (n < 0 && errno == EINTR) continue;
    if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
      struct pollfd pfd;
      pfd.fd = fd;
      pfd.events = POLLOUT;
      pfd.revents = 0;
      int rc = poll(&pfd, 1, -1);
      if (rc < 0) {
        if (errno == EINTR) continue;
        return -1;
      }
      if (pfd.revents & (POLLERR | POLLHUP | POLLNVAL)) return -1;
      continue;
    }
    return -1;
  }
  return 0;
}

static int parse_nonneg_int(const char *s, int32_t *out) {
  if (!s || s[0] == '\0') return -1;
  char *end = NULL;
  errno = 0;
  long v = strtol(s, &end, 10);
  if (errno != 0 || !end || *end != '\0' || v < 0 || v > INT32_MAX) return -1;
  *out = (int32_t)v;
  return 0;
}

int main(int argc, char **argv) {
  int32_t sock_fd = -1;
  int32_t worker_id = -1;
  int32_t expected_ppid = -1;

  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--pxmt-fd") == 0 && i + 1 < argc) {
      if (parse_nonneg_int(argv[++i], &sock_fd) != 0) _exit(10);
    } else if (strcmp(argv[i], "--worker-id") == 0 && i + 1 < argc) {
      if (parse_nonneg_int(argv[++i], &worker_id) != 0) _exit(10);
    } else if (strcmp(argv[i], "--ppid") == 0 && i + 1 < argc) {
      if (parse_nonneg_int(argv[++i], &expected_ppid) != 0) _exit(10);
    } else {
      _exit(10);
    }
  }

  if (sock_fd != 3 || worker_id < 0 || worker_id >= (int32_t)PXMT_MAX_WORKERS ||
      expected_ppid <= 0) {
    _exit(11);
  }

  /* Process isolation hardening: fail closed if disabling core dumps,
   * ignoring SIGPIPE, clearing dumpable, setting NO_NEW_PRIVS, or installing
   * Linux parent-death signal fails; recheck ppid to cover races. */
  struct rlimit rl = {0, 0};
  if (setrlimit(RLIMIT_CORE, &rl) != 0) _exit(12);

  struct sigaction sa;
  memset(&sa, 0, sizeof(sa));
  sa.sa_handler = SIG_IGN;
  sigemptyset(&sa.sa_mask);
  if (sigaction(SIGPIPE, &sa, NULL) != 0) _exit(12);

#ifdef __linux__
  if (prctl(PR_SET_DUMPABLE, 0, 0, 0, 0) != 0) _exit(12);
  if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) _exit(12);
  if (prctl(PR_SET_PDEATHSIG, SIGTERM, 0, 0, 0) != 0) _exit(12);
#endif
  if ((int32_t)getppid() != expected_ppid) _exit(13);

  /* Authenticate expected parent over Unix domain socket before enabling work. */
#ifdef __linux__
  struct ucred cred;
  socklen_t cred_len = sizeof(cred);
  if (getsockopt(sock_fd, SOL_SOCKET, SO_PEERCRED, &cred, &cred_len) != 0 ||
      cred_len != sizeof(cred) || (int32_t)cred.pid != expected_ppid ||
      cred.uid != getuid()) {
    _exit(14);
  }
#endif

  /* Allocate single bounded 2 MiB reusable body buffer. */
  uint8_t *body_buf = (uint8_t *)malloc(PXMT_MAX_BODY_LEN);
  if (!body_buf) _exit(15);

  pxmt_verify_cache cache;
  pxmt_cache_init(&cache);

  uint8_t req_hdr[PXMT_REQ_HDR_LEN];
  uint8_t rep_frame[PXMT_REP_FRAME_LEN];

  for (;;) {
    int r = worker_read_exact(sock_fd, req_hdr, sizeof(req_hdr));
    if (r == 0) {
      /* Clean EOF from parent closing pool. */
      break;
    }
    if (r < 0) {
      pxmt_cache_destroy(&cache);
      free(body_buf);
      _exit(20);
    }

    if (memcmp(req_hdr, "PXMR", 4) != 0) {
      pxmt_cache_destroy(&cache);
      free(body_buf);
      _exit(21);
    }
    uint32_t body_len = rd_be32(req_hdr + 4);
    uint64_t batch_id = rd_be64(req_hdr + 8);
    uint32_t slot_index = rd_be32(req_hdr + 16);

    if (body_len < 16U || body_len > PXMT_MAX_BODY_LEN || batch_id == 0U ||
        slot_index >= PXMT_MAX_BATCH_SIZE) {
      pxmt_cache_destroy(&cache);
      free(body_buf);
      _exit(22);
    }

    r = worker_read_exact(sock_fd, body_buf, (size_t)body_len);
    if (r <= 0) {
      pxmt_cache_destroy(&cache);
      free(body_buf);
      _exit(23);
    }

    uint8_t verdict = PXMT_VERDICT_FAULT;
    int vrc = pxmt_verify_ipc_body(&cache, body_buf, (size_t)body_len, &verdict);
    if (vrc != 0 || verdict == PXMT_VERDICT_FAULT) {
      pxmt_cache_destroy(&cache);
      free(body_buf);
      _exit(vrc == -2 || verdict == PXMT_VERDICT_FAULT ? 26 : 24);
    }

    memcpy(rep_frame, "PXMS", 4);
    wr_be64(rep_frame + 4, batch_id);
    wr_be32(rep_frame + 12, slot_index);
    rep_frame[16] = verdict;

    if (worker_write_exact(sock_fd, rep_frame, sizeof(rep_frame)) != 0) {
      pxmt_cache_destroy(&cache);
      free(body_buf);
      _exit(25);
    }
  }

  pxmt_cache_destroy(&cache);
  free(body_buf);
  (void)close(sock_fd);
  return 0;
}
