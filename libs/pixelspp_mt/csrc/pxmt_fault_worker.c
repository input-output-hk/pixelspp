/*
 * Test-only fault-injecting worker for Cell 4 coordinator negative tests.
 * NEVER linked into pixelspp-mcw or libs/pixelspp_mt library stubs.
 * Selects fault behavior from argv[0] basename so hardlinks share one SHA-256
 * while exercising the unmodified production posix_spawn + SHA-256 pin path.
 */
#define _GNU_SOURCE

#include <errno.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <time.h>
#include <unistd.h>

#ifdef __linux__
#include <sys/prctl.h>
#endif

static uint32_t rd_be32(const uint8_t *p) {
  return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
         ((uint32_t)p[2] << 8) | (uint32_t)p[3];
}
static uint64_t rd_be64(const uint8_t *p) {
  return ((uint64_t)rd_be32(p) << 32) | (uint64_t)rd_be32(p + 4);
}
static void wr_be32(uint8_t *p, uint32_t v) {
  p[0] = (uint8_t)(v >> 24);
  p[1] = (uint8_t)(v >> 16);
  p[2] = (uint8_t)(v >> 8);
  p[3] = (uint8_t)v;
}
static void wr_be64(uint8_t *p, uint64_t v) {
  wr_be32(p, (uint32_t)(v >> 32));
  wr_be32(p + 4, (uint32_t)v);
}

static int read_exact(int fd, uint8_t *buf, size_t len) {
  size_t off = 0;
  while (off < len) {
    ssize_t n = recv(fd, buf + off, len - off, 0);
    if (n > 0) {
      off += (size_t)n;
      continue;
    }
    if (n == 0) return (off == 0) ? 0 : -1;
    if (errno == EINTR) continue;
    if (errno == EAGAIN || errno == EWOULDBLOCK) {
      struct pollfd pfd = {fd, POLLIN, 0};
      if (poll(&pfd, 1, -1) < 0 && errno != EINTR) return -1;
      continue;
    }
    return -1;
  }
  return 1;
}

static int write_exact(int fd, const uint8_t *buf, size_t len) {
  size_t off = 0;
  while (off < len) {
    ssize_t n = send(fd, buf + off, len - off, MSG_NOSIGNAL);
    if (n > 0) {
      off += (size_t)n;
      continue;
    }
    if (n < 0 && errno == EINTR) continue;
    if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
      struct pollfd pfd = {fd, POLLOUT, 0};
      if (poll(&pfd, 1, -1) < 0 && errno != EINTR) return -1;
      continue;
    }
    return -1;
  }
  return 0;
}

static void mk_reply(uint8_t out[17], const char magic[4], uint64_t batch_id,
                     uint32_t slot, uint8_t verdict) {
  memcpy(out, magic, 4);
  wr_be64(out + 4, batch_id);
  wr_be32(out + 12, slot);
  out[16] = verdict;
}

int main(int argc, char **argv) {
  int fd = 3;
  int wid = 0;
  int ppid = 0;
  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--pxmt-fd") == 0 && i + 1 < argc) {
      fd = atoi(argv[++i]);
    } else if (strcmp(argv[i], "--worker-id") == 0 && i + 1 < argc) {
      wid = atoi(argv[++i]);
    } else if (strcmp(argv[i], "--ppid") == 0 && i + 1 < argc) {
      ppid = atoi(argv[++i]);
    }
  }
#ifdef __linux__
  (void)prctl(PR_SET_PDEATHSIG, SIGTERM, 0, 0, 0);
#endif
  if (ppid > 0 && (int)getppid() != ppid) _exit(1);

  const char *base = strrchr(argv[0], '/');
  base = base ? (base + 1) : argv[0];

  uint8_t *body = (uint8_t *)malloc(2U * 1024U * 1024U);
  if (!body) _exit(2);

  uint8_t hdr[20];
  for (;;) {
    int r = read_exact(fd, hdr, sizeof(hdr));
    if (r == 0) break;
    if (r < 0) _exit(3);
    uint32_t blen = rd_be32(hdr + 4);
    uint64_t batch_id = rd_be64(hdr + 8);
    uint32_t slot = rd_be32(hdr + 16);
    if (blen > 2U * 1024U * 1024U) _exit(4);
    if (read_exact(fd, body, blen) <= 0) _exit(5);

    uint8_t rep[34];
    if (strcmp(base, "pxmt-fault-stale") == 0) {
      if (batch_id >= 2U && wid == 0) {
        /* Emit a complete old-epoch stale reply before the live reply. */
        mk_reply(rep, "PXMS", batch_id - 1U, slot, 1);
        mk_reply(rep + 17, "PXMS", batch_id, slot, 0);
        if (write_exact(fd, rep, 34) != 0) _exit(6);
      } else {
        mk_reply(rep, "PXMS", batch_id, slot, 0);
        if (write_exact(fd, rep, 17) != 0) _exit(6);
      }
    } else if (strcmp(base, "pxmt-fault-future") == 0) {
      mk_reply(rep, "PXMS", batch_id + 1U, slot, 0);
      if (write_exact(fd, rep, 17) != 0) _exit(6);
    } else if (strcmp(base, "pxmt-fault-dup") == 0) {
      mk_reply(rep, "PXMS", batch_id, slot, 0);
      mk_reply(rep + 17, "PXMS", batch_id, slot, 0);
      if (write_exact(fd, rep, 34) != 0) _exit(6);
    } else if (strcmp(base, "pxmt-fault-misassign") == 0) {
      /* Reply claiming a slot owned by another worker (slot + 1). */
      mk_reply(rep, "PXMS", batch_id, slot + 1U, 0);
      if (write_exact(fd, rep, 17) != 0) _exit(6);
    } else if (strcmp(base, "pxmt-fault-oob") == 0) {
      mk_reply(rep, "PXMS", batch_id, 999999U, 0);
      if (write_exact(fd, rep, 17) != 0) _exit(6);
    } else if (strcmp(base, "pxmt-fault-badverdict") == 0) {
      mk_reply(rep, "PXMS", batch_id, slot, 2U);
      if (write_exact(fd, rep, 17) != 0) _exit(6);
    } else if (strcmp(base, "pxmt-fault-badmagic") == 0) {
      mk_reply(rep, "XXXX", batch_id, slot, 0);
      if (write_exact(fd, rep, 17) != 0) _exit(6);
    } else if (strcmp(base, "pxmt-fault-trunc") == 0) {
      mk_reply(rep, "PXMS", batch_id, slot, 0);
      (void)write_exact(fd, rep, 9);
      _exit(0);
    } else if (strcmp(base, "pxmt-fault-slow") == 0) {
      struct timespec ts = {5, 0};
      (void)nanosleep(&ts, NULL);
      mk_reply(rep, "PXMS", batch_id, slot, 0);
      (void)write_exact(fd, rep, 17);
    } else if (strcmp(base, "pxmt-fault-die") == 0) {
      _exit(99);
    } else {
      mk_reply(rep, "PXMS", batch_id, slot, 0);
      if (write_exact(fd, rep, 17) != 0) _exit(6);
    }
  }
  free(body);
  return 0;
}
