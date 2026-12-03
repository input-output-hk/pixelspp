/*
 * Minimal POSIX C11 durability, lock/fencing, and volatile zeroization barrier
 * helper for hoskinson/pixelspp_custody (native target only).
 *
 * Implements:
 * - Directory-fd-relative openat(..., O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK),
 *   fstatat(..., AT_SYMLINK_NOFOLLOW), mkdirat, renameat, and unlinkat across
 *   all path operations (eliminating lstat path-prefix TOCTOU races).
 * - Atomic temp file (O_CREAT|O_EXCL|O_NOFOLLOW|O_NONBLOCK + fstat S_ISREG)
 *   -> full write (treating write()==0 as error) -> fsync(fd) -> close
 *   -> renameat -> fsync(parent_dir_fd) with definite pre-barrier (-1) vs
 *   ambiguous post-barrier (-2) return distinction.
 * - wal.v3 O_NOFOLLOW creation (with parent dir fsync on initial create),
 *   pwrite + fsync, and checkpoint/recovery truncation (ftruncate + fsync).
 * - Exclusive non-blocking flock with owner_pid fork detection and dev/ino
 *   verification via pinned directory descriptor.
 * - explicit_bzero + volatile readback wipe verification.
 * - getrandom(2) CSPRNG read loop handling EINTR and short reads.
 * - Fault-injection hooks and scoped test helpers strictly gated behind
 *   #ifdef PXP_TEST_HOOKS (absent from production C11 object compilation).
 */
#define _POSIX_C_SOURCE 200809L
#define _DEFAULT_SOURCE

#include <moonbit.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/random.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>

#define PXP_CUSTODY_MAX_PATH 1024
#define PXP_CUSTODY_MAX_BASE 256
#define PXP_CUSTODY_MAX_FILE (32 * 1024 * 1024)
#define PXP_CUSTODY_MAX_LOCKS 256

typedef struct {
  int in_use;
  int32_t fd;
  int32_t dir_fd;
  pid_t owner_pid;
  dev_t lock_dev;
  ino_t lock_ino;
  dev_t dir_dev;
  ino_t dir_ino;
  char base[PXP_CUSTODY_MAX_BASE];
} pxp_lock_entry_t;

static atomic_flag g_pxp_locks_spin = ATOMIC_FLAG_INIT;
static pxp_lock_entry_t g_pxp_locks[PXP_CUSTODY_MAX_LOCKS];
static _Atomic uint64_t g_pxp_tmp_seq = 0;

static void locks_spin_lock(void) {
  while (atomic_flag_test_and_set_explicit(&g_pxp_locks_spin, memory_order_acquire)) {
  }
}

static void locks_spin_unlock(void) {
  atomic_flag_clear_explicit(&g_pxp_locks_spin, memory_order_release);
}

#ifdef PXP_TEST_HOOKS
#define PXP_TEST_PREFIX "/tmp/pxp-custody-test-"

/* Strictly /tmp/pxp-custody-test- scoped fault counters for native crash tests. */
static int32_t g_fail_snapshot_write = 0;
static int32_t g_fail_snapshot_fsync = 0;
static int32_t g_fail_snapshot_rename = 0;
static int32_t g_fail_snapshot_dir_fsync = 0;
static int32_t g_fail_wal_open_dir_fsync = 0;
static int32_t g_fail_wal_write = 0;
static int32_t g_fail_wal_short_write = 0;
static int32_t g_fail_wal_fsync = 0;
static int32_t g_fail_wal_rollback = 0;
static int32_t g_fail_anchor_write = 0;
static int32_t g_fail_anchor_fsync = 0;
static int32_t g_fail_anchor_rename = 0;
static int32_t g_fail_anchor_dir_fsync = 0;
static int32_t g_fail_wipe_verify = 0;

static int is_scoped_test_path(const char *path) {
  size_t pfx_len = strlen(PXP_TEST_PREFIX);
  return strncmp(path, PXP_TEST_PREFIX, pfx_len) == 0;
}

static int has_suffix(const char *s, const char *sfx) {
  size_t slen = strlen(s);
  size_t xlen = strlen(sfx);
  if (slen < xlen) {
    return 0;
  }
  return memcmp(s + (slen - xlen), sfx, xlen) == 0;
}
#endif

static int copy_cpath(const uint8_t *buf, int32_t len, char out[PXP_CUSTODY_MAX_PATH]) {
  if (!buf || len <= 0 || len >= PXP_CUSTODY_MAX_PATH) {
    return -1;
  }
  for (int32_t i = 0; i < len; i++) {
    if (buf[i] == 0) {
      return -1;
    }
  }
  memcpy(out, buf, (size_t)len);
  out[len] = '\0';
  /* Reject '..' path traversal components. */
  const char *p = out;
  while (*p != '\0') {
    while (*p == '/') {
      p++;
    }
    const char *start = p;
    while (*p != '\0' && *p != '/') {
      p++;
    }
    size_t clen = (size_t)(p - start);
    if (clen == 2 && start[0] == '.' && start[1] == '.') {
      return -1;
    }
  }
  return 0;
}

/*
 * Walks every intermediate directory component of `path` using dirfd-relative
 * openat(..., O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC), pinning the
 * verified parent directory fd in `*out_dfd` and copying the final filename
 * component into `out_base`.
 *
 * Returns:
 *   0  success (*out_dfd >= 0, caller owns and must close)
 *  -3  an intermediate component does not exist (ENOENT)
 *  -1  invalid path, symlink encountered (ELOOP/ENOTDIR), or error
 */
static int open_parent_dir_nofollow(
    const char *path,
    int *out_dfd,
    char out_base[PXP_CUSTODY_MAX_BASE]) {
  size_t len = strlen(path);
  if (len == 0 || len >= PXP_CUSTODY_MAX_PATH || path[len - 1] == '/') {
    return -1;
  }
  const char *slash = strrchr(path, '/');
  const char *base_src = slash ? (slash + 1) : path;
  size_t blen = strlen(base_src);
  if (blen == 0 || blen >= PXP_CUSTODY_MAX_BASE) {
    return -1;
  }
  if ((blen == 1 && base_src[0] == '.') ||
      (blen == 2 && base_src[0] == '.' && base_src[1] == '.')) {
    return -1;
  }

  int dfd;
  const char *p;
  if (path[0] == '/') {
    dfd = open("/", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    p = path + 1;
  } else {
    dfd = open(".", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    p = path;
  }
  if (dfd < 0) {
    return -1;
  }

  const char *end = slash ? slash : path;
  while (p < end) {
    while (p < end && *p == '/') {
      p++;
    }
    if (p >= end) {
      break;
    }
    const char *start = p;
    while (p < end && *p != '/') {
      p++;
    }
    size_t clen = (size_t)(p - start);
    if (clen == 0 || clen >= PXP_CUSTODY_MAX_BASE) {
      close(dfd);
      return -1;
    }
    if (clen == 1 && start[0] == '.') {
      continue;
    }
    if (clen == 2 && start[0] == '.' && start[1] == '.') {
      close(dfd);
      return -1;
    }
    char comp[PXP_CUSTODY_MAX_BASE];
    memcpy(comp, start, clen);
    comp[clen] = '\0';
    int next_dfd = openat(dfd, comp, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    int err = errno;
    close(dfd);
    if (next_dfd < 0) {
      return (err == ENOENT) ? -3 : -1;
    }
    dfd = next_dfd;
  }

  memcpy(out_base, base_src, blen + 1);
  *out_dfd = dfd;
  return 0;
}

/*
 * Opens a directory path by walking every component via openat(..., O_DIRECTORY | O_NOFOLLOW).
 * Returns >=0 fd, -3 on ENOENT, -1 on symlink/error.
 */
static int open_dir_nofollow(const char *dir_path) {
  size_t len = strlen(dir_path);
  if (len == 0 || len >= PXP_CUSTODY_MAX_PATH) {
    return -1;
  }
  int dfd;
  const char *p;
  if (dir_path[0] == '/') {
    dfd = open("/", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    p = dir_path + 1;
  } else {
    dfd = open(".", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    p = dir_path;
  }
  if (dfd < 0) {
    return -1;
  }
  while (*p != '\0') {
    while (*p == '/') {
      p++;
    }
    if (*p == '\0') {
      break;
    }
    const char *start = p;
    while (*p != '\0' && *p != '/') {
      p++;
    }
    size_t clen = (size_t)(p - start);
    if (clen == 0 || clen >= PXP_CUSTODY_MAX_BASE) {
      close(dfd);
      return -1;
    }
    if (clen == 1 && start[0] == '.') {
      continue;
    }
    if (clen == 2 && start[0] == '.' && start[1] == '.') {
      close(dfd);
      return -1;
    }
    char comp[PXP_CUSTODY_MAX_BASE];
    memcpy(comp, start, clen);
    comp[clen] = '\0';
    int next_dfd = openat(dfd, comp, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    int err = errno;
    close(dfd);
    if (next_dfd < 0) {
      return (err == ENOENT) ? -3 : -1;
    }
    dfd = next_dfd;
  }
  return dfd;
}

#ifdef PXP_TEST_HOOKS
MOONBIT_FFI_EXPORT
void pxp_posix_test_reset_faults(void) {
  g_fail_snapshot_write = 0;
  g_fail_snapshot_fsync = 0;
  g_fail_snapshot_rename = 0;
  g_fail_snapshot_dir_fsync = 0;
  g_fail_wal_open_dir_fsync = 0;
  g_fail_wal_write = 0;
  g_fail_wal_short_write = 0;
  g_fail_wal_fsync = 0;
  g_fail_wal_rollback = 0;
  g_fail_anchor_write = 0;
  g_fail_anchor_fsync = 0;
  g_fail_anchor_rename = 0;
  g_fail_anchor_dir_fsync = 0;
  g_fail_wipe_verify = 0;
}

/* fault_kind:
 *  1=snapshot_write, 2=snapshot_fsync, 3=snapshot_rename, 4=snapshot_dir_fsync,
 *  5=wal_open_dir_fsync, 6=wal_write, 7=wal_short_write, 8=wal_fsync, 9=wal_rollback,
 * 10=anchor_write, 11=anchor_fsync, 12=anchor_rename, 13=anchor_dir_fsync,
 * 14=wipe_verify
 */
MOONBIT_FFI_EXPORT
void pxp_posix_test_set_fault(int32_t fault_kind, int32_t count) {
  if (count < 0) {
    count = 0;
  }
  switch (fault_kind) {
    case 1: g_fail_snapshot_write = count; break;
    case 2: g_fail_snapshot_fsync = count; break;
    case 3: g_fail_snapshot_rename = count; break;
    case 4: g_fail_snapshot_dir_fsync = count; break;
    case 5: g_fail_wal_open_dir_fsync = count; break;
    case 6: g_fail_wal_write = count; break;
    case 7: g_fail_wal_short_write = count; break;
    case 8: g_fail_wal_fsync = count; break;
    case 9: g_fail_wal_rollback = count; break;
    case 10: g_fail_anchor_write = count; break;
    case 11: g_fail_anchor_fsync = count; break;
    case 12: g_fail_anchor_rename = count; break;
    case 13: g_fail_anchor_dir_fsync = count; break;
    case 14: g_fail_wipe_verify = count; break;
    default: break;
  }
}

MOONBIT_FFI_EXPORT
int32_t pxp_posix_getpid(void) {
  return (int32_t)getpid();
}
#endif

MOONBIT_FFI_EXPORT
int32_t pxp_posix_getrandom(uint8_t *out_buf, int32_t len) {
  if (!out_buf || len < 0 || len > 1048576) {
    return -1;
  }
  int32_t off = 0;
  while (off < len) {
    ssize_t r = getrandom(out_buf + off, (size_t)(len - off), 0);
    if (r < 0) {
      if (errno == EINTR) {
        continue;
      }
      return -1;
    }
    if (r == 0) {
      return -1;
    }
    off += (int32_t)r;
  }
  return 0;
}

MOONBIT_FFI_EXPORT
int32_t pxp_posix_wipe_bytes(uint8_t *buf, int32_t len) {
  if (!buf && len != 0) {
    return -1;
  }
  if (len < 0 || len > PXP_CUSTODY_MAX_FILE) {
    return -1;
  }
  if (len == 0) {
    return 0;
  }
  explicit_bzero(buf, (size_t)len);
  __asm__ __volatile__("" : : "r"(buf) : "memory");
#ifdef PXP_TEST_HOOKS
  if (g_fail_wipe_verify > 0) {
    g_fail_wipe_verify--;
    return -2;
  }
#endif
  const volatile uint8_t *vp = (const volatile uint8_t *)buf;
  uint8_t acc = 0;
  for (int32_t i = 0; i < len; i++) {
    acc |= vp[i];
  }
  return acc == 0 ? 0 : -1;
}

MOONBIT_FFI_EXPORT
int32_t pxp_posix_mkdir_p(const uint8_t *path_buf, int32_t path_len, int32_t mode) {
  char path[PXP_CUSTODY_MAX_PATH];
  if (copy_cpath(path_buf, path_len, path) != 0) {
    return -1;
  }
  int dfd;
  const char *p;
  if (path[0] == '/') {
    dfd = open("/", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    p = path + 1;
  } else {
    dfd = open(".", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    p = path;
  }
  if (dfd < 0) {
    return -1;
  }
  while (*p != '\0') {
    while (*p == '/') {
      p++;
    }
    if (*p == '\0') {
      break;
    }
    const char *start = p;
    while (*p != '\0' && *p != '/') {
      p++;
    }
    size_t clen = (size_t)(p - start);
    if (clen == 0 || clen >= PXP_CUSTODY_MAX_BASE) {
      close(dfd);
      return -1;
    }
    if (clen == 1 && start[0] == '.') {
      continue;
    }
    if (clen == 2 && start[0] == '.' && start[1] == '.') {
      close(dfd);
      return -1;
    }
    char comp[PXP_CUSTODY_MAX_BASE];
    memcpy(comp, start, clen);
    comp[clen] = '\0';

    int next_dfd = openat(dfd, comp, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    if (next_dfd < 0 && errno == ENOENT) {
      if (mkdirat(dfd, comp, (mode_t)mode) != 0 && errno != EEXIST) {
        close(dfd);
        return -1;
      }
      if (fsync(dfd) != 0) {
        close(dfd);
        return -1;
      }
      next_dfd = openat(dfd, comp, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    }
    close(dfd);
    if (next_dfd < 0) {
      return -1;
    }
    dfd = next_dfd;
  }
  int fs_rc = fsync(dfd);
  int cl_rc = close(dfd);
  return (fs_rc == 0 && cl_rc == 0) ? 0 : -1;
}

/*
 * Atomic file write barrier using pinned parent directory fd:
 *   openat(dfd, tmp, O_CREAT|O_EXCL|O_NOFOLLOW|O_CLOEXEC|O_NONBLOCK)
 *   -> fstat S_ISREG check -> write loop (w==0 -> error) -> fsync(fd) -> close
 *   -> renameat(dfd, tmp, dfd, base) -> fsync(dfd)
 *
 * Returns:
 *   0  durably persisted
 *  -1  definite pre-rename failure (target file untouched, temp unlinked)
 *  -2  ambiguous post-rename failure (rename ALREADY happened on disk!)
 */
MOONBIT_FFI_EXPORT
int32_t pxp_posix_atomic_write(
    const uint8_t *path_buf,
    int32_t path_len,
    const uint8_t *data,
    int32_t data_len) {
  if (!data && data_len != 0) {
    return -1;
  }
  if (data_len < 0 || data_len > PXP_CUSTODY_MAX_FILE) {
    return -1;
  }
  char target[PXP_CUSTODY_MAX_PATH];
  if (copy_cpath(path_buf, path_len, target) != 0) {
    return -1;
  }
  int dfd = -1;
  char base[PXP_CUSTODY_MAX_BASE];
  if (open_parent_dir_nofollow(target, &dfd, base) != 0) {
    return -1;
  }

#ifdef PXP_TEST_HOOKS
  int is_test = is_scoped_test_path(target);
  int is_anchor = has_suffix(target, "/.anchor") || strcmp(target, ".anchor") == 0;
  int is_snap = has_suffix(target, ".pxps");

  if (is_test && is_snap && g_fail_snapshot_write > 0) {
    g_fail_snapshot_write--;
    close(dfd);
    return -1;
  }
  if (is_test && is_anchor && g_fail_anchor_write > 0) {
    g_fail_anchor_write--;
    close(dfd);
    return -1;
  }
#endif

  struct stat st;
  if (fstatat(dfd, base, &st, AT_SYMLINK_NOFOLLOW) == 0 &&
      (S_ISLNK(st.st_mode) || !S_ISREG(st.st_mode))) {
    close(dfd);
    return -1;
  }

  char tmp_name[PXP_CUSTODY_MAX_BASE];
  uint64_t seq = atomic_fetch_add_explicit(&g_pxp_tmp_seq, 1ULL, memory_order_relaxed) + 1ULL;
  int n = snprintf(
      tmp_name,
      sizeof(tmp_name),
      "%s.tmp.%ld.%llu",
      base,
      (long)getpid(),
      (unsigned long long)seq);
  if (n <= 0 || (size_t)n >= sizeof(tmp_name)) {
    close(dfd);
    return -1;
  }

  int fd = openat(
      dfd,
      tmp_name,
      O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK,
      0600);
  if (fd < 0) {
    close(dfd);
    return -1;
  }
  struct stat tmp_st;
  if (fstat(fd, &tmp_st) != 0 || !S_ISREG(tmp_st.st_mode)) {
    close(fd);
    unlinkat(dfd, tmp_name, 0);
    close(dfd);
    return -1;
  }

  int32_t off = 0;
  while (off < data_len) {
    ssize_t w = write(fd, data + off, (size_t)(data_len - off));
    if (w < 0) {
      if (errno == EINTR) {
        continue;
      }
      close(fd);
      unlinkat(dfd, tmp_name, 0);
      close(dfd);
      return -1;
    }
    if (w == 0) {
      close(fd);
      unlinkat(dfd, tmp_name, 0);
      close(dfd);
      return -1;
    }
    off += (int32_t)w;
  }

#ifdef PXP_TEST_HOOKS
  if (is_test && is_snap && g_fail_snapshot_fsync > 0) {
    g_fail_snapshot_fsync--;
    close(fd);
    unlinkat(dfd, tmp_name, 0);
    close(dfd);
    return -1;
  }
  if (is_test && is_anchor && g_fail_anchor_fsync > 0) {
    g_fail_anchor_fsync--;
    close(fd);
    unlinkat(dfd, tmp_name, 0);
    close(dfd);
    return -1;
  }
#endif

  if (fsync(fd) != 0) {
    close(fd);
    unlinkat(dfd, tmp_name, 0);
    close(dfd);
    return -1;
  }
  if (close(fd) != 0) {
    unlinkat(dfd, tmp_name, 0);
    close(dfd);
    return -1;
  }

#ifdef PXP_TEST_HOOKS
  if (is_test && is_snap && g_fail_snapshot_rename > 0) {
    g_fail_snapshot_rename--;
    close(dfd);
    return -1;
  }
  if (is_test && is_anchor && g_fail_anchor_rename > 0) {
    g_fail_anchor_rename--;
    close(dfd);
    return -1;
  }
#endif

  if (renameat(dfd, tmp_name, dfd, base) != 0) {
    unlinkat(dfd, tmp_name, 0);
    close(dfd);
    return -1;
  }

#ifdef PXP_TEST_HOOKS
  if (is_test && is_snap && g_fail_snapshot_dir_fsync > 0) {
    g_fail_snapshot_dir_fsync--;
    close(dfd);
    return -2;
  }
  if (is_test && is_anchor && g_fail_anchor_dir_fsync > 0) {
    g_fail_anchor_dir_fsync--;
    close(dfd);
    return -2;
  }
#endif

  int fs_rc = fsync(dfd);
  int cl_rc = close(dfd);
  if (fs_rc != 0 || cl_rc != 0) {
    return -2;
  }
  return 0;
}

/* Returns >=0 file size, -3 on ENOENT, -2 if > MAX_FILE, -1 on symlink/error. */
MOONBIT_FFI_EXPORT
int32_t pxp_posix_file_size(const uint8_t *path_buf, int32_t path_len) {
  char path[PXP_CUSTODY_MAX_PATH];
  if (copy_cpath(path_buf, path_len, path) != 0) {
    return -1;
  }
  int dfd = -1;
  char base[PXP_CUSTODY_MAX_BASE];
  int prc = open_parent_dir_nofollow(path, &dfd, base);
  if (prc != 0) {
    return prc;
  }
  struct stat st;
  if (fstatat(dfd, base, &st, AT_SYMLINK_NOFOLLOW) != 0) {
    int err = errno;
    close(dfd);
    if (err == ENOENT) {
      return -3;
    }
    return -1;
  }
  close(dfd);
  if (!S_ISREG(st.st_mode)) {
    return -1;
  }
  if (st.st_size < 0 || st.st_size > (off_t)PXP_CUSTODY_MAX_FILE) {
    return -2;
  }
  return (int32_t)st.st_size;
}

/* Returns >=0 bytes read, -3 on ENOENT, -2 if file > cap, -1 on symlink/error. */
MOONBIT_FFI_EXPORT
int32_t pxp_posix_read_file(
    const uint8_t *path_buf,
    int32_t path_len,
    uint8_t *out_buf,
    int32_t cap) {
  if (!out_buf && cap != 0) {
    return -1;
  }
  if (cap < 0 || cap > PXP_CUSTODY_MAX_FILE) {
    return -1;
  }
  char path[PXP_CUSTODY_MAX_PATH];
  if (copy_cpath(path_buf, path_len, path) != 0) {
    return -1;
  }
  int dfd = -1;
  char base[PXP_CUSTODY_MAX_BASE];
  int prc = open_parent_dir_nofollow(path, &dfd, base);
  if (prc != 0) {
    return prc;
  }
  int fd = openat(dfd, base, O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK);
  int err = errno;
  close(dfd);
  if (fd < 0) {
    if (err == ENOENT) {
      return -3;
    }
    return -1;
  }
  struct stat st;
  if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) {
    close(fd);
    return -1;
  }
  if (st.st_size < 0 || st.st_size > (off_t)cap) {
    close(fd);
    return -2;
  }
  int32_t target_len = (int32_t)st.st_size;
  int32_t off = 0;
  while (off < target_len) {
    ssize_t r = read(fd, out_buf + off, (size_t)(target_len - off));
    if (r < 0) {
      if (errno == EINTR) {
        continue;
      }
      close(fd);
      return -1;
    }
    if (r == 0) {
      break;
    }
    off += (int32_t)r;
  }
  close(fd);
  if (off != target_len) {
    return -1;
  }
  return off;
}

/* Exclusive non-blocking flock with owner_pid + dev/ino + pinned dir_fd binding.
 * Returns >=0 fd, -2 on lock contention (EWOULDBLOCK/EAGAIN), -1 on error. */
MOONBIT_FFI_EXPORT
int32_t pxp_posix_acquire_flock(const uint8_t *path_buf, int32_t path_len) {
  char path[PXP_CUSTODY_MAX_PATH];
  if (copy_cpath(path_buf, path_len, path) != 0) {
    return -1;
  }
  int dir_fd = -1;
  char base[PXP_CUSTODY_MAX_BASE];
  if (open_parent_dir_nofollow(path, &dir_fd, base) != 0) {
    return -1;
  }
  struct stat dir_st;
  if (fstat(dir_fd, &dir_st) != 0 || !S_ISDIR(dir_st.st_mode)) {
    close(dir_fd);
    return -1;
  }
  int fd = openat(
      dir_fd,
      base,
      O_RDWR | O_CREAT | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK,
      0600);
  if (fd < 0) {
    close(dir_fd);
    return -1;
  }
  struct stat lock_st;
  if (fstat(fd, &lock_st) != 0 || !S_ISREG(lock_st.st_mode)) {
    close(fd);
    close(dir_fd);
    return -1;
  }
  if (flock(fd, LOCK_EX | LOCK_NB) != 0) {
    int err = errno;
    close(fd);
    close(dir_fd);
    if (err == EWOULDBLOCK || err == EAGAIN) {
      return -2;
    }
    return -1;
  }
  struct stat path_st;
  if (fstatat(dir_fd, base, &path_st, AT_SYMLINK_NOFOLLOW) != 0 ||
      !S_ISREG(path_st.st_mode) ||
      lock_st.st_dev != path_st.st_dev ||
      lock_st.st_ino != path_st.st_ino) {
    flock(fd, LOCK_UN);
    close(fd);
    close(dir_fd);
    return -1;
  }

  pid_t owner_pid = getpid();
  int slot = -1;
  locks_spin_lock();
  for (int i = 0; i < PXP_CUSTODY_MAX_LOCKS; i++) {
    if (g_pxp_locks[i].in_use && g_pxp_locks[i].fd == fd) {
      slot = i;
      break;
    }
    if (!g_pxp_locks[i].in_use && slot < 0) {
      slot = i;
    }
  }
  if (slot >= 0) {
    g_pxp_locks[slot].in_use = 1;
    g_pxp_locks[slot].fd = fd;
    g_pxp_locks[slot].dir_fd = dir_fd;
    g_pxp_locks[slot].owner_pid = owner_pid;
    g_pxp_locks[slot].lock_dev = lock_st.st_dev;
    g_pxp_locks[slot].lock_ino = lock_st.st_ino;
    g_pxp_locks[slot].dir_dev = dir_st.st_dev;
    g_pxp_locks[slot].dir_ino = dir_st.st_ino;
    memcpy(g_pxp_locks[slot].base, base, strlen(base) + 1);
  }
  locks_spin_unlock();
  if (slot < 0) {
    close(dir_fd);
    flock(fd, LOCK_UN);
    close(fd);
    return -1;
  }
  return fd;
}

/* Verifies caller still owns lock fd in same process with unchanged file/dir inodes.
 * Returns 0 on valid ownership, -2 on fork mismatch, -3 on inode/dir replacement, -1 otherwise. */
MOONBIT_FFI_EXPORT
int32_t pxp_posix_check_lock_owner(
    int32_t fd,
    const uint8_t *lock_path_buf,
    int32_t lock_path_len) {
  if (fd < 0) {
    return -1;
  }
  char lock_path[PXP_CUSTODY_MAX_PATH];
  if (copy_cpath(lock_path_buf, lock_path_len, lock_path) != 0) {
    return -1;
  }
  pxp_lock_entry_t snap;
  int found = 0;
  locks_spin_lock();
  for (int i = 0; i < PXP_CUSTODY_MAX_LOCKS; i++) {
    if (g_pxp_locks[i].in_use && g_pxp_locks[i].fd == fd) {
      snap = g_pxp_locks[i];
      found = 1;
      break;
    }
  }
  locks_spin_unlock();
  if (!found) {
    return -1;
  }
  if (getpid() != snap.owner_pid) {
    return -2;
  }
  struct stat fd_st;
  struct stat path_st;
  if (fstat(fd, &fd_st) != 0 ||
      !S_ISREG(fd_st.st_mode) ||
      fstatat(snap.dir_fd, snap.base, &path_st, AT_SYMLINK_NOFOLLOW) != 0 ||
      !S_ISREG(path_st.st_mode) ||
      fd_st.st_dev != snap.lock_dev ||
      fd_st.st_ino != snap.lock_ino ||
      path_st.st_dev != snap.lock_dev ||
      path_st.st_ino != snap.lock_ino) {
    return -3;
  }
  int cur_dfd = -1;
  char cur_base[PXP_CUSTODY_MAX_BASE];
  if (open_parent_dir_nofollow(lock_path, &cur_dfd, cur_base) != 0) {
    return -3;
  }
  struct stat dir_st;
  int ok_dir = (fstat(cur_dfd, &dir_st) == 0 &&
                S_ISDIR(dir_st.st_mode) &&
                dir_st.st_dev == snap.dir_dev &&
                dir_st.st_ino == snap.dir_ino &&
                strcmp(cur_base, snap.base) == 0);
  close(cur_dfd);
  if (!ok_dir) {
    return -3;
  }
  return 0;
}

MOONBIT_FFI_EXPORT
int32_t pxp_posix_release_flock(int32_t fd) {
  if (fd < 0) {
    return -1;
  }
  int found = 0;
  pid_t owner_pid = 0;
  int32_t dir_fd = -1;
  locks_spin_lock();
  for (int i = 0; i < PXP_CUSTODY_MAX_LOCKS; i++) {
    if (g_pxp_locks[i].in_use && g_pxp_locks[i].fd == fd) {
      found = 1;
      owner_pid = g_pxp_locks[i].owner_pid;
      dir_fd = g_pxp_locks[i].dir_fd;
      g_pxp_locks[i].in_use = 0;
      g_pxp_locks[i].dir_fd = -1;
      break;
    }
  }
  locks_spin_unlock();
  int dir_rc = 0;
  if (dir_fd >= 0) {
    dir_rc = close(dir_fd);
  }
  if (found && getpid() == owner_pid) {
    flock(fd, LOCK_UN);
  }
  int fd_rc = close(fd);
  return (dir_rc == 0 && fd_rc == 0) ? 0 : -1;
}

/*
 * Opens or creates wal.v3 with dirfd-relative O_NOFOLLOW | O_NONBLOCK;
 * fsyncs parent directory fd on initial creation.
 * Returns >=0 fd, -1 on error.
 */
MOONBIT_FFI_EXPORT
int32_t pxp_posix_wal_open(const uint8_t *wal_path_buf, int32_t wal_path_len) {
  char wal_path[PXP_CUSTODY_MAX_PATH];
  if (copy_cpath(wal_path_buf, wal_path_len, wal_path) != 0) {
    return -1;
  }
  int dfd = -1;
  char base[PXP_CUSTODY_MAX_BASE];
  if (open_parent_dir_nofollow(wal_path, &dfd, base) != 0) {
    return -1;
  }
  int created = 0;
  int fd = openat(dfd, base, O_RDWR | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK);
  if (fd < 0 && errno == ENOENT) {
    fd = openat(
        dfd,
        base,
        O_RDWR | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK,
        0600);
    if (fd < 0) {
      close(dfd);
      return -1;
    }
    created = 1;
#ifdef PXP_TEST_HOOKS
    if (is_scoped_test_path(wal_path) && g_fail_wal_open_dir_fsync > 0) {
      g_fail_wal_open_dir_fsync--;
      close(fd);
      unlinkat(dfd, base, 0);
      close(dfd);
      return -1;
    }
#endif
    if (fsync(dfd) != 0) {
      close(fd);
      unlinkat(dfd, base, 0);
      close(dfd);
      return -1;
    }
  } else if (fd < 0) {
    close(dfd);
    return -1;
  }
  struct stat st;
  if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_size < 0 ||
      st.st_size > (off_t)PXP_CUSTODY_MAX_FILE) {
    close(fd);
    if (created) {
      unlinkat(dfd, base, 0);
    }
    close(dfd);
    return -1;
  }
  close(dfd);
  return fd;
}

static int32_t wal_rollback_or_fence(
    int32_t wal_fd,
    const char *wal_path,
    off_t old_size,
    int32_t written) {
#ifndef PXP_TEST_HOOKS
  (void)wal_path;
#endif
  if (written == 0) {
    struct stat st_zero;
    if (fstat(wal_fd, &st_zero) == 0 &&
        S_ISREG(st_zero.st_mode) &&
        st_zero.st_size == old_size) {
      return -1;
    }
  }
#ifdef PXP_TEST_HOOKS
  if (is_scoped_test_path(wal_path) && g_fail_wal_rollback > 0) {
    g_fail_wal_rollback--;
    return -2;
  }
#endif
  while (ftruncate(wal_fd, old_size) != 0) {
    if (errno == EINTR) {
      continue;
    }
    return -2;
  }
  if (fsync(wal_fd) != 0) {
    return -2;
  }
  struct stat st_after;
  if (fstat(wal_fd, &st_after) != 0 ||
      !S_ISREG(st_after.st_mode) ||
      st_after.st_size != old_size) {
    return -2;
  }
  return -1;
}

/*
 * Appends one wal.v3 intent record via pwrite + fsync(wal_fd).
 * Returns:
 *   0  durably appended
 *  -1  definite pre-commit failure (rolled back cleanly)
 *  -2  ambiguous failure (bytes may have reached media; caller MUST fence)
 */
MOONBIT_FFI_EXPORT
int32_t pxp_posix_wal_append(
    int32_t wal_fd,
    const uint8_t *wal_path_buf,
    int32_t wal_path_len,
    const uint8_t *data,
    int32_t data_len) {
  if (wal_fd < 0 || !data || data_len <= 0 || data_len > PXP_CUSTODY_MAX_FILE) {
    return -1;
  }
  char wal_path[PXP_CUSTODY_MAX_PATH];
  if (copy_cpath(wal_path_buf, wal_path_len, wal_path) != 0) {
    return -1;
  }
#ifdef PXP_TEST_HOOKS
  int is_test = is_scoped_test_path(wal_path);
  if (is_test && g_fail_wal_write > 0) {
    g_fail_wal_write--;
    return -1;
  }
#endif
  struct stat st;
  if (fstat(wal_fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_size < 0 ||
      st.st_size > (off_t)PXP_CUSTODY_MAX_FILE - (off_t)data_len) {
    return -1;
  }
  off_t old_size = st.st_size;
  int32_t off = 0;
#ifdef PXP_TEST_HOOKS
  int short_write = (is_test && g_fail_wal_short_write > 0);
  if (short_write) {
    g_fail_wal_short_write--;
  }
#endif
  while (off < data_len) {
    size_t to_write = (size_t)(data_len - off);
#ifdef PXP_TEST_HOOKS
    if (short_write && off == 0 && data_len > 1) {
      to_write = (size_t)(data_len / 2);
      if (to_write == 0) {
        to_write = 1;
      }
    }
#endif
    ssize_t w = pwrite(wal_fd, data + off, to_write, old_size + (off_t)off);
    if (w < 0) {
      if (errno == EINTR) {
        continue;
      }
      return wal_rollback_or_fence(wal_fd, wal_path, old_size, off);
    }
    if (w == 0) {
      return wal_rollback_or_fence(wal_fd, wal_path, old_size, off);
    }
    off += (int32_t)w;
#ifdef PXP_TEST_HOOKS
    if (short_write && off < data_len) {
      return wal_rollback_or_fence(wal_fd, wal_path, old_size, off);
    }
#endif
  }
#ifdef PXP_TEST_HOOKS
  if (is_test && g_fail_wal_fsync > 0) {
    g_fail_wal_fsync--;
    return wal_rollback_or_fence(wal_fd, wal_path, old_size, off);
  }
#endif
  if (fsync(wal_fd) != 0) {
    return -2;
  }
  return 0;
}

/*
 * Durably truncates wal.v3 down to `new_size` (<= current file size) via
 * ftruncate + fsync + fstat size verification. Used after committed anchor
 * checkpoints and during recovery to remove torn tails (M-08).
 * Returns 0 on success (or ENOENT when new_size == 0), -1 on error.
 */
MOONBIT_FFI_EXPORT
int32_t pxp_posix_wal_truncate(
    int32_t wal_fd,
    const uint8_t *wal_path_buf,
    int32_t wal_path_len,
    int32_t new_size) {
  if (new_size < 0 || new_size > PXP_CUSTODY_MAX_FILE) {
    return -1;
  }
  int own_fd = 0;
  int fd = wal_fd;
  if (fd < 0) {
    char wal_path[PXP_CUSTODY_MAX_PATH];
    if (copy_cpath(wal_path_buf, wal_path_len, wal_path) != 0) {
      return -1;
    }
    int dfd = -1;
    char base[PXP_CUSTODY_MAX_BASE];
    int prc = open_parent_dir_nofollow(wal_path, &dfd, base);
    if (prc == -3 && new_size == 0) {
      return 0;
    }
    if (prc != 0) {
      return -1;
    }
    fd = openat(dfd, base, O_RDWR | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK);
    int err = errno;
    close(dfd);
    if (fd < 0) {
      if (err == ENOENT && new_size == 0) {
        return 0;
      }
      return -1;
    }
    own_fd = 1;
  }
  struct stat st;
  if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_size < 0 ||
      (off_t)new_size > st.st_size) {
    if (own_fd) {
      close(fd);
    }
    return -1;
  }
  if (st.st_size != (off_t)new_size) {
    while (ftruncate(fd, (off_t)new_size) != 0) {
      if (errno == EINTR) {
        continue;
      }
      if (own_fd) {
        close(fd);
      }
      return -1;
    }
    if (fsync(fd) != 0) {
      if (own_fd) {
        close(fd);
      }
      return -1;
    }
    struct stat st_after;
    if (fstat(fd, &st_after) != 0 ||
        !S_ISREG(st_after.st_mode) ||
        st_after.st_size != (off_t)new_size) {
      if (own_fd) {
        close(fd);
      }
      return -1;
    }
  }
  if (own_fd) {
    return close(fd) == 0 ? 0 : -1;
  }
  return 0;
}

MOONBIT_FFI_EXPORT
int32_t pxp_posix_wal_close(int32_t wal_fd) {
  if (wal_fd < 0) {
    return 0;
  }
  return close(wal_fd) == 0 ? 0 : -1;
}

/* Unlinks a regular file only (refuses symlinks via dirfd fstatat + unlinkat)
 * and fsyncs parent directory fd. Returns 0 on unlinked or ENOENT, -1 on error. */
MOONBIT_FFI_EXPORT
int32_t pxp_posix_unlink_regular(const uint8_t *path_buf, int32_t path_len) {
  char path[PXP_CUSTODY_MAX_PATH];
  if (copy_cpath(path_buf, path_len, path) != 0) {
    return -1;
  }
  int dfd = -1;
  char base[PXP_CUSTODY_MAX_BASE];
  int prc = open_parent_dir_nofollow(path, &dfd, base);
  if (prc == -3) {
    return 0;
  }
  if (prc != 0) {
    return -1;
  }
  struct stat st;
  if (fstatat(dfd, base, &st, AT_SYMLINK_NOFOLLOW) != 0) {
    int err = errno;
    close(dfd);
    if (err == ENOENT) {
      return 0;
    }
    return -1;
  }
  if (S_ISLNK(st.st_mode) || !S_ISREG(st.st_mode)) {
    close(dfd);
    return -1;
  }
  if (unlinkat(dfd, base, 0) != 0 && errno != ENOENT) {
    close(dfd);
    return -1;
  }
  int fs_rc = fsync(dfd);
  int cl_rc = close(dfd);
  return (fs_rc == 0 && cl_rc == 0) ? 0 : -1;
}

/* Removes leftover *.tmp.* regular files in dir_path via dirfd fstatat/unlinkat
 * and fsyncs dirfd. */
MOONBIT_FFI_EXPORT
int32_t pxp_posix_clean_stale_temps(const uint8_t *dir_buf, int32_t dir_len) {
  char dir_path[PXP_CUSTODY_MAX_PATH];
  if (copy_cpath(dir_buf, dir_len, dir_path) != 0) {
    return -1;
  }
  int dfd = open_dir_nofollow(dir_path);
  if (dfd == -3) {
    return 0;
  }
  if (dfd < 0) {
    return -1;
  }
  int dup_fd = dup(dfd);
  if (dup_fd < 0) {
    close(dfd);
    return -1;
  }
  DIR *d = fdopendir(dup_fd);
  if (!d) {
    close(dup_fd);
    close(dfd);
    return -1;
  }
  int removed = 0;
  struct dirent *ent;
  while ((ent = readdir(d)) != NULL) {
    if (strstr(ent->d_name, ".tmp.") != NULL) {
      struct stat st;
      if (fstatat(dfd, ent->d_name, &st, AT_SYMLINK_NOFOLLOW) == 0 &&
          S_ISREG(st.st_mode)) {
        if (unlinkat(dfd, ent->d_name, 0) == 0) {
          removed++;
        }
      }
    }
  }
  closedir(d);
  if (removed > 0) {
    if (fsync(dfd) != 0) {
      close(dfd);
      return -1;
    }
  }
  if (close(dfd) != 0) {
    return -1;
  }
  return removed;
}

#ifdef PXP_TEST_HOOKS
/* Test-only helper (strictly scoped to /tmp/pxp-custody-test-): creates a symlink
 * to exercise O_NOFOLLOW rejection. */
MOONBIT_FFI_EXPORT
int32_t pxp_posix_test_create_symlink(
    const uint8_t *target_buf,
    int32_t target_len,
    const uint8_t *link_buf,
    int32_t link_len) {
  char target[PXP_CUSTODY_MAX_PATH];
  char linkp[PXP_CUSTODY_MAX_PATH];
  if (copy_cpath(target_buf, target_len, target) != 0 ||
      copy_cpath(link_buf, link_len, linkp) != 0) {
    return -1;
  }
  if (!is_scoped_test_path(linkp)) {
    return -1;
  }
  int dfd = -1;
  char base[PXP_CUSTODY_MAX_BASE];
  if (open_parent_dir_nofollow(linkp, &dfd, base) != 0) {
    return -1;
  }
  unlinkat(dfd, base, 0);
  int rc = symlinkat(target, dfd, base) == 0 ? 0 : -1;
  close(dfd);
  return rc;
}

/* Test-only helper (strictly scoped to /tmp/pxp-custody-test-): writes raw bytes directly
 * (for tampering / restoring older volume tests). */
MOONBIT_FFI_EXPORT
int32_t pxp_posix_test_raw_write(
    const uint8_t *path_buf,
    int32_t path_len,
    const uint8_t *data,
    int32_t data_len) {
  char path[PXP_CUSTODY_MAX_PATH];
  if (copy_cpath(path_buf, path_len, path) != 0 || !is_scoped_test_path(path)) {
    return -1;
  }
  if (!data && data_len != 0) {
    return -1;
  }
  if (data_len < 0 || data_len > PXP_CUSTODY_MAX_FILE) {
    return -1;
  }
  int dfd = -1;
  char base[PXP_CUSTODY_MAX_BASE];
  if (open_parent_dir_nofollow(path, &dfd, base) != 0) {
    return -1;
  }
  int fd = openat(
      dfd,
      base,
      O_WRONLY | O_CREAT | O_TRUNC | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK,
      0600);
  close(dfd);
  if (fd < 0) {
    return -1;
  }
  struct stat st;
  if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) {
    close(fd);
    return -1;
  }
  int32_t off = 0;
  while (off < data_len) {
    ssize_t w = write(fd, data + off, (size_t)(data_len - off));
    if (w < 0) {
      if (errno == EINTR) {
        continue;
      }
      close(fd);
      return -1;
    }
    if (w == 0) {
      close(fd);
      return -1;
    }
    off += (int32_t)w;
  }
  int fs_rc = fsync(fd);
  int cl_rc = close(fd);
  return (fs_rc == 0 && cl_rc == 0) ? 0 : -1;
}

/* Test-only helper (strictly scoped to /tmp/pxp-custody-test-): lists entry names
 * in dir_path separated by '\n' into out_buf for full-disk leak scanning.
 * Explicitly bounds cap <= PXP_CUSTODY_MAX_FILE to prevent signed overflow. */
MOONBIT_FFI_EXPORT
int32_t pxp_posix_test_list_dir(
    const uint8_t *dir_buf,
    int32_t dir_len,
    uint8_t *out_buf,
    int32_t cap) {
  char dir_path[PXP_CUSTODY_MAX_PATH];
  if (copy_cpath(dir_buf, dir_len, dir_path) != 0 || !is_scoped_test_path(dir_path)) {
    return -1;
  }
  if (!out_buf || cap <= 0 || cap > PXP_CUSTODY_MAX_FILE) {
    return -1;
  }
  int dfd = open_dir_nofollow(dir_path);
  if (dfd == -3) {
    return 0;
  }
  if (dfd < 0) {
    return -1;
  }
  DIR *d = fdopendir(dfd);
  if (!d) {
    close(dfd);
    return -1;
  }
  int32_t off = 0;
  struct dirent *ent;
  while ((ent = readdir(d)) != NULL) {
    if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) {
      continue;
    }
    size_t nlen = strlen(ent->d_name);
    if (nlen >= (size_t)cap || (size_t)off > (size_t)cap - nlen - 1U) {
      closedir(d);
      return -2;
    }
    memcpy(out_buf + off, ent->d_name, nlen);
    off += (int32_t)nlen;
    out_buf[off++] = '\n';
  }
  closedir(d);
  return off;
}

/* Hardened dirfd-relative recursive test directory teardown (M-04):
 * strictly uses openat(..., O_DIRECTORY | O_NOFOLLOW) + fstatat(..., AT_SYMLINK_NOFOLLOW)
 * + unlinkat(..., 0 / AT_REMOVEDIR) with depth bound <= 4. Consumes `dfd`. */
static void rm_rf_scoped(int dfd, int depth) {
  if (dfd < 0) {
    return;
  }
  if (depth > 4) {
    close(dfd);
    return;
  }
  int dup_fd = dup(dfd);
  if (dup_fd < 0) {
    close(dfd);
    return;
  }
  DIR *d = fdopendir(dup_fd);
  if (!d) {
    close(dup_fd);
    close(dfd);
    return;
  }
  struct dirent *ent;
  while ((ent = readdir(d)) != NULL) {
    if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) {
      continue;
    }
    struct stat st;
    if (fstatat(dfd, ent->d_name, &st, AT_SYMLINK_NOFOLLOW) != 0) {
      continue;
    }
    if (S_ISDIR(st.st_mode)) {
      int child_dfd = openat(
          dfd,
          ent->d_name,
          O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
      if (child_dfd >= 0) {
        rm_rf_scoped(child_dfd, depth + 1);
      }
      unlinkat(dfd, ent->d_name, AT_REMOVEDIR);
    } else {
      unlinkat(dfd, ent->d_name, 0);
    }
  }
  closedir(d);
  close(dfd);
}

/* Strictly /tmp/pxp-custody-test- scoped directory cleanup for test teardown. */
MOONBIT_FFI_EXPORT
int32_t pxp_posix_test_cleanup_dir(const uint8_t *dir_buf, int32_t dir_len) {
  char dir_path[PXP_CUSTODY_MAX_PATH];
  if (copy_cpath(dir_buf, dir_len, dir_path) != 0 || !is_scoped_test_path(dir_path)) {
    return -1;
  }
  int pdfd = -1;
  char base[PXP_CUSTODY_MAX_BASE];
  int prc = open_parent_dir_nofollow(dir_path, &pdfd, base);
  if (prc == -3) {
    return 0;
  }
  if (prc != 0) {
    return -1;
  }
  int child_dfd = openat(pdfd, base, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
  if (child_dfd < 0) {
    if (errno == ENOTDIR || errno == ELOOP) {
      unlinkat(pdfd, base, 0);
    }
    close(pdfd);
    return 0;
  }
  rm_rf_scoped(child_dfd, 0);
  unlinkat(pdfd, base, AT_REMOVEDIR);
  close(pdfd);
  return 0;
}
#endif
