/*
 * Minimal POSIX C11 I/O & timing stub for tools/tribble/mbt native runner.
 */

#define _POSIX_C_SOURCE 200809L

#include <moonbit.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#ifndef PATH_MAX
#define PATH_MAX 4096
#endif

static void copy_path(const uint8_t *src, int32_t len, char *dst, size_t cap) {
  if (len < 0) len = 0;
  size_t n = (size_t)len;
  if (n >= cap) n = cap - 1;
  if (n > 0) memcpy(dst, src, n);
  dst[n] = '\0';
}

MOONBIT_FFI_EXPORT
int32_t pxp_tribble_read_file(
    const uint8_t *path_buf, int32_t path_len,
    uint8_t *out_buf, int32_t out_cap) {
  char path[PATH_MAX];
  copy_path(path_buf, path_len, path, sizeof(path));
  int fd = open(path, O_RDONLY);
  if (fd < 0) return -1;
  struct stat st;
  if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) {
    close(fd);
    return -1;
  }
  if (st.st_size < 0 || st.st_size > (off_t)out_cap) {
    close(fd);
    return -2;
  }
  size_t total = 0;
  while (total < (size_t)st.st_size) {
    ssize_t n = read(fd, out_buf + total, (size_t)st.st_size - total);
    if (n < 0) {
      if (errno == EINTR) continue;
      close(fd);
      return -1;
    }
    if (n == 0) break;
    total += (size_t)n;
  }
  close(fd);
  return (int32_t)total;
}

MOONBIT_FFI_EXPORT
int32_t pxp_tribble_write_file(
    const uint8_t *path_buf, int32_t path_len,
    const uint8_t *data, int32_t data_len) {
  char path[PATH_MAX];
  copy_path(path_buf, path_len, path, sizeof(path));
  if (data_len < 0) return -1;
  int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
  if (fd < 0) return -1;
  size_t off = 0;
  while (off < (size_t)data_len) {
    ssize_t n = write(fd, data + off, (size_t)data_len - off);
    if (n < 0) {
      if (errno == EINTR) continue;
      close(fd);
      return -1;
    }
    off += (size_t)n;
  }
  close(fd);
  return 0;
}

MOONBIT_FFI_EXPORT
int32_t pxp_tribble_list_dir_files(
    const uint8_t *dir_buf, int32_t dir_len,
    uint8_t *out_buf, int32_t out_cap) {
  char dir_path[PATH_MAX];
  copy_path(dir_buf, dir_len, dir_path, sizeof(dir_path));
  DIR *d = opendir(dir_path);
  if (!d) return -1;

  size_t pos = 0;
  struct dirent *ent;
  while ((ent = readdir(d)) != NULL) {
    if (ent->d_name[0] == '.') continue;
    char full[PATH_MAX];
    size_t dlen = strlen(dir_path);
    size_t nlen = strlen(ent->d_name);
    if (dlen + 1 + nlen + 1 >= sizeof(full)) continue;
    memcpy(full, dir_path, dlen);
    size_t flen = dlen;
    if (flen > 0 && full[flen - 1] != '/') full[flen++] = '/';
    memcpy(full + flen, ent->d_name, nlen);
    flen += nlen;
    full[flen] = '\0';

    struct stat st;
    if (stat(full, &st) != 0 || !S_ISREG(st.st_mode)) continue;
    if (pos + flen + 1 > (size_t)out_cap) break;
    memcpy(out_buf + pos, full, flen);
    pos += flen;
    out_buf[pos++] = '\n';
  }
  closedir(d);
  return (int32_t)pos;
}

MOONBIT_FFI_EXPORT
int64_t pxp_tribble_now_ms(void) {
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0;
  return (int64_t)ts.tv_sec * 1000LL + (int64_t)(ts.tv_nsec / 1000000LL);
}

MOONBIT_FFI_EXPORT
void pxp_tribble_exit(int32_t code) {
  exit((int)code);
}
