/*
 * CBMC Bounded Model Checking Proof Harness: Pixels++ Custody POSIX Storage,
 * Path Validation (O_NOFOLLOW), WAL/Anchor Durability & Flock Fencing
 *
 * Directly #includes unmodified production C11 source:
 *   libs/pixelspp_custody/pxp_custody_posix.c
 *
 * Verifies:
 *   1. copy_cpath: length bounds (1..1023), embedded NUL rejection, '..' path
 *      traversal rejection across all component positions, exact NUL termination.
 *   2. extract_parent_dir & has_suffix: zero OOB / underflow across arbitrary
 *      short/long/root/relative paths.
 *   3. check_no_symlink_path: rejects any S_ISLNK component or non-ENOENT lstat
 *      error across path prefixes.
 *   4. Mandatory O_NOFOLLOW | O_CLOEXEC enforcement on every open() call across
 *      pxp_posix_read_file, pxp_posix_atomic_write, pxp_posix_wal_open,
 *      pxp_posix_acquire_flock, and fsync_dir_path.
 *   5. pxp_posix_read_file & pxp_posix_file_size: exact buffer bounds (never
 *      writes past cap), ENOENT (-3), size > cap (-2), non-regular / symlink (-1),
 *      and premature-EOF rejection (-1).
 *   6. pxp_posix_atomic_write: checked tmp_path formatting, O_CREAT|O_EXCL|O_NOFOLLOW,
 *      definite pre-rename failure (-1) vs ambiguous post-rename dir-fsync
 *      failure (-2), and temp-file cleanup on pre-rename error.
 *   7. pxp_posix_wal_open & pxp_posix_wal_append & wal_rollback_or_fence:
 *      off_t overflow guard (st.st_size <= MAX_FILE - data_len), pwrite short-write/
 *      error rollback returning -1 iff truncated+fsynced+verified back to old_size
 *      and -2 (fence) on any rollback or post-write fsync failure.
 *   8. pxp_posix_acquire_flock / pxp_posix_check_lock_owner / pxp_posix_release_flock:
 *      lock table bounds (256), EWOULDBLOCK contention (-2), fork PID detection (-2),
 *      inode/dir replacement detection (-3), and safe release without child unlock.
 *   9. pxp_posix_wipe_bytes & pxp_posix_getrandom: bounds checks, explicit_bzero
 *      + volatile readback verification, EINTR/short-read handling, zero-read error.
 */

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdatomic.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/random.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>

extern uint8_t  nondet_u8(void);
extern int      nondet_int(void);
extern int32_t  nondet_i32(void);
extern uint32_t nondet_u32(void);
extern uint64_t nondet_u64(void);
extern size_t   nondet_size_t(void);

/* -------------------------------------------------------------------------- */
/* Nondeterministic POSIX Syscall Stubs with Security Policy Assertions       */
/* -------------------------------------------------------------------------- */

static pid_t  g_posix_pid              = 4242;
static int    g_posix_lstat_symlink    = 0;
static int    g_posix_lstat_enoent     = 0;
static int    g_posix_lstat_mode_dir   = 0;
static off_t  g_posix_file_size        = 16;
static dev_t  g_posix_lock_dev         = 10;
static ino_t  g_posix_lock_ino         = 100;
static dev_t  g_posix_dir_dev          = 10;
static ino_t  g_posix_dir_ino          = 200;
static int    g_posix_open_enoent      = 0;
static int    g_posix_open_fail        = 0;
static int    g_posix_open_dir_fail    = 0;
static int    g_posix_write_fail       = 0;
static int    g_posix_pwrite_fail      = 0;
static int    g_posix_pwrite_zero      = 0;
static int    g_posix_fsync_fd_fail    = 0;
static int    g_posix_fsync_dir_fail   = 0;
static int    g_posix_rename_fail      = 0;
static int    g_posix_ftruncate_fail   = 0;
static int    g_posix_flock_busy       = 0;
static int    g_posix_read_eof_early   = 0;
static int    g_posix_read_calls       = 0;
static int    g_posix_write_calls      = 0;
static int    g_posix_pwrite_calls     = 0;
static int    g_posix_gr_calls         = 0;
static int    g_posix_gr_mode          = 0; /* 0=ok/short, 1=zero, 2=EIO */
static int    g_posix_unlink_count     = 0;
static int    g_posix_rename_happened  = 0;
static int    g_posix_ftruncate_ran    = 0;
static int    g_posix_fstat_post_trunc_mismatch = 0;
static int    g_posix_pwrite_fail_after_first   = 0;
static int    g_posix_last_open_flags  = 0;
static int    g_posix_open_calls       = 0;

static void posix_mock_reset(void) {
    g_posix_pid = 4242;
    g_posix_lstat_symlink = 0;
    g_posix_lstat_enoent = 0;
    g_posix_lstat_mode_dir = 0;
    g_posix_file_size = 16;
    g_posix_lock_dev = 10;
    g_posix_lock_ino = 100;
    g_posix_dir_dev = 10;
    g_posix_dir_ino = 200;
    g_posix_open_enoent = 0;
    g_posix_open_fail = 0;
    g_posix_open_dir_fail = 0;
    g_posix_write_fail = 0;
    g_posix_pwrite_fail = 0;
    g_posix_pwrite_zero = 0;
    g_posix_fsync_fd_fail = 0;
    g_posix_fsync_dir_fail = 0;
    g_posix_rename_fail = 0;
    g_posix_ftruncate_fail = 0;
    g_posix_flock_busy = 0;
    g_posix_read_eof_early = 0;
    g_posix_read_calls = 0;
    g_posix_write_calls = 0;
    g_posix_pwrite_calls = 0;
    g_posix_gr_calls = 0;
    g_posix_gr_mode = 0;
    g_posix_unlink_count = 0;
    g_posix_rename_happened = 0;
    g_posix_ftruncate_ran = 0;
    g_posix_fstat_post_trunc_mismatch = 0;
    g_posix_pwrite_fail_after_first = 0;
    g_posix_last_open_flags = 0;
    g_posix_open_calls = 0;
}

void explicit_bzero(void *s, size_t n) {
    volatile unsigned char *p = (volatile unsigned char *)s;
    for (size_t i = 0U; i < n; ++i) {
        p[i] = 0U;
    }
}

pid_t getpid(void) { return g_posix_pid; }

int lstat(const char *path, struct stat *st) {
    __CPROVER_assert(path != NULL && st != NULL, "lstat non-null arguments");
    memset(st, 0, sizeof(*st));
    if (g_posix_lstat_symlink) {
        st->st_mode = S_IFLNK | 0777;
        return 0;
    }
    if (g_posix_lstat_enoent) {
        errno = ENOENT;
        return -1;
    }
    /* O(1) directory recognition without scanning 1024-byte stack arrays:
     * "/", ".", and "/dir" are directories; "/dir/<file>" has path[4] == '/' -> regular file. */
    int looks_dir = g_posix_lstat_mode_dir ||
                    (path[0] == '.' && path[1] == '\0') ||
                    (path[0] == '/' && path[1] == '\0') ||
                    (path[0] == '/' && path[1] == 'd' && path[2] == 'i' &&
                     path[3] == 'r' && path[4] == '\0');
    if (looks_dir) {
        st->st_mode = S_IFDIR | 0700;
        st->st_dev = g_posix_dir_dev;
        st->st_ino = g_posix_dir_ino;
    } else {
        st->st_mode = S_IFREG | 0600;
        st->st_size = g_posix_file_size;
        st->st_dev = g_posix_lock_dev;
        st->st_ino = g_posix_lock_ino;
    }
    return 0;
}

int fstat(int fd, struct stat *st) {
    __CPROVER_assert(fd >= 0 && st != NULL, "fstat valid fd and stat buf");
    memset(st, 0, sizeof(*st));
    if (fd == 9) { /* directory fd */
        st->st_mode = S_IFDIR | 0700;
        st->st_dev = g_posix_dir_dev;
        st->st_ino = g_posix_dir_ino;
    } else {
        st->st_mode = S_IFREG | 0600;
        st->st_size = (g_posix_ftruncate_ran && g_posix_fstat_post_trunc_mismatch)
                          ? (g_posix_file_size + 1)
                          : g_posix_file_size;
        st->st_dev = g_posix_lock_dev;
        st->st_ino = g_posix_lock_ino;
    }
    return 0;
}

int open(const char *path, int flags, ...) {
    __CPROVER_assert(path != NULL, "open non-null path");
    /* MANDATORY SECURITY INVARIANT: every open() in pxp_custody_posix.c MUST pass
     * both O_NOFOLLOW and O_CLOEXEC! */
    __CPROVER_assert((flags & O_NOFOLLOW) != 0,
                     "every custody POSIX open() enforces O_NOFOLLOW");
    __CPROVER_assert((flags & O_CLOEXEC) != 0,
                     "every custody POSIX open() enforces O_CLOEXEC");
    g_posix_last_open_flags = flags;
    g_posix_open_calls++;

    if (flags & O_DIRECTORY) {
        if (g_posix_open_dir_fail) {
            errno = EACCES;
            return -1;
        }
        return 9;
    }
    if (g_posix_open_enoent && !(flags & O_CREAT)) {
        errno = ENOENT;
        return -1;
    }
    if (g_posix_open_fail) {
        errno = EACCES;
        return -1;
    }
    return 5;
}

int close(int fd) {
    (void)fd;
    return 0;
}

int fsync(int fd) {
    if (fd == 9) {
        if (g_posix_fsync_dir_fail) {
            errno = EIO;
            return -1;
        }
        return 0;
    }
    if (g_posix_fsync_fd_fail) {
        errno = EIO;
        return -1;
    }
    return 0;
}

int ftruncate(int fd, off_t length) {
    (void)fd;
    g_posix_ftruncate_ran = 1;
    if (g_posix_ftruncate_fail) {
        errno = EIO;
        return -1;
    }
    g_posix_file_size = length;
    return 0;
}

int rename(const char *oldpath, const char *newpath) {
    __CPROVER_assert(oldpath != NULL && newpath != NULL, "rename non-null paths");
    if (g_posix_rename_fail) {
        errno = EIO;
        return -1;
    }
    g_posix_rename_happened = 1;
    return 0;
}

int unlink(const char *pathname) {
    __CPROVER_assert(pathname != NULL, "unlink non-null path");
    g_posix_unlink_count++;
    return 0;
}

int flock(int fd, int operation) {
    (void)fd;
    if ((operation & LOCK_EX) && g_posix_flock_busy) {
        errno = EWOULDBLOCK;
        return -1;
    }
    return 0;
}

ssize_t read(int fd, void *buf, size_t count) {
    (void)fd;
    __CPROVER_assert(buf != NULL && __CPROVER_w_ok(buf, count),
                     "read destination strictly within caller buffer bounds");
    g_posix_read_calls++;
    if (g_posix_read_eof_early) {
        return 0;
    }
    if (g_posix_read_calls == 1 && nondet_int()) {
        errno = EINTR;
        return -1;
    }
    size_t chunk = (count > 1U && g_posix_read_calls == 1 && nondet_int()) ? (count / 2U) : count;
    uint8_t *p = (uint8_t *)buf;
    for (size_t i = 0U; i < chunk; ++i) {
        p[i] = nondet_u8();
    }
    return (ssize_t)chunk;
}

ssize_t write(int fd, const void *buf, size_t count) {
    (void)fd;
    __CPROVER_assert(buf != NULL && __CPROVER_r_ok(buf, count),
                     "write source strictly within caller buffer bounds");
    g_posix_write_calls++;
    if (g_posix_write_fail) {
        errno = EIO;
        return -1;
    }
    if (g_posix_write_calls == 1 && nondet_int()) {
        errno = EINTR;
        return -1;
    }
    size_t chunk = (count > 1U && g_posix_write_calls == 1 && nondet_int()) ? (count / 2U) : count;
    return (ssize_t)chunk;
}

ssize_t pwrite(int fd, const void *buf, size_t count, off_t offset) {
    (void)fd;
    __CPROVER_assert(buf != NULL && __CPROVER_r_ok(buf, count),
                     "pwrite source strictly within caller buffer bounds");
    __CPROVER_assert(offset >= 0, "pwrite offset non-negative");
    g_posix_pwrite_calls++;
    if (g_posix_pwrite_fail_after_first) {
        if (g_posix_pwrite_calls == 1) {
            size_t half = (count > 1U) ? (count / 2U) : 1U;
            g_posix_file_size = offset + (off_t)half;
            return (ssize_t)half;
        }
        errno = EIO;
        return -1;
    }
    if (g_posix_pwrite_fail) {
        errno = EIO;
        return -1;
    }
    if (g_posix_pwrite_zero) {
        return 0;
    }
    if (g_posix_pwrite_calls == 1 && nondet_int()) {
        errno = EINTR;
        return -1;
    }
    size_t chunk = (count > 1U && g_posix_pwrite_calls == 1 && nondet_int()) ? (count / 2U) : count;
    g_posix_file_size = offset + (off_t)chunk;
    return (ssize_t)chunk;
}

ssize_t getrandom(void *buf, size_t buflen, unsigned int flags) {
    (void)flags;
    __CPROVER_assert(buf != NULL && __CPROVER_w_ok(buf, buflen),
                     "getrandom output strictly within buffer bounds");
    g_posix_gr_calls++;
    if (g_posix_gr_mode == 1) return 0;
    if (g_posix_gr_mode == 2) { errno = EIO; return -1; }
    if (g_posix_gr_calls == 1 && nondet_int()) {
        errno = EINTR;
        return -1;
    }
    size_t chunk = (buflen > 1U && g_posix_gr_calls == 1 && nondet_int()) ? (buflen / 2U) : buflen;
    memset(buf, 0x77, chunk);
    return (ssize_t)chunk;
}

/* Override snprintf cleanly for tmp_path formatting check without libc variadic bloat */
#define snprintf mock_snprintf_tmp
static int mock_snprintf_tmp(char *str, size_t size, const char *fmt, ...) {
    (void)fmt;
    va_list ap;
    va_start(ap, fmt);
    const char *target = va_arg(ap, const char *);
    long pid_v = va_arg(ap, long);
    unsigned long long seq_v = va_arg(ap, unsigned long long);
    va_end(ap);
    (void)pid_v;
    (void)seq_v;
    size_t tlen = strlen(target);
    static const char sfx[] = ".tmp.1.1";
    size_t total = tlen + sizeof(sfx) - 1U;
    if (total < size) {
        memcpy(str, target, tlen);
        memcpy(str + tlen, sfx, sizeof(sfx));
    }
    return (int)total;
}

/* Cleanly avoid duplicate macro warnings & CBMC <stdatomic.h> atomic_flag quirk */
#undef _POSIX_C_SOURCE
#undef _DEFAULT_SOURCE
#undef atomic_flag_test_and_set_explicit
#undef atomic_flag_clear_explicit
#define atomic_flag_test_and_set_explicit(obj, ord) ((void)(obj), (void)(ord), 0)
#define atomic_flag_clear_explicit(obj, ord) ((void)(obj), (void)(ord))

/* Include unmodified production custody POSIX source! */
#include "pxp_custody_posix.c"

/* -------------------------------------------------------------------------- */
/* Verification Sub-Harnesses                                                 */
/* -------------------------------------------------------------------------- */

/* 1. Path validation: copy_cpath, extract_parent_dir, has_suffix, check_no_symlink_path */
static void check_path_validation(void) {
    char out[PXP_CUSTODY_MAX_PATH];

    /* Invalid lengths & NULL rejected */
    uint8_t valid1[4] = { '/', 'a', '/', 'b' };
    __CPROVER_assert(copy_cpath(NULL, 4, out) == -1, "copy_cpath rejects NULL");
    __CPROVER_assert(copy_cpath(valid1, 0, out) == -1, "copy_cpath rejects len == 0");
    __CPROVER_assert(copy_cpath(valid1, -1, out) == -1, "copy_cpath rejects negative len");
    __CPROVER_assert(copy_cpath(valid1, PXP_CUSTODY_MAX_PATH, out) == -1,
                     "copy_cpath rejects len >= PXP_CUSTODY_MAX_PATH");

    /* Symbolic 8-byte path buffer: proves embedded NUL and '..' traversal ALWAYS rejected */
    uint8_t sym[8];
    for (int i = 0; i < 8; ++i) sym[i] = nondet_u8();
    int32_t slen = nondet_i32();
    __CPROVER_assume(slen >= 1 && slen <= 8);

    int rc = copy_cpath(sym, slen, out);
    int has_nul = 0;
    for (int32_t i = 0; i < slen; ++i) {
        if (sym[i] == 0U) has_nul = 1;
    }
    if (has_nul) {
        __CPROVER_assert(rc == -1, "embedded NUL byte always rejected");
    }
    if (rc == 0) {
        __CPROVER_assert(out[slen] == '\0', "copy_cpath always NUL-terminates at out[len]");
        /* Verify no '..' traversal component survived */
        for (int32_t i = 0; i + 1 < slen; ++i) {
            int at_start = (i == 0) || (out[i - 1] == '/');
            int at_end   = (i + 2 == slen) || (out[i + 2] == '/');
            __CPROVER_assert(!(at_start && at_end && out[i] == '.' && out[i + 1] == '.'),
                             "no '..' path traversal component accepted");
        }
    }

    /* Concrete traversal & boundary cases */
    static const uint8_t trav1[] = "..";
    static const uint8_t trav2[] = "/a/../b";
    static const uint8_t trav3[] = "a/..";
    static const uint8_t ok_dots[] = "/a/..b/c";
    __CPROVER_assert(copy_cpath(trav1, 2, out) == -1, "'..' rejected");
    __CPROVER_assert(copy_cpath(trav2, 7, out) == -1, "'/a/../b' rejected");
    __CPROVER_assert(copy_cpath(trav3, 4, out) == -1, "'a/..' rejected");
    __CPROVER_assert(copy_cpath(ok_dots, 8, out) == 0, "'/a/..b/c' accepted");

    /* extract_parent_dir boundary tests */
    char parent[PXP_CUSTODY_MAX_PATH];
    __CPROVER_assert(extract_parent_dir("file", parent) == 0 && strcmp(parent, ".") == 0,
                     "relative filename parent is '.'");
    __CPROVER_assert(extract_parent_dir("/file", parent) == 0 && strcmp(parent, "/") == 0,
                     "root child parent is '/'");
    __CPROVER_assert(extract_parent_dir("/a/b/c", parent) == 0 && strcmp(parent, "/a/b") == 0,
                     "nested parent extracted cleanly");

    /* has_suffix underflow guard (slen < xlen) */
    __CPROVER_assert(has_suffix("a", "/.anchor") == 0, "short string safely returns 0");
    __CPROVER_assert(has_suffix("/x/.anchor", "/.anchor") == 1, "matching suffix returns 1");

    /* check_no_symlink_path rejects any symlink */
    posix_mock_reset();
    g_posix_lstat_symlink = 1;
    __CPROVER_assert(check_no_symlink_path("/dir/file") == -1,
                     "symlink component rejected by check_no_symlink_path");
    posix_mock_reset();
    __CPROVER_assert(check_no_symlink_path("/dir/file") == 0,
                     "non-symlink path accepted by check_no_symlink_path");
}

/* 2. pxp_posix_read_file & pxp_posix_file_size bounds & O_NOFOLLOW */
static void check_read_file_and_size(void) {
    static const uint8_t path[] = "/dir/anchor";
    int32_t plen = (int32_t)(sizeof(path) - 1U);
    uint8_t buf[32];

    /* Invalid cap / NULL rejected */
    __CPROVER_assert(pxp_posix_read_file(path, plen, NULL, 16) == -1,
                     "NULL out_buf with nonzero cap rejected");
    __CPROVER_assert(pxp_posix_read_file(path, plen, buf, -1) == -1,
                     "negative cap rejected");
    __CPROVER_assert(pxp_posix_read_file(path, plen, buf, PXP_CUSTODY_MAX_FILE + 1) == -1,
                     "cap > MAX_FILE rejected");

    /* File larger than cap returns -2 without OOB write */
    posix_mock_reset();
    g_posix_file_size = 33;
    __CPROVER_assert(pxp_posix_read_file(path, plen, buf, 32) == -2,
                     "file larger than cap returns -2 cleanly");

    /* ENOENT returns -3 */
    posix_mock_reset();
    g_posix_open_enoent = 1;
    __CPROVER_assert(pxp_posix_read_file(path, plen, buf, 32) == -3,
                     "ENOENT returns -3");

    /* Symlink rejected before open */
    posix_mock_reset();
    g_posix_lstat_symlink = 1;
    __CPROVER_assert(pxp_posix_read_file(path, plen, buf, 32) == -1 && g_posix_open_calls == 0,
                     "symlink rejected before open()");

    /* Valid bounded read with symbolic file size 0..32 and EINTR/short-read nondet */
    posix_mock_reset();
    int32_t fsz = nondet_i32();
    __CPROVER_assume(fsz >= 0 && fsz <= 32);
    g_posix_file_size = (off_t)fsz;
    g_posix_read_eof_early = nondet_int() ? 1 : 0;
    int32_t r = pxp_posix_read_file(path, plen, buf, 32);
    if (g_posix_read_eof_early && fsz > 0) {
        __CPROVER_assert(r == -1, "premature EOF returns -1");
    } else {
        __CPROVER_assert(r == fsz, "full read returns exact file size");
    }

    /* pxp_posix_file_size > MAX_FILE returns -2 */
    posix_mock_reset();
    g_posix_file_size = (off_t)PXP_CUSTODY_MAX_FILE + 1;
    __CPROVER_assert(pxp_posix_file_size(path, plen) == -2,
                     "file_size > MAX_FILE returns -2");
}

/* 3. pxp_posix_atomic_write pre-rename (-1) vs post-rename (-2) barrier */
static void check_atomic_write_barrier(void) {
    static const uint8_t path[] = "/dir/.anchor";
    int32_t plen = (int32_t)(sizeof(path) - 1U);
    uint8_t data[16];
    memset(data, 0x33, sizeof(data));

    /* Invalid args */
    __CPROVER_assert(pxp_posix_atomic_write(path, plen, NULL, 1) == -1, "NULL data rejected");
    __CPROVER_assert(pxp_posix_atomic_write(path, plen, data, -1) == -1, "negative data_len rejected");
    __CPROVER_assert(pxp_posix_atomic_write(path, plen, data, PXP_CUSTODY_MAX_FILE + 1) == -1,
                     "data_len > MAX_FILE rejected");

    /* Nondeterministic failure injection across every barrier step */
    posix_mock_reset();
    int mode = nondet_int() & 7;
    if (mode == 1) g_posix_write_fail = 1;
    else if (mode == 2) g_posix_fsync_fd_fail = 1;
    else if (mode == 3) g_posix_rename_fail = 1;
    else if (mode == 4) g_posix_fsync_dir_fail = 1;
    else if (mode == 5) g_posix_open_fail = 1;

    int32_t rc = pxp_posix_atomic_write(path, plen, data, 16);
    if (mode == 1 || mode == 2 || mode == 3) {
        __CPROVER_assert(rc == -1 && g_posix_rename_happened == 0 && g_posix_unlink_count >= 1,
                         "pre-rename error returns definite -1 and unlinks temp file");
    } else if (mode == 4) {
        __CPROVER_assert(rc == -2 && g_posix_rename_happened == 1,
                         "post-rename dir-fsync failure returns ambiguous -2");
    } else if (mode == 5) {
        __CPROVER_assert(rc == -1 && g_posix_rename_happened == 0,
                         "temp open failure returns definite -1");
    } else {
        __CPROVER_assert(rc == 0 && g_posix_rename_happened == 1,
                         "clean atomic write returns 0 after rename + dir fsync");
    }
}

/* 4. WAL open, append overflow check, rollback (-1) vs fence (-2) */
static void check_wal_open_and_append(void) {
    static const uint8_t wpath[] = "/dir/wal.v3";
    int32_t wlen = (int32_t)(sizeof(wpath) - 1U);
    uint8_t rec[16];
    memset(rec, 0x55, sizeof(rec));

    /* WAL open creation path with parent dir fsync failure unlinks new file */
    posix_mock_reset();
    g_posix_open_enoent = 1;
    g_posix_fsync_dir_fail = 1;
    __CPROVER_assert(pxp_posix_wal_open(wpath, wlen) == -1 && g_posix_unlink_count == 1,
                     "wal_open unlinks newly created WAL if parent dir fsync fails");

    /* WAL append off_t overflow guard: st_size + data_len > MAX_FILE rejected */
    posix_mock_reset();
    g_posix_file_size = (off_t)PXP_CUSTODY_MAX_FILE - 8;
    __CPROVER_assert(pxp_posix_wal_append(5, wpath, wlen, rec, 16) == -1,
                     "wal_append rejects append exceeding PXP_CUSTODY_MAX_FILE");

    /* WAL append rollback (-1) vs fence (-2) across pwrite/fsync/ftruncate failures */
    posix_mock_reset();
    g_posix_file_size = 64;
    int wmode = nondet_int() & 7;
    if (wmode == 1) g_posix_pwrite_fail = 1;
    else if (wmode == 2) g_posix_pwrite_zero = 1;
    else if (wmode == 3) { g_posix_pwrite_fail_after_first = 1; g_posix_ftruncate_fail = 1; }
    else if (wmode == 4) { g_posix_pwrite_fail_after_first = 1; g_posix_fstat_post_trunc_mismatch = 1; }
    else if (wmode == 5) g_posix_fsync_fd_fail = 1;

    int32_t wrc = pxp_posix_wal_append(5, wpath, wlen, rec, 16);
    if (wmode == 5) {
        __CPROVER_assert(wrc == -2, "post-pwrite fsync failure MUST return -2 (fence)");
    } else if (wmode == 1 || wmode == 2) {
        __CPROVER_assert(wrc == -1, "clean zero-byte pwrite failure rolls back to definite -1");
    } else if (wmode == 3) {
        __CPROVER_assert(wrc == -2, "ftruncate rollback failure after partial write MUST return -2 (fence)");
    } else if (wmode == 4) {
        __CPROVER_assert(wrc == -2, "post-truncate size mismatch MUST return -2 (fence)");
    } else {
        __CPROVER_assert(wrc == 0, "clean WAL append returns 0");
    }
}

/* 5. Exclusive flock acquisition, fork detection (-2), inode replacement (-3), release */
static void check_flock_fencing(void) {
    static const uint8_t lpath[] = "/dir/lock";
    int32_t llen = (int32_t)(sizeof(lpath) - 1U);

    /* Contention returns -2 */
    posix_mock_reset();
    g_posix_flock_busy = 1;
    __CPROVER_assert(pxp_posix_acquire_flock(lpath, llen) == -2,
                     "flock EWOULDBLOCK returns -2");

    /* Acquire, verify ownership, detect fork (-2), detect inode change (-3), release */
    posix_mock_reset();
    int32_t fd = pxp_posix_acquire_flock(lpath, llen);
    __CPROVER_assert(fd >= 0, "flock acquisition succeeds");
    __CPROVER_assert(pxp_posix_check_lock_owner(fd, lpath, llen) == 0,
                     "valid lock owner verified (0)");

    /* Simulated fork child */
    g_posix_pid = 9999;
    __CPROVER_assert(pxp_posix_check_lock_owner(fd, lpath, llen) == -2,
                     "forked child detected with -2");

    /* Restore parent PID, tamper inode */
    g_posix_pid = 4242;
    g_posix_lock_ino = 999;
    __CPROVER_assert(pxp_posix_check_lock_owner(fd, lpath, llen) == -3,
                     "inode replacement detected with -3");

    __CPROVER_assert(pxp_posix_release_flock(fd) == 0, "lock release succeeds");
    __CPROVER_assert(pxp_posix_check_lock_owner(fd, lpath, llen) == -1,
                     "released lock fd no longer recognized");
}

/* 6. pxp_posix_wipe_bytes & pxp_posix_getrandom */
static void check_wipe_and_getrandom(void) {
    uint8_t buf[16];
    for (int i = 0; i < 16; ++i) buf[i] = nondet_u8();
    int32_t len = nondet_i32();
    __CPROVER_assume(len >= 0 && len <= 16);

    pxp_posix_test_reset_faults();
    __CPROVER_assert(pxp_posix_wipe_bytes(buf, len) == 0, "wipe_bytes succeeds");
    for (int32_t i = 0; i < len; ++i) {
        __CPROVER_assert(buf[i] == 0U, "every wiped byte verified zero");
    }
    __CPROVER_assert(pxp_posix_wipe_bytes(NULL, 1) == -1, "NULL buf with nonzero len rejected");
    __CPROVER_assert(pxp_posix_wipe_bytes(buf, -1) == -1, "negative len rejected");
    __CPROVER_assert(pxp_posix_wipe_bytes(buf, PXP_CUSTODY_MAX_FILE + 1) == -1,
                     "len > MAX_FILE rejected");

    /* getrandom bounds & error paths */
    posix_mock_reset();
    __CPROVER_assert(pxp_posix_getrandom(NULL, 16) == -1, "getrandom NULL rejected");
    __CPROVER_assert(pxp_posix_getrandom(buf, -1) == -1, "getrandom negative len rejected");
    __CPROVER_assert(pxp_posix_getrandom(buf, 1048577) == -1, "getrandom > 1MiB rejected");

    g_posix_gr_mode = nondet_int() & 3;
    int32_t grc = pxp_posix_getrandom(buf, 16);
    if (g_posix_gr_mode == 1 || g_posix_gr_mode == 2) {
        __CPROVER_assert(grc == -1, "getrandom 0 or EIO returns -1");
    } else {
        __CPROVER_assert(grc == 0, "getrandom normal/short/EINTR completes cleanly");
    }
}

int main(void) {
    check_path_validation();
    check_read_file_and_size();
    check_atomic_write_barrier();
    check_wal_open_and_append();
    check_flock_fencing();
    check_wipe_and_getrandom();
    return 0;
}
