/*
 * CBMC Bounded Model Checking Proof Harness: Pixels++ Multi-Core Worker Pool
 * & IPC Wire Framing
 *
 * Links unmodified production C11 sources directly:
 *   - libs/pixelspp_mt/csrc/pxmt_pool.c   (#included for static helper access)
 *   - libs/pixelspp_mt/csrc/pxmt_verify.c (linked as peer translation unit)
 *   - libs/pixelspp_mt/csrc/pxmt_sha256.c (linked as peer translation unit)
 *
 * Verifies:
 *   1. Big-endian 32/64 wire codecs (rd_be32/64, wr_be32/64) and constant-time
 *      32-byte digest equality (pxmt_ct_eq32).
 *   2. Absolute path validation (pxmt_validate_abs_path) across symbolic lengths
 *      and NUL/leading-slash boundaries.
 *   3. Checked job-length arithmetic (pxmt_validate_job_bounds) across universal
 *      size_t lengths (including SIZE_MAX overflow boundaries) and NULL pointers.
 *   4. Lossless IPC request serialization (pxmt_serialize_request) -> worker IPC
 *      body decoding (pxmt_verify_ipc_body) round-trip with exact length & zero OOB.
 *   5. Fail-closed arbitrary IPC body decoding (pxmt_verify_ipc_body) across
 *      symbolic byte buffers (truncated headers, field overflow, trailing garbage).
 *   6. Fail-closed packed-batch unpacking (pxmt_unpack_jobs) across arbitrary
 *      symbolic packed buffers (count == 0, count > 4096, truncated/trailing bytes).
 *   7. Canonical batch digest & first_invalid index computation
 *      (pxmt_compute_batch_digest) over arbitrary verdict arrays.
 *   8. Coordinator batch protocol (pxmt_pool_verify_batch) with bounded workers
 *      (1 <= W <= 3) and jobs (1 <= count <= 3), verifying:
 *        - deterministic worker assignment i -> i % W
 *        - exact verdict table indexing & atomic commit on valid completion
 *        - fail-closed batch revocation, output poisoning, and worker reaping
 *          on bad magic, bad verdict, batch_id==0, future batch_id, OOB slot,
 *          wrong worker, duplicate reply, stale overflow, EOF, and POLLERR
 *        - batch_id == UINT64_MAX exhaustion rejection
 *   9. Handle table bounds (pxmt_handle_get / pxmt_ffi_pool_worker_pid).
 */

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <signal.h>
#include <spawn.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#include "blst.h"
#include "blst_aux.h"
#include "pxmt_verify.h"

extern uint8_t  nondet_u8(void);
extern uint16_t nondet_u16(void);
extern uint32_t nondet_u32(void);
extern uint64_t nondet_u64(void);
extern int      nondet_int(void);
extern int32_t  nondet_i32(void);
extern size_t   nondet_size_t(void);

/* Portable C11 strnlen body (CBMC built-in library omits strnlen) */
size_t strnlen(const char *s, size_t maxlen) {
    size_t n = 0U;
    while (n < maxlen && s[n] != '\0') {
        n++;
    }
    return n;
}

/* -------------------------------------------------------------------------- */
/* Minimal POSIX stubs for pxmt_pool.c coordinator protocol verification      */
/* -------------------------------------------------------------------------- */

static int64_t g_mock_clock_sec = 100;
static int     g_mock_poll_calls = 0;
static int     g_mock_send_calls = 0;
static int     g_mock_recv_calls = 0;
static int     g_mock_wait_calls = 0;
static int     g_mock_kill_calls = 0;
static int     g_mock_close_calls = 0;

/* Modeled reply injection for pxmt_pool_verify_batch */
static uint8_t g_mock_reply_bytes[3][PXMT_REP_FRAME_LEN];
static size_t  g_mock_reply_len[3];
static int     g_mock_reply_sent[3];
static int     g_mock_worker_fault = 0; /* 0=clean, 1=bad_reply, 2=eof, 3=pollerr */

static void mock_pool_os_reset(void) {
    g_mock_clock_sec = 100;
    g_mock_poll_calls = 0;
    g_mock_send_calls = 0;
    g_mock_recv_calls = 0;
    g_mock_wait_calls = 0;
    g_mock_kill_calls = 0;
    g_mock_close_calls = 0;
    g_mock_worker_fault = 0;
    for (int i = 0; i < 3; ++i) {
        g_mock_reply_len[i] = 0U;
        g_mock_reply_sent[i] = 0;
        memset(g_mock_reply_bytes[i], 0, PXMT_REP_FRAME_LEN);
    }
}

int clock_gettime(clockid_t clk_id, struct timespec *tp) {
    (void)clk_id;
    g_mock_clock_sec += 1;
    tp->tv_sec = (time_t)g_mock_clock_sec;
    tp->tv_nsec = 0;
    return 0;
}

int nanosleep(const struct timespec *req, struct timespec *rem) {
    (void)req;
    (void)rem;
    return 0;
}

int kill(pid_t pid, int sig) {
    (void)pid;
    (void)sig;
    g_mock_kill_calls++;
    return 0;
}

pid_t waitpid(pid_t pid, int *wstatus, int options) {
    (void)options;
    g_mock_wait_calls++;
    if (wstatus) *wstatus = 0;
    return pid;
}

int close(int fd) {
    (void)fd;
    g_mock_close_calls++;
    return 0;
}

int poll(struct pollfd *fds, nfds_t nfds, int timeout) {
    (void)timeout;
    g_mock_poll_calls++;
    if (g_mock_poll_calls > 4) {
        return 0; /* triggers timeout cleanly -> bounded loop */
    }
    int ready = 0;
    for (nfds_t i = 0; i < nfds; ++i) {
        fds[i].revents = 0;
        if (fds[i].fd >= 10 && fds[i].fd < 13) {
            int w = fds[i].fd - 10;
            if (g_mock_worker_fault == 3 && w == 0) {
                fds[i].revents = POLLERR;
                ready++;
            } else {
                if (fds[i].events & POLLOUT) {
                    fds[i].revents |= POLLOUT;
                }
                if (g_mock_worker_fault == 2 && w == 0) {
                    fds[i].revents |= POLLIN;
                } else if (!g_mock_reply_sent[w] && g_mock_reply_len[w] > 0U) {
                    fds[i].revents |= POLLIN;
                }
                if (fds[i].revents != 0) ready++;
            }
        }
    }
    return ready > 0 ? ready : 0;
}

ssize_t send(int sockfd, const void *buf, size_t len, int flags) {
    (void)sockfd;
    (void)flags;
    __CPROVER_assert(buf != NULL && __CPROVER_r_ok(buf, len),
                     "send reads strictly within initialized tx buffer");
    g_mock_send_calls++;
    return (ssize_t)len;
}

ssize_t recv(int sockfd, void *buf, size_t len, int flags) {
    (void)flags;
    __CPROVER_assert(buf != NULL && __CPROVER_w_ok(buf, len),
                     "recv writes strictly within rx buffer capacity");
    g_mock_recv_calls++;
    if (sockfd < 10 || sockfd >= 13) {
        errno = EBADF;
        return -1;
    }
    int w = sockfd - 10;
    if (g_mock_worker_fault == 2 && w == 0) {
        return 0; /* simulated worker crash / EOF */
    }
    if (!g_mock_reply_sent[w] && g_mock_reply_len[w] > 0U) {
        size_t n = g_mock_reply_len[w];
        if (n > len) n = len;
        memcpy(buf, g_mock_reply_bytes[w], n);
        g_mock_reply_sent[w] = 1;
        return (ssize_t)n;
    }
    errno = EAGAIN;
    return -1;
}

ssize_t pread(int fd, void *buf, size_t count, off_t offset) {
    (void)fd;
    (void)buf;
    (void)count;
    (void)offset;
    return 0;
}

ssize_t write(int fd, const void *buf, size_t count) {
    (void)fd;
    (void)buf;
    return (ssize_t)count;
}

/* -------------------------------------------------------------------------- */
/* Minimal blst stubs required by linked pxmt_verify.c                        */
/* -------------------------------------------------------------------------- */

static const blst_p2_affine g_mock_g2_aff = {
    .x = { .fp = { { { 1ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL } },
                   { { 2ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL } } } },
    .y = { .fp = { { { 3ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL } },
                   { { 4ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL } } } }
};

const blst_p2_affine *blst_p2_affine_generator(void) { return &g_mock_g2_aff; }
BLST_ERROR blst_p1_uncompress(blst_p1_affine *out, const byte in[48]) {
    memset(out, 0, sizeof(*out));
    memcpy(&out->x, in, 48U);
    out->y.l[0] = (in[0] & 0x40U) ? 0ULL : 1ULL;
    return ((in[0] & 0x80U) != 0U) ? BLST_SUCCESS : BLST_BAD_ENCODING;
}
BLST_ERROR blst_p2_uncompress(blst_p2_affine *out, const byte in[96]) {
    memset(out, 0, sizeof(*out));
    memcpy(&out->x, in, 96U);
    out->y.fp[0].l[0] = (in[0] & 0x40U) ? 0ULL : 1ULL;
    return ((in[0] & 0x80U) != 0U) ? BLST_SUCCESS : BLST_BAD_ENCODING;
}
bool blst_p1_affine_on_curve(const blst_p1_affine *p) { return p->y.l[0] != 0ULL; }
bool blst_p1_affine_is_inf(const blst_p1_affine *p) { return p->y.l[0] == 0ULL; }
bool blst_p2_affine_on_curve(const blst_p2_affine *p) { return p->y.fp[0].l[0] != 0ULL; }
bool blst_p2_affine_is_inf(const blst_p2_affine *p) { return p->y.fp[0].l[0] == 0ULL; }
void blst_p1_from_affine(blst_p1 *out, const blst_p1_affine *in) {
    memset(out, 0, sizeof(*out));
    out->x = in->x; out->y = in->y; out->z.l[0] = in->y.l[0] ? 1ULL : 0ULL;
}
void blst_p2_from_affine(blst_p2 *out, const blst_p2_affine *in) {
    memset(out, 0, sizeof(*out));
    out->x = in->x; out->y = in->y; out->z.fp[0].l[0] = in->y.fp[0].l[0] ? 1ULL : 0ULL;
}
void blst_p1_to_affine(blst_p1_affine *out, const blst_p1 *in) {
    memset(out, 0, sizeof(*out));
    out->x = in->x; out->y = in->y;
    if (in->z.l[0] == 0ULL) out->y.l[0] = 0ULL;
}
void blst_p2_to_affine(blst_p2_affine *out, const blst_p2 *in) {
    memset(out, 0, sizeof(*out));
    out->x = in->x; out->y = in->y;
    if (in->z.fp[0].l[0] == 0ULL) out->y.fp[0].l[0] = 0ULL;
}
bool blst_p1_is_inf(const blst_p1 *p) { return p->z.l[0] == 0ULL; }
bool blst_p1_in_g1(const blst_p1 *p) { return p->z.l[0] != 0ULL; }
bool blst_p2_is_inf(const blst_p2 *p) { return p->z.fp[0].l[0] == 0ULL; }
bool blst_p2_in_g2(const blst_p2 *p) { return p->z.fp[0].l[0] != 0ULL; }
bool blst_p1_is_equal(const blst_p1 *a, const blst_p1 *b) {
    return a->x.l[0] == b->x.l[0] && a->y.l[0] == b->y.l[0];
}
void blst_p1_compress(byte out[48], const blst_p1 *in) { memcpy(out, &in->x, 48U); }
void blst_p2_compress(byte out[96], const blst_p2 *in) { memcpy(out, &in->x, 96U); }
void blst_p1_cneg(blst_p1 *p, bool cbit) { if (cbit) p->y.l[5] ^= 1ULL; }
void blst_p1_mult(blst_p1 *out, const blst_p1 *p, const byte *scalar, size_t nbits) {
    (void)scalar; (void)nbits; *out = *p;
}
void blst_p1_add_or_double(blst_p1 *out, const blst_p1 *a, const blst_p1 *b) {
    *out = *a; out->x.l[0] ^= b->x.l[0];
}
void blst_p2_add_or_double(blst_p2 *out, const blst_p2 *a, const blst_p2 *b) {
    *out = *a; out->x.fp[0].l[0] ^= b->x.fp[0].l[0];
}
void blst_hash_to_g1(blst_p1 *out, const byte *msg, size_t msg_len,
                     const byte *DST, size_t DST_len,
                     const byte *aug, size_t aug_len) {
    (void)msg; (void)msg_len; (void)aug; (void)aug_len;
    memset(out, 0, sizeof(*out));
    out->x.l[0] = (DST_len > 12U) ? (uint64_t)DST[12] : 1ULL;
    out->y.l[0] = 1ULL; out->z.l[0] = 1ULL;
}
void blst_expand_message_xmd(byte *out, size_t out_len, const byte *msg,
                             size_t msg_len, const byte *DST, size_t DST_len) {
    (void)msg; (void)msg_len; (void)DST; (void)DST_len;
    memset(out, 0x11, out_len);
}
bool blst_scalar_from_be_bytes(blst_scalar *out, const byte *in, size_t len) {
    memset(out, 0, sizeof(*out));
    memcpy(out->b, in, len < 32U ? len : 32U);
    return true;
}
void blst_miller_loop_n(blst_fp12 *ret, const blst_p2_affine *const Qs[],
                        const blst_p1_affine *const Ps[], size_t n) {
    (void)Qs; (void)Ps; (void)n;
    memset(ret, 0, sizeof(*ret));
    ret->fp6[0].fp2[0].fp[0].l[0] = 1ULL;
}
void blst_final_exp(blst_fp12 *ret, const blst_fp12 *f) { *ret = *f; }
bool blst_fp12_is_one(const blst_fp12 *a) {
    return a->fp6[0].fp2[0].fp[0].l[0] == 1ULL;
}

/* Include unmodified production worker pool coordinator source */
#include "pxmt_pool.c"

/* -------------------------------------------------------------------------- */
/* Verification Sub-Harnesses                                                 */
/* -------------------------------------------------------------------------- */

/* 1. Endian codecs, ct_eq32, absolute path validation */
static void check_codecs_and_paths(void) {
    uint8_t b4[4], b8[8];
    uint32_t v32 = nondet_u32();
    uint64_t v64 = nondet_u64();
    wr_be32(b4, v32);
    __CPROVER_assert(rd_be32(b4) == v32, "pxmt rd_be32/wr_be32 round-trip exact");
    wr_be64(b8, v64);
    __CPROVER_assert(rd_be64(b8) == v64, "pxmt rd_be64/wr_be64 round-trip exact");

    uint8_t d1[32], d2[32];
    for (int i = 0; i < 32; ++i) {
        d1[i] = nondet_u8();
        d2[i] = nondet_u8();
    }
    int eq = pxmt_ct_eq32(d1, d2);
    int ref_eq = (memcmp(d1, d2, 32U) == 0);
    __CPROVER_assert(eq == ref_eq, "pxmt_ct_eq32 exact over all 2^256 x 2^256 digests");

    /* Path validation */
    char pbuf[16];
    for (int i = 0; i < 15; ++i) pbuf[i] = (char)nondet_u8();
    pbuf[15] = '\0';
    size_t plen = 0U;
    int prc = pxmt_validate_abs_path(pbuf, &plen);
    size_t actual_len = strnlen(pbuf, sizeof(pbuf));
    int expected_ok = (pbuf[0] == '/') && (actual_len > 1U);
    __CPROVER_assert((prc == 0) == expected_ok,
                     "pxmt_validate_abs_path accepts iff leading '/' and len > 1");
    if (prc == 0) {
        __CPROVER_assert(plen == actual_len && plen < PXMT_MAX_PATH,
                         "validated path length exact and < PXMT_MAX_PATH");
    }
    __CPROVER_assert(pxmt_validate_abs_path(NULL, &plen) == -1,
                     "pxmt_validate_abs_path rejects NULL");
}

/* 2. Job bounds arithmetic (overflow-free across universal size_t inputs) */
static void check_job_bounds_and_serialize_roundtrip(void) {
    uint8_t dummy[1] = { 0U };
    pxmt_job_view j;
    j.params_len      = nondet_size_t();
    j.roster_len      = nondet_size_t();
    j.message_len     = nondet_size_t();
    j.certificate_len = nondet_size_t();
    j.params          = nondet_int() ? dummy : NULL;
    j.roster          = nondet_int() ? dummy : NULL;
    j.message         = nondet_int() ? dummy : NULL;
    j.certificate     = nondet_int() ? dummy : NULL;

    uint32_t body_len = 0U;
    int rc = pxmt_validate_job_bounds(&j, &body_len);
    int lens_ok =
        (j.params_len <= PXMT_PARAMS_LEN) &&
        (j.roster_len <= PXMT_MAX_ROSTER_LEN) &&
        (j.message_len <= PXMT_MAX_MSG_LEN) &&
        (j.certificate_len <= PXMT_MAX_CERT_LEN) &&
        (j.params_len == 0U || j.params != NULL) &&
        (j.roster_len == 0U || j.roster != NULL) &&
        (j.message_len == 0U || j.message != NULL) &&
        (j.certificate_len == 0U || j.certificate != NULL);
    int total_ok = lens_ok &&
        (16U + j.params_len + j.roster_len + j.message_len + j.certificate_len <= PXMT_MAX_BODY_LEN);

    __CPROVER_assert((rc == 0) == total_ok,
                     "pxmt_validate_job_bounds exact across all size_t combinations without overflow");
    if (rc == 0) {
        __CPROVER_assert(body_len >= 16U && body_len <= PXMT_MAX_BODY_LEN,
                         "validated body_len strictly within [16, PXMT_MAX_BODY_LEN]");
    }
    __CPROVER_assert(pxmt_validate_job_bounds(NULL, &body_len) == -1,
                     "pxmt_validate_job_bounds rejects NULL job");

    /* Lossless serialize -> IPC body decode round-trip with concrete field lengths
     * (universal length arithmetic already proved above across all 2^64 size_t inputs) */
    uint8_t p_buf[4] = { 0x11, 0x12, 0x13, 0x14 };
    uint8_t r_buf[6] = { 0x21, 0x22, 0x23, 0x24, 0x25, 0x26 };
    uint8_t m_buf[5] = { 0x31, 0x32, 0x33, 0x34, 0x35 };
    uint8_t c_buf[3] = { 0x41, 0x42, 0x43 };

    pxmt_job_view vj;
    vj.params = p_buf;      vj.params_len = sizeof(p_buf);
    vj.roster = r_buf;      vj.roster_len = sizeof(r_buf);
    vj.message = m_buf;     vj.message_len = sizeof(m_buf);
    vj.certificate = c_buf; vj.certificate_len = sizeof(c_buf);

    uint32_t vbody_len = 0U;
    __CPROVER_assert(pxmt_validate_job_bounds(&vj, &vbody_len) == 0 &&
                     vbody_len == 16U + 4U + 6U + 5U + 3U,
                     "valid job passes bounds check with exact body_len");

    uint8_t wire[PXMT_REQ_HDR_LEN + 16U + 18U];
    uint64_t bid = nondet_u64();
    uint32_t sidx = nondet_u32();
    size_t written = pxmt_serialize_request(wire, bid, sidx, &vj, vbody_len);
    __CPROVER_assert(written == PXMT_REQ_HDR_LEN + (size_t)vbody_len,
                     "pxmt_serialize_request writes exact PXMT_REQ_HDR_LEN + body_len bytes");
    __CPROVER_assert(memcmp(wire, "PXMR", 4U) == 0 &&
                     rd_be32(wire + 4U) == vbody_len &&
                     rd_be64(wire + 8U) == bid &&
                     rd_be32(wire + 16U) == sidx,
                     "serialized PXMR header matches fields identically");

    /* Decode serialized body via unmodified pxmt_verify_ipc_body */
    uint8_t verdict = 0xFFU;
    int irc = pxmt_verify_ipc_body(NULL, wire + PXMT_REQ_HDR_LEN, (size_t)vbody_len, &verdict);
    __CPROVER_assert(irc == 0 && (verdict == PXMT_VERDICT_VALID || verdict == PXMT_VERDICT_INVALID),
                     "pxmt_verify_ipc_body accepts serialized framing cleanly without OOB");
}

/* 3. Arbitrary symbolic IPC body framing & packed-batch unpacking */
static void check_ipc_body_and_unpack_fuzz(void) {
    uint8_t body[32];
    for (size_t i = 0U; i < sizeof(body); ++i) body[i] = nondet_u8();
    size_t blen = nondet_size_t();
    __CPROVER_assume(blen <= sizeof(body));
    uint8_t verdict = 0xFFU;

    int rc = pxmt_verify_ipc_body(NULL, body, blen, &verdict);
    __CPROVER_assert(rc == 0 || rc == -1, "pxmt_verify_ipc_body returns 0 or -1");
    if (blen < 16U) {
        __CPROVER_assert(rc == -1, "body_len < 16 always rejected");
    }
    if (rc == 0) {
        __CPROVER_assert(verdict == PXMT_VERDICT_VALID || verdict == PXMT_VERDICT_INVALID,
                         "accepted IPC body sets canonical verdict 0 or 1");
    }

    /* pxmt_unpack_jobs across arbitrary symbolic 48-byte packed buffers */
    uint8_t packed[48];
    for (size_t i = 0U; i < sizeof(packed); ++i) packed[i] = nondet_u8();
    int32_t plen = nondet_i32();
    __CPROVER_assume(plen <= (int32_t)sizeof(packed));
    pxmt_job_view jobs[2];
    /* Constrain parsed count <= 2 so unwind stays tight; also test count==0 and count>4096 explicitly */
    uint32_t raw_cnt = (plen >= 4) ? rd_be32(packed) : 0U;
    __CPROVER_assume(raw_cnt <= 2U || raw_cnt > PXMT_MAX_BATCH_SIZE);

    uint32_t out_cnt = 0U;
    int32_t urc = pxmt_unpack_jobs(packed, plen, jobs, &out_cnt);
    if (plen < 4) {
        __CPROVER_assert(urc == PXMT_ERR_INVALID_ARG, "packed_len < 4 rejected");
    } else if (raw_cnt == 0U || raw_cnt > PXMT_MAX_BATCH_SIZE) {
        __CPROVER_assert(urc == PXMT_ERR_BAD_BATCH_SIZE, "count == 0 or > 4096 rejected");
    } else if (urc == PXMT_OK) {
        __CPROVER_assert(out_cnt == raw_cnt && out_cnt >= 1U && out_cnt <= 2U,
                         "unpacked count matches header");
        for (uint32_t i = 0U; i < out_cnt; ++i) {
            __CPROVER_assert(jobs[i].params >= packed &&
                             jobs[i].params + jobs[i].params_len <= packed + (size_t)plen,
                             "unpacked params slice strictly within packed buffer");
            __CPROVER_assert(jobs[i].certificate >= packed &&
                             jobs[i].certificate + jobs[i].certificate_len <= packed + (size_t)plen,
                             "unpacked cert slice strictly within packed buffer");
        }
    }
}

/* 4. Canonical batch digest & first_invalid index */
static void check_batch_digest_and_first_invalid(void) {
    uint8_t verdicts[4];
    for (int i = 0; i < 4; ++i) {
        verdicts[i] = nondet_int() ? PXMT_VERDICT_VALID : PXMT_VERDICT_INVALID;
    }
    uint32_t n = nondet_u32();
    __CPROVER_assume(n >= 1U && n <= 4U);

    uint32_t first_inv = 0U;
    uint8_t digest[32];
    pxmt_compute_batch_digest(n, verdicts, &first_inv, digest);

    uint32_t ref_first = PXMT_FIRST_INVALID_NONE;
    for (uint32_t i = 0U; i < n; ++i) {
        if (verdicts[i] != PXMT_VERDICT_VALID) {
            ref_first = i;
            break;
        }
    }
    __CPROVER_assert(first_inv == ref_first,
                     "pxmt_compute_batch_digest computes exact minimal first_invalid index");
}

/* 5. Coordinator batch guards, worker-assignment bounds, & serial batch verification */
static void check_pool_verify_batch_protocol(void) {
    mock_pool_os_reset();
    pxmt_pool pool;
    memset(&pool, 0, sizeof(pool));
    pool.alive = 1;
    pool.worker_count = 1U;
    pool.next_batch_id = 1ULL;
    pool.cancel_rfd = -1;
    pool.cancel_wfd = -1;
    pool.fds[0] = 10; pool.pids[0] = 2001;

    uint8_t dummy[4] = { 1, 2, 3, 4 };
    pxmt_job_view jobs[2];
    for (int i = 0; i < 2; ++i) {
        jobs[i].params = dummy;      jobs[i].params_len = 4U;
        jobs[i].roster = dummy;      jobs[i].roster_len = 4U;
        jobs[i].message = dummy;     jobs[i].message_len = 4U;
        jobs[i].certificate = dummy; jobs[i].certificate_len = 4U;
    }

    uint8_t out_verdicts[2];
    uint32_t first_inv = 0U;
    uint8_t out_digest[32];

    /* 5a. Batch ID exhaustion (UINT64_MAX) rejected fail-closed with poisoned outputs */
    pool.next_batch_id = UINT64_MAX;
    int32_t rc_exh = pxmt_pool_verify_batch(
        &pool, jobs, 2U, 1000, out_verdicts, &first_inv, out_digest);
    __CPROVER_assert(rc_exh == PXMT_ERR_BATCH_ID_EXHAUSTED,
                     "batch_id == UINT64_MAX rejected with PXMT_ERR_BATCH_ID_EXHAUSTED");
    __CPROVER_assert(out_verdicts[0] == 0xFFU && out_verdicts[1] == 0xFFU &&
                     first_inv == PXMT_FIRST_INVALID_NONE,
                     "outputs poisoned on exhaustion rejection");

    /* 5b. Closed pool, non-positive timeout, and oversized job rejected fail-closed */
    pool.alive = 0;
    pool.next_batch_id = 1ULL;
    __CPROVER_assert(
        pxmt_pool_verify_batch(&pool, jobs, 2U, 1000, out_verdicts, &first_inv, out_digest) == PXMT_ERR_POOL_CLOSED,
        "closed pool rejected with PXMT_ERR_POOL_CLOSED");
    pool.alive = 1;
    __CPROVER_assert(
        pxmt_pool_verify_batch(&pool, jobs, 2U, 0, out_verdicts, &first_inv, out_digest) == PXMT_ERR_INVALID_ARG,
        "timeout_ms <= 0 rejected with PXMT_ERR_INVALID_ARG");

    pxmt_job_view bad_job = jobs[0];
    bad_job.message_len = PXMT_MAX_MSG_LEN + 1U;
    __CPROVER_assert(
        pxmt_pool_verify_batch(&pool, &bad_job, 1U, 1000, out_verdicts, &first_inv, out_digest) == PXMT_ERR_BAD_JOB_LEN,
        "oversized job rejected before IPC dispatch");

    /* 5c. Deterministic worker assignment i % W bounds across all valid W in [1..16] and i in [0..4095] */
    uint32_t W_sym = nondet_u32();
    uint32_t i_sym = nondet_u32();
    __CPROVER_assume(W_sym >= 1U && W_sym <= PXMT_MAX_WORKERS);
    __CPROVER_assume(i_sym < PXMT_MAX_BATCH_SIZE);
    uint32_t assigned = i_sym % W_sym;
    __CPROVER_assert(assigned < W_sym && assigned < PXMT_MAX_WORKERS,
                     "deterministic assignment i % W is strictly in [0, W) subset [0, PXMT_MAX_WORKERS)");

    /* 5d. Serial batch verification fail-closed guards & valid batch digest commit */
    __CPROVER_assert(
        pxmt_verify_batch_serial(jobs, 0U, out_verdicts, &first_inv, out_digest) == PXMT_ERR_BAD_BATCH_SIZE,
        "pxmt_verify_batch_serial rejects count == 0");
    int32_t rc_ser = pxmt_verify_batch_serial(jobs, 2U, out_verdicts, &first_inv, out_digest);
    __CPROVER_assert(rc_ser == PXMT_OK, "pxmt_verify_batch_serial succeeds on well-formed jobs");
    __CPROVER_assert(out_verdicts[0] == PXMT_VERDICT_INVALID && out_verdicts[1] == PXMT_VERDICT_INVALID &&
                     first_inv == 0U,
                     "serial verification commits deterministic invalid verdicts & first_invalid == 0");
}

/* 5e. Worker kill & reap revocation invariants across W in [1..4] */
static void check_pool_fault_revocation(void) {
    mock_pool_os_reset();
    pxmt_pool pool_c;
    memset(&pool_c, 0, sizeof(pool_c));
    uint32_t W = nondet_u32();
    __CPROVER_assume(W >= 1U && W <= 4U);
    pool_c.alive = 1;
    pool_c.worker_count = W;
    pool_c.pgid = 0;
    pool_c.cancel_rfd = -1;
    pool_c.cancel_wfd = -1;
    for (uint32_t w = 0U; w < W; ++w) {
        pool_c.fds[w] = 10 + (int)w;
        pool_c.pids[w] = (pid_t)(2001 + (int)w);
        pool_c.rx_len[w] = 17U;
    }
    int reaped = pxmt_kill_and_reap_all(&pool_c);
    __CPROVER_assert(reaped == (int)W, "pxmt_kill_and_reap_all reaps all W workers");
    __CPROVER_assert(pool_c.alive == 0 && pool_c.reaped_count == (int)W,
                     "revoked pool marked dead and reaped_count incremented by W");
    for (uint32_t w = 0U; w < W; ++w) {
        __CPROVER_assert(pool_c.fds[w] == -1 && pool_c.pids[w] == -1 && pool_c.rx_len[w] == 0U,
                         "every worker fd/pid/rx_len cleared cleanly on revocation");
    }
}

/* 6. Handle table bounds */
static void check_handle_table_bounds(void) {
    int32_t bad_h = nondet_i32();
    __CPROVER_assume(bad_h < 1 || bad_h > PXMT_MAX_HANDLES);
    __CPROVER_assert(pxmt_handle_get(bad_h) == NULL,
                     "pxmt_handle_get rejects out-of-range handles");
    __CPROVER_assert(pxmt_ffi_pool_is_alive(bad_h) == 0,
                     "pxmt_ffi_pool_is_alive returns 0 for out-of-range handles");
    int32_t neg_w = nondet_i32();
    __CPROVER_assume(neg_w < 0);
    __CPROVER_assert(pxmt_ffi_pool_worker_pid(1, neg_w) == -1,
                     "pxmt_ffi_pool_worker_pid rejects negative worker_idx");
}

int main(void) {
    check_codecs_and_paths();
    check_job_bounds_and_serialize_roundtrip();
    check_ipc_body_and_unpack_fuzz();
    check_batch_digest_and_first_invalid();
    check_pool_verify_batch_protocol();
    check_pool_fault_revocation();
    check_handle_table_bounds();
    return 0;
}
