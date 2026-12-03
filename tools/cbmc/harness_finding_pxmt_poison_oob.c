/*
 * CBMC Real-Bug Reproducer: Finding F-02 (HIGH — Buffer Overflow)
 *
 * Target: libs/pixelspp_mt/csrc/pxmt_pool.c:518 (pxmt_pool_verify_batch)
 *         libs/pixelspp_mt/csrc/pxmt_pool.c:817 (pxmt_verify_batch_serial)
 *
 * Both public C API entry points invoke:
 *   pxmt_poison_outputs(out_verdicts, count, out_first_invalid, out_digest);
 * which executes `memset(out_verdicts, 0xFF, count)` BEFORE validating
 * `if (count < 1U || count > PXMT_MAX_BATCH_SIZE) return PXMT_ERR_BAD_BATCH_SIZE;`.
 *
 * Calling either function with a maximum protocol-sized output buffer
 * `uint8_t out_verdicts[PXMT_MAX_BATCH_SIZE]` and an invalid `count > PXMT_MAX_BATCH_SIZE`
 * (e.g. count == 4097) overflows `out_verdicts` by (count - 4096) bytes BEFORE
 * returning PXMT_ERR_BAD_BATCH_SIZE.
 *
 * Expected CBMC result: VERIFICATION FAILED (exit 10) on memset destination
 * writeable bounds check in pxmt_poison_outputs.
 */

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "pxmt_pool.c"

int main(void) {
    static uint8_t out_verdicts[PXMT_MAX_BATCH_SIZE];
    uint32_t first_inv = 0U;
    uint8_t out_digest[32];
    pxmt_job_view dummy_job;
    memset(&dummy_job, 0, sizeof(dummy_job));

    pxmt_pool pool;
    memset(&pool, 0, sizeof(pool));
    pool.alive = 1;
    pool.worker_count = 1U;
    pool.next_batch_id = 1ULL;

    /* Untrusted invalid count == PXMT_MAX_BATCH_SIZE + 1 (4097) passed to both public APIs:
     * MUST fail closed with PXMT_ERR_BAD_BATCH_SIZE without writing past out_verdicts[4095]. */
    int32_t rc_pool = pxmt_pool_verify_batch(
        &pool, &dummy_job, PXMT_MAX_BATCH_SIZE + 1U, 1000,
        out_verdicts, &first_inv, out_digest);
    __CPROVER_assert(rc_pool == PXMT_ERR_BAD_BATCH_SIZE,
                     "pxmt_pool_verify_batch rejects count > PXMT_MAX_BATCH_SIZE");

    int32_t rc_ser = pxmt_verify_batch_serial(
        &dummy_job, PXMT_MAX_BATCH_SIZE + 1U,
        out_verdicts, &first_inv, out_digest);
    __CPROVER_assert(rc_ser == PXMT_ERR_BAD_BATCH_SIZE,
                     "pxmt_verify_batch_serial rejects count > PXMT_MAX_BATCH_SIZE");
    return 0;
}
