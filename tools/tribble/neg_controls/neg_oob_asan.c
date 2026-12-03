/*
 * Tribble Negative Control 1: neg_oob_asan
 *
 * Fail-closed verification that AddressSanitizer (-fsanitize=fuzzer,address,undefined)
 * genuinely traps an out-of-bounds heap write when parsing a Pixels++-framed
 * buffer and exits non-zero with a reproducer artifact.
 */

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static volatile uint8_t g_sink = 0U;

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size < 4U) {
        return 0;
    }
    /* Deliberate heap-buffer-overflow via dynamic index so ASan (not static UBSan) traps */
    if (data[0] == (uint8_t)'P') {
        volatile size_t alloc_len = 8U;
        uint8_t *buf = (uint8_t *)malloc(alloc_len);
        if (!buf) return 0;
        memset(buf, 0, alloc_len);
        volatile size_t oob_idx = alloc_len + (size_t)(data[1] & 0x07U);
        /* Intentional OOB write past heap allocation caught by AddressSanitizer */
        buf[oob_idx] = data[2];
        g_sink ^= buf[oob_idx];
        free(buf);
    }
    return 0;
}
