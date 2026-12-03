/*
 * Tribble Negative Control 2: neg_ubsan_overflow
 *
 * Fail-closed verification that UndefinedBehaviorSanitizer
 * (-fsanitize=fuzzer,address,undefined -fno-sanitize-recover=undefined)
 * genuinely traps signed integer overflow when parsing a fuzzer length field
 * and exits non-zero with a reproducer artifact.
 */

#include <limits.h>
#include <stdint.h>
#include <stddef.h>

static volatile int32_t g_sink = 0;

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size < 2U) {
        return 0;
    }
    /* Deliberate signed 32-bit integer overflow when byte 0 matches trigger */
    if (data[0] == (uint8_t)'U' || size >= 4U) {
        int32_t base = INT32_MAX - 2;
        int32_t delta = (int32_t)(data[1] | 0x04U);
        /* Guaranteed signed overflow: (INT32_MAX - 2) + (>= 4) > INT32_MAX */
        int32_t bad = base + delta;
        g_sink ^= bad;
    }
    return 0;
}
