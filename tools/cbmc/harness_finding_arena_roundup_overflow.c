/*
 * CBMC Real-Bug Reproducer: Finding F-01 (LOW — Intermediate Unsigned Overflow)
 *
 * Target: libs/pixelspp_ffi/csrc/pixelspp_custody_ffi.c:197 (pxp_round_up_checked)
 *
 * Production code checks:
 *   if (raw > SIZE_MAX - (page_size - 1U)) return 0;
 *   *out = (raw + page_size - 1U) & ~(page_size - 1U);
 *
 * Because '+' and '-' associate left-to-right in C11, `(raw + page_size - 1U)`
 * evaluates as `(raw + page_size) - 1U`. At `raw == SIZE_MAX - (page_size - 1U)`
 * (e.g. `0xFFFFFFFFFFFFF000ULL` for page_size == 4096), `raw + page_size` wraps
 * past `SIZE_MAX` to `0`, and `0 - 1U` wraps back to `SIZE_MAX`.
 *
 * Writing `(raw + (page_size - 1U)) & ~(page_size - 1U)` eliminates both
 * intermediate unsigned overflows completely.
 *
 * Expected CBMC result with --unsigned-overflow-check: VERIFICATION FAILED (exit 10)
 * at pixelspp_custody_ffi.c:197.
 */

#include <stddef.h>
#include <stdint.h>

extern size_t nondet_size_t(void);

#include "pixelspp_custody_ffi.c"

int main(void) {
    size_t raw = nondet_size_t();
    size_t out = 0U;
    (void)pxp_round_up_checked(raw, 4096U, &out);
    return 0;
}
