#!/usr/bin/env bash
set -euo pipefail

CSRC_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
FFI_DIR="$(cd "${CSRC_DIR}/.." && pwd)"
BLST_DIR="${FFI_DIR}/vendor_blst"
BUILD_DIR="${FFI_DIR}/build"

mkdir -p "${BUILD_DIR}"

echo "--- Compiling & running native test binary (guarded stack trampoline + PROT_NONE + fork SIGSEGV canary) ---"
gcc -std=c11 -O2 -Wall -Wextra -Werror -fstack-protector-strong -D_FORTIFY_SOURCE=2 -DPXP_TEST_HOOKS=1 \
    -I"${CSRC_DIR}" -I"${BLST_DIR}/include" \
    "${CSRC_DIR}/test_pixelspp.c" "${CSRC_DIR}/pixelspp_pub.c" "${CSRC_DIR}/pixelspp_custody_ffi.c" \
    "${BLST_DIR}/libblst.a" -pthread -lm -o "${BUILD_DIR}/test_pixelspp_native"
"${BUILD_DIR}/test_pixelspp_native"

echo "--- Compiling & running ASan+UBSan test binary ---"
gcc -std=c11 -O1 -g -Wall -Wextra -Werror -fstack-protector-strong -D_FORTIFY_SOURCE=2 -DPXP_TEST_HOOKS=1 \
    -fsanitize=address,undefined -fno-omit-frame-pointer \
    -I"${CSRC_DIR}" -I"${BLST_DIR}/include" \
    "${CSRC_DIR}/test_pixelspp.c" "${CSRC_DIR}/pixelspp_pub.c" "${CSRC_DIR}/pixelspp_custody_ffi.c" \
    "${BLST_DIR}/libblst.a" -pthread -lm -o "${BUILD_DIR}/test_pixelspp_asan"
ASAN_OPTIONS=detect_leaks=1:abort_on_error=1 \
UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 \
    "${BUILD_DIR}/test_pixelspp_asan"

echo "--- Compiling benchmark binary (verifying PXP_TEST_HOOKS bench build) ---"
gcc -std=c11 -O2 -Wall -Wextra -Werror -fstack-protector-strong -D_FORTIFY_SOURCE=2 -DPXP_TEST_HOOKS=1 \
    -I"${CSRC_DIR}" -I"${BLST_DIR}/include" \
    "${CSRC_DIR}/bench_pixelspp.c" "${CSRC_DIR}/pixelspp_pub.c" "${CSRC_DIR}/pixelspp_custody_ffi.c" \
    "${BLST_DIR}/libblst.a" -pthread -lm -o "${BUILD_DIR}/bench_pixelspp"
