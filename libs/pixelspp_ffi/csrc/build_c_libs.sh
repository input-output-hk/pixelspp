#!/usr/bin/env bash
set -euo pipefail

CSRC_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
FFI_DIR="$(cd "${CSRC_DIR}/.." && pwd)"
BLST_DIR="${FFI_DIR}/vendor_blst"
BUILD_DIR="${FFI_DIR}/build"

mkdir -p "${BUILD_DIR}"

CC="${CC:-gcc}"
COMMON_CFLAGS=(-std=c11 -O2 -Wall -Wextra -Werror -Wpedantic -fstack-protector-strong -D_FORTIFY_SOURCE=2 -fPIC -ffunction-sections -fdata-sections -I"${CSRC_DIR}" -I"${BLST_DIR}/include")

# 1. Build public closure object & archive (ZERO custody/secret headers or symbols)
"${CC}" "${COMMON_CFLAGS[@]}" -c "${CSRC_DIR}/pixelspp_pub.c" -o "${BUILD_DIR}/pixelspp_pub.o"
rm -f "${BUILD_DIR}/libpixelspp_pub.a"
ar rcsD "${BUILD_DIR}/libpixelspp_pub.a" "${BUILD_DIR}/pixelspp_pub.o"

# 2. Build custody closure object & archive (production: NO PXP_TEST_HOOKS, NO raw fork)
"${CC}" "${COMMON_CFLAGS[@]}" -c "${CSRC_DIR}/pixelspp_custody_ffi.c" -o "${BUILD_DIR}/pixelspp_custody_ffi.o"
rm -f "${BUILD_DIR}/libpixelspp_custody.a"
ar rcsD "${BUILD_DIR}/libpixelspp_custody.a" "${BUILD_DIR}/pixelspp_custody_ffi.o"

# 3. Link verify-only probe binary with --gc-sections
"${CC}" "${COMMON_CFLAGS[@]}" "${CSRC_DIR}/verify_only_probe.c" \
    "${BUILD_DIR}/libpixelspp_pub.a" "${BLST_DIR}/libblst.a" \
    -Wl,--gc-sections -o "${BUILD_DIR}/verify_only_probe"

# 4. Run nm -a zero-secret symbol audits
FORBIDDEN_PUB_RE='(pxp_custody|pxp_arena|pxp_csprng|pxp_secure_zero|pxp_call_on_stack|blst_keygen|blst_sk_to_pk|blst_sign_pk|blst_fp12_inverse|\bmmap\b|\bmlock\b|\bmunlock\b|\bmadvise\b|\bgetrandom\b|\bfork\b|pthread_atfork|explicit_bzero)'
FORBIDDEN_CUSTODY_RE='(blst_keygen|blst_sk_to_pk|blst_sign_pk|blst_fp12_inverse|\bfork\b|pxp_custody_sign_direct|pxp_custody_punc_tag|pxp_custody_test_)'

NM_PUB_OBJ="$(nm -a "${BUILD_DIR}/pixelspp_pub.o")"
NM_PUB_BIN="$(nm -a "${BUILD_DIR}/verify_only_probe")"
NM_CUSTODY_OBJ="$(nm -a "${BUILD_DIR}/pixelspp_custody_ffi.o")"

PUB_OBJ_HITS="$(printf '%s\n' "${NM_PUB_OBJ}" | grep -E "${FORBIDDEN_PUB_RE}" || true)"
PUB_BIN_HITS="$(printf '%s\n' "${NM_PUB_BIN}" | grep -E "${FORBIDDEN_PUB_RE}" || true)"
CUSTODY_OBJ_HITS="$(printf '%s\n' "${NM_CUSTODY_OBJ}" | grep -E "${FORBIDDEN_CUSTODY_RE}" || true)"

if [ -n "${PUB_OBJ_HITS}" ]; then
    echo "FAIL: forbidden symbols in pixelspp_pub.o:" >&2
    printf '%s\n' "${PUB_OBJ_HITS}" >&2
    exit 1
fi
if [ -n "${PUB_BIN_HITS}" ]; then
    echo "FAIL: forbidden symbols in verify_only_probe:" >&2
    printf '%s\n' "${PUB_BIN_HITS}" >&2
    exit 1
fi
if [ -n "${CUSTODY_OBJ_HITS}" ]; then
    echo "FAIL: forbidden symbols in pixelspp_custody_ffi.o:" >&2
    printf '%s\n' "${CUSTODY_OBJ_HITS}" >&2
    exit 1
fi

echo "BUILD_AND_NM_AUDIT_OK pub_obj_forbidden=0 verify_probe_forbidden=0 custody_forbidden=0"
sha256sum "${BUILD_DIR}/libpixelspp_pub.a" "${BUILD_DIR}/libpixelspp_custody.a" "${BUILD_DIR}/verify_only_probe"
