#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
echo "=== Pixels++ Master Verification Suite (root: ${ROOT}) ==="

echo "[0/5] Bootstrap pinned blst v0.3.17 and C11 archives"
if [ ! -f "${ROOT}/libs/pixelspp_ffi/vendor_blst/libblst.a" ]; then
  bash "${ROOT}/libs/pixelspp_ffi/vendor_blst/build_blst.sh"
fi
bash "${ROOT}/libs/pixelspp_ffi/csrc/build_c_libs.sh"

echo "[1/5] pixelspp_core (native, wasm, wasm-gc, js)"
(cd "${ROOT}/libs/pixelspp_core" && \
  moon test --target native --deny-warn && \
  moon test --target wasm --deny-warn && \
  moon test --target wasm-gc --deny-warn && \
  moon test --target js --deny-warn)

echo "[2/5] pixelspp_algebra (native, wasm, wasm-gc, js)"
(cd "${ROOT}/libs/pixelspp_algebra" && \
  moon test --target native --deny-warn && \
  moon test --target wasm --deny-warn && \
  moon test --target wasm-gc --deny-warn && \
  moon test --target js --deny-warn)

echo "[3/5] pixelspp_ffi (C11 native + ASan/UBSan + nm-audit + MoonBit native)"
(cd "${ROOT}/libs/pixelspp_ffi/csrc" && bash run_tests.sh)
(cd "${ROOT}/libs/pixelspp_ffi" && moon test --target native --deny-warn)

echo "[4/5] pixelspp_custody (POSIX crash barriers + adversarial tests + native/wasm-gc/js)"
(cd "${ROOT}/libs/pixelspp_custody" && \
  moon test --target native --deny-warn && \
  moon test --target wasm-gc --deny-warn && \
  moon test --target js --deny-warn)

echo "[5/5] pixelspp_mt / pixelspp-mcw (build + nm-audit + C11 + MoonBit pool)"
(cd "${ROOT}/libs/pixelspp_mt/csrc" && make all nm-audit nm-negative-control suite)
(cd "${ROOT}/libs/pixelspp_mt" && \
  moon test --target native --deny-warn && \
  moon test --target wasm-gc --deny-warn && \
  moon test --target js --deny-warn)

echo "=== ALL PIXELS++ VERIFICATION SUITES PASSED ==="
