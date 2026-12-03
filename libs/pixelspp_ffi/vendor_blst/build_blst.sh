#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CARGO_HOME_EFF="${CARGO_HOME:-${HOME}/.cargo}"
AUTO_BLST_SRC="$(find "${CARGO_HOME_EFF}/registry/src" -maxdepth 3 -type d -path '*/blst-0.3.17/blst' 2>/dev/null | head -n 1 || true)"
BLST_SRC="${BLST_SRC:-${BLST_SRC_DIR:-${AUTO_BLST_SRC}}}"
OUT_DIR="${SCRIPT_DIR}"
OBJ_DIR="${OUT_DIR}/obj"
INC_DIR="${OUT_DIR}/include"

if [ ! -f "${BLST_SRC}/src/server.c" ] || [ ! -f "${BLST_SRC}/build/assembly.S" ]; then
    echo "ERROR: blst v0.3.17 source not found at ${BLST_SRC}" >&2
    exit 1
fi

mkdir -p "${OBJ_DIR}" "${INC_DIR}"

cp "${BLST_SRC}/bindings/blst.h" "${INC_DIR}/blst.h"
cp "${BLST_SRC}/bindings/blst_aux.h" "${INC_DIR}/blst_aux.h"

# Compute deterministic SHA-256 over the entire upstream blst source tree
(
    cd "${BLST_SRC}"
    LC_ALL=C find src build bindings -type f | LC_ALL=C sort | xargs sha256sum
) > "${OUT_DIR}/blst-source-manifest.sha256"
SOURCE_TREE_SHA256="$(sha256sum "${OUT_DIR}/blst-source-manifest.sha256" | awk '{print $1}')"

CC="${CC:-gcc}"
ARCH="$(uname -m)"
CFLAGS=(-O2 -fno-builtin -Wno-unused-function -ffunction-sections -fdata-sections -fPIC -fvisibility=default)

if [ "${ARCH}" = "x86_64" ]; then
    CFLAGS+=(-mno-avx)
    if grep -qw adx /proc/cpuinfo 2>/dev/null; then
        CFLAGS+=(-D__ADX__)
    fi
fi

"${CC}" "${CFLAGS[@]}" -c "${BLST_SRC}/src/server.c" -o "${OBJ_DIR}/server.o"
"${CC}" "${CFLAGS[@]}" -c "${BLST_SRC}/build/assembly.S" -o "${OBJ_DIR}/assembly.o"

rm -f "${OUT_DIR}/libblst.a"
ar rcsD "${OUT_DIR}/libblst.a" "${OBJ_DIR}/server.o" "${OBJ_DIR}/assembly.o"

LIB_SHA256="$(sha256sum "${OUT_DIR}/libblst.a" | awk '{print $1}')"
BLST_H_SHA256="$(sha256sum "${INC_DIR}/blst.h" | awk '{print $1}')"

# Verify mandatory blst symbols are present
NM_OUT="$(nm -g "${OUT_DIR}/libblst.a")"
for sym in blst_p1_in_g1 blst_p2_in_g2 blst_hash_to_g1 blst_pairing_init blst_pairing_finalverify blst_miller_loop_n blst_final_exp blst_expand_message_xmd; do
    if ! printf '%s\n' "${NM_OUT}" | grep -q " T ${sym}$"; then
        echo "ERROR: missing required blst symbol ${sym}" >&2
        exit 1
    fi
done

cat > "${OUT_DIR}/BLST_PROVENANCE.txt" <<EOF
package=blst
version=0.3.17
source_dir=${BLST_SRC}
arch=${ARCH}
compiler=$("${CC}" --version | head -n 1)
cflags=${CFLAGS[*]}
source_tree_sha256=${SOURCE_TREE_SHA256}
blst_h_sha256=${BLST_H_SHA256}
libblst_a_sha256=${LIB_SHA256}
EOF

echo "BLST_BUILD_OK source_tree_sha256=${SOURCE_TREE_SHA256} libblst_a_sha256=${LIB_SHA256}"
