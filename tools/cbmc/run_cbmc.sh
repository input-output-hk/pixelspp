#!/usr/bin/env bash
set -euo pipefail

# Pixels++ Silverfire Stage 7 — CBMC + Bitwuzla Bounded Model Checking Runner
# Zero-Python executable runner: executes all positive CBMC proofs, mandatory
# 1-bit negative controls (Bitwuzla + CaDiCaL), and confirmed production bug
# reproducers over the unmodified C11 wrappers, emitting a structured JSON
# receipt using Selune Section 8 evidence vocabulary.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"

OUT_PATH="${REPO_ROOT}/receipts/stage7-cbmc-receipt.json"
CBMC_BIN="${CBMC_BIN:-}"
BITWUZLA_BIN="${BITWUZLA_BIN:-}"
MEMORY_MAX="10G"
MEMORY_SWAP_MAX="2G"
KEEP_RAW_JSON=0

usage() {
  cat <<'EOF'
Usage: tools/cbmc/run_cbmc.sh [OPTIONS]

Options:
  --out PATH           Write JSON receipt to PATH
                       (default: receipts/stage7-cbmc-receipt.json)
  --cbmc-bin PATH      Path to cbmc binary (default: PATH or ~/.local/bin/cbmc)
  --bitwuzla-bin PATH  Path to bitwuzla binary (default: PATH or ~/.local/bin/bitwuzla)
  --memory-max SIZE    systemd-run MemoryMax cap per CBMC invocation (default: 10G)
  --help               Show this help message
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --out)
      [[ $# -ge 2 ]] || { echo "error: --out requires PATH" >&2; exit 2; }
      OUT_PATH="$2"
      shift 2
      ;;
    --cbmc-bin)
      [[ $# -ge 2 ]] || { echo "error: --cbmc-bin requires PATH" >&2; exit 2; }
      CBMC_BIN="$2"
      shift 2
      ;;
    --bitwuzla-bin)
      [[ $# -ge 2 ]] || { echo "error: --bitwuzla-bin requires PATH" >&2; exit 2; }
      BITWUZLA_BIN="$2"
      shift 2
      ;;
    --memory-max)
      [[ $# -ge 2 ]] || { echo "error: --memory-max requires SIZE" >&2; exit 2; }
      MEMORY_MAX="$2"
      shift 2
      ;;
    --help|-h)
      usage
      exit 0
      ;;
    *)
      echo "error: unknown argument: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

# Resolve binaries.
if [[ -z "${CBMC_BIN}" ]]; then
  if command -v cbmc >/dev/null 2>&1; then
    CBMC_BIN="$(command -v cbmc)"
  elif [[ -x "${HOME}/.local/bin/cbmc" ]]; then
    CBMC_BIN="${HOME}/.local/bin/cbmc"
  else
    echo "error: cbmc binary not found in PATH or ~/.local/bin/cbmc" >&2
    exit 127
  fi
fi

if [[ -z "${BITWUZLA_BIN}" ]]; then
  if command -v bitwuzla >/dev/null 2>&1; then
    BITWUZLA_BIN="$(command -v bitwuzla)"
  elif [[ -x "${HOME}/.local/bin/bitwuzla" ]]; then
    BITWUZLA_BIN="${HOME}/.local/bin/bitwuzla"
  else
    echo "error: bitwuzla binary not found in PATH or ~/.local/bin/bitwuzla" >&2
    exit 127
  fi
fi

if ! command -v jq >/dev/null 2>&1; then
  echo "error: jq is required to parse CBMC --json-ui output" >&2
  exit 127
fi

export PATH="$(dirname "${BITWUZLA_BIN}"):$(dirname "${CBMC_BIN}"):${PATH}"

# Honor disk governor STOP flag when present.
if [[ -e "/run/user/$(id -u)/disk-governor/STOP" ]]; then
  echo "error: disk-governor STOP flag is active; refusing to run CBMC" >&2
  exit 1
fi

CBMC_VERSION="$("${CBMC_BIN}" --version 2>/dev/null | head -n 1 || echo "unknown")"
BITWUZLA_VERSION="$("${BITWUZLA_BIN}" --version 2>/dev/null | head -n 1 || echo "unknown")"

USE_SYSTEMD_SCOPE=0
if command -v systemd-run >/dev/null 2>&1; then
  if systemd-run --user --scope -p MemoryMax=64M -- true >/dev/null 2>&1; then
    USE_SYSTEMD_SCOPE=1
  fi
fi

TMP_BASE="${TMPDIR:-/tmp}"
WORK_DIR="$(mktemp -d "${TMP_BASE}/pixelspp-cbmc-XXXXXX")"
cleanup() {
  if [[ "${KEEP_RAW_JSON}" -eq 0 && -n "${WORK_DIR:-}" && -d "${WORK_DIR}" ]]; then
    rm -rf "${WORK_DIR:?}"
  fi
}
trap cleanup EXIT

mkdir -p "$(dirname "${OUT_PATH}")"

sha256_of() {
  sha256sum "$1" | awk '{print $1}'
}

run_cbmc_cmd() {
  if [[ "${USE_SYSTEMD_SCOPE}" -eq 1 ]]; then
    systemd-run --user --scope -p "MemoryMax=${MEMORY_MAX}" -p "MemorySwapMax=${MEMORY_SWAP_MAX}" -- "$@"
  else
    "$@"
  fi
}

HARNESS_JSON_LINES="${WORK_DIR}/proof_units.jsonl"
: > "${HARNESS_JSON_LINES}"

POSITIVE_TOTAL=0
POSITIVE_PASSED=0
NEG_CONTROL_TOTAL=0
NEG_CONTROL_REFUTED=0
FINDING_TOTAL=0
FINDING_CONFIRMED=0
TOTAL_PROPS_PROVED=0
TOTAL_UNWIND_ASSERTIONS=0
TOTAL_UNWIND_FAILS=0
TOTAL_ELAPSED_MS=0

BITWUZLA_POS_UNITS=0
BITWUZLA_POS_PROPS=0
BITWUZLA_NEG_UNITS=0
CADICAL_POS_UNITS=0
CADICAL_POS_PROPS=0
CADICAL_NEG_UNITS=0

# run_unit NAME KIND HARNESS_REL EXTRA_C_CSV TARGET_SOURCES_CSV EXPECTED_FAIL_RE SOLVER [CBMC_FLAGS...]
# KIND: "positive" | "negative_control" | "finding"
run_unit() {
  local name="$1"
  local kind="$2"
  local rel_file="$3"
  local extra_c_csv="$4"
  local target_sources_csv="$5"
  local expected_fail_re="$6"
  local solver_choice="$7"
  shift 7
  local extra_flags=("$@")

  local abs_file="${REPO_ROOT}/${rel_file}"
  local raw_json="${WORK_DIR}/${name}.json"
  local raw_err="${WORK_DIR}/${name}.err"
  local solver_args=()
  local c_inputs=("${abs_file}")

  if [[ -n "${extra_c_csv}" ]]; then
    local IFS=','
    for ec in ${extra_c_csv}; do
      c_inputs+=("${REPO_ROOT}/${ec}")
    done
  fi

  if [[ "${solver_choice}" == "bitwuzla" ]]; then
    solver_args=(--bitwuzla)
  else
    solver_choice="cadical"
    solver_args=(--sat-solver cadical)
  fi

  local full_args=("${extra_flags[@]}" "${solver_args[@]}" --json-ui "${c_inputs[@]}")
  local t0 t1 rc elapsed_ms
  t0="$(date +%s%3N)"
  set +e
  run_cbmc_cmd "${CBMC_BIN}" "${full_args[@]}" > "${raw_json}" 2> "${raw_err}"
  rc=$?
  set -e
  t1="$(date +%s%3N)"
  elapsed_ms=$((t1 - t0))
  TOTAL_ELAPSED_MS=$((TOTAL_ELAPSED_MS + elapsed_ms))

  local cprover_status="error"
  local props_total=0
  local props_passed=0
  local props_failed=0
  local unwind_total=0
  local unwind_fails=0
  local matched_fail="false"
  local failed_samples_json="[]"

  if jq -e 'type == "array"' "${raw_json}" >/dev/null 2>&1; then
    cprover_status="$(jq -r '[ .[] | select(.cProverStatus != null) | .cProverStatus ] | last // "error"' "${raw_json}")"
    props_total="$(jq -r '[ .[] | select(.result != null) | .result[] ] | length' "${raw_json}")"
    props_passed="$(jq -r '[ .[] | select(.result != null) | .result[] | select(.status == "SUCCESS") ] | length' "${raw_json}")"
    props_failed="$(jq -r '[ .[] | select(.result != null) | .result[] | select(.status == "FAILURE") ] | length' "${raw_json}")"
    unwind_total="$(jq -r '[ .[] | select(.result != null) | .result[] | select(.property | test("unwind")) ] | length' "${raw_json}")"
    unwind_fails="$(jq -r '[ .[] | select(.result != null) | .result[] | select(.status == "FAILURE" and (.property | test("unwind"))) ] | length' "${raw_json}")"
    failed_samples_json="$(jq -c '[ .[] | select(.result != null) | .result[] | select(.status == "FAILURE") | {property, description} ] | .[:6]' "${raw_json}")"
    if [[ -n "${expected_fail_re}" ]]; then
      if jq -e --arg re "${expected_fail_re}" \
        '[ .[] | select(.result != null) | .result[] | select(.status == "FAILURE" and ((.description | test($re)) or (.property | test($re)))) ] | length > 0' \
        "${raw_json}" >/dev/null 2>&1; then
        matched_fail="true"
      fi
    fi
  fi

  local unit_ok="false"
  local evidence_status="failed"

  if [[ "${kind}" == "positive" ]]; then
    POSITIVE_TOTAL=$((POSITIVE_TOTAL + 1))
    if [[ "${rc}" -eq 0 && "${cprover_status}" == "success" && "${props_failed}" -eq 0 && "${unwind_fails}" -eq 0 && "${props_total}" -gt 0 ]]; then
      unit_ok="true"
      evidence_status="proved"
      POSITIVE_PASSED=$((POSITIVE_PASSED + 1))
      TOTAL_PROPS_PROVED=$((TOTAL_PROPS_PROVED + props_passed))
      if [[ "${solver_choice}" == "bitwuzla" ]]; then
        BITWUZLA_POS_UNITS=$((BITWUZLA_POS_UNITS + 1))
        BITWUZLA_POS_PROPS=$((BITWUZLA_POS_PROPS + props_passed))
      else
        CADICAL_POS_UNITS=$((CADICAL_POS_UNITS + 1))
        CADICAL_POS_PROPS=$((CADICAL_POS_PROPS + props_passed))
      fi
    fi
  elif [[ "${kind}" == "negative_control" ]]; then
    NEG_CONTROL_TOTAL=$((NEG_CONTROL_TOTAL + 1))
    if [[ "${rc}" -eq 10 && "${cprover_status}" == "failure" && "${unwind_fails}" -eq 0 && "${matched_fail}" == "true" ]]; then
      unit_ok="true"
      evidence_status="counterexample"
      NEG_CONTROL_REFUTED=$((NEG_CONTROL_REFUTED + 1))
      if [[ "${solver_choice}" == "bitwuzla" ]]; then
        BITWUZLA_NEG_UNITS=$((BITWUZLA_NEG_UNITS + 1))
      else
        CADICAL_NEG_UNITS=$((CADICAL_NEG_UNITS + 1))
      fi
    fi
  else
    FINDING_TOTAL=$((FINDING_TOTAL + 1))
    if [[ "${rc}" -eq 10 && "${cprover_status}" == "failure" && "${unwind_fails}" -eq 0 && "${matched_fail}" == "true" ]]; then
      unit_ok="true"
      evidence_status="counterexample"
      FINDING_CONFIRMED=$((FINDING_CONFIRMED + 1))
      if [[ "${solver_choice}" == "bitwuzla" ]]; then
        BITWUZLA_NEG_UNITS=$((BITWUZLA_NEG_UNITS + 1))
      else
        CADICAL_NEG_UNITS=$((CADICAL_NEG_UNITS + 1))
      fi
    fi
  fi

  TOTAL_UNWIND_ASSERTIONS=$((TOTAL_UNWIND_ASSERTIONS + unwind_total))
  TOTAL_UNWIND_FAILS=$((TOTAL_UNWIND_FAILS + unwind_fails))

  local file_sha
  file_sha="$(sha256_of "${abs_file}")"
  local flags_json
  flags_json="$(printf '%s\n' "${extra_flags[@]}" "${solver_args[@]}" --json-ui | jq -R . | jq -s .)"
  local sources_json
  sources_json="$(printf '%s' "${target_sources_csv}" | tr ',' '\n' | jq -R . | jq -s .)"

  jq -n -c \
    --arg name "${name}" \
    --arg kind "${kind}" \
    --arg evidence_status "${evidence_status}" \
    --arg file "${rel_file}" \
    --arg file_sha256 "${file_sha}" \
    --argjson target_sources "${sources_json}" \
    --arg solver "${solver_choice}" \
    --argjson flags "${flags_json}" \
    --argjson exit_code "${rc}" \
    --arg cprover_status "${cprover_status}" \
    --argjson properties_total "${props_total}" \
    --argjson properties_passed "${props_passed}" \
    --argjson properties_failed "${props_failed}" \
    --argjson unwinding_assertions_total "${unwind_total}" \
    --argjson unwinding_failures "${unwind_fails}" \
    --argjson matched_expected_failure "${matched_fail}" \
    --argjson passed_gate "${unit_ok}" \
    --argjson elapsed_ms "${elapsed_ms}" \
    --argjson failed_samples "${failed_samples_json}" \
    '{
      name: $name,
      kind: $kind,
      evidence_status: $evidence_status,
      file: $file,
      file_sha256: $file_sha256,
      target_sources: $target_sources,
      solver: $solver,
      flags: $flags,
      exit_code: $exit_code,
      cprover_status: $cprover_status,
      properties_total: $properties_total,
      properties_passed: $properties_passed,
      properties_failed: $properties_failed,
      unwinding_assertions_total: $unwinding_assertions_total,
      unwinding_failures: $unwinding_failures,
      matched_expected_failure: $matched_expected_failure,
      passed_gate: $passed_gate,
      elapsed_ms: $elapsed_ms,
      failed_samples: $failed_samples
    }' >> "${HARNESS_JSON_LINES}"

  echo "[cbmc] unit=${name} kind=${kind} solver=${solver_choice} status=${evidence_status} props=${props_passed}/${props_total} unwind_ok=$((unwind_total - unwind_fails))/${unwind_total} gate=${unit_ok} elapsed_ms=${elapsed_ms}"
}

INC_FFI=(-I "${REPO_ROOT}/libs/pixelspp_ffi/csrc" -I "${REPO_ROOT}/libs/pixelspp_ffi/vendor_blst/include")
INC_MT=(-I "${REPO_ROOT}/libs/pixelspp_mt/csrc" -I "${REPO_ROOT}/libs/pixelspp_mt/csrc/vendor_blst/include" -I "${REPO_ROOT}/libs/pixelspp_ffi/csrc" -I "${HOME}/.moon/include")
INC_POSIX=(-I "${REPO_ROOT}/libs/pixelspp_custody" -I "${HOME}/.moon/include")

COMMON_CHECKS_WITH_UOV=(
  --c11 --drop-unused-functions --slice-formula
  --bounds-check --pointer-check --pointer-overflow-check
  --signed-overflow-check --unsigned-overflow-check
  --div-by-zero-check --undefined-shift-check
  --unwinding-assertions
)

COMMON_CHECKS_HASH=(
  --c11 --drop-unused-functions --slice-formula
  --bounds-check --pointer-check --pointer-overflow-check
  --signed-overflow-check
  --div-by-zero-check --undefined-shift-check
  --unwinding-assertions
)

# ---------------------------------------------------------------------------
# 1. Custody Arena Layout, Guard Pages, RLIMIT_MEMLOCK, Wipe-Before-Free
#    (libs/pixelspp_ffi/csrc/pixelspp_custody_ffi.c)
# ---------------------------------------------------------------------------
run_unit "pxp_arena_layout" "positive" \
  "tools/cbmc/harness_pxp_arena_layout.c" "" \
  "libs/pixelspp_ffi/csrc/pixelspp_custody_ffi.c,libs/pixelspp_ffi/csrc/pixelspp_custody_ffi.h,libs/pixelspp_ffi/csrc/pixelspp.h" \
  "" "bitwuzla" \
  -D__SANITIZE_ADDRESS__ "${COMMON_CHECKS_WITH_UOV[@]}" \
  --unwind 34 \
  --unwindset pxp_secure_zero.0:577,pxp_volatile_is_all_zero.0:577,pxp_csprng_scalar_nonzero.0:3,pxp_csprng_bytes.0:4,pxp_csprng_bytes.1:4 \
  "${INC_FFI[@]}"

# ---------------------------------------------------------------------------
# 2. Public Wire Parsing, SHA-256 KATs, Unbiased Bloom Math, Setup/Cert/Batch
#    (libs/pixelspp_ffi/csrc/pixelspp_pub.c)
# ---------------------------------------------------------------------------
PUB_SRC="libs/pixelspp_ffi/csrc/pixelspp_pub.c,libs/pixelspp_ffi/csrc/pixelspp_pub.h,libs/pixelspp_ffi/csrc/pixelspp.h"

run_unit "pxp_pub_endian_overlap" "positive" \
  "tools/cbmc/harness_pxp_pub_wire.c" "" "${PUB_SRC}" "" "cadical" \
  "${COMMON_CHECKS_HASH[@]}" --object-bits 10 --function check_endian_and_overlap --unwind 10 "${INC_FFI[@]}"

run_unit "pxp_pub_sha256_kats" "positive" \
  "tools/cbmc/harness_pxp_pub_wire.c" "" "${PUB_SRC}" "" "bitwuzla" \
  "${COMMON_CHECKS_HASH[@]}" --object-bits 10 --function check_sha256_kats_and_bounds \
  --unwind 12 --unwindset check_sha256_kats_and_bounds.0:66,memcmp.0:33,sha256_transform.0:17,sha256_transform.1:49,sha256_transform.2:65,sha256_update.0:4,sha256_final.0:65 \
  "${INC_FFI[@]}"

run_unit "pxp_pub_bloom_math" "positive" \
  "tools/cbmc/harness_pxp_pub_wire.c" "" "${PUB_SRC}" "" "bitwuzla" \
  "${COMMON_CHECKS_HASH[@]}" --object-bits 10 --function check_bloom_math_universal \
  --unwind 12 --unwindset mod_2_256.0:9,sha256_transform.0:17,sha256_transform.1:49,sha256_transform.2:65,sha256_update.0:4,sha256_final.0:65 \
  "${INC_FFI[@]}"

run_unit "pxp_pub_canonical_decoders" "positive" \
  "tools/cbmc/harness_pxp_pub_wire.c" "" "${PUB_SRC}" "" "cadical" \
  "${COMMON_CHECKS_HASH[@]}" --object-bits 10 --function check_canonical_point_decoders \
  --unwind 10 --unwindset memcmp.0:97 \
  "${INC_FFI[@]}"

run_unit "pxp_pub_setup_parsing" "positive" \
  "tools/cbmc/harness_pxp_pub_wire.c" "" "${PUB_SRC}" "" "bitwuzla" \
  "${COMMON_CHECKS_HASH[@]}" --object-bits 10 --function check_setup_parsing \
  --unwind 12 --unwindset memcmp.0:33,sha256_transform.0:17,sha256_transform.1:49,sha256_transform.2:65,sha256_update.0:4,sha256_final.0:65 \
  "${INC_FFI[@]}"

run_unit "pxp_pub_message_framing" "positive" \
  "tools/cbmc/harness_pxp_pub_wire.c" "" "${PUB_SRC}" "" "bitwuzla" \
  "${COMMON_CHECKS_HASH[@]}" --object-bits 10 --function check_message_framing_and_tag \
  --unwind 34 --unwindset memcmp.0:33 \
  "${INC_FFI[@]}"

run_unit "pxp_pub_key_agg_wire" "positive" \
  "tools/cbmc/harness_pxp_pub_wire.c" "" "${PUB_SRC}" "" "bitwuzla" \
  "${COMMON_CHECKS_HASH[@]}" --object-bits 10 --function check_key_agg_wire \
  --unwind 10 \
  "${INC_FFI[@]}"

run_unit "pxp_pub_cert_framing_rejects" "positive" \
  "tools/cbmc/harness_pxp_pub_wire.c" "" "${PUB_SRC}" "" "bitwuzla" \
  "${COMMON_CHECKS_HASH[@]}" --object-bits 10 --function check_cert_framing_rejects \
  --unwind 10 \
  --unwindset memcmp.0:33,blst_expand_message_xmd.0:1,pxp_pub_bloom_eval_one.0:1,pxp_pub_bloom_eval_one.1:1,sha256_transform.0:1,sha256_transform.1:1,sha256_transform.2:1,sha256_update.0:1,sha256_final.0:1,mod_2_256.0:1 \
  "${INC_FFI[@]}"

run_unit "pxp_pub_cert_valid_e2e" "positive" \
  "tools/cbmc/harness_pxp_pub_wire.c" "" "${PUB_SRC}" "" "cadical" \
  "${COMMON_CHECKS_HASH[@]}" --object-bits 10 --function check_cert_valid_end_to_end \
  --unwind 10 \
  --unwindset memcmp.0:97,blst_expand_message_xmd.0:49,pxp_pub_bloom_eval_one.0:9,pxp_pub_bloom_eval_one.1:2,sha256_transform.0:17,sha256_transform.1:49,sha256_transform.2:65,sha256_update.0:6,sha256_final.0:65,mod_2_256.0:9 \
  "${INC_FFI[@]}"

run_unit "pxp_pub_batch_guards" "positive" \
  "tools/cbmc/harness_pxp_pub_wire.c" "" "${PUB_SRC}" "" "bitwuzla" \
  "${COMMON_CHECKS_HASH[@]}" --object-bits 10 --function check_batch_guards_wire \
  --unwind 34 \
  "${INC_FFI[@]}"

# ---------------------------------------------------------------------------
# 3. Multicore Worker Pool Wire Framing, Unpack, Batch Digest & Kill-Reap
#    (libs/pixelspp_mt/csrc/{pxmt_pool.c,pxmt_verify.c,pxmt_sha256.c})
# ---------------------------------------------------------------------------
MT_EXTRA_C="libs/pixelspp_mt/csrc/pxmt_verify.c,libs/pixelspp_mt/csrc/pxmt_sha256.c"
MT_SRC="libs/pixelspp_mt/csrc/pxmt_pool.c,libs/pixelspp_mt/csrc/pxmt_pool.h,libs/pixelspp_mt/csrc/pxmt_verify.c,libs/pixelspp_mt/csrc/pxmt_verify.h,libs/pixelspp_mt/csrc/pxmt_sha256.c,libs/pixelspp_mt/csrc/pxmt_sha256.h"

run_unit "pxmt_codecs_paths" "positive" \
  "tools/cbmc/harness_pxmt_frame_pool.c" "${MT_EXTRA_C}" "${MT_SRC}" "" "cadical" \
  "${COMMON_CHECKS_HASH[@]}" --object-bits 10 --function check_codecs_and_paths \
  --unwind 34 --unwindset memcmp.0:33 \
  "${INC_MT[@]}"

run_unit "pxmt_job_bounds_serialize" "positive" \
  "tools/cbmc/harness_pxmt_frame_pool.c" "${MT_EXTRA_C}" "${MT_SRC}" "" "bitwuzla" \
  "${COMMON_CHECKS_HASH[@]}" --object-bits 10 --function check_job_bounds_and_serialize_roundtrip \
  --unwind 12 --unwindset memcmp.0:5 \
  "${INC_MT[@]}"

run_unit "pxmt_ipc_unpack_fuzz" "positive" \
  "tools/cbmc/harness_pxmt_frame_pool.c" "${MT_EXTRA_C}" "${MT_SRC}" "" "bitwuzla" \
  "${COMMON_CHECKS_HASH[@]}" --object-bits 10 --function check_ipc_body_and_unpack_fuzz \
  --unwind 50 --unwindset memcmp.0:5 \
  "${INC_MT[@]}"

run_unit "pxmt_batch_digest" "positive" \
  "tools/cbmc/harness_pxmt_frame_pool.c" "${MT_EXTRA_C}" "${MT_SRC}" "" "cadical" \
  "${COMMON_CHECKS_HASH[@]}" --object-bits 10 --function check_batch_digest_and_first_invalid \
  --unwind 10 --unwindset pxmt_sha256_compress.0:17,pxmt_sha256_compress.1:49,pxmt_sha256_compress.2:65,pxmt_sha256_update.0:4,pxmt_sha256_final.0:65 \
  "${INC_MT[@]}"

run_unit "pxmt_pool_guards_serial" "positive" \
  "tools/cbmc/harness_pxmt_frame_pool.c" "${MT_EXTRA_C}" "${MT_SRC}" "" "bitwuzla" \
  "${COMMON_CHECKS_HASH[@]}" --object-bits 10 --function check_pool_verify_batch_protocol \
  --unwind 4 \
  --unwindset mock_pool_os_reset.0:4,memcmp.0:5,pxmt_cache_destroy.0:9,pxmt_pool_verify_batch.1:1,pxmt_pool_verify_batch.2:1,pxmt_pool_verify_batch.3:1,pxmt_pool_verify_batch.4:1,pxmt_pool_verify_batch.5:1,pxmt_pool_verify_batch.6:1,pxmt_pool_verify_batch.7:1,pxmt_pool_verify_batch.8:1,pxmt_pool_verify_batch.9:1,pxmt_pool_verify_batch.10:1,pxmt_pool_verify_batch.11:1,pxmt_pool_verify_batch.12:1,pxmt_pool_verify_batch.13:1,pxmt_pool_verify_batch.14:1,pxmt_sha256_compress.0:17,pxmt_sha256_compress.1:49,pxmt_sha256_compress.2:65,pxmt_sha256_update.0:4,pxmt_sha256_final.0:65 \
  "${INC_MT[@]}"

run_unit "pxmt_pool_kill_reap" "positive" \
  "tools/cbmc/harness_pxmt_frame_pool.c" "${MT_EXTRA_C}" "${MT_SRC}" "" "cadical" \
  "${COMMON_CHECKS_HASH[@]}" --object-bits 10 --function check_pool_fault_revocation \
  --unwind 6 \
  "${INC_MT[@]}"

run_unit "pxmt_handle_table" "positive" \
  "tools/cbmc/harness_pxmt_frame_pool.c" "${MT_EXTRA_C}" "${MT_SRC}" "" "cadical" \
  "${COMMON_CHECKS_HASH[@]}" --object-bits 10 --function check_handle_table_bounds \
  --unwind 10 \
  "${INC_MT[@]}"

# ---------------------------------------------------------------------------
# 4. Custody POSIX Durability, Path Validation (O_NOFOLLOW), WAL & Flock
#    (libs/pixelspp_custody/pxp_custody_posix.c)
# ---------------------------------------------------------------------------
POSIX_SRC="libs/pixelspp_custody/pxp_custody_posix.c"

run_unit "pxp_posix_path_validation" "positive" \
  "tools/cbmc/harness_pxp_custody_posix.c" "" "${POSIX_SRC}" "" "bitwuzla" \
  "${COMMON_CHECKS_WITH_UOV[@]}" --object-bits 10 --function check_path_validation \
  --unwind 18 --unwindset copy_cpath.3:10,check_no_symlink_path.0:10,strlen.0:20 \
  "${INC_POSIX[@]}"

run_unit "pxp_posix_read_file_size" "positive" \
  "tools/cbmc/harness_pxp_custody_posix.c" "" "${POSIX_SRC}" "" "bitwuzla" \
  "${COMMON_CHECKS_WITH_UOV[@]}" --object-bits 10 --function check_read_file_and_size \
  --unwind 18 --unwindset copy_cpath.3:10,check_no_symlink_path.0:26,pxp_posix_read_file.0:8,read.0:33,strlen.0:28 \
  "${INC_POSIX[@]}"

run_unit "pxp_posix_atomic_write" "positive" \
  "tools/cbmc/harness_pxp_custody_posix.c" "" "${POSIX_SRC}" "" "bitwuzla" \
  "${COMMON_CHECKS_WITH_UOV[@]}" --object-bits 10 --function check_atomic_write_barrier \
  --unwind 18 --unwindset copy_cpath.3:10,check_no_symlink_path.0:26,strlen.0:28 \
  "${INC_POSIX[@]}"

run_unit "pxp_posix_wal_append" "positive" \
  "tools/cbmc/harness_pxp_custody_posix.c" "" "${POSIX_SRC}" "" "bitwuzla" \
  "${COMMON_CHECKS_WITH_UOV[@]}" --object-bits 10 --function check_wal_open_and_append \
  --unwind 18 --unwindset copy_cpath.3:10,check_no_symlink_path.0:26,strlen.0:28 \
  "${INC_POSIX[@]}"

run_unit "pxp_posix_flock_fencing" "positive" \
  "tools/cbmc/harness_pxp_custody_posix.c" "" "${POSIX_SRC}" "" "bitwuzla" \
  "${COMMON_CHECKS_WITH_UOV[@]}" --object-bits 10 --function check_flock_fencing \
  --unwind 18 --unwindset copy_cpath.3:10,check_no_symlink_path.0:26,pxp_posix_acquire_flock.0:257,pxp_posix_check_lock_owner.0:257,pxp_posix_release_flock.0:257,strlen.0:28 \
  "${INC_POSIX[@]}"

run_unit "pxp_posix_wipe_getrandom" "positive" \
  "tools/cbmc/harness_pxp_custody_posix.c" "" "${POSIX_SRC}" "" "bitwuzla" \
  "${COMMON_CHECKS_WITH_UOV[@]}" --object-bits 10 --function check_wipe_and_getrandom \
  --unwind 40 \
  "${INC_POSIX[@]}"

# ---------------------------------------------------------------------------
# 5. Mandatory 1-Bit Negative Controls (Bitwuzla + CaDiCaL)
# ---------------------------------------------------------------------------
run_unit "neg_control_bitwuzla" "negative_control" \
  "tools/cbmc/harness_neg_control.c" "" "libs/pixelspp_ffi/csrc/pixelspp_pub.c" \
  "NEG_CONTROL_EXPECTED_FAILURE" "bitwuzla" \
  "${COMMON_CHECKS_HASH[@]}" --unwind 10 "${INC_FFI[@]}"

run_unit "neg_control_cadical" "negative_control" \
  "tools/cbmc/harness_neg_control.c" "" "libs/pixelspp_ffi/csrc/pixelspp_pub.c" \
  "NEG_CONTROL_EXPECTED_FAILURE" "cadical" \
  "${COMMON_CHECKS_HASH[@]}" --unwind 10 "${INC_FFI[@]}"

# ---------------------------------------------------------------------------
# 6. Confirmed Real C11 Production Bug Reproducers (Counterexamples)
# ---------------------------------------------------------------------------
run_unit "finding_f01_pxmt_poison_oob" "finding" \
  "tools/cbmc/harness_finding_pxmt_poison_oob.c" "" \
  "libs/pixelspp_mt/csrc/pxmt_pool.c,libs/pixelspp_mt/csrc/pxmt_pool.h" \
  "memset destination region writeable|W_OK" "cadical" \
  --c11 --drop-unused-functions --bounds-check --pointer-check --pointer-overflow-check \
  --signed-overflow-check --div-by-zero-check --undefined-shift-check \
  --unwind 4 --unwinding-assertions \
  "${INC_MT[@]}"

run_unit "finding_f02_arena_roundup_overflow" "finding" \
  "tools/cbmc/harness_finding_arena_roundup_overflow.c" "" \
  "libs/pixelspp_ffi/csrc/pixelspp_custody_ffi.c,libs/pixelspp_ffi/csrc/pixelspp_custody_ffi.h" \
  "arithmetic overflow on unsigned" "bitwuzla" \
  -D__SANITIZE_ADDRESS__ --c11 --drop-unused-functions \
  --bounds-check --pointer-check --signed-overflow-check --unsigned-overflow-check \
  --div-by-zero-check --undefined-shift-check \
  --unwind 4 --unwinding-assertions \
  "${INC_FFI[@]}"

# ---------------------------------------------------------------------------
# Aggregate verdict & emit structured JSON receipt
# ---------------------------------------------------------------------------
OVERALL_VERDICT="PASS"
FINAL_RC=0
if [[ "${POSITIVE_PASSED}" -ne "${POSITIVE_TOTAL}" \
   || "${NEG_CONTROL_REFUTED}" -ne "${NEG_CONTROL_TOTAL}" \
   || "${FINDING_CONFIRMED}" -ne "${FINDING_TOTAL}" \
   || "${TOTAL_UNWIND_FAILS}" -ne 0 ]]; then
  OVERALL_VERDICT="FAIL"
  FINAL_RC=1
fi

REPO_COMMIT="$(git -C "${REPO_ROOT}" rev-parse HEAD 2>/dev/null || echo "unknown")"
GENERATED_UTC="$(date -u +%Y-%m-%dT%H:%M:%SZ)"
HOST_ARCH="$(uname -m)"

jq -s \
  --arg schema "pixelspp.silverfire.stage7.cbmc.receipt.v1" \
  --arg evidence_vocabulary "selune.sec8" \
  --arg generated_utc "${GENERATED_UTC}" \
  --arg host_arch "${HOST_ARCH}" \
  --arg repo_commit "${REPO_COMMIT}" \
  --arg cbmc_binary "${CBMC_BIN}" \
  --arg cbmc_version "${CBMC_VERSION}" \
  --arg bitwuzla_binary "${BITWUZLA_BIN}" \
  --arg bitwuzla_version "${BITWUZLA_VERSION}" \
  --arg sha_custody_ffi_c "$(sha256_of "${REPO_ROOT}/libs/pixelspp_ffi/csrc/pixelspp_custody_ffi.c")" \
  --arg sha_custody_ffi_h "$(sha256_of "${REPO_ROOT}/libs/pixelspp_ffi/csrc/pixelspp_custody_ffi.h")" \
  --arg sha_pub_c "$(sha256_of "${REPO_ROOT}/libs/pixelspp_ffi/csrc/pixelspp_pub.c")" \
  --arg sha_pub_h "$(sha256_of "${REPO_ROOT}/libs/pixelspp_ffi/csrc/pixelspp_pub.h")" \
  --arg sha_pixelspp_h "$(sha256_of "${REPO_ROOT}/libs/pixelspp_ffi/csrc/pixelspp.h")" \
  --arg sha_pxmt_pool_c "$(sha256_of "${REPO_ROOT}/libs/pixelspp_mt/csrc/pxmt_pool.c")" \
  --arg sha_pxmt_pool_h "$(sha256_of "${REPO_ROOT}/libs/pixelspp_mt/csrc/pxmt_pool.h")" \
  --arg sha_pxmt_verify_c "$(sha256_of "${REPO_ROOT}/libs/pixelspp_mt/csrc/pxmt_verify.c")" \
  --arg sha_pxmt_verify_h "$(sha256_of "${REPO_ROOT}/libs/pixelspp_mt/csrc/pxmt_verify.h")" \
  --arg sha_pxmt_sha256_c "$(sha256_of "${REPO_ROOT}/libs/pixelspp_mt/csrc/pxmt_sha256.c")" \
  --arg sha_pxmt_sha256_h "$(sha256_of "${REPO_ROOT}/libs/pixelspp_mt/csrc/pxmt_sha256.h")" \
  --arg sha_posix_c "$(sha256_of "${REPO_ROOT}/libs/pixelspp_custody/pxp_custody_posix.c")" \
  --arg sha_h_arena "$(sha256_of "${REPO_ROOT}/tools/cbmc/harness_pxp_arena_layout.c")" \
  --arg sha_h_pub "$(sha256_of "${REPO_ROOT}/tools/cbmc/harness_pxp_pub_wire.c")" \
  --arg sha_h_pxmt "$(sha256_of "${REPO_ROOT}/tools/cbmc/harness_pxmt_frame_pool.c")" \
  --arg sha_h_posix "$(sha256_of "${REPO_ROOT}/tools/cbmc/harness_pxp_custody_posix.c")" \
  --arg sha_h_neg "$(sha256_of "${REPO_ROOT}/tools/cbmc/harness_neg_control.c")" \
  --arg sha_h_f01 "$(sha256_of "${REPO_ROOT}/tools/cbmc/harness_finding_pxmt_poison_oob.c")" \
  --arg sha_h_f02 "$(sha256_of "${REPO_ROOT}/tools/cbmc/harness_finding_arena_roundup_overflow.c")" \
  --argjson positive_total "${POSITIVE_TOTAL}" \
  --argjson positive_passed "${POSITIVE_PASSED}" \
  --argjson neg_total "${NEG_CONTROL_TOTAL}" \
  --argjson neg_refuted "${NEG_CONTROL_REFUTED}" \
  --argjson findings_total "${FINDING_TOTAL}" \
  --argjson findings_confirmed "${FINDING_CONFIRMED}" \
  --argjson total_props_proved "${TOTAL_PROPS_PROVED}" \
  --argjson total_unwind_assertions "${TOTAL_UNWIND_ASSERTIONS}" \
  --argjson total_unwind_fails "${TOTAL_UNWIND_FAILS}" \
  --argjson total_elapsed_ms "${TOTAL_ELAPSED_MS}" \
  --argjson bw_pos_units "${BITWUZLA_POS_UNITS}" \
  --argjson bw_pos_props "${BITWUZLA_POS_PROPS}" \
  --argjson bw_neg_units "${BITWUZLA_NEG_UNITS}" \
  --argjson cd_pos_units "${CADICAL_POS_UNITS}" \
  --argjson cd_pos_props "${CADICAL_POS_PROPS}" \
  --argjson cd_neg_units "${CADICAL_NEG_UNITS}" \
  --arg verdict "${OVERALL_VERDICT}" \
  '{
    schema: $schema,
    evidence_vocabulary: $evidence_vocabulary,
    generated_utc: $generated_utc,
    host_arch: $host_arch,
    repo_commit: $repo_commit,
    toolchain: {
      cbmc_binary: $cbmc_binary,
      cbmc_version: $cbmc_version,
      bitwuzla_binary: $bitwuzla_binary,
      bitwuzla_version: $bitwuzla_version,
      solvers_exercised: ["bitwuzla", "cadical"]
    },
    target_source_sha256: {
      "libs/pixelspp_ffi/csrc/pixelspp_custody_ffi.c": $sha_custody_ffi_c,
      "libs/pixelspp_ffi/csrc/pixelspp_custody_ffi.h": $sha_custody_ffi_h,
      "libs/pixelspp_ffi/csrc/pixelspp_pub.c": $sha_pub_c,
      "libs/pixelspp_ffi/csrc/pixelspp_pub.h": $sha_pub_h,
      "libs/pixelspp_ffi/csrc/pixelspp.h": $sha_pixelspp_h,
      "libs/pixelspp_mt/csrc/pxmt_pool.c": $sha_pxmt_pool_c,
      "libs/pixelspp_mt/csrc/pxmt_pool.h": $sha_pxmt_pool_h,
      "libs/pixelspp_mt/csrc/pxmt_verify.c": $sha_pxmt_verify_c,
      "libs/pixelspp_mt/csrc/pxmt_verify.h": $sha_pxmt_verify_h,
      "libs/pixelspp_mt/csrc/pxmt_sha256.c": $sha_pxmt_sha256_c,
      "libs/pixelspp_mt/csrc/pxmt_sha256.h": $sha_pxmt_sha256_h,
      "libs/pixelspp_custody/pxp_custody_posix.c": $sha_posix_c
    },
    harness_sha256: {
      "tools/cbmc/harness_pxp_arena_layout.c": $sha_h_arena,
      "tools/cbmc/harness_pxp_pub_wire.c": $sha_h_pub,
      "tools/cbmc/harness_pxmt_frame_pool.c": $sha_h_pxmt,
      "tools/cbmc/harness_pxp_custody_posix.c": $sha_h_posix,
      "tools/cbmc/harness_neg_control.c": $sha_h_neg,
      "tools/cbmc/harness_finding_pxmt_poison_oob.c": $sha_h_f01,
      "tools/cbmc/harness_finding_arena_roundup_overflow.c": $sha_h_f02
    },
    proof_units: .,
    real_bugs_found: [
      {
        id: "CBMC-F01",
        severity: "HIGH",
        evidence_status: "counterexample",
        locations: [
          "libs/pixelspp_mt/csrc/pxmt_pool.c:518",
          "libs/pixelspp_mt/csrc/pxmt_pool.c:817",
          "libs/pixelspp_mt/csrc/pxmt_pool.c:508"
        ],
        functions: ["pxmt_pool_verify_batch", "pxmt_verify_batch_serial", "pxmt_poison_outputs"],
        property: "pxmt_poison_outputs line 508: memset destination region writeable: W_OK((void *)out_verdicts, (size_t)count)",
        reproducer: "tools/cbmc/harness_finding_pxmt_poison_oob.c",
        solver: "cadical",
        counterexample_summary: "Passing count = PXMT_MAX_BATCH_SIZE + 1 (4097) with a max-protocol-sized buffer uint8_t out_verdicts[4096] overflows out_verdicts by (count - 4096) bytes via memset(out_verdicts, 0xFF, count) BEFORE the count > PXMT_MAX_BATCH_SIZE check at lines 525 and 821 executes.",
        recommended_fix: "Validate count <= PXMT_MAX_BATCH_SIZE (or clamp memset length to count <= PXMT_MAX_BATCH_SIZE ? count : 0) BEFORE calling pxmt_poison_outputs in both pxmt_pool_verify_batch and pxmt_verify_batch_serial."
      },
      {
        id: "CBMC-F02",
        severity: "LOW",
        evidence_status: "counterexample",
        locations: [
          "libs/pixelspp_ffi/csrc/pixelspp_custody_ffi.c:197"
        ],
        functions: ["pxp_round_up_checked"],
        property: "pxp_round_up_checked.overflow.4 & .5 line 197: unsigned + overflow in (raw + page_size) and unsigned - underflow in (raw + page_size) - 1U",
        reproducer: "tools/cbmc/harness_finding_arena_roundup_overflow.c",
        solver: "bitwuzla",
        counterexample_summary: "Left-to-right C associativity evaluates (raw + page_size - 1U) as ((raw + page_size) - 1U). At raw = SIZE_MAX - (page_size - 1U) (e.g. 0xFFFFFFFFFFFFF000ULL for page_size=4096), raw + page_size wraps to 0 and 0 - 1U wraps back to SIZE_MAX (benign under C11 modular unsigned arithmetic, fails strict --unsigned-overflow-check).",
        recommended_fix: "Parenthesize as *out = (raw + (page_size - 1U)) & ~(page_size - 1U);."
      }
    ],
    static_observations: [
      {
        id: "OBS-01",
        severity: "LOW",
        evidence_status: "static_observation",
        locations: [
          "libs/pixelspp_custody/pxp_custody_posix.c:393",
          "libs/pixelspp_custody/pxp_custody_posix.c:996"
        ],
        note: "write() retry loop in pxp_posix_atomic_write and test helper pxp_posix_test_raw_write does not check w == 0 (unlike pxp_posix_wal_append:857); adding if (w <= 0) prevents a theoretical spin if a broken filesystem returns 0."
      },
      {
        id: "OBS-02",
        severity: "LOW",
        evidence_status: "static_observation",
        locations: [
          "libs/pixelspp_custody/pxp_custody_posix.c:1038"
        ],
        note: "Test-only helper pxp_posix_test_list_dir does not bound cap <= PXP_CUSTODY_MAX_FILE before evaluating off + (int32_t)nlen + 1 > cap."
      }
    ],
    summary: {
      positive_units_total: $positive_total,
      positive_units_proved: $positive_passed,
      negative_controls_total: $neg_total,
      negative_controls_refuted: $neg_refuted,
      real_bug_findings_total: $findings_total,
      real_bug_findings_confirmed: $findings_confirmed,
      total_properties_proved: $total_props_proved,
      total_unwinding_assertions: $total_unwind_assertions,
      total_unwinding_failures: $total_unwind_fails,
      solver_breakdown: {
        bitwuzla: {
          positive_units_proved: $bw_pos_units,
          properties_proved: $bw_pos_props,
          counterexample_units_confirmed: $bw_neg_units
        },
        cadical: {
          positive_units_proved: $cd_pos_units,
          properties_proved: $cd_pos_props,
          counterexample_units_confirmed: $cd_neg_units
        }
      },
      total_elapsed_ms: $total_elapsed_ms,
      verdict: $verdict
    }
  }' "${HARNESS_JSON_LINES}" > "${OUT_PATH}"

echo "[cbmc] receipt=${OUT_PATH} verdict=${OVERALL_VERDICT} positive=${POSITIVE_PASSED}/${POSITIVE_TOTAL} neg_control=${NEG_CONTROL_REFUTED}/${NEG_CONTROL_TOTAL} findings=${FINDING_CONFIRMED}/${FINDING_TOTAL} props_proved=${TOTAL_PROPS_PROVED} unwind_total=${TOTAL_UNWIND_ASSERTIONS} unwind_fails=${TOTAL_UNWIND_FAILS} elapsed_ms=${TOTAL_ELAPSED_MS}"
exit "${FINAL_RC}"
