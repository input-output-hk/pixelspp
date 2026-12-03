#!/usr/bin/env bash
set -euo pipefail

# Pixels++ Stage 9 Empirical Constant-Time Timing Runner (dudect)
# Runs both IDLE and SATURATED (12-worker CPU load) Welch t-test passes and
# emits receipts/stage9-dudect-receipt.json.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
FFI_DIR="${ROOT}/libs/pixelspp_ffi"
RECEIPT_PATH="${ROOT}/receipts/stage9-dudect-receipt.json"
BIN_PATH="${SCRIPT_DIR}/dudect_pixelspp"

SIGN_SAMPLES="${PXP_DUDECT_SIGN_SAMPLES:-4000}"
FAST_SAMPLES="${PXP_DUDECT_FAST_SAMPLES:-40000}"
LOAD_WORKERS="${PXP_DUDECT_LOAD_WORKERS:-12}"

TMP_WORK="$(mktemp -d "${TMPDIR:-/tmp}/pxp-dudect-work.XXXXXX")"
WORKER_PIDS=()

stop_workers() {
  if [ "${#WORKER_PIDS[@]}" -gt 0 ]; then
    for pid in "${WORKER_PIDS[@]}"; do
      kill -TERM "${pid}" 2>/dev/null || true
    done
    for pid in "${WORKER_PIDS[@]}"; do
      wait "${pid}" 2>/dev/null || true
    done
    WORKER_PIDS=()
  fi
}

cleanup() {
  stop_workers
  rm -rf "${TMP_WORK:?}"
}
trap cleanup EXIT INT TERM

echo "=== [Stage 9] Compiling dudect_pixelspp (gcc -O2 -std=c11) ==="
gcc -std=c11 -O2 -Wall -Wextra -Werror \
  -I"${FFI_DIR}/csrc" -I"${FFI_DIR}/vendor_blst/include" \
  "${SCRIPT_DIR}/dudect_pixelspp.c" \
  "${FFI_DIR}/build/libpixelspp_custody.a" \
  "${FFI_DIR}/build/libpixelspp_pub.a" \
  "${FFI_DIR}/vendor_blst/libblst.a" \
  -pthread -lm \
  -o "${BIN_PATH}"

echo "=== [Stage 9] Pass 1/2: IDLE (sign N=${SIGN_SAMPLES}, fast N=${FAST_SAMPLES}) ==="
IDLE_RC=0
"${BIN_PATH}" \
  --mode idle \
  --sign-samples "${SIGN_SAMPLES}" \
  --fast-samples "${FAST_SAMPLES}" \
  --pin-cpu 0 \
  --json-out "${TMP_WORK}/idle.json" || IDLE_RC=$?

echo "=== [Stage 9] Building self-terminating CPU-burn load worker (${LOAD_WORKERS} workers) ==="
cat > "${TMP_WORK}/cpu_burn.c" << 'EOF'
#define _GNU_SOURCE
#include <sched.h>
#include <signal.h>
#include <stdint.h>
#include <stdlib.h>
#include <unistd.h>

static volatile sig_atomic_t g_stop = 0;
static void on_sig(int sig) { (void)sig; g_stop = 1; }

int main(int argc, char **argv) {
    signal(SIGTERM, on_sig);
    signal(SIGINT, on_sig);
    signal(SIGALRM, on_sig);
    alarm(120U); /* Hard safety watchdog so no worker can ever linger */
    if (argc > 1) {
        int cpu = atoi(argv[1]);
        if (cpu >= 0) {
            cpu_set_t set;
            CPU_ZERO(&set);
            CPU_SET(cpu, &set);
            (void)sched_setaffinity(0, sizeof(set), &set);
        }
    }
    volatile uint64_t x = 0x9E3779B97F4A7C15ULL ^ (uint64_t)getpid();
    while (!g_stop) {
        for (int i = 0; i < 4096; ++i) {
            x = (x * 0x2545F4914F6CDD1DULL) ^ (x >> 27);
        }
    }
    return 0;
}
EOF
gcc -std=c11 -O2 -Wall -Wextra -Werror "${TMP_WORK}/cpu_burn.c" -o "${TMP_WORK}/pxp_dudect_cpu_burn"

NPROC="$(nproc)"
for ((w = 0; w < LOAD_WORKERS; w++)); do
  cpu_id=$((w % NPROC))
  "${TMP_WORK}/pxp_dudect_cpu_burn" "${cpu_id}" &
  WORKER_PIDS+=("$!")
done
sleep 0.5

echo "=== [Stage 9] Pass 2/2: SATURATED (${LOAD_WORKERS} CPU workers, sign N=${SIGN_SAMPLES}, fast N=${FAST_SAMPLES}) ==="
SAT_RC=0
"${BIN_PATH}" \
  --mode saturated \
  --sign-samples "${SIGN_SAMPLES}" \
  --fast-samples "${FAST_SAMPLES}" \
  --pin-cpu 0 \
  --json-out "${TMP_WORK}/saturated.json" || SAT_RC=$?

stop_workers

LINGERING=0
if pgrep -f "pxp_dudect_cpu_burn" >/dev/null 2>&1; then
  LINGERING=1
fi

echo "=== [Stage 9] Assembling ${RECEIPT_PATH} ==="
python3 - "${TMP_WORK}/idle.json" "${TMP_WORK}/saturated.json" "${RECEIPT_PATH}" "${BIN_PATH}" "${FFI_DIR}" "${LOAD_WORKERS}" "${LINGERING}" << 'PY'
import json, os, platform, subprocess, sys, hashlib
from datetime import datetime, timezone

idle_path, sat_path, out_path, bin_path, ffi_dir, workers, lingering = sys.argv[1:8]
workers = int(workers)
lingering = int(lingering)

def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()

def cmd_out(cmd):
    return subprocess.check_output(cmd, text=True).strip()

with open(idle_path) as f:
    idle = json.load(f)
with open(sat_path) as f:
    sat = json.load(f)

cpu_model = "unknown"
try:
    for line in cmd_out(["lscpu"]).splitlines():
        if line.startswith("Model name:"):
            cpu_model = line.split(":", 1)[1].strip()
            break
except Exception:
    pass

gcc_ver = cmd_out(["gcc", "--version"]).splitlines()[0]
uname_s = cmd_out(["uname", "-srmo"])

all_passed = (idle["status"] == "passed") and (sat["status"] == "passed") and (lingering == 0)

receipt = {
    "stage": "stage9-dudect-empirical-ct",
    "spec_change": "selune-pixelspp",
    "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    "evidence_vocabulary": "selune-sec8",
    "status": "passed" if all_passed else "failed",
    "evidence_level": "L0",
    "promotesToConstantTimeProof": False,
    "non_upgradable_evidence": {
        "hardware_microarch_timing": True,
        "single_host_empirical_only": True,
        "blst_c_asm_tcb": True,
        "note": "Single-host x86_64 empirical Welch t-test timing (L0); does NOT upgrade to a formal or cross-microarchitecture constant-time proof."
    },
    "methodology": {
        "algorithm": "Reparaz-Balasch-Verbauwhede dudect Welch two-sample t-test (Welford online variance)",
        "timer": "x86_64 serialized lfence; rdtsc; lfence calibrated against CLOCK_MONOTONIC_RAW",
        "class_scheduling": "SplitMix64 seeded from Linux getrandom() (paired random coin-flip per identical Bloom slot for pxp_sign; Fisher-Yates balanced random interleaving for fast kernels)",
        "percentile_crops": ["p10", "p25", "p50", "p75", "p90", "p95", "p99", "uncropped"],
        "ct_pass_threshold_abs_t": 4.5,
        "negative_control_min_abs_t": 20.0,
        "saturation_load_workers": workers,
        "lingering_background_workers": lingering
    },
    "host": {
        "hostname": platform.node(),
        "arch": platform.machine(),
        "cpu_model": cpu_model,
        "logical_cpus": os.cpu_count(),
        "uname": uname_s,
        "wsl2": "microsoft-standard-WSL2" in uname_s,
        "compiler": gcc_ver
    },
    "artifacts": {
        "harness_source": "tools/dudect/dudect_pixelspp.c",
        "harness_binary": "tools/dudect/dudect_pixelspp",
        "harness_binary_sha256": sha256_file(bin_path),
        "libpixelspp_custody_a_sha256": sha256_file(os.path.join(ffi_dir, "build/libpixelspp_custody.a")),
        "libpixelspp_pub_a_sha256": sha256_file(os.path.join(ffi_dir, "build/libpixelspp_pub.a")),
        "libblst_a_sha256": sha256_file(os.path.join(ffi_dir, "vendor_blst/libblst.a"))
    },
    "summary_max_abs_t": {
        "idle": {k: v["max_abs_t"] for k, v in idle["workloads"].items()},
        "saturated": {k: v["max_abs_t"] for k, v in sat["workloads"].items()}
    },
    "runs": {
        "idle": idle,
        "saturated": sat
    }
}

os.makedirs(os.path.dirname(out_path), exist_ok=True)
with open(out_path, "w") as f:
    json.dump(receipt, f, indent=2)
    f.write("\n")

print(f"Wrote {out_path} (status={receipt['status']}, lingering_workers={lingering})")
PY

if [ "${IDLE_RC}" -ne 0 ] || [ "${SAT_RC}" -ne 0 ] || [ "${LINGERING}" -ne 0 ]; then
  echo "FAIL: Stage 9 dudect failed (idle_rc=${IDLE_RC}, sat_rc=${SAT_RC}, lingering=${LINGERING})" >&2
  exit 1
fi

echo "=== [Stage 9] PASS: idle + saturated + negative control all passed, 0 lingering workers ==="
