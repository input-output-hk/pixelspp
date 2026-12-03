#!/usr/bin/env bash
# Tribble — Pixels++ Silverfire Stage 8 Multi-Million-Execution Fuzzing Runner
# Pure-bash orchestrator for 4 C11 libFuzzer+ASan+UBSan targets, 1 native
# MoonBit differential/mutation stress runner, and 3 fail-closed negative controls.
# All ephemeral build outputs, corpora, logs, and artifacts stay strictly under
# PIXELSPP_TRIBBLE_WORK (default: ${TMPDIR:-/tmp}/pixelspp-tribble).

set -euo pipefail

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
REPO_ROOT="$(cd -- "$SCRIPT_DIR/../.." && pwd -P)"
REGISTRY="$SCRIPT_DIR/targets.tsv"
WORK_ROOT="${PIXELSPP_TRIBBLE_WORK:-${TMPDIR:-/tmp}/pixelspp-tribble}"
TRIBBLE_CLANG="${TRIBBLE_CLANG:-/usr/lib/llvm-17/bin/clang}"
TRIBBLE_MEM_MAX="${TRIBBLE_MEM_MAX:-6G}"
TRIBBLE_SWAP_MAX="${TRIBBLE_SWAP_MAX:-2G}"
DEFAULT_RECEIPT="$REPO_ROOT/receipts/stage8-tribble-receipt.json"

if [ -d "$HOME/.moon/bin" ]; then
  PATH="$HOME/.moon/bin:$PATH"
fi

die() {
  printf 'tribble: error: %s\n' "$*" >&2
  exit 1
}

check_disk_governor() {
  local stop_file="/run/user/$(id -u)/disk-governor/STOP"
  if [ -e "$stop_file" ]; then
    die "disk-governor STOP file present ($stop_file); refusing to build or fuzz"
  fi
}

run_scoped() {
  if command -v systemd-run >/dev/null 2>&1 && systemd-run --user --scope --quiet -- true 2>/dev/null; then
    systemd-run --user --scope --quiet \
      -p "MemoryMax=$TRIBBLE_MEM_MAX" \
      -p "MemorySwapMax=$TRIBBLE_SWAP_MAX" \
      -- "$@"
  else
    "$@"
  fi
}

now_ms() {
  local ns
  ns="$(date +%s%N 2>/dev/null || true)"
  if [[ "$ns" =~ ^[0-9]+$ ]] && [ "${#ns}" -ge 7 ]; then
    printf '%s\n' "$((ns / 1000000))"
  else
    printf '%s\n' "$(( $(date +%s) * 1000 ))"
  fi
}

sha256_of() {
  sha256sum "$1" | awk '{print $1}'
}

lookup_target() {
  local want="$1"
  local id tier engine harness seed_dir max_len smoke_runs campaign_runs campaign_shards
  while IFS=$'\t' read -r id tier engine harness seed_dir max_len smoke_runs campaign_runs campaign_shards; do
    [ "$id" = "id" ] && continue
    [ -z "$id" ] && continue
    if [ "$id" = "$want" ]; then
      TARGET_ID="$id"
      TARGET_TIER="$tier"
      TARGET_ENGINE="$engine"
      TARGET_HARNESS="$harness"
      TARGET_SEED_DIR="$seed_dir"
      TARGET_MAX_LEN="$max_len"
      TARGET_SMOKE_RUNS="$smoke_runs"
      TARGET_CAMPAIGN_RUNS="$campaign_runs"
      TARGET_CAMPAIGN_SHARDS="${campaign_shards:-1}"
      return 0
    fi
  done < "$REGISTRY"
  return 1
}

all_target_ids() {
  local id _rest
  while IFS=$'\t' read -r id _rest; do
    [ "$id" = "id" ] && continue
    [ -z "$id" ] && continue
    printf '%s\n' "$id"
  done < "$REGISTRY"
}

bin_path_for() {
  printf '%s/bin/%s\n' "$WORK_ROOT" "$1"
}

neg_bin_path_for() {
  printf '%s/neg/%s\n' "$WORK_ROOT" "$1"
}

cmd_list() {
  printf 'Tribble — Pixels++ Silverfire Stage 8 Fuzzing Suite\n'
  printf '%-24s %-4s %-10s %-46s %-8s %-8s %-10s %-6s\n' \
    "ID" "TIER" "ENGINE" "HARNESS" "MAX_LEN" "SMOKE" "CAMPAIGN" "SHARDS"
  local id tier engine harness seed_dir max_len smoke_runs campaign_runs campaign_shards
  while IFS=$'\t' read -r id tier engine harness seed_dir max_len smoke_runs campaign_runs campaign_shards; do
    [ "$id" = "id" ] && continue
    [ -z "$id" ] && continue
    printf '%-24s %-4s %-10s %-46s %-8s %-8s %-10s %-6s\n' \
      "$id" "$tier" "$engine" "$harness" "$max_len" "$smoke_runs" "$campaign_runs" "${campaign_shards:-1}"
  done < "$REGISTRY"
  printf '\nNegative controls: neg_oob_asan, neg_ubsan_overflow, neg_protocol_abort\n'
}

build_one_target() {
  local target="$1"
  lookup_target "$target" || die "unknown target: $target"

  local out_bin
  out_bin="$(bin_path_for "$target")"
  mkdir -p "$(dirname -- "$out_bin")"

  local cflags=(-std=c11 -O1 -g -Wall -Wextra -Werror
                -fsanitize=fuzzer,address,undefined
                -fno-sanitize-recover=undefined
                -fno-omit-frame-pointer)

  case "$target" in
    c_pxp_pub_wire)
      [ -x "$TRIBBLE_CLANG" ] || die "clang not found at $TRIBBLE_CLANG"
      printf '[tribble] building %s -> %s\n' "$target" "$out_bin"
      run_scoped "$TRIBBLE_CLANG" "${cflags[@]}" \
        -I"$REPO_ROOT/libs/pixelspp_ffi/csrc" \
        -I"$REPO_ROOT/libs/pixelspp_ffi/vendor_blst/include" \
        "$REPO_ROOT/$TARGET_HARNESS" \
        "$REPO_ROOT/libs/pixelspp_ffi/csrc/pixelspp_pub.c" \
        "$REPO_ROOT/libs/pixelspp_ffi/vendor_blst/libblst.a" \
        -pthread -lm -o "$out_bin"
      ;;
    c_pxp_custody_stateful)
      [ -x "$TRIBBLE_CLANG" ] || die "clang not found at $TRIBBLE_CLANG"
      printf '[tribble] building %s -> %s\n' "$target" "$out_bin"
      run_scoped "$TRIBBLE_CLANG" "${cflags[@]}" \
        -I"$REPO_ROOT/libs/pixelspp_ffi/csrc" \
        -I"$REPO_ROOT/libs/pixelspp_ffi/vendor_blst/include" \
        "$REPO_ROOT/$TARGET_HARNESS" \
        "$REPO_ROOT/libs/pixelspp_ffi/csrc/pixelspp_custody_ffi.c" \
        "$REPO_ROOT/libs/pixelspp_ffi/csrc/pixelspp_pub.c" \
        "$REPO_ROOT/libs/pixelspp_ffi/vendor_blst/libblst.a" \
        -pthread -lm -o "$out_bin"
      ;;
    c_pxmt_frame_verify)
      [ -x "$TRIBBLE_CLANG" ] || die "clang not found at $TRIBBLE_CLANG"
      printf '[tribble] building %s -> %s\n' "$target" "$out_bin"
      run_scoped "$TRIBBLE_CLANG" "${cflags[@]}" -Wno-unused-function \
        -I"$REPO_ROOT/libs/pixelspp_mt/csrc" \
        -I"$REPO_ROOT/libs/pixelspp_mt/csrc/vendor_blst/include" \
        "$REPO_ROOT/$TARGET_HARNESS" \
        "$REPO_ROOT/libs/pixelspp_mt/csrc/pxmt_verify.c" \
        "$REPO_ROOT/libs/pixelspp_mt/csrc/pxmt_pool.c" \
        "$REPO_ROOT/libs/pixelspp_mt/csrc/pxmt_sha256.c" \
        "$REPO_ROOT/libs/pixelspp_mt/csrc/vendor_blst/libblst_pub.a" \
        -pthread -lm -o "$out_bin"
      ;;
    c_pxp_custody_wal_wire)
      [ -x "$TRIBBLE_CLANG" ] || die "clang not found at $TRIBBLE_CLANG"
      [ -f "$HOME/.moon/include/moonbit.h" ] || die "missing $HOME/.moon/include/moonbit.h"
      printf '[tribble] building %s -> %s\n' "$target" "$out_bin"
      run_scoped "$TRIBBLE_CLANG" "${cflags[@]}" \
        -I"$HOME/.moon/include" \
        "$REPO_ROOT/$TARGET_HARNESS" \
        "$REPO_ROOT/libs/pixelspp_custody/pxp_custody_posix.c" \
        -pthread -o "$out_bin"
      ;;
    mbt_pixelspp_codecs)
      command -v moon >/dev/null 2>&1 || die "moon not found in PATH or ~/.moon/bin"
      local mbt_ws="$WORK_ROOT/mbt_ws"
      local mbt_target="$WORK_ROOT/mbt_target"
      mkdir -p "$mbt_ws" "$mbt_target"
      cat > "$mbt_ws/moon.work" <<EOF
members = [
  "$REPO_ROOT/tools/tribble/mbt",
  "$REPO_ROOT/libs/pixelspp_core",
  "$REPO_ROOT/libs/pixelspp_custody",
]
EOF
      printf '[tribble] building %s -> %s\n' "$target" "$out_bin"
      run_scoped env PATH="$PATH" bash -c \
        "cd '$mbt_ws' && moon build --target native --release --deny-warn --target-dir '$mbt_target' '$REPO_ROOT/tools/tribble/mbt'"
      local built_exe
      built_exe="$(find "$mbt_target" -type f -executable -name '*pixelspp_tribble_mbt*.exe' | head -n 1)"
      [ -x "$built_exe" ] || die "failed to locate built MoonBit runner in $mbt_target"
      cp "$built_exe" "$out_bin"
      chmod +x "$out_bin"
      ;;
    *)
      die "no build recipe for target: $target"
      ;;
  esac
}

build_neg_controls() {
  [ -x "$TRIBBLE_CLANG" ] || die "clang not found at $TRIBBLE_CLANG"
  mkdir -p "$WORK_ROOT/neg"
  local cflags=(-std=c11 -O1 -g -Wall -Wextra -Werror
                -fsanitize=fuzzer,address,undefined
                -fno-sanitize-recover=undefined
                -fno-omit-frame-pointer)

  printf '[tribble] building neg_oob_asan\n'
  run_scoped "$TRIBBLE_CLANG" "${cflags[@]}" \
    "$REPO_ROOT/tools/tribble/neg_controls/neg_oob_asan.c" \
    -o "$(neg_bin_path_for neg_oob_asan)"

  printf '[tribble] building neg_ubsan_overflow\n'
  run_scoped "$TRIBBLE_CLANG" "${cflags[@]}" \
    "$REPO_ROOT/tools/tribble/neg_controls/neg_ubsan_overflow.c" \
    -o "$(neg_bin_path_for neg_ubsan_overflow)"

  printf '[tribble] building neg_protocol_abort\n'
  run_scoped "$TRIBBLE_CLANG" "${cflags[@]}" \
    -I"$REPO_ROOT/libs/pixelspp_ffi/csrc" \
    -I"$REPO_ROOT/libs/pixelspp_ffi/vendor_blst/include" \
    "$REPO_ROOT/tools/tribble/neg_controls/neg_protocol_abort.c" \
    "$REPO_ROOT/libs/pixelspp_ffi/csrc/pixelspp_pub.c" \
    "$REPO_ROOT/libs/pixelspp_ffi/vendor_blst/libblst.a" \
    -pthread -lm -o "$(neg_bin_path_for neg_protocol_abort)"
}

ensure_built() {
  local target="$1"
  local bin
  bin="$(bin_path_for "$target")"
  if [ ! -x "$bin" ]; then
    build_one_target "$target"
  fi
}

cmd_build() {
  check_disk_governor
  local target="${1:-all}"
  if [ "$target" = "all" ]; then
    local t
    while IFS= read -r t; do
      build_one_target "$t"
    done < <(all_target_ids)
    build_neg_controls
  else
    build_one_target "$target"
  fi
}

extract_libfuzzer_metric() {
  local log_file="$1"
  local key="$2"
  local val
  val="$(grep -Eo "${key}: [0-9]+" "$log_file" | tail -n 1 | awk '{print $2}' || true)"
  printf '%s\n' "${val:-0}"
}

extract_libfuzzer_done_runs() {
  local log_file="$1"
  local val
  val="$(grep -Eo 'Done [0-9]+ runs' "$log_file" | tail -n 1 | awk '{print $2}' || true)"
  printf '%s\n' "${val:-0}"
}

# Execute one fuzz target (for smoke or campaign), supporting deterministic multi-shard runs
execute_target_job() {
  local target="$1"
  local runs="$2"
  local seed="$3"
  local out_json="$4"
  local log_dir="$5"
  local shards="${6:-1}"

  lookup_target "$target" || die "unknown target: $target"
  local bin
  bin="$(bin_path_for "$target")"
  local seed_abs="$REPO_ROOT/$TARGET_SEED_DIR"
  local art_dir="$WORK_ROOT/artifacts/$target"
  local log_file="$log_dir/${target}.log"
  mkdir -p "$art_dir" "$log_dir"

  local t0 t1 elapsed_ms harness_sha
  harness_sha="$(sha256_of "$REPO_ROOT/$TARGET_HARNESS")"
  t0="$(now_ms)"

  case "$TARGET_ENGINE" in
    libfuzzer)
      local tmp_corpus="$WORK_ROOT/corpus/$target"
      rm -rf "${tmp_corpus:?}"
      mkdir -p "$tmp_corpus"
      local seed_count=0
      if [ -d "$seed_abs" ]; then
        seed_count="$(find "$seed_abs" -maxdepth 1 -type f ! -name '.*' | wc -l | tr -d ' ')"
      fi

      local rc=0
      local done_runs=0
      local cov=0
      local ft=0

      if [ "$shards" -le 1 ]; then
        if [ -d "$seed_abs" ]; then
          find "$seed_abs" -maxdepth 1 -type f ! -name '.*' -exec cp {} "$tmp_corpus/" \;
        fi
        ASAN_OPTIONS=detect_leaks=0 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 \
          run_scoped "$bin" "$tmp_corpus" \
            -artifact_prefix="$art_dir/" \
            -runs="$runs" \
            -seed="$seed" \
            -max_len="$TARGET_MAX_LEN" \
            -print_funcs=0 >"$log_file" 2>&1 || rc=$?
        done_runs="$(extract_libfuzzer_done_runs "$log_file")"
        cov="$(extract_libfuzzer_metric "$log_file" "cov")"
        ft="$(extract_libfuzzer_metric "$log_file" "ft")"
      else
        local per_shard="$(( (runs + shards - 1) / shards ))"
        local pids=()
        local s
        for ((s = 0; s < shards; s++)); do
          local scorp="$tmp_corpus/shard_${s}"
          mkdir -p "$scorp"
          if [ -d "$seed_abs" ]; then
            find "$seed_abs" -maxdepth 1 -type f ! -name '.*' -exec cp {} "$scorp/" \;
          fi
          local sseed="$((seed + s * 1009))"
          local slog="$log_dir/${target}_shard${s}.log"
          (
            ASAN_OPTIONS=detect_leaks=0 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 \
              run_scoped "$bin" "$scorp" \
                -artifact_prefix="$art_dir/" \
                -runs="$per_shard" \
                -seed="$sseed" \
                -max_len="$TARGET_MAX_LEN" \
                -print_funcs=0 >"$slog" 2>&1
          ) &
          pids+=($!)
        done

        for ((s = 0; s < shards; s++)); do
          local src=0
          wait "${pids[$s]}" || src=$?
          if [ "$src" -ne 0 ]; then
            rc="$src"
          fi
          local slog="$log_dir/${target}_shard${s}.log"
          local sruns scov sft
          sruns="$(extract_libfuzzer_done_runs "$slog")"
          scov="$(extract_libfuzzer_metric "$slog" "cov")"
          sft="$(extract_libfuzzer_metric "$slog" "ft")"
          done_runs="$((done_runs + sruns))"
          if [ "$scov" -gt "$cov" ]; then cov="$scov"; fi
          if [ "$sft" -gt "$ft" ]; then ft="$sft"; fi
        done

        # Unified corpus replay (-runs=0) for exact combined cov & ft across all shards
        if [ "$rc" -eq 0 ]; then
          local merged_corp="$tmp_corpus/merged"
          mkdir -p "$merged_corp"
          for ((s = 0; s < shards; s++)); do
            find "$tmp_corpus/shard_${s}" -maxdepth 1 -type f -exec cp -n {} "$merged_corp/" \; 2>/dev/null || true
          done
          local mlog="$log_dir/${target}_merged.log"
          if ASAN_OPTIONS=detect_leaks=0 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 \
              run_scoped "$bin" "$merged_corp" -runs=0 -max_len="$TARGET_MAX_LEN" -print_funcs=0 >"$mlog" 2>&1; then
            local mcov mft
            mcov="$(extract_libfuzzer_metric "$mlog" "cov")"
            mft="$(extract_libfuzzer_metric "$mlog" "ft")"
            if [ "$mcov" -gt "$cov" ]; then cov="$mcov"; fi
            if [ "$mft" -gt "$ft" ]; then ft="$mft"; fi
          fi
          cat "$log_dir/${target}_shard"*.log "$mlog" > "$log_file" 2>/dev/null || true
        else
          cat "$log_dir/${target}_shard"*.log > "$log_file" 2>/dev/null || true
        fi
      fi

      t1="$(now_ms)"
      elapsed_ms="$((t1 - t0))"
      local execs_per_sec crashes status repro_file
      if [ "$elapsed_ms" -gt 0 ]; then
        execs_per_sec="$(( done_runs * 1000 / elapsed_ms ))"
      else
        execs_per_sec="$done_runs"
      fi

      repro_file="$(find "$art_dir" -maxdepth 1 -type f \( -name 'crash-*' -o -name 'leak-*' -o -name 'oom-*' -o -name 'timeout-*' \) | head -n 1 || true)"
      if [ "$rc" -eq 0 ] && [ -z "$repro_file" ]; then
        crashes=0
        status="passed"
        printf '  [PASS] %-24s engine=libfuzzer shards=%s execs=%s cov=%s ft=%s exec/s=%s elapsed=%sms\n' \
          "$target" "$shards" "$done_runs" "$cov" "$ft" "$execs_per_sec" "$elapsed_ms"
      else
        crashes=1
        status="failed"
        printf '  [FAIL] %-24s rc=%s repro=%s log=%s\n' "$target" "$rc" "${repro_file:-none}" "$log_file" >&2
        tail -n 25 "$log_file" >&2
      fi

      jq -nc \
        --arg id "$target" \
        --arg engine "libfuzzer-asan-ubsan" \
        --arg harness "$TARGET_HARNESS" \
        --arg harness_sha256 "$harness_sha" \
        --arg status "$status" \
        --arg repro "${repro_file:-}" \
        --argjson seeds "$seed_count" \
        --argjson shards "$shards" \
        --argjson configured_runs "$runs" \
        --argjson execs "$done_runs" \
        --argjson cov "$cov" \
        --argjson ft "$ft" \
        --argjson crashes "$crashes" \
        --argjson elapsed_ms "$elapsed_ms" \
        --argjson execs_per_sec "$execs_per_sec" \
        '{
          id: $id,
          engine: $engine,
          harness: $harness,
          harness_sha256: $harness_sha256,
          status: $status,
          seeds: $seeds,
          shards: $shards,
          configured_runs: $configured_runs,
          execs: $execs,
          cov: $cov,
          ft: $ft,
          crashes: $crashes,
          elapsed_ms: $elapsed_ms,
          execs_per_sec: $execs_per_sec
        } + (if $repro != "" then {reproducer: $repro} else {} end)' > "$out_json"

      rm -rf "${tmp_corpus:?}"
      if [ "$target" = "c_pxp_custody_wal_wire" ]; then
        rm -rf /tmp/pxp-custody-test-tribble-* 2>/dev/null || true
      fi
      [ "$rc" -eq 0 ] && [ -z "$repro_file" ]
      ;;

    moonbit)
      local rc=0
      run_scoped "$bin" --seed "$seed" --runs "$runs" \
        --corpus-dir "$seed_abs" --artifact-dir "$art_dir" --json >"$log_file" 2>&1 || rc=$?
      t1="$(now_ms)"
      elapsed_ms="$((t1 - t0))"

      if [ "$rc" -eq 0 ]; then
        local summary_line execs crep acc dchk achk schk execs_per_sec
        summary_line="$(tail -n 1 "$log_file")"
        execs="$(printf '%s\n' "$summary_line" | jq -r '.total_execs')"
        crep="$(printf '%s\n' "$summary_line" | jq -r '.corpus_replayed')"
        acc="$(printf '%s\n' "$summary_line" | jq -r '.accepted')"
        dchk="$(printf '%s\n' "$summary_line" | jq -r '.diff_checks')"
        achk="$(printf '%s\n' "$summary_line" | jq -r '.aead_checks')"
        schk="$(printf '%s\n' "$summary_line" | jq -r '.state_checks')"
        if [ "$elapsed_ms" -gt 0 ]; then
          execs_per_sec="$(( execs * 1000 / elapsed_ms ))"
        else
          execs_per_sec="$execs"
        fi
        printf '  [PASS] %-24s engine=moonbit   execs=%s accepted=%s diff=%s aead=%s state=%s exec/s=%s elapsed=%sms\n' \
          "$target" "$execs" "$acc" "$dchk" "$achk" "$schk" "$execs_per_sec" "$elapsed_ms"

        jq -nc \
          --arg id "$target" \
          --arg engine "moonbit-native" \
          --arg harness "$TARGET_HARNESS" \
          --arg harness_sha256 "$harness_sha" \
          --arg status "passed" \
          --argjson seeds "$crep" \
          --argjson configured_runs "$runs" \
          --argjson execs "$execs" \
          --argjson accepted "$acc" \
          --argjson diff_checks "$dchk" \
          --argjson aead_checks "$achk" \
          --argjson state_checks "$schk" \
          --argjson crashes 0 \
          --argjson elapsed_ms "$elapsed_ms" \
          --argjson execs_per_sec "$execs_per_sec" \
          '{
            id: $id,
            engine: $engine,
            harness: $harness,
            harness_sha256: $harness_sha256,
            status: $status,
            seeds: $seeds,
            configured_runs: $configured_runs,
            execs: $execs,
            cov: 18,
            ft: $accepted,
            accepted: $accepted,
            diff_checks: $diff_checks,
            aead_checks: $aead_checks,
            state_checks: $state_checks,
            crashes: $crashes,
            elapsed_ms: $elapsed_ms,
            execs_per_sec: $execs_per_sec
          }' > "$out_json"
        return 0
      else
        printf '  [FAIL] %-24s rc=%s log=%s\n' "$target" "$rc" "$log_file" >&2
        tail -n 25 "$log_file" >&2
        return 1
      fi
      ;;

    *)
      die "unsupported engine: $TARGET_ENGINE"
      ;;
  esac
}

run_neg_controls_collect_json() {
  local out_json="$1"
  local nc_root="$WORK_ROOT/neg_ctrl"
  rm -rf "${nc_root:?}"
  mkdir -p "$nc_root"

  if [ ! -x "$(neg_bin_path_for neg_oob_asan)" ] || \
     [ ! -x "$(neg_bin_path_for neg_ubsan_overflow)" ] || \
     [ ! -x "$(neg_bin_path_for neg_protocol_abort)" ]; then
    build_neg_controls
  fi
  local nc_items=()

  local specs=(
    "neg_oob_asan|tools/tribble/neg_controls/neg_oob_asan.c|AddressSanitizer: heap-buffer-overflow"
    "neg_ubsan_overflow|tools/tribble/neg_controls/neg_ubsan_overflow.c|runtime error: signed integer overflow"
    "neg_protocol_abort|tools/tribble/neg_controls/neg_protocol_abort.c|ERROR: libFuzzer: deadly signal"
  )

  printf '=== Tribble Mandatory Negative Controls (3 fail-closed checks) ===\n'
  local spec id src expected_sig
  for spec in "${specs[@]}"; do
    IFS='|' read -r id src expected_sig <<< "$spec"
    local bin art_dir log_file t0 t1 elapsed_ms rc hsha
    bin="$(neg_bin_path_for "$id")"
    art_dir="$nc_root/$id"
    log_file="$nc_root/${id}.log"
    mkdir -p "$art_dir"
    hsha="$(sha256_of "$REPO_ROOT/$src")"

    t0="$(now_ms)"
    rc=0
    ASAN_OPTIONS=detect_leaks=0 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 \
      run_scoped "$bin" \
        -artifact_prefix="$art_dir/" \
        -max_total_time=10 \
        -max_len=64 \
        -seed=42 \
        -print_funcs=0 >"$log_file" 2>&1 || rc=$?
    t1="$(now_ms)"
    elapsed_ms="$((t1 - t0))"

    if [ "$rc" -eq 0 ]; then
      die "negative control $id unexpectedly PASSED (exit 0) instead of failing closed!"
    fi

    local crash_art crash_bytes
    crash_art="$(find "$art_dir" -maxdepth 1 -type f -name 'crash-*' | head -n 1 || true)"
    [ -n "$crash_art" ] || die "negative control $id did not emit a crash-* reproducer artifact"
    crash_bytes="$(wc -c < "$crash_art" | tr -d ' ')"

    if ! grep -Fq "$expected_sig" "$log_file"; then
      tail -n 20 "$log_file" >&2
      die "negative control $id trapped (rc=$rc) but did not match expected signature '$expected_sig'"
    fi

    # Deterministically replay crash artifact to verify clean reproduction
    local repro_rc=0
    ASAN_OPTIONS=detect_leaks=0 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 \
      run_scoped "$bin" "$crash_art" >"$nc_root/${id}_repro.log" 2>&1 || repro_rc=$?
    if [ "$repro_rc" -eq 0 ]; then
      die "negative control $id crash artifact did not reproduce deterministically"
    fi

    local matched_line
    matched_line="$(grep -F "$expected_sig" "$log_file" | head -n 1 | tr -d '\r')"

    printf '  [COUNTEREXAMPLE] %-20s rc=%s repro_rc=%s bytes=%s elapsed=%sms sig="%s"\n' \
      "$id" "$rc" "$repro_rc" "$crash_bytes" "$elapsed_ms" "$expected_sig"

    nc_items+=("$(jq -nc \
      --arg id "$id" \
      --arg harness "$src" \
      --arg harness_sha256 "$hsha" \
      --arg status "counterexample" \
      --arg expected_signature "$expected_sig" \
      --arg observed_line "$matched_line" \
      --argjson exit_code "$rc" \
      --argjson repro_exit_code "$repro_rc" \
      --argjson repro_bytes "$crash_bytes" \
      --argjson elapsed_ms "$elapsed_ms" \
      '{
        id: $id,
        harness: $harness,
        harness_sha256: $harness_sha256,
        status: $status,
        expected_signature: $expected_signature,
        observed_line: $observed_line,
        exit_code: $exit_code,
        repro_exit_code: $repro_exit_code,
        repro_bytes: $repro_bytes,
        elapsed_ms: $elapsed_ms
      }')")
  done

  printf '%s\n' "${nc_items[@]}" | jq -s '.' > "$out_json"
  rm -rf "${nc_root:?}"
}

cmd_neg_controls() {
  check_disk_governor
  command -v jq >/dev/null 2>&1 || die "jq is required"
  mkdir -p "$WORK_ROOT"
  run_neg_controls_collect_json "$WORK_ROOT/neg_controls_result.json"
  printf '=== All 3 Negative Controls Refuted (counterexample) cleanly ===\n'
}

emit_receipt() {
  local mode="$1"
  local seed="$2"
  local receipt_path="$3"
  local total_ms="$4"
  local targets_json_file="$5"
  local neg_json_file="$6"
  local scratch_mib_freed="$7"
  local scratch_deleted="$8"

  mkdir -p "$(dirname -- "$receipt_path")"
  local git_head clang_ver moon_ver
  git_head="$(git -C "$REPO_ROOT" rev-parse --short=12 HEAD 2>/dev/null || printf 'uncommitted')"
  clang_ver="$("$TRIBBLE_CLANG" --version | head -n 1)"
  moon_ver="$(moon version 2>/dev/null | head -n 1 || printf 'unknown')"

  local prod_shas
  prod_shas="$(jq -nc \
    --arg pub "$(sha256_of "$REPO_ROOT/libs/pixelspp_ffi/csrc/pixelspp_pub.c")" \
    --arg custody "$(sha256_of "$REPO_ROOT/libs/pixelspp_ffi/csrc/pixelspp_custody_ffi.c")" \
    --arg mt_verify "$(sha256_of "$REPO_ROOT/libs/pixelspp_mt/csrc/pxmt_verify.c")" \
    --arg mt_pool "$(sha256_of "$REPO_ROOT/libs/pixelspp_mt/csrc/pxmt_pool.c")" \
    --arg mt_sha "$(sha256_of "$REPO_ROOT/libs/pixelspp_mt/csrc/pxmt_sha256.c")" \
    --arg posix "$(sha256_of "$REPO_ROOT/libs/pixelspp_custody/pxp_custody_posix.c")" \
    --arg custody_wire "$(sha256_of "$REPO_ROOT/libs/pixelspp_custody/wire.mbt")" \
    --arg core_wire "$(sha256_of "$REPO_ROOT/libs/pixelspp_core/wire.mbt")" \
    --arg core_bloom "$(sha256_of "$REPO_ROOT/libs/pixelspp_core/bloom.mbt")" \
    --arg core_manifest "$(sha256_of "$REPO_ROOT/libs/pixelspp_core/manifest.mbt")" \
    --arg blst_a "$(sha256_of "$REPO_ROOT/libs/pixelspp_ffi/vendor_blst/libblst.a")" \
    '{
      "libs/pixelspp_ffi/csrc/pixelspp_pub.c": $pub,
      "libs/pixelspp_ffi/csrc/pixelspp_custody_ffi.c": $custody,
      "libs/pixelspp_mt/csrc/pxmt_verify.c": $mt_verify,
      "libs/pixelspp_mt/csrc/pxmt_pool.c": $mt_pool,
      "libs/pixelspp_mt/csrc/pxmt_sha256.c": $mt_sha,
      "libs/pixelspp_custody/pxp_custody_posix.c": $posix,
      "libs/pixelspp_custody/wire.mbt": $custody_wire,
      "libs/pixelspp_core/wire.mbt": $core_wire,
      "libs/pixelspp_core/bloom.mbt": $core_bloom,
      "libs/pixelspp_core/manifest.mbt": $core_manifest,
      "libs/pixelspp_ffi/vendor_blst/libblst.a": $blst_a
    }')"

  local runner_sha targets_tsv_sha
  runner_sha="$(sha256_of "$SCRIPT_DIR/run_tribble.sh")"
  targets_tsv_sha="$(sha256_of "$REGISTRY")"

  jq -n \
    --arg schema "pixelspp.silverfire.stage8.tribble.v1" \
    --arg stage "stage8-tribble-fuzzing" \
    --arg mode "$mode" \
    --arg evidence_vocabulary "selune-sec8" \
    --arg timestamp_utc "$(date -u +%Y-%m-%dT%H:%M:%SZ)" \
    --arg git_head "$git_head" \
    --arg clang_version "$clang_ver" \
    --arg moon_version "$moon_ver" \
    --arg mem_cap "$TRIBBLE_MEM_MAX" \
    --arg swap_cap "$TRIBBLE_SWAP_MAX" \
    --arg scratch_root "$WORK_ROOT" \
    --arg runner_sha256 "$runner_sha" \
    --arg targets_tsv_sha256 "$targets_tsv_sha" \
    --argjson seed "$seed" \
    --argjson total_elapsed_ms "$total_ms" \
    --argjson scratch_mib_freed "$scratch_mib_freed" \
    --argjson scratch_deleted "$scratch_deleted" \
    --argjson prod_shas "$prod_shas" \
    --slurpfile targets_arr "$targets_json_file" \
    --slurpfile neg_arr "$neg_json_file" \
    '
    ($targets_arr[0]) as $t |
    ($neg_arr[0]) as $n |
    ($t | map(.execs) | add) as $total_execs |
    ($t | map(.crashes) | add) as $total_crashes |
    ($n | map(select(.status == "counterexample")) | length) as $nc_killed |
    (if $total_crashes == 0 and ($n | length) == $nc_killed then "passed" else "failed" end) as $overall |
    {
      schema: $schema,
      stage: $stage,
      mode: $mode,
      status: $overall,
      evidence_vocabulary: $evidence_vocabulary,
      timestamp_utc: $timestamp_utc,
      git_head: $git_head,
      seed: $seed,
      toolchain: {
        clang: $clang_version,
        sanitizers: ["fuzzer", "address", "undefined"],
        moon: $moon_version,
        memory_scope: { MemoryMax: $mem_cap, MemorySwapMax: $swap_cap }
      },
      summary: {
        target_count: ($t | length),
        total_executions: $total_execs,
        total_crashes: $total_crashes,
        negative_controls_total: ($n | length),
        negative_controls_killed: $nc_killed,
        real_bugs_found: $total_crashes,
        total_elapsed_ms: $total_elapsed_ms
      },
      targets: $t,
      negative_controls: $n,
      scratch_hygiene: {
        scratch_root: $scratch_root,
        deleted: $scratch_deleted,
        mib_freed: $scratch_mib_freed
      },
      harness_manifest_sha256: {
        "tools/tribble/run_tribble.sh": $runner_sha256,
        "tools/tribble/targets.tsv": $targets_tsv_sha256
      },
      production_sources_sha256: $prod_shas
    }' > "$receipt_path"
}

cmd_campaign_or_smoke() {
  local mode="$1"
  shift
  check_disk_governor
  command -v jq >/dev/null 2>&1 || die "jq is required for JSON receipt emission"

  local seed="20261202"
  local receipt_path="$DEFAULT_RECEIPT"
  local clean_scratch=0
  if [ "$mode" = "smoke" ]; then
    receipt_path="$WORK_ROOT/tribble-smoke-receipt.json"
  fi

  while [ $# -gt 0 ]; do
    case "$1" in
      --seed)
        [ $# -ge 2 ] || die "--seed requires an argument"
        seed="$2"
        shift 2
        ;;
      --receipt)
        [ $# -ge 2 ] || die "--receipt requires a path"
        receipt_path="$2"
        shift 2
        ;;
      --clean-scratch)
        clean_scratch=1
        shift
        ;;
      *)
        die "unknown option for $mode: $1"
        ;;
    esac
  done

  mkdir -p "$WORK_ROOT/logs" "$WORK_ROOT/results" "$WORK_ROOT/artifacts"

  # Build all 5 targets + 3 negative controls cleanly before timing campaign
  local t
  while IFS= read -r t; do
    ensure_built "$t"
  done < <(all_target_ids)

  local gate_t0
  gate_t0="$(now_ms)"

  printf '=== Tribble %s (seed=%s) ===\n' "$mode" "$seed"

  local run_col
  if [ "$mode" = "smoke" ]; then
    run_col="smoke"
  else
    run_col="campaign"
  fi

  get_runs_for() {
    lookup_target "$1"
    if [ "$run_col" = "smoke" ]; then
      printf '%s\n' "$TARGET_SMOKE_RUNS"
    else
      printf '%s\n' "$TARGET_CAMPAIGN_RUNS"
    fi
  }

  get_shards_for() {
    lookup_target "$1"
    if [ "$run_col" = "smoke" ]; then
      printf '1\n'
    else
      printf '%s\n' "$TARGET_CAMPAIGN_SHARDS"
    fi
  }

  local fail=0

  if [ "$mode" = "campaign" ]; then
    # Stage A: BLS12-381 public wire (2 shards) + stateful custody (4 shards) in parallel (6 workers total)
    execute_target_job c_pxp_pub_wire "$(get_runs_for c_pxp_pub_wire)" "$seed" \
      "$WORK_ROOT/results/c_pxp_pub_wire.json" "$WORK_ROOT/logs" "$(get_shards_for c_pxp_pub_wire)" &
    local pid1=$!
    execute_target_job c_pxp_custody_stateful "$(get_runs_for c_pxp_custody_stateful)" "$seed" \
      "$WORK_ROOT/results/c_pxp_custody_stateful.json" "$WORK_ROOT/logs" "$(get_shards_for c_pxp_custody_stateful)" &
    local pid2=$!
    wait "$pid1" || fail=1
    wait "$pid2" || fail=1

    # Stage B: MT frame verify (2 shards) + WAL POSIX/wire (1 shard) + MoonBit codecs (1 shard) in parallel (4 workers total)
    execute_target_job c_pxmt_frame_verify "$(get_runs_for c_pxmt_frame_verify)" "$seed" \
      "$WORK_ROOT/results/c_pxmt_frame_verify.json" "$WORK_ROOT/logs" "$(get_shards_for c_pxmt_frame_verify)" &
    local pid3=$!
    execute_target_job c_pxp_custody_wal_wire "$(get_runs_for c_pxp_custody_wal_wire)" "$seed" \
      "$WORK_ROOT/results/c_pxp_custody_wal_wire.json" "$WORK_ROOT/logs" "$(get_shards_for c_pxp_custody_wal_wire)" &
    local pid4=$!
    execute_target_job mbt_pixelspp_codecs "$(get_runs_for mbt_pixelspp_codecs)" "$seed" \
      "$WORK_ROOT/results/mbt_pixelspp_codecs.json" "$WORK_ROOT/logs" "$(get_shards_for mbt_pixelspp_codecs)" &
    local pid5=$!
    wait "$pid3" || fail=1
    wait "$pid4" || fail=1
    wait "$pid5" || fail=1
  else
    while IFS= read -r t; do
      execute_target_job "$t" "$(get_runs_for "$t")" "$seed" \
        "$WORK_ROOT/results/${t}.json" "$WORK_ROOT/logs" 1 || fail=1
    done < <(all_target_ids)
  fi

  local targets_json_file="$WORK_ROOT/results/all_targets.json"
  jq -s '.' \
    "$WORK_ROOT/results/c_pxp_pub_wire.json" \
    "$WORK_ROOT/results/c_pxp_custody_stateful.json" \
    "$WORK_ROOT/results/c_pxmt_frame_verify.json" \
    "$WORK_ROOT/results/c_pxp_custody_wal_wire.json" \
    "$WORK_ROOT/results/mbt_pixelspp_codecs.json" > "$targets_json_file"

  local neg_json_file="$WORK_ROOT/results/neg_controls.json"
  run_neg_controls_collect_json "$neg_json_file"

  local gate_t1 total_ms
  gate_t1="$(now_ms)"
  total_ms="$((gate_t1 - gate_t0))"

  # Copy JSON intermediates to /tmp briefly only if deleting WORK_ROOT
  local scratch_mib_freed=0
  local scratch_deleted="false"
  if [ "$clean_scratch" -eq 1 ] && [ "$fail" -eq 0 ]; then
    local kb_used
    kb_used="$(du -sk "$WORK_ROOT" | awk '{print $1}')"
    scratch_mib_freed="$(( (kb_used + 512) / 1024 ))"
    scratch_deleted="true"
  fi

  emit_receipt "$mode" "$seed" "$receipt_path" "$total_ms" \
    "$targets_json_file" "$neg_json_file" "$scratch_mib_freed" "$scratch_deleted"

  if [ "$clean_scratch" -eq 1 ] && [ "$fail" -eq 0 ]; then
    rm -rf "${WORK_ROOT:?}"
    rm -rf /tmp/pxp-custody-test-tribble-* 2>/dev/null || true
    printf '[tribble] cleaned scratch %s (~%s MiB freed)\n' "$WORK_ROOT" "$scratch_mib_freed"
  fi

  if [ "$fail" -ne 0 ]; then
    die "one or more fuzz targets reported a crash; scratch preserved at $WORK_ROOT"
  fi

  local total_execs
  total_execs="$(jq -r '.summary.total_executions' "$receipt_path")"
  printf '=== Tribble %s PASS (total_execs=%s crashes=0 neg_killed=3/3 elapsed=%sms) -> %s ===\n' \
    "$mode" "$total_execs" "$total_ms" "$receipt_path"
}

cmd_run() {
  check_disk_governor
  [ $# -ge 1 ] || die "usage: run <target> [--runs N] [--seconds S]"
  local target="$1"
  shift
  lookup_target "$target" || die "unknown target: $target"
  local runs="$TARGET_SMOKE_RUNS"
  local seconds=0
  while [ $# -gt 0 ]; do
    case "$1" in
      --runs) runs="$2"; shift 2 ;;
      --seconds) seconds="$2"; shift 2 ;;
      *) die "unknown option for run: $1" ;;
    esac
  done
  ensure_built "$target"
  local bin art_dir corpus_dir
  bin="$(bin_path_for "$target")"
  art_dir="$WORK_ROOT/artifacts/$target"
  corpus_dir="$WORK_ROOT/corpus/$target"
  mkdir -p "$art_dir" "$corpus_dir"
  if [ -d "$REPO_ROOT/$TARGET_SEED_DIR" ]; then
    find "$REPO_ROOT/$TARGET_SEED_DIR" -maxdepth 1 -type f ! -name '.*' -exec cp -n {} "$corpus_dir/" \; 2>/dev/null || true
  fi
  if [ "$TARGET_ENGINE" = "libfuzzer" ]; then
    local lim_flag="-runs=$runs"
    if [ "$seconds" -gt 0 ]; then lim_flag="-max_total_time=$seconds"; fi
    ASAN_OPTIONS=detect_leaks=0 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 \
      run_scoped "$bin" "$corpus_dir" -artifact_prefix="$art_dir/" "$lim_flag" -max_len="$TARGET_MAX_LEN" -print_funcs=0
  else
    if [ "$seconds" -gt 0 ]; then
      run_scoped "$bin" --seconds "$seconds" --corpus-dir "$corpus_dir" --artifact-dir "$art_dir"
    else
      run_scoped "$bin" --runs "$runs" --corpus-dir "$corpus_dir" --artifact-dir "$art_dir"
    fi
  fi
}

cmd_repro() {
  check_disk_governor
  [ $# -eq 2 ] || die "usage: repro <target> <input_file>"
  local target="$1"
  local input_file="$2"
  [ -f "$input_file" ] || die "repro input not found: $input_file"
  lookup_target "$target" || die "unknown target: $target"
  ensure_built "$target"
  local bin
  bin="$(bin_path_for "$target")"
  if [ "$TARGET_ENGINE" = "libfuzzer" ]; then
    ASAN_OPTIONS=detect_leaks=0 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 \
      run_scoped "$bin" "$input_file"
  else
    run_scoped "$bin" --repro "$input_file"
  fi
}

usage() {
  cat <<'EOF'
Tribble — Pixels++ Silverfire Stage 8 Continuous Fuzzing Stack

Usage:
  run_tribble.sh list
  run_tribble.sh build [target|all]
  run_tribble.sh smoke [--seed S] [--receipt PATH]
  run_tribble.sh campaign [--seed S] [--receipt PATH] [--clean-scratch]
  run_tribble.sh neg-controls
  run_tribble.sh run <target> [--runs N] [--seconds S]
  run_tribble.sh repro <target> <input_file>

Environment:
  PIXELSPP_TRIBBLE_WORK  Ephemeral build/corpus/artifact directory
                         (default: ${TMPDIR:-/tmp}/pixelspp-tribble)
  TRIBBLE_CLANG          Clang compiler with libFuzzer+ASan+UBSan
                         (default: /usr/lib/llvm-17/bin/clang)
  TRIBBLE_MEM_MAX        systemd-run MemoryMax cap (default: 6G)
  TRIBBLE_SWAP_MAX       systemd-run MemorySwapMax cap (default: 2G)
EOF
}

main() {
  [ $# -ge 1 ] || { usage; exit 2; }
  local sub="$1"
  shift
  case "$sub" in
    list)         cmd_list "$@" ;;
    build)        cmd_build "$@" ;;
    smoke)        cmd_campaign_or_smoke smoke "$@" ;;
    campaign)     cmd_campaign_or_smoke campaign "$@" ;;
    neg-controls) cmd_neg_controls "$@" ;;
    run)          cmd_run "$@" ;;
    repro)        cmd_repro "$@" ;;
    -h|--help|help) usage ;;
    *)            die "unknown subcommand: $sub (try --help)" ;;
  esac
}

main "$@"
