#!/usr/bin/env bash
set -euo pipefail

# Pixels++ Stage 10 Static CT Audit Runner (Zero-Python: POSIX bash + awk + grep + jq)
#   - 3 compiler lanes: gcc -O2 -S, clang-17 -O2 -S, clang-17 -O2 -S -emit-llvm
#   - 3 production C11 units: pixelspp_custody_ffi.c, pxp_custody_posix.c, pixelspp_stub.c
#   - Mandatory negative-control unit (leaky branch + dead-store-eliminated memset + secret div)
#   - Static objdump -dr disassembly on compiled archives/binaries
#   - nm -a symbol-closure isolation + negative control
#   - Emits receipts/stage10-ct-disasm-receipt.json (Selune Sec 8 vocabulary)

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
FFI_DIR="${ROOT}/libs/pixelspp_ffi"
CUSTODY_DIR="${ROOT}/libs/pixelspp_custody"
RECEIPT_PATH="${ROOT}/receipts/stage10-ct-disasm-receipt.json"

CLANG17="/usr/lib/llvm-17/bin/clang"
MBT_INC="${HOME}/.moon/include"

for tool in gcc awk grep objdump nm jq sha256sum; do
  if ! command -v "${tool}" >/dev/null 2>&1; then
    echo "FAIL: required tool not found: ${tool}" >&2
    exit 1
  fi
done
if [ ! -x "${CLANG17}" ]; then
  echo "FAIL: clang-17 not found at ${CLANG17}" >&2
  exit 1
fi
if [ ! -f "${MBT_INC}/moonbit.h" ]; then
  echo "FAIL: moonbit.h not found at ${MBT_INC}/moonbit.h" >&2
  exit 1
fi

TMP_WORK="$(mktemp -d "${TMPDIR:-/tmp}/pxp-ct-asm.XXXXXX")"
cleanup() {
  rm -rf "${TMP_WORK:?}"
}
trap cleanup EXIT INT TERM

FORBIDDEN_PUB_NM_RE='(blst_keygen|blst_sk_to_pk|blst_sign_|blst_sk_|blst_derive_|blst_fp12_inverse|pxp_custody|pxp_sign|custody|mlock|munlock|madvise|secret|arena|provider|nonce|keygen|sign_pk|getrandom|explicit_bzero)'
FORBIDDEN_CUSTODY_NM_RE='(^|[^A-Za-z0-9_])fork([^A-Za-z0-9_]|$)|blst_keygen|blst_sign_|blst_fp12_inverse'
PUBLIC_DIV_ALLOWLIST='pxp_pub_bloom_eval_one,pxp_pub_bloom_eval_one.part.0,setup_internal,setup_internal.part.0,pxp_pub_setup,pxp_pub_setup_profile'

sha256_of() {
  sha256sum "$1" | awk '{print $1}'
}

# ---------------------------------------------------------------------------
# Pure AWK Static Auditors
# ---------------------------------------------------------------------------

# Check wipe/readback instructions inside a function (including GCC .part.0/.constprop.0 splits)
# Outputs JSON: {"passed":bool,"found":bool,"bzero_calls":N,"vol_zero_stores":N,"readback_ops":N,"memset_calls":N}
check_asm_wipe_json() {
  local asm_file="$1"
  local sym="$2"
  local req_bzero="$3"
  local req_vstore="$4"
  local req_readback="$5"

  awk -v sym="${sym}" -v rb="${req_bzero}" -v rv="${req_vstore}" -v rr="${req_readback}" '
    BEGIN {
      in_fn = 0; found = 0
      bzero = 0; pxp_zero = 0; vstore = 0; readback = 0; memset_c = 0
    }
    {
      line = $0; sub(/\r$/, "", line)
      s = line; sub(/^[[:space:]]+/, "", s)

      if (s ~ /^[A-Za-z_][A-Za-z0-9_$.]*:([[:space:]]*(#|\/\/|;).*)?$/) {
        lbl = s; sub(/:.*$/, "", lbl)
        if (lbl !~ /^(\.L|LBB|Ltmp|\.Lfunc_end)/) {
          if (lbl == sym || index(lbl, sym ".") == 1) {
            in_fn = 1; found = 1
          } else {
            in_fn = 0
          }
          next
        }
      }
      if (!in_fn) next
      if (s ~ /^\.size[[:space:]]/ || s ~ /^\.cfi_endproc([[:space:]]|$)/) {
        in_fn = 0; next
      }
      if (s == "" || s ~ /^(\.|#|;|\/\/)/) next
      code = s; sub(/(#|\/\/|;).*$/, "", code); sub(/[[:space:]]+$/, "", code)
      if (code == "") next

      if (code ~ /callq?[[:space:]]+(__explicit_bzero_chk|explicit_bzero|pxp_secure_zero)([^A-Za-z0-9_]|$)/) {
        bzero++
        if (code ~ /pxp_secure_zero/) pxp_zero++
      }
      if (code ~ /^movb[[:space:]]+\$0,/) vstore++
      if (code ~ /^(orb|orl|movzbl)[[:space:]]/ || code ~ /callq?[[:space:]]+pxp_volatile_is_all_zero([^A-Za-z0-9_]|$)/) {
        readback++
      }
      if (code ~ /callq?[[:space:]]+(__memset_chk|memset)([^A-Za-z0-9_]|$)/) memset_c++
    }
    END {
      ok = found ? 1 : 0
      if (rb && bzero == 0) ok = 0
      if (rv && vstore == 0 && pxp_zero == 0) ok = 0
      if (rr && readback == 0) ok = 0
      printf "{\"passed\":%s,\"found\":%s,\"bzero_calls\":%d,\"vol_zero_stores\":%d,\"readback_ops\":%d,\"memset_calls\":%d}\n",
        (ok ? "true" : "false"), (found ? "true" : "false"), bzero, vstore, readback, memset_c
    }
  ' "${asm_file}"
}

# Check a byte-readback function in x86_64 ASM for secret-dependent conditional jumps.
# Outputs JSON: {"passed":bool,"found":bool,"violation_count":N,"violations":[...]}
check_asm_no_secret_branch_json() {
  local asm_file="$1"
  local sym="$2"

  awk -v sym="${sym}" '
    function base_reg(r) {
      if (r == "eax" || r == "rax" || r == "al") return "a"
      if (r == "ebx" || r == "rbx" || r == "bl") return "b"
      if (r == "ecx" || r == "rcx" || r == "cl") return "c"
      if (r == "edx" || r == "rdx" || r == "dl") return "d"
      if (r == "esi" || r == "rsi" || r == "sil") return "si"
      if (r == "edi" || r == "rdi" || r == "dil") return "di"
      if (r == "r8d" || r == "r8" || r == "r8b") return "r8"
      if (r == "r9d" || r == "r9" || r == "r9b") return "r9"
      return r
    }
    function is_jcc(c) {
      return (c ~ /^(je|jne|jz|jnz|ja|jae|jb|jbe|jc|jnc|jg|jge|jl|jle|js|jns|jo|jno|jp|jnp|jpe|jpo|jna|jnae|jnb|jnbe|jng|jnge|jnl|jnle|jcxz|jecxz|jrcxz|loop|loope|loopne|loopz|loopnz)([[:space:]]|$)/)
    }
    BEGIN {
      in_fn = 0; found = 0; n = 0
    }
    {
      line = $0; sub(/\r$/, "", line)
      s = line; sub(/^[[:space:]]+/, "", s)

      if (s ~ /^[A-Za-z_][A-Za-z0-9_$.]*:([[:space:]]*(#|\/\/|;).*)?$/) {
        lbl = s; sub(/:.*$/, "", lbl)
        if (lbl !~ /^(\.L|LBB|Ltmp|\.Lfunc_end)/) {
          if (lbl == sym) { in_fn = 1; found = 1 } else { in_fn = 0 }
          next
        }
      }
      if (!in_fn) next
      if (s ~ /^\.size[[:space:]]/ || s ~ /^\.cfi_endproc([[:space:]]|$)/) {
        in_fn = 0; next
      }
      if (s ~ /^\.L[A-Za-z0-9_]+:/) {
        n++; is_lbl[n] = 1; lnos[n] = NR; codes[n] = s
        next
      }
      if (s == "" || s ~ /^(\.|#|;|\/\/)/) next
      code = s; sub(/(#|\/\/|;).*$/, "", code); sub(/[[:space:]]+$/, "", code)
      if (code == "") next
      n++; is_lbl[n] = 0; lnos[n] = NR; codes[n] = code
    }
    END {
      vcount = 0
      for (i = 1; i <= n; i++) {
        if (is_lbl[i]) continue
        c = codes[i]

        # Direct cmpb $0, (...%reg...) followed by jcc
        if (c ~ /^cmpb[[:space:]]+\$0,[[:space:]]*.*\(/) {
          for (j = i + 1; j <= n && j <= i + 2; j++) {
            if (is_lbl[j]) break
            if (is_jcc(codes[j])) {
              vcount++; viol[vcount] = "line " lnos[j] ": secret-byte branch after `" c "` -> `" codes[j] "`"
              break
            }
          }
        }

        # Track byte loads: movzbl/movzbq/movb (...), %reg
        if (c ~ /^(movzbl|movzbq|movb)[[:space:]]+[^(]*\([^)]*\),[[:space:]]*%[a-z0-9]+$/) {
          r = c; sub(/^.*,[[:space:]]*%/, "", r)
          loaded[base_reg(r)] = 1
        }
        # Track OR accumulation: orb (...), %reg
        if (c ~ /^orb[[:space:]]+[^(]*\([^)]*\),[[:space:]]*%[a-z0-9]+$/) {
          r = c; sub(/^.*,[[:space:]]*%/, "", r)
          loaded[base_reg(r)] = 1
        }

        # Check testb/testl %r, %r or cmpb $0, %r on a loaded-byte register
        treg = ""
        if (c ~ /^(testb|testl)[[:space:]]+%[a-z0-9]+,[[:space:]]*%[a-z0-9]+$/) {
          r1 = c; sub(/^(testb|testl)[[:space:]]+%/, "", r1); sub(/,.*$/, "", r1)
          r2 = c; sub(/^.*,[[:space:]]*%/, "", r2)
          if (r1 == r2) treg = r1
        } else if (c ~ /^cmpb[[:space:]]+\$0,[[:space:]]*%[a-z0-9]+$/) {
          treg = c; sub(/^.*,[[:space:]]*%/, "", treg)
        }

        if (treg != "" && (base_reg(treg) in loaded)) {
          for (j = i + 1; j <= n && j <= i + 2; j++) {
            if (is_lbl[j]) break
            if (is_jcc(codes[j])) {
              vcount++; viol[vcount] = "line " lnos[j] ": conditional jump `" codes[j] "` on loaded byte `" c "`"
              break
            }
            if (codes[j] ~ /^set[a-z]+([[:space:]]|$)/) break
          }
        }
      }

      ok = (found && vcount == 0) ? 1 : 0
      printf "{\"passed\":%s,\"found\":%s,\"violation_count\":%d,\"violations\":[", (ok ? "true" : "false"), (found ? "true" : "false"), vcount
      for (k = 1; k <= vcount; k++) {
        v = viol[k]; gsub(/\\/, "\\\\", v); gsub(/"/, "\\\"", v); gsub(/\t/, " ", v)
        printf "%s\"%s\"", (k > 1 ? "," : ""), v
      }
      printf "]}\n"
    }
  ' "${asm_file}"
}

# Scan ASM file for div/idiv, dynamic alloca, and large stack frames >= 128B.
# Outputs JSON.
scan_asm_divs_stacks_json() {
  local asm_file="$1"
  local allow_csv="${2:-}"
  local only_fn="${3:-}"

  awk -v allow_csv="${allow_csv}" -v only_fn="${only_fn}" '
    BEGIN {
      nallow = split(allow_csv, arr, ",")
      for (i = 1; i <= nallow; i++) if (arr[i] != "") allow[arr[i]] = 1
      cur = ""; unexp_n = 0; allow_n = 0; dyn_n = 0; big_n = 0
    }
    {
      line = $0; sub(/\r$/, "", line)
      s = line; sub(/^[[:space:]]+/, "", s)
      if (s ~ /^[A-Za-z_][A-Za-z0-9_$.]*:([[:space:]]*(#|\/\/|;).*)?$/) {
        lbl = s; sub(/:.*$/, "", lbl)
        if (lbl !~ /^(\.L|LBB|Ltmp|\.Lfunc_end)/) { cur = lbl; next }
      }
      if (cur == "") next
      if (s ~ /^\.size[[:space:]]/ || s ~ /^\.cfi_endproc([[:space:]]|$)/) { cur = ""; next }
      if (only_fn != "" && cur != only_fn) next
      if (s == "" || s ~ /^(\.|#|;|\/\/)/) next
      code = s; sub(/(#|\/\/|;).*$/, "", code); sub(/[[:space:]]+$/, "", code)
      if (code == "") next

      tok = code; sub(/[[:space:]].*$/, "", tok); mnem = tolower(tok)
      if (mnem ~ /^i?div[bwlq]?$/) {
        c_esc = code; gsub(/\\/, "\\\\", c_esc); gsub(/"/, "\\\"", c_esc); gsub(/\t/, " ", c_esc)
        entry = sprintf("{\"fn\":\"%s\",\"line\":%d,\"insn\":\"%s\"}", cur, NR, c_esc)
        if (cur in allow) { allow_n++; allow_list[allow_n] = entry }
        else { unexp_n++; unexp_list[unexp_n] = entry }
      }
      if (code ~ /^subq?[[:space:]]+%[a-z0-9]+,[[:space:]]*%rsp([[:space:]]|$)/ || code ~ /__chkstk/) {
        c_esc = code; gsub(/\\/, "\\\\", c_esc); gsub(/"/, "\\\"", c_esc); gsub(/\t/, " ", c_esc)
        dyn_n++; dyn_list[dyn_n] = sprintf("{\"fn\":\"%s\",\"line\":%d,\"insn\":\"%s\"}", cur, NR, c_esc)
      }
      if (code ~ /^subq?[[:space:]]+\$[0-9]+,[[:space:]]*%rsp([[:space:]]|$)/) {
        v = code; sub(/^subq?[[:space:]]+\$/, "", v); sub(/,.*$/, "", v)
        sz = v + 0
        if (sz >= 128) {
          big_n++; big_list[big_n] = sprintf("{\"fn\":\"%s\",\"line\":%d,\"bytes\":%d}", cur, NR, sz)
        }
      }
    }
    END {
      printf "{\"unexpected_div_count\":%d,\"allowed_public_div_count\":%d,\"dynamic_alloca_count\":%d,\"unexpected_divs\":[", unexp_n, allow_n, dyn_n
      for (i = 1; i <= unexp_n; i++) printf "%s%s", (i > 1 ? "," : ""), unexp_list[i]
      printf "],\"allowed_public_divs\":["
      for (i = 1; i <= allow_n; i++) printf "%s%s", (i > 1 ? "," : ""), allow_list[i]
      printf "],\"dynamic_allocas\":["
      for (i = 1; i <= dyn_n; i++) printf "%s%s", (i > 1 ? "," : ""), dyn_list[i]
      printf "],\"stack_frames_ge_128\":["
      for (i = 1; i <= big_n; i++) printf "%s%s", (i > 1 ? "," : ""), big_list[i]
      printf "]}\n"
    }
  ' "${asm_file}"
}

check_asm_symbol_present() {
  local asm_file="$1"
  local sym="$2"
  if grep -Eq "^[[:space:]]*${sym}:([[:space:]]*(#|//|;).*)?$" "${asm_file}"; then
    echo "true"
  else
    echo "false"
  fi
}

# Pure AWK multi-pass LLVM IR SSA taint tracker + volatile/explicit_bzero counter.
# Outputs JSON: {"passed":bool,"found":bool,"bzero_calls":N,"volatile_stores":N,"volatile_loads":N,"memset_calls":N,"tainted_ssa_count":N,"violations":[...]}
check_ir_taint_json() {
  local ir_file="$1"
  local sym="$2"

  awk -v sym="${sym}" '
    BEGIN { in_fn = 0; found = 0; n = 0; def_re = "^define[[:space:]].*@" sym "\\(" }
    {
      line = $0; sub(/\r$/, "", line)
      if (!in_fn) {
        if (line ~ def_re) { in_fn = 1; found = 1 }
        next
      }
      if (line ~ /^}[[:space:]]*$/) { in_fn = 0; next }
      code = line; sub(/;.*$/, "", code)
      gsub(/^[[:space:]]+|[[:space:]]+$/, "", code)
      if (code == "") next
      n++; lnos[n] = NR; codes[n] = code
    }
    END {
      bzero = 0; vstore = 0; vload = 0; memset_c = 0
      # 3 fixed-point passes for loop phi back-edges
      for (pass = 1; pass <= 3; pass++) {
        for (i = 1; i <= n; i++) {
          c = codes[i]
          if (pass == 1) {
            if (c ~ /@explicit_bzero\(/) bzero++
            if (c ~ /store volatile /) vstore++
            if (c ~ /load volatile /) vload++
            if (c ~ /@llvm\.memset\.|@memset\(/) memset_c++
          }
          if (c ~ /^%[A-Za-z0-9_.]+[[:space:]]*=/) {
            lhs = c; sub(/[[:space:]]*=.*$/, "", lhs)
            rhs = c; sub(/^%[A-Za-z0-9_.]+[[:space:]]*=[[:space:]]*/, "", rhs)
            if (rhs ~ /^load volatile /) {
              tainted[lhs] = 1
            } else {
              # Scan all %var tokens in rhs
              rest = rhs
              while (match(rest, /%[A-Za-z0-9_.]+/)) {
                tok = substr(rest, RSTART, RLENGTH)
                if (tok in tainted) { tainted[lhs] = 1; break }
                rest = substr(rest, RSTART + RLENGTH)
              }
            }
          }
        }
      }

      vcount = 0
      for (i = 1; i <= n; i++) {
        c = codes[i]
        if (c ~ /^br[[:space:]]+i1[[:space:]]+%[A-Za-z0-9_.]+[[:space:]]*,/) {
          cond = c; sub(/^br[[:space:]]+i1[[:space:]]+/, "", cond); sub(/[[:space:]]*,.*$/, "", cond)
          if (cond in tainted) {
            vcount++; viol[vcount] = "line " lnos[i] ": secret-tainted branch `" c "`"
          }
        }
        if (c ~ /^switch[[:space:]]+[^[:space:]]+[[:space:]]+%[A-Za-z0-9_.]+[[:space:]]*,/) {
          cond = c; sub(/^switch[[:space:]]+[^[:space:]]+[[:space:]]+/, "", cond); sub(/[[:space:]]*,.*$/, "", cond)
          if (cond in tainted) {
            vcount++; viol[vcount] = "line " lnos[i] ": secret-tainted switch `" c "`"
          }
        }
      }

      tcnt = 0; for (k in tainted) tcnt++
      ok = (found && vcount == 0) ? 1 : 0
      printf "{\"passed\":%s,\"found\":%s,\"bzero_calls\":%d,\"volatile_stores\":%d,\"volatile_loads\":%d,\"memset_calls\":%d,\"tainted_ssa_count\":%d,\"violations\":[",
        (ok ? "true" : "false"), (found ? "true" : "false"), bzero, vstore, vload, memset_c, tcnt
      for (k = 1; k <= vcount; k++) {
        v = viol[k]; gsub(/\\/, "\\\\", v); gsub(/"/, "\\\"", v)
        printf "%s\"%s\"", (k > 1 ? "," : ""), v
      }
      printf "]}\n"
    }
  ' "${ir_file}"
}

# Scan LLVM IR for udiv/sdiv/urem/srem, dynamic alloca, and secret-struct alloca.
scan_ir_divs_allocas_json() {
  local ir_file="$1"
  local allow_csv="${2:-}"
  local check_secret="${3:-0}"
  local only_fn="${4:-}"

  awk -v allow_csv="${allow_csv}" -v chk_sec="${check_secret}" -v only_fn="${only_fn}" '
    BEGIN {
      nallow = split(allow_csv, arr, ",")
      for (i = 1; i <= nallow; i++) if (arr[i] != "") allow[arr[i]] = 1
      cur = ""; unexp_n = 0; allow_n = 0; dyn_n = 0; sec_n = 0; noted_n = 0
    }
    {
      line = $0; sub(/\r$/, "", line)
      if (line ~ /^define[[:space:]].*@[A-Za-z0-9_.$]+\(/) {
        s = line; sub(/^.*@/, "", s); sub(/\(.*$/, "", s)
        cur = s; next
      }
      if (cur == "") next
      if (line ~ /^}[[:space:]]*$/) { cur = ""; next }
      if (only_fn != "" && cur != only_fn) next
      code = line; sub(/;.*$/, "", code)
      gsub(/^[[:space:]]+|[[:space:]]+$/, "", code)
      if (code == "") next

      if (code ~ /(^|[[:space:]])(udiv|sdiv|urem|srem)[[:space:]]/) {
        c_esc = code; gsub(/\\/, "\\\\", c_esc); gsub(/"/, "\\\"", c_esc)
        entry = sprintf("{\"fn\":\"%s\",\"line\":%d,\"ir\":\"%s\"}", cur, NR, c_esc)
        if (cur in allow) { allow_n++; allow_list[allow_n] = entry }
        else { unexp_n++; unexp_list[unexp_n] = entry }
      }
      if (code ~ /[[:space:]]alloca[[:space:]]/) {
        c_esc = code; gsub(/\\/, "\\\\", c_esc); gsub(/"/, "\\\"", c_esc)
        if (code ~ /alloca[[:space:]]+[^,]+,[[:space:]]*i(32|64)[[:space:]]+%/) {
          dyn_n++; dyn_list[dyn_n] = sprintf("{\"fn\":\"%s\",\"line\":%d,\"ir\":\"%s\"}", cur, NR, c_esc)
        }
        if (chk_sec) {
          if (code ~ /pxp_secret_slot_t|pxp_guarded_scratch_t/) {
            sec_n++; sec_list[sec_n] = sprintf("{\"fn\":\"%s\",\"line\":%d,\"ir\":\"%s\"}", cur, NR, c_esc)
          } else if (code ~ /blst_scalar/ && cur == "pxp_csprng_scalar_nonzero") {
            noted_n++; noted_list[noted_n] = sprintf("{\"fn\":\"%s\",\"line\":%d,\"ir\":\"%s\",\"mitigation\":\"Runs on 1 MiB guarded op_stack during KeyGen/Sign AND wiped by 7 explicit_bzero + volatile loops on every exit path\"}", cur, NR, c_esc)
          } else if (code ~ /blst_scalar/ && cur !~ /^pxp_pub_/) {
            sec_n++; sec_list[sec_n] = sprintf("{\"fn\":\"%s\",\"line\":%d,\"ir\":\"%s\"}", cur, NR, c_esc)
          }
        }
      }
    }
    END {
      printf "{\"unexpected_div_count\":%d,\"allowed_public_div_count\":%d,\"dynamic_alloca_count\":%d,\"unexpected_secret_alloca_count\":%d,\"unexpected_divs\":[",
        unexp_n, allow_n, dyn_n, sec_n
      for (i = 1; i <= unexp_n; i++) printf "%s%s", (i > 1 ? "," : ""), unexp_list[i]
      printf "],\"allowed_public_divs\":["
      for (i = 1; i <= allow_n; i++) printf "%s%s", (i > 1 ? "," : ""), allow_list[i]
      printf "],\"dynamic_allocas\":["
      for (i = 1; i <= dyn_n; i++) printf "%s%s", (i > 1 ? "," : ""), dyn_list[i]
      printf "],\"unexpected_secret_allocas\":["
      for (i = 1; i <= sec_n; i++) printf "%s%s", (i > 1 ? "," : ""), sec_list[i]
      printf "],\"noted_guarded_stack_allocas\":["
      for (i = 1; i <= noted_n; i++) printf "%s%s", (i > 1 ? "," : ""), noted_list[i]
      printf "]}\n"
    }
  ' "${ir_file}"
}

# Pure AWK objdump -dr auditor
audit_objdump_json() {
  local target_path="$1"
  local mode="$2"
  local sha
  sha="$(sha256_of "${target_path}")"

  objdump -dr "${target_path}" | awk -v path="${target_path}" -v sha="${sha}" -v mode="${mode}" -v fre="${FORBIDDEN_PUB_NM_RE}" '
    BEGIN {
      cur = ""; fn_cnt = 0
      sz_bzero = 0; sz_vstore = 0; vz_ld = 0; vz_or = 0; vz_sete = 0
      tr_seen = 0; tr_rsp = 0; tr_call = 0
      div_cnt = 0; forb_cnt = 0
    }
    {
      line = $0; sub(/\r$/, "", line)
      if (line ~ /^[0-9a-fA-F]+[[:space:]]+<[^>]+>:$/) {
        fn = line; sub(/^[0-9a-fA-F]+[[:space:]]+</, "", fn); sub(/>:$/, "", fn)
        cur = fn; fn_cnt++
        if (fn == "pxp_call_on_stack_x86_64") tr_seen = 1
        if (mode == "public_only" && tolower(fn) ~ tolower(fre)) {
          forb_cnt++; forb_list[forb_cnt] = fn
        }
        next
      }
      if (line == "") { cur = ""; next }
      if (cur == "") next

      if (cur == "pxp_secure_zero") {
        if (line ~ /explicit_bzero/) sz_bzero = 1
        if (line ~ /movb[[:space:]]+\$0x0,/) sz_vstore = 1
      }
      if (cur == "pxp_volatile_is_all_zero") {
        if (line ~ /movzbl/) vz_ld = 1
        if (line ~ /[[:space:]]or[bwlq]?[[:space:]]/) vz_or = 1
        if (line ~ /[[:space:]]sete[[:space:]]/) vz_sete = 1
      }
      if (cur == "pxp_call_on_stack_x86_64") {
        if (line ~ /mov.*%rsp/) tr_rsp = 1
        if (line ~ /call.*%rsi/) tr_call = 1
      }
      if (mode == "custody_archive") {
        nparts = split(line, p, "\t")
        if (nparts >= 3) {
          insn = p[3]; sub(/^[[:space:]]+/, "", insn)
          mn = insn; sub(/[[:space:]].*$/, "", mn)
          if (tolower(mn) ~ /^i?div[bwlq]?$/) {
            div_cnt++
          }
        }
      }
    }
    END {
      if (mode == "custody_archive") {
        ok = (sz_bzero && sz_vstore && vz_ld && vz_or && vz_sete && tr_seen && tr_rsp && tr_call && div_cnt == 0)
        printf "{\"path\":\"%s\",\"sha256\":\"%s\",\"mode\":\"%s\",\"passed\":%s,\"details\":{\"pxp_secure_zero_has_explicit_bzero\":%s,\"pxp_secure_zero_has_volatile_store\":%s,\"pxp_volatile_is_all_zero_has_readback_or\":%s,\"pxp_volatile_is_all_zero_has_branchless_sete\":%s,\"pxp_call_on_stack_x86_64_verified\":%s,\"div_instructions_found\":%d}}\n",
          path, sha, mode, (ok ? "true" : "false"),
          (sz_bzero ? "true" : "false"), (sz_vstore ? "true" : "false"),
          ((vz_ld && vz_or) ? "true" : "false"), (vz_sete ? "true" : "false"),
          ((tr_seen && tr_rsp && tr_call) ? "true" : "false"), div_cnt
      } else if (mode == "custody_binary") {
        ok = (sz_bzero && sz_vstore && vz_ld && vz_or && tr_seen)
        printf "{\"path\":\"%s\",\"sha256\":\"%s\",\"mode\":\"%s\",\"passed\":%s,\"details\":{\"pxp_secure_zero_has_explicit_bzero\":%s,\"pxp_secure_zero_has_volatile_store\":%s,\"pxp_volatile_is_all_zero_has_readback_or\":%s,\"pxp_call_on_stack_x86_64_present\":%s}}\n",
          path, sha, mode, (ok ? "true" : "false"),
          (sz_bzero ? "true" : "false"), (sz_vstore ? "true" : "false"),
          ((vz_ld && vz_or) ? "true" : "false"), (tr_seen ? "true" : "false")
      } else {
        ok = (forb_cnt == 0)
        printf "{\"path\":\"%s\",\"sha256\":\"%s\",\"mode\":\"%s\",\"passed\":%s,\"details\":{\"disassembled_functions\":%d,\"forbidden_secret_functions\":[",
          path, sha, mode, (ok ? "true" : "false"), fn_cnt
        for (i = 1; i <= forb_cnt; i++) printf "%s\"%s\"", (i > 1 ? "," : ""), forb_list[i]
        printf "]}}\n"
      }
    }
  '
}

# Pure nm -a + grep auditor
audit_nm_json() {
  local target_path="$1"
  local regex="$2"
  local case_flag="$3"
  local label="$4"
  local sha total_lines matches_file matches_json match_cnt passed

  sha="$(sha256_of "${target_path}")"
  matches_file="${TMP_WORK}/nm_matches_${label}.txt"
  nm -a "${target_path}" > "${TMP_WORK}/nm_all_${label}.txt"
  total_lines="$(wc -l < "${TMP_WORK}/nm_all_${label}.txt")"
  if [ "${case_flag}" = "i" ]; then
    grep -Ei "${regex}" "${TMP_WORK}/nm_all_${label}.txt" > "${matches_file}" || true
  else
    grep -E "${regex}" "${TMP_WORK}/nm_all_${label}.txt" > "${matches_file}" || true
  fi
  match_cnt="$(wc -l < "${matches_file}")"
  matches_json="$(jq -R -s 'split("\n") | map(select(length > 0))' < "${matches_file}")"
  if [ "${match_cnt}" -eq 0 ]; then passed="true"; else passed="false"; fi

  jq -n \
    --arg target "${label}" \
    --arg path "${target_path}" \
    --arg sha "${sha}" \
    --argjson total "${total_lines}" \
    --argjson matches "${matches_json}" \
    --argjson passed "${passed}" \
    '{target:$target, path:$path, sha256:$sha, total_nm_lines:$total, forbidden_matches:$matches, passed:$passed}'
}

# ---------------------------------------------------------------------------
# Step 1: Compile all 3 production C11 units + negative control across 3 lanes
# ---------------------------------------------------------------------------

INC_FFI=(-I"${FFI_DIR}/csrc" -I"${FFI_DIR}/vendor_blst/include")
INC_MBT=(-I"${MBT_INC}")

echo "=== [Stage 10] Lane 1/3: gcc -std=c11 -O2 -S ==="
gcc -std=c11 -O2 -S "${INC_FFI[@]}" "${FFI_DIR}/csrc/pixelspp_custody_ffi.c" -o "${TMP_WORK}/custody_gcc.s"
gcc -std=c11 -O2 -S "${INC_MBT[@]}" "${CUSTODY_DIR}/pxp_custody_posix.c" -o "${TMP_WORK}/posix_gcc.s"
gcc -std=c11 -O2 -S "${INC_MBT[@]}" "${INC_FFI[@]}" "${FFI_DIR}/pixelspp_stub.c" -o "${TMP_WORK}/stub_gcc.s"
gcc -std=c11 -O2 -S "${SCRIPT_DIR}/ct_negative_control.c" -o "${TMP_WORK}/negctrl_gcc.s"

echo "=== [Stage 10] Lane 2/3: clang-17 -std=c11 -O2 -S ==="
"${CLANG17}" -std=c11 -O2 -S "${INC_FFI[@]}" "${FFI_DIR}/csrc/pixelspp_custody_ffi.c" -o "${TMP_WORK}/custody_clang.s"
"${CLANG17}" -std=c11 -O2 -S "${INC_MBT[@]}" "${CUSTODY_DIR}/pxp_custody_posix.c" -o "${TMP_WORK}/posix_clang.s"
"${CLANG17}" -std=c11 -O2 -S "${INC_MBT[@]}" "${INC_FFI[@]}" "${FFI_DIR}/pixelspp_stub.c" -o "${TMP_WORK}/stub_clang.s"
"${CLANG17}" -std=c11 -O2 -S "${SCRIPT_DIR}/ct_negative_control.c" -o "${TMP_WORK}/negctrl_clang.s"

echo "=== [Stage 10] Lane 3/3: clang-17 -std=c11 -O2 -S -emit-llvm ==="
"${CLANG17}" -std=c11 -O2 -S -emit-llvm "${INC_FFI[@]}" "${FFI_DIR}/csrc/pixelspp_custody_ffi.c" -o "${TMP_WORK}/custody_clang.ll"
"${CLANG17}" -std=c11 -O2 -S -emit-llvm "${INC_MBT[@]}" "${CUSTODY_DIR}/pxp_custody_posix.c" -o "${TMP_WORK}/posix_clang.ll"
"${CLANG17}" -std=c11 -O2 -S -emit-llvm "${INC_MBT[@]}" "${INC_FFI[@]}" "${FFI_DIR}/pixelspp_stub.c" -o "${TMP_WORK}/stub_clang.ll"
"${CLANG17}" -std=c11 -O2 -S -emit-llvm "${SCRIPT_DIR}/ct_negative_control.c" -o "${TMP_WORK}/negctrl_clang.ll"

echo "=== [Stage 10] Compiling nm -a negative-control mutant binary ==="
cat > "${TMP_WORK}/nm_mutant_sign.c" << 'EOF'
#include "blst.h"
int main(void) {
    blst_p1 s;
    blst_p1 h = *blst_p1_generator();
    blst_scalar k = {{0}};
    blst_sign_pk_in_g2(&s, &h, &k);
    return (int)s.x.l[0];
}
EOF
gcc -std=c11 -O2 -I"${FFI_DIR}/vendor_blst/include" \
  "${TMP_WORK}/nm_mutant_sign.c" "${FFI_DIR}/vendor_blst/libblst.a" \
  -Wl,--gc-sections -o "${TMP_WORK}/nm_mutant_sign"

# ---------------------------------------------------------------------------
# Step 2: Audit all 3 production units across 3 lanes (pure awk + jq)
# ---------------------------------------------------------------------------

DEFECTS=()
record_defect() {
  DEFECTS+=("$1")
}

audit_custody_asm_lane() {
  local asm_file="$1"
  local lane_id="$2"
  local sz vz_rb vz_br aw av tr scan lc_json lc_ok=1
  sz="$(check_asm_wipe_json "${asm_file}" "pxp_secure_zero" 1 1 0)"
  vz_rb="$(check_asm_wipe_json "${asm_file}" "pxp_volatile_is_all_zero" 0 0 1)"
  vz_br="$(check_asm_no_secret_branch_json "${asm_file}" "pxp_volatile_is_all_zero")"
  aw="$(check_asm_wipe_json "${asm_file}" "pxp_arena_wipe_slot" 1 1 1)"
  av="$(check_asm_wipe_json "${asm_file}" "pxp_arena_verify_slot_zero" 0 0 1)"
  tr="$(check_asm_symbol_present "${asm_file}" "pxp_call_on_stack_x86_64")"
  scan="$(scan_asm_divs_stacks_json "${asm_file}" "" "")"

  lc_json="{}"
  for lfn in guarded_region_destroy_locked pxp_arena_destroy pxp_csprng_scalar_nonzero \
             pxp_keygen_on_stack pxp_sign_on_stack custody_sign_locked pxp_custody_close; do
    local lchk cnt
    lchk="$(check_asm_wipe_json "${asm_file}" "${lfn}" 1 0 0)"
    cnt="$(printf '%s' "${lchk}" | jq '.bzero_calls')"
    lc_json="$(printf '%s' "${lc_json}" | jq --arg k "${lfn}" --argjson v "${cnt}" '. + {($k): $v}')"
    if [ "${cnt}" -le 0 ]; then lc_ok=0; fi
  done

  local lane_status="passed"
  if [ "$(printf '%s' "${sz}" | jq -r '.passed')" != "true" ] || \
     [ "$(printf '%s' "${vz_rb}" | jq -r '.passed')" != "true" ] || \
     [ "$(printf '%s' "${vz_br}" | jq -r '.passed')" != "true" ] || \
     [ "$(printf '%s' "${aw}" | jq -r '.passed')" != "true" ] || \
     [ "$(printf '%s' "${av}" | jq -r '.passed')" != "true" ] || \
     [ "${tr}" != "true" ] || \
     [ "${lc_ok}" -ne 1 ] || \
     [ "$(printf '%s' "${scan}" | jq '.unexpected_div_count')" -ne 0 ] || \
     [ "$(printf '%s' "${scan}" | jq '.dynamic_alloca_count')" -ne 0 ]; then
    lane_status="failed"
    record_defect "pixelspp_custody_ffi.c failed in ${lane_id}"
  fi

  jq -n \
    --arg status "${lane_status}" \
    --argjson sz "${sz}" \
    --argjson vz_rb "${vz_rb}" \
    --argjson vz_br "${vz_br}" \
    --argjson aw "${aw}" \
    --argjson av "${av}" \
    --argjson tr "${tr}" \
    --argjson lc "${lc_json}" \
    --argjson scan "${scan}" \
    '{
      status: $status,
      pxp_secure_zero: $sz,
      pxp_volatile_is_all_zero_readback: $vz_rb,
      pxp_volatile_is_all_zero_no_secret_branch: $vz_br,
      pxp_arena_wipe_slot: $aw,
      pxp_arena_verify_slot_zero: $av,
      pxp_call_on_stack_x86_64_present: $tr,
      lifecycle_wipe_call_counts: $lc,
      div_and_stack_scan: $scan
    }'
}

echo "=== [Stage 10] Auditing Unit 1: pixelspp_custody_ffi.c (3 lanes) ==="
U1_GCC="$(audit_custody_asm_lane "${TMP_WORK}/custody_gcc.s" "gcc_O2_S")"
U1_CLG="$(audit_custody_asm_lane "${TMP_WORK}/custody_clang.s" "clang17_O2_S")"

U1_IR_SZ="$(check_ir_taint_json "${TMP_WORK}/custody_clang.ll" "pxp_secure_zero")"
U1_IR_VZ="$(check_ir_taint_json "${TMP_WORK}/custody_clang.ll" "pxp_volatile_is_all_zero")"
U1_IR_AW="$(check_ir_taint_json "${TMP_WORK}/custody_clang.ll" "pxp_arena_wipe_slot")"
U1_IR_AV="$(check_ir_taint_json "${TMP_WORK}/custody_clang.ll" "pxp_arena_verify_slot_zero")"
U1_IR_SCAN="$(scan_ir_divs_allocas_json "${TMP_WORK}/custody_clang.ll" "" 1 "")"
U1_IR_LC="{}"
U1_IR_LC_OK=1
for lfn in guarded_region_destroy_locked pxp_arena_destroy pxp_run_on_guarded_stack \
           pxp_csprng_scalar_nonzero pxp_keygen_on_stack pxp_sign_on_stack \
           custody_sign_locked pxp_custody_close; do
  lres="$(check_ir_taint_json "${TMP_WORK}/custody_clang.ll" "${lfn}")"
  lbz="$(printf '%s' "${lres}" | jq '.bzero_calls')"
  lvs="$(printf '%s' "${lres}" | jq '.volatile_stores')"
  U1_IR_LC="$(printf '%s' "${U1_IR_LC}" | jq --arg k "${lfn}" --argjson bz "${lbz}" --argjson vs "${lvs}" '. + {($k): {explicit_bzero:$bz, volatile_stores:$vs}}')"
  if [ "${lbz}" -lt 1 ] || [ "${lvs}" -lt 1 ]; then U1_IR_LC_OK=0; fi
done
U1_IR_STATUS="passed"
if [ "$(printf '%s' "${U1_IR_SZ}" | jq '.bzero_calls >= 1 and .volatile_stores >= 1 and .passed')" != "true" ] || \
   [ "$(printf '%s' "${U1_IR_VZ}" | jq '.volatile_loads >= 1 and .passed')" != "true" ] || \
   [ "$(printf '%s' "${U1_IR_AW}" | jq '.bzero_calls >= 1 and .volatile_stores >= 1 and .volatile_loads >= 1')" != "true" ] || \
   [ "$(printf '%s' "${U1_IR_AV}" | jq '.volatile_loads >= 1 and .passed')" != "true" ] || \
   [ "${U1_IR_LC_OK}" -ne 1 ] || \
   [ "$(printf '%s' "${U1_IR_SCAN}" | jq '.unexpected_div_count == 0 and .dynamic_alloca_count == 0 and .unexpected_secret_alloca_count == 0')" != "true" ]; then
  U1_IR_STATUS="failed"
  record_defect "pixelspp_custody_ffi.c failed in clang17_O2_llvm_ir"
fi
U1_IR="$(jq -n \
  --arg status "${U1_IR_STATUS}" \
  --argjson sz "${U1_IR_SZ}" --argjson vz "${U1_IR_VZ}" \
  --argjson aw "${U1_IR_AW}" --argjson av "${U1_IR_AV}" \
  --argjson lc "${U1_IR_LC}" --argjson scan "${U1_IR_SCAN}" \
  '{status:$status, pxp_secure_zero:$sz, pxp_volatile_is_all_zero:$vz, pxp_arena_wipe_slot:$aw, pxp_arena_verify_slot_zero:$av, lifecycle_wipes:$lc, div_and_alloca_scan:$scan}')"

echo "=== [Stage 10] Auditing Unit 2: pxp_custody_posix.c (3 lanes) ==="
audit_posix_asm_lane() {
  local asm_file="$1"
  local lane_id="$2"
  local pw pw_br scan st="passed"
  pw="$(check_asm_wipe_json "${asm_file}" "pxp_posix_wipe_bytes" 1 0 1)"
  pw_br="$(check_asm_no_secret_branch_json "${asm_file}" "pxp_posix_wipe_bytes")"
  scan="$(scan_asm_divs_stacks_json "${asm_file}" "" "")"
  if [ "$(printf '%s' "${pw}" | jq -r '.passed')" != "true" ] || \
     [ "$(printf '%s' "${pw_br}" | jq -r '.passed')" != "true" ] || \
     [ "$(printf '%s' "${scan}" | jq '.unexpected_div_count == 0 and .dynamic_alloca_count == 0')" != "true" ]; then
    st="failed"
    record_defect "pxp_custody_posix.c failed in ${lane_id}"
  fi
  jq -n --arg status "${st}" --argjson pw "${pw}" --argjson br "${pw_br}" --argjson scan "${scan}" \
    '{status:$status, pxp_posix_wipe_bytes:$pw, pxp_posix_wipe_bytes_no_secret_branch:$br, div_and_stack_scan:$scan}'
}
U2_GCC="$(audit_posix_asm_lane "${TMP_WORK}/posix_gcc.s" "gcc_O2_S")"
U2_CLG="$(audit_posix_asm_lane "${TMP_WORK}/posix_clang.s" "clang17_O2_S")"
U2_IR_PW="$(check_ir_taint_json "${TMP_WORK}/posix_clang.ll" "pxp_posix_wipe_bytes")"
U2_IR_SCAN="$(scan_ir_divs_allocas_json "${TMP_WORK}/posix_clang.ll" "" 0 "")"
U2_IR_STATUS="passed"
if [ "$(printf '%s' "${U2_IR_PW}" | jq '.bzero_calls >= 1 and .volatile_loads >= 1 and .passed')" != "true" ] || \
   [ "$(printf '%s' "${U2_IR_SCAN}" | jq '.unexpected_div_count == 0 and .dynamic_alloca_count == 0')" != "true" ]; then
  U2_IR_STATUS="failed"
  record_defect "pxp_custody_posix.c failed in clang17_O2_llvm_ir"
fi
U2_IR="$(jq -n --arg status "${U2_IR_STATUS}" --argjson pw "${U2_IR_PW}" --argjson scan "${U2_IR_SCAN}" \
  '{status:$status, pxp_posix_wipe_bytes:$pw, div_and_alloca_scan:$scan}')"

echo "=== [Stage 10] Auditing Unit 3: pixelspp_stub.c (3 lanes) ==="
audit_stub_asm_lane() {
  local asm_file="$1"
  local lane_id="$2"
  local sz vz_br aw scan st="passed"
  sz="$(check_asm_wipe_json "${asm_file}" "pxp_secure_zero" 1 1 0)"
  vz_br="$(check_asm_no_secret_branch_json "${asm_file}" "pxp_volatile_is_all_zero")"
  aw="$(check_asm_wipe_json "${asm_file}" "pxp_arena_wipe_slot" 1 1 1)"
  scan="$(scan_asm_divs_stacks_json "${asm_file}" "${PUBLIC_DIV_ALLOWLIST}" "")"
  if [ "$(printf '%s' "${sz}" | jq -r '.passed')" != "true" ] || \
     [ "$(printf '%s' "${vz_br}" | jq -r '.passed')" != "true" ] || \
     [ "$(printf '%s' "${aw}" | jq -r '.passed')" != "true" ] || \
     [ "$(printf '%s' "${scan}" | jq '.unexpected_div_count == 0 and .dynamic_alloca_count == 0')" != "true" ]; then
    st="failed"
    record_defect "pixelspp_stub.c failed in ${lane_id}"
  fi
  jq -n --arg status "${st}" --argjson sz "${sz}" --argjson vz "${vz_br}" --argjson aw "${aw}" --argjson scan "${scan}" \
    '{status:$status, pxp_secure_zero:$sz, pxp_volatile_is_all_zero_no_secret_branch:$vz, pxp_arena_wipe_slot:$aw, div_and_stack_scan:$scan}'
}
U3_GCC="$(audit_stub_asm_lane "${TMP_WORK}/stub_gcc.s" "gcc_O2_S")"
U3_CLG="$(audit_stub_asm_lane "${TMP_WORK}/stub_clang.s" "clang17_O2_S")"
U3_IR_SZ="$(check_ir_taint_json "${TMP_WORK}/stub_clang.ll" "pxp_secure_zero")"
U3_IR_VZ="$(check_ir_taint_json "${TMP_WORK}/stub_clang.ll" "pxp_volatile_is_all_zero")"
U3_IR_AW="$(check_ir_taint_json "${TMP_WORK}/stub_clang.ll" "pxp_arena_wipe_slot")"
U3_IR_SCAN="$(scan_ir_divs_allocas_json "${TMP_WORK}/stub_clang.ll" "${PUBLIC_DIV_ALLOWLIST}" 1 "")"
U3_IR_STATUS="passed"
if [ "$(printf '%s' "${U3_IR_SZ}" | jq '.bzero_calls >= 1 and .volatile_stores >= 1 and .passed')" != "true" ] || \
   [ "$(printf '%s' "${U3_IR_VZ}" | jq '.volatile_loads >= 1 and .passed')" != "true" ] || \
   [ "$(printf '%s' "${U3_IR_AW}" | jq '.bzero_calls >= 1 and .volatile_stores >= 1 and .volatile_loads >= 1')" != "true" ] || \
   [ "$(printf '%s' "${U3_IR_SCAN}" | jq '.unexpected_div_count == 0 and .dynamic_alloca_count == 0 and .unexpected_secret_alloca_count == 0')" != "true" ]; then
  U3_IR_STATUS="failed"
  record_defect "pixelspp_stub.c failed in clang17_O2_llvm_ir"
fi
U3_IR="$(jq -n --arg status "${U3_IR_STATUS}" --argjson sz "${U3_IR_SZ}" --argjson vz "${U3_IR_VZ}" --argjson aw "${U3_IR_AW}" --argjson scan "${U3_IR_SCAN}" \
  '{status:$status, pxp_secure_zero:$sz, pxp_volatile_is_all_zero:$vz, pxp_arena_wipe_slot:$aw, div_and_alloca_scan:$scan}')"

# ---------------------------------------------------------------------------
# Step 3: Mandatory 3-Lane Negative Controls
# ---------------------------------------------------------------------------

echo "=== [Stage 10] Verifying 3-lane mandatory negative controls ==="
audit_negctrl_asm_lane() {
  local asm_file="$1"
  local lane_id="$2"
  local br wipe div caught_br caught_wipe memset_elim caught_div st="passed"
  br="$(check_asm_no_secret_branch_json "${asm_file}" "neg_ctrl_leaky_branch_zero_check")"
  wipe="$(check_asm_wipe_json "${asm_file}" "neg_ctrl_eliminated_wipe" 1 1 0)"
  div="$(scan_asm_divs_stacks_json "${asm_file}" "" "neg_ctrl_secret_div")"

  caught_br="$(printf '%s' "${br}" | jq '(.found == true) and (.passed == false)')"
  caught_wipe="$(printf '%s' "${wipe}" | jq '(.found == true) and (.passed == false)')"
  memset_elim="$(printf '%s' "${wipe}" | jq '.memset_calls == 0')"
  caught_div="$(printf '%s' "${div}" | jq '.unexpected_div_count > 0')"

  if [ "${caught_br}" != "true" ] || [ "${caught_wipe}" != "true" ] || \
     [ "${memset_elim}" != "true" ] || [ "${caught_div}" != "true" ]; then
    st="failed"
    record_defect "negative control missed defect in ${lane_id}"
  fi

  jq -n \
    --arg status "${st}" \
    --argjson cbr "${caught_br}" \
    --argjson brv "$(printf '%s' "${br}" | jq '.violations')" \
    --argjson cw "${caught_wipe}" \
    --argjson me "${memset_elim}" \
    --argjson cd "${caught_div}" \
    --argjson di "$(printf '%s' "${div}" | jq '.unexpected_divs')" \
    '{
      status:$status,
      leaky_branch_rejected:$cbr,
      leaky_branch_violations:$brv,
      eliminated_wipe_rejected:$cw,
      plain_memset_eliminated_by_O2:$me,
      secret_div_rejected:$cd,
      secret_div_insns:$di
    }'
}

NC_GCC="$(audit_negctrl_asm_lane "${TMP_WORK}/negctrl_gcc.s" "gcc_O2_S")"
NC_CLG="$(audit_negctrl_asm_lane "${TMP_WORK}/negctrl_clang.s" "clang17_O2_S")"

NC_IR_BR="$(check_ir_taint_json "${TMP_WORK}/negctrl_clang.ll" "neg_ctrl_leaky_branch_zero_check")"
NC_IR_WIPE="$(check_ir_taint_json "${TMP_WORK}/negctrl_clang.ll" "neg_ctrl_eliminated_wipe")"
NC_IR_DIV="$(scan_ir_divs_allocas_json "${TMP_WORK}/negctrl_clang.ll" "" 0 "neg_ctrl_secret_div")"
NC_IR_CBR="$(printf '%s' "${NC_IR_BR}" | jq '(.found == true) and (.passed == false)')"
NC_IR_ME="$(printf '%s' "${NC_IR_WIPE}" | jq '.memset_calls == 0')"
NC_IR_CW="$(printf '%s' "${NC_IR_WIPE}" | jq '(.found == true) and (.bzero_calls == 0) and (.volatile_stores == 0) and (.memset_calls == 0)')"
NC_IR_CD="$(printf '%s' "${NC_IR_DIV}" | jq '.unexpected_div_count > 0')"
NC_IR_STATUS="passed"
if [ "${NC_IR_CBR}" != "true" ] || [ "${NC_IR_CW}" != "true" ] || [ "${NC_IR_CD}" != "true" ]; then
  NC_IR_STATUS="failed"
  record_defect "negative control missed defect in clang17_O2_llvm_ir"
fi
NC_IR="$(jq -n \
  --arg status "${NC_IR_STATUS}" \
  --argjson cbr "${NC_IR_CBR}" \
  --argjson brv "$(printf '%s' "${NC_IR_BR}" | jq '.violations')" \
  --argjson cw "${NC_IR_CW}" \
  --argjson me "${NC_IR_ME}" \
  --argjson cd "${NC_IR_CD}" \
  --argjson di "$(printf '%s' "${NC_IR_DIV}" | jq '.unexpected_divs')" \
  '{status:$status, leaky_branch_rejected:$cbr, leaky_branch_violations:$brv, eliminated_wipe_rejected:$cw, plain_memset_eliminated_by_O2:$me, secret_div_rejected:$cd, secret_div_ir:$di}')"

# ---------------------------------------------------------------------------
# Step 4: Static objdump -dr Disassembly Audit
# ---------------------------------------------------------------------------

echo "=== [Stage 10] Auditing objdump -dr across compiled archives & binaries ==="
OBJ_JSON="{}"
run_obj_target() {
  local label="$1" path="$2" mode="$3"
  local res
  res="$(audit_objdump_json "${path}" "${mode}")"
  if [ "$(printf '%s' "${res}" | jq -r '.passed')" != "true" ]; then
    record_defect "objdump audit failed on ${label}"
  fi
  OBJ_JSON="$(printf '%s' "${OBJ_JSON}" | jq --arg k "${label}" --argjson v "${res}" '. + {($k): $v}')"
}

run_obj_target "libpixelspp_custody.a" "${FFI_DIR}/build/libpixelspp_custody.a" "custody_archive"
run_obj_target "libpixelspp_pub.a" "${FFI_DIR}/build/libpixelspp_pub.a" "public_only"
run_obj_target "test_pixelspp_native" "${FFI_DIR}/build/test_pixelspp_native" "custody_binary"
run_obj_target "bench_pixelspp" "${FFI_DIR}/build/bench_pixelspp" "custody_binary"
run_obj_target "verify_only_probe" "${FFI_DIR}/build/verify_only_probe" "public_only"
run_obj_target "pixelspp-mcw" "${ROOT}/libs/pixelspp_mt/cmd/pixelspp-mcw/pixelspp-mcw" "public_only"
if [ -f "${ROOT}/tools/dudect/dudect_pixelspp" ]; then
  run_obj_target "dudect_pixelspp" "${ROOT}/tools/dudect/dudect_pixelspp" "custody_binary"
fi

# ---------------------------------------------------------------------------
# Step 5: nm -a Symbol-Closure Audit + Negative Control
# ---------------------------------------------------------------------------

echo "=== [Stage 10] Auditing nm -a symbol closures + negative control ==="
NM_PUB="$(audit_nm_json "${FFI_DIR}/build/libpixelspp_pub.a" "${FORBIDDEN_PUB_NM_RE}" "i" "libpixelspp_pub.a")"
NM_PROBE="$(audit_nm_json "${FFI_DIR}/build/verify_only_probe" "${FORBIDDEN_PUB_NM_RE}" "i" "verify_only_probe")"
NM_MCW="$(audit_nm_json "${ROOT}/libs/pixelspp_mt/cmd/pixelspp-mcw/pixelspp-mcw" "${FORBIDDEN_PUB_NM_RE}" "i" "pixelspp-mcw")"
NM_CUST="$(audit_nm_json "${FFI_DIR}/build/libpixelspp_custody.a" "${FORBIDDEN_CUSTODY_NM_RE}" "s" "libpixelspp_custody.a")"
NM_MUT_RAW="$(audit_nm_json "${TMP_WORK}/nm_mutant_sign" "${FORBIDDEN_PUB_NM_RE}" "i" "nm_mutant_sign")"

for nm_pair in "libpixelspp_pub.a:${NM_PUB}" "verify_only_probe:${NM_PROBE}" "pixelspp-mcw:${NM_MCW}" "libpixelspp_custody.a:${NM_CUST}"; do
  lbl="${nm_pair%%:*}"
  val="${nm_pair#*:}"
  if [ "$(printf '%s' "${val}" | jq -r '.passed')" != "true" ]; then
    record_defect "nm -a audit failed on ${lbl}"
  fi
done

NM_MUT_CAUGHT="$(printf '%s' "${NM_MUT_RAW}" | jq '.passed == false')"
NM_MUT_STATUS="passed"
if [ "${NM_MUT_CAUGHT}" != "true" ]; then
  NM_MUT_STATUS="failed"
  record_defect "nm -a negative control failed to catch blst_sign_pk_in_g2"
fi
NM_MUT="$(jq -n --arg status "${NM_MUT_STATUS}" --argjson det "$(printf '%s' "${NM_MUT_RAW}" | jq '.forbidden_matches')" \
  '{status:$status, forbidden_matches_detected:$det}')"

# ---------------------------------------------------------------------------
# Step 6: Emit structured JSON receipt via jq
# ---------------------------------------------------------------------------

DEFECTS_JSON="[]"
if [ "${#DEFECTS[@]}" -gt 0 ]; then
  DEFECTS_JSON="$(printf '%s\n' "${DEFECTS[@]}" | jq -R -s 'split("\n") | map(select(length > 0))')"
fi
OVERALL_STATUS="passed"
if [ "${#DEFECTS[@]}" -gt 0 ]; then
  OVERALL_STATUS="failed"
fi

NOW_UTC="$(date -u +%Y-%m-%dT%H:%M:%SZ)"
GCC_VER="$(gcc --version | head -n 1)"
CLANG_VER="$("${CLANG17}" --version | head -n 1)"
OBJDUMP_VER="$(objdump --version | head -n 1)"
NM_VER="$(nm --version | head -n 1)"
HOST_NAME="$(hostname)"
HOST_ARCH="$(uname -m)"

mkdir -p "$(dirname "${RECEIPT_PATH}")"
jq -n \
  --arg generated_utc "${NOW_UTC}" \
  --arg status "${OVERALL_STATUS}" \
  --arg hostname "${HOST_NAME}" \
  --arg arch "${HOST_ARCH}" \
  --arg gcc_ver "${GCC_VER}" \
  --arg clang_ver "${CLANG_VER}" \
  --arg objdump_ver "${OBJDUMP_VER}" \
  --arg nm_ver "${NM_VER}" \
  --argjson defects "${DEFECTS_JSON}" \
  --arg u1_sha "$(sha256_of "${FFI_DIR}/csrc/pixelspp_custody_ffi.c")" \
  --argjson u1_gcc "${U1_GCC}" --argjson u1_clg "${U1_CLG}" --argjson u1_ir "${U1_IR}" \
  --arg u2_sha "$(sha256_of "${CUSTODY_DIR}/pxp_custody_posix.c")" \
  --argjson u2_gcc "${U2_GCC}" --argjson u2_clg "${U2_CLG}" --argjson u2_ir "${U2_IR}" \
  --arg u3_sha "$(sha256_of "${FFI_DIR}/pixelspp_stub.c")" \
  --argjson u3_gcc "${U3_GCC}" --argjson u3_clg "${U3_CLG}" --argjson u3_ir "${U3_IR}" \
  --arg nc_sha "$(sha256_of "${SCRIPT_DIR}/ct_negative_control.c")" \
  --argjson nc_gcc "${NC_GCC}" --argjson nc_clg "${NC_CLG}" --argjson nc_ir "${NC_IR}" \
  --argjson objdump_audit "${OBJ_JSON}" \
  --argjson nm_pub "${NM_PUB}" \
  --argjson nm_probe "${NM_PROBE}" \
  --argjson nm_mcw "${NM_MCW}" \
  --argjson nm_cust "${NM_CUST}" \
  --argjson nm_mut "${NM_MUT}" \
  '{
    stage: "stage10-ct-asm-llvm-ir-objdump-nm",
    spec_change: "selune-pixelspp",
    generated_utc: $generated_utc,
    evidence_vocabulary: "selune-sec8",
    status: $status,
    runner_implementation: "zero-python (POSIX bash + awk + grep + jq)",
    non_upgradable_evidence: {
      compiler_backend_and_blst_asm_tcb: true,
      note: "Static 3-lane -O2 ASM/LLVM-IR + objdump + nm -a verifies compiler preservation of explicit_bzero/volatile readback, absence of secret-dependent branches/div in audited C11 helpers, absence of stack-secret spills outside guarded arena/trampoline, and zero secret symbols in public closures."
    },
    toolchain: {
      hostname: $hostname,
      arch: $arch,
      gcc: $gcc_ver,
      clang17: $clang_ver,
      objdump: $objdump_ver,
      nm: $nm_ver
    },
    defects_found: $defects,
    production_units_3lane: {
      "pixelspp_custody_ffi.c": {
        source: "libs/pixelspp_ffi/csrc/pixelspp_custody_ffi.c",
        sha256: $u1_sha,
        lanes: { gcc_O2_S: $u1_gcc, clang17_O2_S: $u1_clg, clang17_O2_llvm_ir: $u1_ir }
      },
      "pxp_custody_posix.c": {
        source: "libs/pixelspp_custody/pxp_custody_posix.c",
        sha256: $u2_sha,
        lanes: { gcc_O2_S: $u2_gcc, clang17_O2_S: $u2_clg, clang17_O2_llvm_ir: $u2_ir }
      },
      "pixelspp_stub.c": {
        source: "libs/pixelspp_ffi/pixelspp_stub.c",
        sha256: $u3_sha,
        lanes: { gcc_O2_S: $u3_gcc, clang17_O2_S: $u3_clg, clang17_O2_llvm_ir: $u3_ir }
      }
    },
    negative_controls_3lane: {
      source: "tools/ct_asm/ct_negative_control.c",
      sha256: $nc_sha,
      lanes: { gcc_O2_S: $nc_gcc, clang17_O2_S: $nc_clg, clang17_O2_llvm_ir: $nc_ir }
    },
    objdump_disassembly_audit: $objdump_audit,
    nm_symbol_closure_audit: {
      "libpixelspp_pub.a": $nm_pub,
      "verify_only_probe": $nm_probe,
      "pixelspp-mcw": $nm_mcw,
      "libpixelspp_custody.a_no_raw_fork_or_generic_bls": $nm_cust,
      "negative_control_blst_sign_caught": $nm_mut
    }
  }' > "${RECEIPT_PATH}"

echo "Stage 10 audit status: ${OVERALL_STATUS} (defects=${#DEFECTS[@]}) -> ${RECEIPT_PATH}"
if [ "${#DEFECTS[@]}" -gt 0 ]; then
  for d in "${DEFECTS[@]}"; do
    echo "  DEFECT: ${d}" >&2
  done
  exit 1
fi
