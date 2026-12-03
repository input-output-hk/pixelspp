# Pixels++ v0.1 (`libs/pixelspp_ffi/`) — Real BLS12-381 Design Verification & Performance Benchmarks

## 1. Host, Toolchain & Pinned `blst` Provenance

- **Host CPU:** AMD RYZEN AI MAX+ 395 (`x86_64`, `ADX` enabled, 12 logical CPUs)
- **OS / Memory Limits:** Linux 6.18 (WSL2), `RLIMIT_MEMLOCK = 67,108,864` bytes (64.00 MiB), `page_size = 4,096` bytes
- **C Compiler:** `gcc (Ubuntu 15.2.0-16ubuntu1) 15.2.0` (`-std=c11 -O2 -Wall -Wextra -Werror -Wpedantic -ffunction-sections -fdata-sections`)
- **MoonBit Toolchain:** `moon 0.1.20261126 (ccd306a 2026-11-26)`, native target (`moon test --target native --deny-warn`)
- **Pinned Curve Library:** Supranational `blst` v0.3.17 (compiled locally with `-O2 -fno-builtin -mno-avx -D__ADX__ -ffunction-sections -fdata-sections -fPIC`)
  - `source_tree_sha256`: `9cb42485a852ebe0ce3b4a04326ff8dcd0d0cd718551f6788d43b37d997f1f93`
  - `blst.h` SHA-256: `ea96fc2ae42c247e91c28a05da443fa70982696947db939506b197d18e0a60b4`
  - `libblst.a` SHA-256: `aa75468ed8f2370c18ec497deb65287e80ae6cad0ad464e3fbe2feb1c2f55a5e`
  - `libpixelspp_pub.a` SHA-256: `df1c1156135303950df4945ad2d4e411e17048f7120f88832fea3035a196d04f`
  - `libpixelspp_custody.a` SHA-256: `c9e0c61afe9da8b15346d09820f8db0d47ad71e99ce3cc63ab247ff6d13c2e0d`
- **Trust Boundary Classification:** Foreign `blst` C/assembly arithmetic, OS kernel `MADV_DONTFORK`/`mlock` enforcement, and hardware microarchitectural timing remain permanently `NonUpgradableEvidence`.

---

## 2. Real-BLS12-381 Empirical Proof-Verification Results (`P1`–`P5`)

All five design and security-proof experiments were executed directly against live `blst` v0.3.17 BLS12-381 pairings (`test_pixelspp_native` and `test_pixelspp_asan`, 11/11 tests passed in both builds).

### P1. Original Pixel++ Post-Puncture Forgery vs. Repaired Pixel++ Rejection

- **Setup:** Single signer provisioned with `ell = 480, k = 4` (mode 0). Target message `m*` was punctured via `pxp_custody_punc_tag`, erasing all `k = 4` indexed slots with `explicit_bzero` and verifying 576/576 bytes zero by volatile readback.
- **Attack Execution:** Simulating post-puncture key exposure, the adversary extracted surviving slot `l_surv = 0` (`0 not in {H_BF_j(m*)}`) and ran `Sign_skip` locally on `m*`.
- **Observed Result:**
  - **Original Pixel++ Verifier** (omitting the check `l' = H_BF_omega(m*)`): **ACCEPTED (`PXP_OK`)** on real BLS12-381 pairings — reproducing the forward-security break with probability 1.
  - **Repaired Pixel++ Verifier (`pxp_verify`):** **REJECTED (`PXP_INVALID`)** across every selector `omega in {0, 1, 2, 3}` because `H_BF_omega(m*) != l_surv`.

### P2. Live `2-wBDHI*_3` Reduction-Oracle Simulator (Distinct Keys vs. Duplicate `(pk*, pk*)`)

- **Instance:** Random CSPRNG secrets `alpha, gamma in Z_r*` were held outside simulator `B`; ground truth `T_true = e(g1, g2)^{gamma * alpha^3}` was computed via `blst_miller_loop` + `blst_final_exp`. Simulator `B` received only `(g1, g1^alpha, g1^{alpha^2}, g1^gamma, g2, g2^alpha, g2^{alpha^2}, g2^gamma)`.
- **Simulation Verification:** Using Appendix A equations verbatim, `B` constructed `h, h0, h1, h2, pk*, pi*` (`KeyVerify == 1`), simulated key components at `l != l*` (producing signatures passing `Verify == 1`), and simulated signatures at `l' = l*` for `m != m*` (passing `Verify == 1`).
- **Extraction Outcomes:**
  - **(a) Distinct-key `KeyAgg` (`PK* = {pk*, pk_2, pk_3}`):** From a valid aggregate forgery on `(m*, l*)` using `H_2(pk_i) = h^{tau_i}` and valid PoPs `pi_i = h^{tau_i x_i}`, `B`'s pairing extractor recovered a `blst_fp12` element satisfying `blst_fp12_is_equal(&extracted, &T_true) == true`.
  - **(b) Unpatched duplicate `KeyAgg` (`PK* = (pk*, pk*)`, `apk = [2*alpha]g2`):** The aggregate forgery satisfied the unpatched pairing verifier, while `B`'s extractor produced `e(g1, g2)^{2*gamma*alpha^3 + gamma*nu*alpha}` (`blst_fp12_is_equal(&extracted_dup, &T_true) == false`), empirically confirming why duplicate keys break the `2-wBDHI*_3` extraction step. Repaired Pixel++ `pxp_key_agg` and `pxp_pub_key_agg_raw` reject duplicate keys before verification.

### P3. Live BLS12-381 Cofactor-Torsion Rejection (`E(F_p) \ G1` and `E'(F_{p^2}) \ G2`)

- Genuine non-subgroup points `P_bad in E(F_p) \ G1` and `Q_bad in E'(F_{p^2}) \ G2` were constructed directly from compressed coordinates such that `blst_p1_uncompress` / `blst_p2_uncompress` returned `BLST_SUCCESS` and `on_curve == true`, while `blst_p1_in_g1 == false` and `blst_p2_in_g2 == false`.
- **Observed Result:** Without cofactor clearing, `pxp_pub_decode_g1`, `pxp_pub_decode_g2`, `pxp_key_verify` (both rogue `pk` and rogue `pop`), and `pxp_verify` (both rogue `S1` and rogue `S2`) **rejected every cofactor-torsion input (`PXP_INVALID`)**.

### P4. Shared-`{H_j}` Proposer DoS Grinding & Message-Mode vs. Slot-Tag Equivocation

- **Proposer DoS Grinding (`ell = 480, k = 4`, exact 50% occupancy = 240/480 bits set, `N = 200` independent trials):**
  - **Measured (native):** `mean = 16.95`, `median = 11`, `p95 = 55`, `min = 1`, `max = 95` hash evaluations per colliding block (matching the mean `2^4 = 16.0` of the geometric distribution).
  - **Measured (ASan run):** `mean = 16.58`, `median = 12`, `p95 = 55`, `min = 1`, `max = 95`.
  - Confirms that an adaptive proposer with unkeyed or predictable message-mode Bloom hashes can halt an entire synchronized committee in ~16 candidate block hashes at 50% fill.
- **Same-Slot Equivocation Test:**
  - **Message Mode (`mode = 0`):** Signing conflicting blocks `B1` and `B2` (`B1 != B2`) for the same conceptual slot succeeded for **both** blocks (`PXP_OK`), and both shares passed `pxp_pub_verify_share`.
  - **Slot-Tag Mode (`mode = 1`):** Signing `B1` at `(epoch = 7, slot = 100)` punctured `tag = be64(7) || be64(100)` and verified (`PXP_OK`). Attempting to sign conflicting `B2` at the same `(7, 100)` immediately returned **`PXP_PUNCTURED`** (all `k = 4` slots zeroed). Signing `B2` at the next slot `(7, 101)` succeeded (`PXP_OK`) and verified.

### P5. Exact Serialized Signature Byte & Bit Count Comparison

Group elements dominate at `|S1| + |S2| = 48 + 96 = 144` bytes (`1,152` bits). Replacing position `l' in [ell]` (`ceil(log2 ell)` bits) with 0-based selector `omega in [k]` (`ceil(log2 k)` bits, wire `u8`) yields:

| Profile `(ell, k)` | Original `(S1, S2, l')` bits | Repaired `(S1, S2, omega)` bits | Bit Savings | Original Bytes (min / `u32`) | Repaired Bytes (`u8`) | Framed Share `PXS1` | Framed Cert `PXC1` (`n` signers) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `(480, 4)` | 1,161 | 1,154 | 7 bits | 146 B / 148 B | 145 B | 183 B | `183 + 2n` B |
| `(4096, 6)` | 1,164 | 1,155 | 9 bits | 146 B / 148 B | 145 B | 183 B | `183 + 2n` B |
| `(11982, 10)` | 1,166 | 1,156 | 10 bits | 146 B / 148 B | 145 B | 183 B | `183 + 2n` B |
| `(14380, 10)` | 1,166 | 1,156 | 10 bits | 146 B / 148 B | 145 B | 183 B | `183 + 2n` B |
| `(76704, 10)` | 1,169 | 1,156 | 13 bits | 147 B / 148 B | 145 B | 183 B | `183 + 2n` B |

---

## 3. Link-Closure Split, Guarded Arena & Sanitizer Gates

| Gate | Target / Command | Outcome (Sec 8) | Measured Detail |
|---|---|---|---|
| Public object `nm -a` zero-secret audit | `build/pixelspp_pub.o` | `passed` | `0` forbidden secret/custody/arena/keygen/sign/fork/`blst_fp12_inverse` symbols |
| Verify-only binary `nm -a` audit | `build/verify_only_probe` (`--gc-sections`) | `passed` | `0` forbidden symbols; only 33 public `blst_*` symbols linked |
| Custody object `nm -a` audit | `build/pixelspp_custody_ffi.o` | `passed` | `0` raw `fork`, `0` `blst_keygen`/`blst_sk_to_pk`/`blst_sign`, `0` `blst_fp12_inverse` |
| Native C11 conformance + proof suite | `build/test_pixelspp_native` | `passed` | `11/11` passed (live `x86_64` 1 MiB guarded stack trampoline, CRYPTO-Q4 fault fencing, volatile zero readback) |
| Live `PROT_NONE` guard-page fault | before & after slot interior | `passed` | Child dereference terminated with `SIGSEGV` (`WIFSIGNALED && WTERMSIG == SIGSEGV`) |
| Live `fork()` `MADV_DONTFORK` canary | `PXP-011` child read of parent secret interior | `passed` | Child terminated with `SIGSEGV`; parent 64-byte sentinel remained intact |
| ASan + UBSan + LSan suite | `build/test_pixelspp_asan` | `passed` | `11/11` passed (`detect_leaks=1:abort_on_error=1`, 0 leaks, 0 UB) |
| MoonBit 1.0 RC1 native FFI suite | `moon test --target native --deny-warn` | `passed` | `5/5` passed, 0 warnings, opaque handles only (`pkg.generated.mbti` verified) |

---

## 4. Real BLS12-381 Performance Benchmarks (`AMD RYZEN AI MAX+ 395`, `x86_64` ADX)

### Guarded `mlock` Arena Footprints (Stride = 576 B/slot + 16 KiB Scratch + 1 MiB Guarded Operation Stack)

| Profile | `ell` | `k` | Raw Slot Bytes | Locked Slot Bytes | Scratch + Stack Locked | Total `mlock` Bytes | Fits 64 MiB `RLIMIT_MEMLOCK` |
|---|---:|---:|---:|---:|---:|---:|---|
| Small normative tier | 480 | 4 | 276,480 B | 278,528 B | 1,064,960 B | 1,343,488 B (1.28 MiB) | Yes |
| Intermediate profile | 4,096 | 6 | 2,359,296 B | 2,359,296 B | 1,064,960 B | 3,424,256 B (3.27 MiB) | Yes |
| Wei Table 3 profile | 11,982 | 10 | 6,901,632 B | 6,901,760 B | 1,064,960 B | 7,966,720 B (7.60 MiB) | Yes |
| Medium normative tier | 14,380 | 10 | 8,282,880 B | 8,286,208 B | 1,064,960 B | 9,351,168 B (8.92 MiB) | Yes |
| Large normative tier | 76,704 | 10 | 44,181,504 B | 44,183,552 B | 1,064,960 B | 45,248,512 B (43.15 MiB) | Yes (`alloc = 28.6 ms`, `wipe+destroy = 25.7 ms`) |

### Measured Operation Latencies (Median / p95 in Microseconds `us`, `CLOCK_MONOTONIC`)

| Operation | `ell=480, k=4` (med / p95 us) | `ell=4096, k=6` (med / p95 us) | `ell=11982, k=10` (med / p95 us) | `ell=14380, k=10` (med / p95 us) |
|---|---:|---:|---:|---:|
| `KeyGen` (guarded arena + `ell` triples + PoP) | 124,652.1 / 127,628.8 | 1,049,011.0 / 1,051,025.6 | 3,064,509.6 / 3,105,909.2 | 3,680,534.7 / 3,716,986.3 |
| `KeyVerify` (subgroup + `H_2` + 2-pairing) | 638.2 / 674.9 | 636.3 / 681.6 | 649.0 / 811.5 | 643.7 / 691.1 |
| `KeyAgg (n=10)` | 43.0 / 43.8 | 43.5 / 43.8 | 43.5 / 44.0 | 42.9 / 51.9 |
| `KeyAgg (n=100)` | 143.2 / 155.3 | 144.0 / 276.0 | 143.1 / 186.7 | 142.7 / 172.1 |
| `Sign` (guarded stack + Q4 self-verify + punc) | 1,203.1 / 1,240.8 | 1,196.0 / 1,252.2 | 1,199.2 / 1,243.8 | 1,195.7 / 1,236.3 |
| `Punc` (`k` Bloom hashes + `explicit_bzero` + readback) | 4.3 / 4.7 | 7.7 / 8.3 | 13.5 / 15.0 | 12.9 / 14.9 |
| `SigAgg (n=10)` (with per-share pairing verify) | 7,021.6 / 7,063.5 | 7,016.5 / 7,119.6 | 7,081.5 / 7,211.7 | 7,020.9 / 8,742.5 |
| `SigAgg (n=100)` (with per-share pairing verify) | 68,466.7 / 70,298.0 | 68,511.9 / 69,081.5 | 69,005.2 / 73,460.6 | 68,868.7 / 69,814.7 |
| `Verify` (single 100-signer aggregate cert) | 898.1 / 933.3 | 899.2 / 954.8 | 899.3 / 956.6 | 902.9 / 943.0 |
| `VerifyBatch (n=10)` independent serial (`PXP-034`) | 7,984.2 / 8,371.9 (798.4/sig) | 7,944.3 / 7,993.7 (794.4/sig) | 7,966.4 / 8,081.8 (796.6/sig) | 8,032.0 / 8,083.9 (803.2/sig) |
| `VerifyBatch (n=10)` randomized multi-pairing | 5,261.3 / 5,345.8 (526.1/sig, **1.52x**) | 5,240.7 / 5,303.7 (524.1/sig, **1.52x**) | 5,270.5 / 5,303.3 (527.1/sig, **1.51x**) | 5,292.2 / 5,337.8 (529.2/sig, **1.52x**) |
| `VerifyBatch (n=100)` independent serial (`PXP-034`) | 80,347.2 / 83,080.2 (803.5/sig) | 80,455.0 / 81,309.0 (804.6/sig) | 79,626.7 / 80,148.7 (796.3/sig) | 79,914.0 / 80,732.3 (799.1/sig) |
| `VerifyBatch (n=100)` randomized multi-pairing | 48,712.4 / 49,302.4 (487.1/sig, **1.65x**) | 48,685.6 / 48,922.6 (486.9/sig, **1.65x**) | 48,871.8 / 49,555.0 (488.7/sig, **1.63x**) | 49,011.0 / 50,185.3 (490.1/sig, **1.63x**) |

### Key Performance & Systems Observations

1. **Constant-Time-in-`ell` Signing (~1.20 ms):** Even with the full 1 MiB guarded stack trampoline, mandatory CRYPTO-Q4 3-pairing self-verification (`~0.90 ms`), and `k`-slot `explicit_bzero` + volatile readback (`4–14 us`), online `Sign` stays tightly bounded around **1.20 ms** across all `ell` from 480 to 14,380 — leaving ample headroom for PoS slot deadlines once durable provider commit latency is budgeted in Cell 3.
2. **Linear `KeyGen` (~256 us/slot):** `KeyGen` scales at `256 us` per slot (`0.125 s` at `ell=480`, `1.05 s` at `ell=4096`, `3.68 s` at `ell=14380`; extrapolates to `~19.6 s` at `ell=76704`), performed once offline per epoch rotation.
3. **Sub-Millisecond Verification & Batching:** Single 100-signer aggregate certificate verification takes **~0.90 ms** (`898–903 us`). Randomized multi-pairing batching reduces 100-certificate verification to **487 us/cert** (**1.65x** speedup on a single core before Cell 4's `W = 1..16` process-isolated parallelism), with automatic fallback to independent per-equation adjudication (`PXP-034`) whenever any item in a batch fails.
