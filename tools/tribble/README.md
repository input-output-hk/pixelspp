# Tribble — Pixels++ Silverfire Stage 8 Continuous Fuzzing Suite

Multi-layer libFuzzer + ASan + UBSan and native MoonBit differential/mutation
fuzzing framework over the unmodified production C11 and MoonBit parsers and
state machines of `Pixels++`.

## Registered Fuzz Targets (`targets.tsv`)

| Target ID | Engine | Production Units Under Test | Campaign Budget | Security Oracles |
| --- | --- | --- | ---: | --- |
| `c_pxp_pub_wire` | `libFuzzer+ASan+UBSan` | `libs/pixelspp_ffi/csrc/pixelspp_pub.c` + `blst` v0.3.17 | `700,000` | `PXP1`/`PXS1`/`PXC1` strict parsing, subgroup/non-identity G1/G2 checks, Bloom bounds, RFC 9380 XMD/Fr parity, `KeyVerify`/`KeyAgg`/`SigAgg`/`Verify` tamper rejection, `pxp_verify_batch` vs `pxp_verify_batch_randomized` differential parity, SHA-256 parity |
| `c_pxp_custody_stateful` | `libFuzzer+ASan+UBSan` | `libs/pixelspp_ffi/csrc/pixelspp_custody_ffi.c` + `pixelspp_pub.c` + `blst` v0.3.17 | `120,000` | Guarded mlock/PROT_NONE/DONTFORK arena lifecycle, volatile zeroization readback, CSPRNG nonzero scalar sampling, `PXP_MODE_MESSAGE` vs `PXP_MODE_SLOT_TAG` stateful `provision -> activate -> sign -> punc -> retire -> close`, CRYPTO-Q4 self-verify, replay `PXP_PUNCTURED` enforcement, OOB/null/unactivated handle rejection |
| `c_pxmt_frame_verify` | `libFuzzer+ASan+UBSan` | `libs/pixelspp_mt/csrc/{pxmt_verify.c,pxmt_pool.c,pxmt_sha256.c}` + `libblst_pub.a` | `800,000` | IPC body 4x u32 framing & LRU context cache, packed-batch unpacker & serial batch verifier, `pxmt_sha256` chunked vs oneshot vs `blst_sha256` parity, `PXP-BATCH-v1` digest oracle, `PXMR`/`PXMS` protocol frame state machine, fail-closed handle/path validation |
| `c_pxp_custody_wal_wire` | `libFuzzer+ASan+UBSan` | `libs/pixelspp_custody/pxp_custody_posix.c` + binary WAL/Anchor/Snapshot framing | `1,000,000` | Path traversal (`..`), NUL, overlong & symlink (`O_NOFOLLOW`) rejection, volatile wipe verification, scoped POSIX `flock`/WAL rollback-vs-fence/atomic-write barriers, strict canonical `PXPW`/`PXPA`/`PXPS` v3 round-trip bijection |
| `mbt_pixelspp_codecs` | `moonbit-native` | `hoskinson/pixelspp_core` + `hoskinson/pixelspp_custody` | `500,000` | Zero panics, strict `encode(decode(x)) == x` across all 15 wire/custody types, cross-package `sha256` & `H_BF` Bloom differential parity, AES-256-GCM-SIV round-trip + 1-bit tamper rejection, `SignerSyncState` `NotReady -> reconcile_log -> Ok -> Punctured` invariants |

## Mandatory Fail-Closed Negative Controls (`neg_controls/`)

1. `neg_oob_asan`: deliberate heap-buffer-overflow proving AddressSanitizer traps and emits a reproducer (`counterexample`).
2. `neg_ubsan_overflow`: deliberate signed 32-bit overflow proving UBSan (`-fno-sanitize-recover=undefined`) traps (`counterexample`).
3. `neg_protocol_abort`: mutant duplicate-key selection shim cross-checked against unmodified `pixelspp_pub.c` proving protocol security oracles abort fail-closed (`counterexample`).

## Usage

```bash
# List targets
./tools/tribble/run_tribble.sh list

# Build all targets into ephemeral scratch
./tools/tribble/run_tribble.sh build all

# Run fast deterministic smoke gate
./tools/tribble/run_tribble.sh smoke

# Run full Stage 8 multi-million-execution campaign + negative controls + receipt
./tools/tribble/run_tribble.sh campaign --clean-scratch

# Verify 3 mandatory negative controls
./tools/tribble/run_tribble.sh neg-controls
```

## Scratch & Safety Rules

- All ephemeral binaries, corpora, logs, and crash artifacts live strictly under
  `PIXELSPP_TRIBBLE_WORK` (default `${TMPDIR:-/tmp}/pixelspp-tribble`).
- Builds and fuzz runs execute inside `systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=2G`.
- Production source files under `libs/pixelspp_*` are strictly read-only.
