<p align="center">
  <img src="assets/pixelspp-logo-8bit.png" alt="Pixels++ Logo" width="260" />
</p>

# Pixels++

**Pixels++** is an Apache-2.0 reference implementation of **Repaired Pixel++**, a hardened forward-secure puncturable multi-signature scheme over BLS12-381 (`blst` v0.3.17), together with its formal verification models (Lean 4, Quint, and SMT contracts) and deterministic known-answer test (KAT) corpus.

> **Status:** Research-grade v0.1 reference implementation. Read [SECURITY.md](SECURITY.md) before considering production custody deployment.

## Why Pixels++ Exists

Original Pixel++ (Wei et al., USENIX Security 2024) omits a Bloom-filter membership check in `Verify` and samples independent Bloom-filter hash functions per signer. Consequently, exposing a punctured key permits a probability-1 forgery on the punctured message whenever $\ell > k$, and honest signers with identical puncturing histories fail to aggregate.

**Repaired Pixel++** restores the missing check and hardens committee admission:

- **Shared public Bloom hashes:** Independent domain-separated SHA-256 rejection-sampled hash functions $\{\beta_j\}_{j \in [k]}$ live in the public parameters $\pp$, synchronizing honest signers who hold identical puncturing histories.
- **Hash-index binding:** Signatures carry a hash index $\omega \in [k]$ rather than a raw filter position $l \in [\ell]$. Verification recomputes $l = \beta_\omega(m)$ directly, shrinking the index field while restoring forward security under the weaker $2$-wBDHI$^*_3$ assumption in the random-oracle model.
- **Hardened key admission:** `KeyVerify` and `Verify` enforce strict prime-order subgroup checks without cofactor clearing, and `KeyAgg` requires a nonempty list of pairwise-distinct keys with valid proofs of possession.
- **Mode 0 and Mode 1:** Supports standalone message puncturing (`Mode 0`) and proof-of-stake slot-tag puncturing (`Mode 1`, hashing `(epoch || slot)` into the Bloom filter while binding the full block payload in `H_3`) to exclude same-slot equivocation locally and remove proposer header grinding.

## Repository Layout

- `libs/pixelspp_core/`: Pure MoonBit protocol core: parameter admission, RFC 9380 domain tags, independent rejection-sampled Bloom hashes, canonical roster sorting, and `PXS1`/`PXC1` wire codecs. Compiles across `native`, `wasm`, `wasm-gc`, and `js`.
- `libs/pixelspp_algebra/`: Opaque algebraic interfaces (separated $\mathbb{F}_q$/$\mathbb{F}_r$ carriers, subgroup equalizers, canonical selector quotient sections, distinct-key aggregation, linear custody tokens) and executable structural diagram validator.
- `libs/pixelspp_ffi/`: Split-privilege C11 archives over pinned `blst` v0.3.17 (`libpixelspp_pub.a` for verify-only binaries; `libpixelspp_custody.a` for guarded `mlock`/`PROT_NONE`/`MADV_DONTFORK` arenas, guarded operation stack, self-verification, and explicit zeroization with volatile readback).
- `libs/pixelspp_custody/`: Durable POSIX write-ahead log (`wal.v3`), per-generation AES-256-GCM-SIV sealed snapshots, chained `.anchor` files, exclusive `flock` locking, and external erasure-anchor integration.
- `libs/pixelspp_mt/`: Process-isolated multicore verification pool (`pixelspp-mcw`) spawned over private Unix stream sockets with SHA-256 binary verification and independent per-equation final exponentiation.
- `models/quint/`: Quint state-machine specifications for protocol safety invariants, crash recovery, worker isolation, and fault-injection mutants.
- `proofs/pixelspp_proofs/`: MoonBit SMT contracts (`moon prove` via Why3/Z3/cvc5) checked under mathematical-integer and fixed-width machine-integer semantics.
- `formal/`: Standalone Lean 4 proofs, controlled-natural-language Lean 4 proofs (`natural_lean`), protocol Quint models, and PoC verification scripts accompanying the paper.
- `tools/`: CBMC + Bitwuzla C11 bounded verification harnesses, `libFuzzer` + ASan/UBSan targets, `dudect` Welch $t$-test timing harness, and compiler-output constant-time assembly/LLVM-IR/`nm` checks.
- `docs/TEST-VECTORS-SPEC.md` and `vectors/pixelspp-kat-v1.json`: Deterministic cross-implementation known-answer and rejection test specification and generated vectors.

## Quickstart

### Prerequisites

- MoonBit toolchain (`moon`)
- C11 compiler (`gcc` or `clang`), `make`, `nm`, `objdump`
- Vendor-pinned `blst` v0.3.17 (built automatically by `libs/pixelspp_ffi/csrc/build_c_libs.sh` if present in `third_party/blst` or via `BLST_DIR`)
- Optional verification tools: `cbmc`, `bitwuzla`, `clang` (`-fsanitize=fuzzer,address,undefined`), `quint`, `lean`/`lake`

### Build and Run Tests

```bash
bash scripts/run_all_tests.sh
```

This builds the split public and custody C11 archives, runs `nm` symbol-closure audits (including negative controls), executes native C11 and ASan/UBSan tests, runs the process-isolated `pixelspp-mcw` suite, and executes the MoonBit unit and algebraic validator suites.

## Verification Summary

- **Formal proofs (`formal/`, `proofs/`, `models/quint/`):** Lean 4 checks algebraic forgery identities, cubic-exponent cancellations, finite total-variation bounds, Bloom-filter combinatorics, Table 3 bit-width savings, and necessity counterexamples with no admitted proofs (`zero sorry`, standard axioms only). SMT contracts (`moon prove`) discharge arithmetic and selection invariants under both mathematical and fixed-width integers. Quint checks state-machine invariants and fault-injection models across bounded randomized traces.
- **C11 memory safety (`tools/cbmc/`):** CBMC + Bitwuzla verifies bounded memory, shift, and overflow safety on unmodified production C11 wrappers with unwinding assertions.
- **Fuzzing, timing, and binary checks (`tools/`):** Coverage-guided `libFuzzer` + ASan/UBSan exercises decoders and state transitions; `dudect` checks single-host timing against leaky controls; `-O2` GCC/Clang assembly, LLVM-IR, `objdump`, and unstripped `nm` checks verify wipe survival and public/custody symbol separation.

## License

Licensed under the [Apache License, Version 2.0](LICENSE). See [NOTICE](NOTICE) for third-party notices.
