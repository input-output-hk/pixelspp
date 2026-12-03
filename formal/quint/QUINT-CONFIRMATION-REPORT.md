# Quint 0.35.0 Executable Confirmation Report: Pixel+, Original Pixel++, and Repaired Pixel++

## 1. Executive Summary & Verification Environment

- **Tool:** `quint` version `0.35.0` (Rust simulation backend)
- **Receipt Manifest:** `formal/quint/QUINT-RECEIPTS.json`
- **Evidence Vocabulary (Selûne Sec. 8):** Strictly uses `passed` (for typechecks, deterministic `quint test` suites, and bounded `quint run` invariant simulations with zero violations and 100% non-zero witness coverage) and `counterexample` (for concrete invariant violations with independently replayed seeds and step counts). Bounded randomized `quint run` simulations are never upgraded to `proved`.

| Category | Executed | Result | Sec. 8 Status |
|---|---|---|---|
| Executable `.qnt` specs typechecked (`quint typecheck`) | 3 / 3 | 3 passed, 0 failed | `passed` |
| Deterministic test suites (`quint test`) | 4 suites (23 tests) | 23 passed, 0 failed | `passed` |
| Unpatched bug invariants falsified (`quint run`) | 16 / 16 | 16 counterexamples (16/16 seed-replayed) | `counterexample` |
| Positive invariant + witness suites (`quint run`) | 3 suites (15 invariants, 16 witnesses) | 0 violations, 16/16 witnesses > 0% | `passed` |
| Fixed Repaired Pixel++ safety suite (5,000 × 25) | 8 invariants, 6 witnesses | 0 violations, witnesses 63.48%–100.00% | `passed` |
| Negative-control mutant checks (`quint run`) | 7 checks (5 distinct mutant modules) | 7 / 7 killed (7/7 seed-replayed) | `counterexample` |

### Modeling Scope and Honesty Statement
- **Covered:** Exact modular safe-prime RSA and Bezout/Shamir-trick arithmetic (`N = 47 * 59 = 2773`, `QR_N` order `667`, generator `g = 4`, period primes `{37, 41, 43, 53}`), exact prime-order Type-3 bilinear pairing exponent algebra (`p = 101`, Appendix A parameters `alpha = 17, gamma = 29, nu = 7, kappa* = 50, R = 41`, target `67`), Bloom-filter state machines (`ell = 6, k = 2`), per-signer vs. shared hash functions, `fu-cma` signing/puncturing/corruption oracles, Appendix A extraction and abort ordering, PoS committee synchronization, proposer grinding, and single-fix-disabled negative-control mutants.
- **Not Covered:** Asymptotic computational hardness reductions (modeled algebraically via finite exponent ring and concrete reduction equations rather than asymptotic PPT adversaries), subgroup-cofactor curve encodings beyond identity rejection (`pk != 0`), serialization/network-layer retries, and non-adversarial accidental Bloom-filter saturation beyond epoch capacity (noted explicitly in Section 4.3 below).

---

## 2. Spec 1: `pixelplus_audit.qnt` (Pixel+ FSMS `fu-cma` & Wei et al. Thm 1)

- **File:** `formal/quint/pixelplus_audit.qnt` (864 lines)
- **Typecheck:** `quint typecheck formal/quint/pixelplus_audit.qnt` — exit `0`, `passed`.
- **Deterministic Tests:** `quint test formal/quint/pixelplus_audit.qnt --main=pixelplus_audit --seed=0x202601` — **7 / 7 passing** (`singleSignerShamirForgeryTest`, `multiSignerPassiveShamirForgeryTest`, `oneTimeEphemeralVkBrokenTest`, `rogueKeyNonInvertibleCounterexampleTest`, `individualSigPeriodKeyRecoveryCrossCommitteeTest`, `zeroQueryDivisibleForgeryTest`, `weiThm1R1SimulationContradictionTest`), exit `0`, `passed`.

### 2.1 Confirmed Bug Counterexamples (`quint run`, `--max-samples=2000 --max-steps=20`)

| Receipt ID | Audit Finding | Falsified Invariant | Repro Seed | Steps | Exit | Sec. 8 Status |
|---|---|---|---|---:|---:|---|
| `PPLUS-CE-01` | Sec. 3.2 (Fig. 1) | `inv_fucma_unforgeable` | `0x2026a1` | 8 | 1 | `counterexample` |
| `PPLUS-CE-02` | Sec. 3.2.3 | `inv_multisigner_passive_unforgeable` | `0x2029f6` | 11 | 1 | `counterexample` |
| `PPLUS-CE-03` | `A02-F01` (one-time / ephemeral `vk`) | `inv_onetime_ephemeral_vk_unforgeable` | `0x2098d6` | 13 | 1 | `counterexample` |
| `PPLUS-CE-04` | `A02-F02` (non-invertible `pk_2 in {0, p}`) | `inv_shamir_always_defined_for_valid_sig` | `0x2026a1` | 8 | 1 | `counterexample` |
| `PPLUS-CE-05` | `A02-F07` (period key `u_{i,t}` recovery) | `inv_no_cross_committee_key_recovery` | `0x2027bc` | 2 | 1 | `counterexample` |
| `PPLUS-CE-06` | `A02-F06` / `A02-F05` (`e_t \| r` 0-query) | `inv_no_zero_query_forgery` | `0x2028db` | 2 | 1 | `counterexample` |
| `PPLUS-CE-07` | `A02-F03` / `IACR-01` (Wei Thm 1 `R=1`) | `inv_wei_thm1_r1_simulation_possible` | `0x2026a1` | 4 | 1 | `counterexample` |

Key confirmed mechanics:
- **`A02-F01` (`PPLUS-CE-03`):** Even with `signedCountInPeriod.get(t) <= 1` strictly enforced and immediate key erasure via `Update` (`t = 1 -> 2`), a single signature on ephemeral `vk_honest` (`m = 1`) yields `w = apk^{1/e_1} mod 2773` and forges a valid Pixel+ signature on attacker-chosen `vk_evil` (`m = 2`) for period `1`.
- **`A02-F02` (`PPLUS-CE-04`):** Both `pk_2 = 0` (`apk = 0`, valid `sigma = 0`) and `pk_2 = 47 = p` (`gcd(apk, 2773) = 47`, valid CRT-constructed `sigma`) verify with `r > 1`, yet `shamirExtractOpt` returns `NoInt` because negative Bezout exponents fail modular inversion mod `N`; meanwhile `pk_2 = 0` admits 0-query forgery `sigma' = 0`, `pk_2 = 47` factors `N` via `gcd(apk, N)` for CRT root recovery, and non-QR unit `pk_2 = 2772 = N - 1` remains invertible under Shamir's trick.
- **`A02-F07` (`PPLUS-CE-05`):** From one individual signature `sigma_{1,t} = u_{1,t}^{r * a_{1,t}} mod 2773` observed under committee `[pk_1, pk_2]`, Shamir's trick with `gcd(r * a_{1,t}, e_t) = 1` recovers exact `u_{1,t}` (confirmed by `inv_recovered_keys_exact`) and forges on a fresh message under an unrelated committee `[pk_1, pk_3]`.
- **`A02-F03` / `IACR-01` (`PPLUS-CE-07`):** With GQ blinding commitment deleted (`R = 1`), answering a single signing query in target period `t*` with `r in [1, 31]` extracts the exact embedded RSA root `Y^{1/e_{t*}} mod 2773`, while `inv_wei_thm1_no_nonzero_multiple_in_range` confirms no nonzero multiple of `e_t` exists in `[1, 2^lambda - 1]`.

### 2.2 Positive Invariants & Non-Vacuity Witnesses (`PPLUS-POS-01`)
- **Command:** `quint run formal/quint/pixelplus_audit.qnt --main=pixelplus_audit --invariants inv_honest_rsaseq_root_consistency inv_forgeries_actually_verify inv_wei_thm1_no_nonzero_multiple_in_range inv_recovered_keys_exact --witnesses witness_single_signer_forgery witness_multi_signer_forgery witness_onetime_ephemeral_vk witness_cross_committee_recovery witness_rogue_non_invertible witness_wei_thm1_contradiction --max-samples=2000 --max-steps=20 --seed=0x2026a2 --verbosity=2`
- **Result:** Exit `0`, `0` violations (`passed`, final seed `0x28cdf9`).
- **Witness Coverage (out of 2,000 traces):** `witness_single_signer_forgery` 906 (45.30%), `witness_multi_signer_forgery` 820 (41.00%), `witness_onetime_ephemeral_vk` 61 (3.05%), `witness_cross_committee_recovery` 1589 (79.45%), `witness_rogue_non_invertible` 1707 (85.35%), `witness_wei_thm1_contradiction` 1768 (88.40%).

---

## 3. Spec 2: `pixelpp_original_audit.qnt` (Original Pixel++ PMS & Wei et al. Thm 2)

- **File:** `formal/quint/pixelpp_original_audit.qnt` (593 lines)
- **Typecheck:** `quint typecheck formal/quint/pixelpp_original_audit.qnt` — exit `0`, `passed`.
- **Deterministic Tests:** `quint test formal/quint/pixelpp_original_audit.qnt --main=pixelpp_original_audit --seed=0x202602` — **5 / 5 passing** (`originalPixelppPostPunctureForgeryTest`, `multiPunctureAndMultiSignerForgeryTest`, `honestMultiSignerSyncFailureTest`, `lateJoinerSyncFailureTest`, `weiThm2ContradictionTest`), exit `0`, `passed`.

### 3.1 Confirmed Bug Counterexamples (`quint run`, `--max-samples=2000 --max-steps=20`)

| Receipt ID | Audit Finding | Falsified Invariant | Repro Seed | Steps | Exit | Sec. 8 Status |
|---|---|---|---|---:|---:|---|
| `PPP-ORIG-CE-01` | Sec. 4.2 / `A03-F08` | `inv_fucma_pms_unforgeable` | `0x2026b1` | 9 | 1 | `counterexample` |
| `PPP-ORIG-CE-02` | `A03-F01` / `A03-F02` | `inv_honest_aggregation_possible` | `0x2026b1` | 10 | 1 | `counterexample` |
| `PPP-ORIG-CE-03` | `A03-F02` (Wei Sec. 6.2 on-the-fly) | `inv_late_joiner_aggregation_possible` | `0x202e75` | 15 | 1 | `counterexample` |

Key confirmed mechanics:
- **Post-puncture `Sign_skip` forgery (`PPP-ORIG-CE-01`):** After puncturing `m* = 1` (erasing `{1, 2}`), corrupting `sk_1`, and selecting smallest surviving `l' = 3 not in {1, 2}`, the adversary forges a valid signature on `m* = 1` passing original `Verify` (and generalizes to multi-puncture `q_p = 2` and multi-signer `{1, 3}` in `multiPunctureAndMultiSignerForgeryTest`).
- **Honest multi-signer sync failure (`PPP-ORIG-CE-02`):** Under Wei et al.'s per-signer `BF.Gen(6, 2)` in `KeyGen`, Signers 1 and 2 with **identical** puncturing history `P_1 = P_2 = {1}` erase `{1, 2}` vs. `{3, 4}` respectively, yielding disjoint smallest surviving indices `l'_1 = 3 != l'_2 = 1`; both `SigAgg` and naive product verification fail (`naiveProductVerifyOk == false`), refuting L589's unconditional correctness concession (`A03-F01`).
- **Late-joiner sync failure (`PPP-ORIG-CE-03`):** Even when Signer 3 shares Signer 1's `{H_j}`, joining on-the-fly with `T_3 = 0^6` gives `l'_3 = 1 != l'_1 = 3`, breaking aggregation (`A03-F02`).

### 3.2 Wei et al. Theorem 2 Proof Impossibility (`PPP-ORIG-POS-01`)
- **Command:** `quint run formal/quint/pixelpp_original_audit.qnt --main=pixelpp_original_audit --invariants inv_wei_thm2_contradiction inv_storage_erasure_sync inv_forgeries_verify_and_outside_bf --witnesses witness_post_puncture_forgery witness_multi_signer_forgery witness_independent_bf_sync_failure witness_late_joiner_sync_failure --max-samples=2000 --max-steps=20 --seed=0x2026b2 --verbosity=2`
- **Result:** Exit `0`, `0` violations (`passed`, final seed `0x47f03b`).
- **Non-vacuity:** `witness_post_puncture_forgery` fired in **1,231 / 2,000 traces (61.55%)** and `witness_multi_signer_forgery` in **789 / 2,000 traces (39.45%)** (plus `witness_independent_bf_sync_failure` 251 / 12.55% and `witness_late_joiner_sync_failure` 633 / 31.65%). Across every single forgery state and every reduction guess `l* in {1..6}`, `T[l*] = 1 /\ T[l'] = 0 /\ l* = l'` was **never satisfiable**, confirming `A03-F07` / `IACR-02`.

---

## 4. Spec 3: `repaired_pixelpp_audit.qnt` (Unpatched Draft, Fixed Protocol, and Negative-Control Mutants)

- **File:** `formal/quint/repaired_pixelpp_audit.qnt` (947 lines, 8 modules: `repaired_pixelpp_core`, `repaired_pixelpp_audit`, `repaired_pixelpp_fixed`, and 5 single-fix-disabled mutant modules)
- **Typecheck:** `quint typecheck formal/quint/repaired_pixelpp_audit.qnt` — exit `0`, `passed`.
- **Deterministic Tests (Unpatched Draft):** `quint test formal/quint/repaired_pixelpp_audit.qnt --main=repaired_pixelpp_audit --seed=0x202603` — **4 / 4 passing** (`unpatchedDupEmptyIdentityKeyBugTest`, `unpatchedBotInSAndPrematureAbortTest`, `unpatchedCorrelatedHaltGrindingAndLateJoinerTest`, `unpatchedSameSlotEquivocationTest`), exit `0`, `passed`.
- **Deterministic Tests (Fixed Protocol):** `quint test formal/quint/repaired_pixelpp_audit.qnt --main=repaired_pixelpp_fixed --seed=0x202604` — **7 / 7 passing** (`fixedKeyAggAndExtractionTest`, `fixedBotSignQueryCleanTest`, `fixedProposerGrindingBlockedTest`, `fixedUnsyncedLateJoinerBlockedTest`, `fixedSyncedLateJoinerHappyPathTest`, `fixedSameSlotEquivocationBlockedOmega1Test`, `fixedSameSlotEquivocationBlockedOmega2Test`), exit `0`, `passed`.

### 4.1 Unpatched Draft Counterexamples (`repaired_pixelpp_audit`, `--max-samples=2000 --max-steps=20`)

| Receipt ID | Audit Finding | Falsified Invariant | Repro Seed | Steps | Exit | Sec. 8 Status |
|---|---|---|---|---:|---:|---|
| `PPP-REP-CE-01` | `A01-F01` / `A04-F01` / `A05-F01` | `inv_duplicate_pk_extraction_sound` | `0x202801` | 12 | 1 | `counterexample` |
| `PPP-REP-CE-02` | `A04-F01` (empty `[]` & identity `[0]`) | `inv_no_empty_or_identity_key_forgery` | `0x202941` | 15 | 1 | `counterexample` |
| `PPP-REP-CE-03` | `A01-F03` (`bot` in `S` & premature abort) | `inv_s_only_nonbot_and_no_spurious_abort` | `0x2026c1` | 6 | 1 | `counterexample` |
| `PPP-REP-CE-04` | `A04-F02` (grinding & 100% correlated halt) | `inv_no_proposer_grinding_dos` | `0x202941` | 8 | 1 | `counterexample` |
| `PPP-REP-CE-05` | `A04-F02` (late-joiner `omega` desync) | `inv_no_late_joiner_sync_desync` | `0x203701` | 6 | 1 | `counterexample` |
| `PPP-REP-CE-06` | `A04-F03` (same-slot block equivocation) | `inv_no_same_slot_equivocation` | `0x203201` | 17 | 1 | `counterexample` |

Concrete algebraic confirmations on the unpatched draft:
- **`A01-F01 / A04-F01 / A05-F01` (`PPP-REP-CE-01`, `PPP-REP-CE-02`):** Mod `p = 101` (`alpha = 17, gamma = 29, nu = 7, kappa* = 50, R = 41, h_exp = 94`), single-signer `[17]` and distinct multi-signer `[17, 23]` extract exact `2-wBDHI*_3` target `67`, whereas duplicate `[17, 17]` with squared forgery `(24, 82, omega)` passes `KeyAgg` + `Verify` yet Appendix A outputs **`50 != 67`**. Empty `[]` and identity `[0]` pass `KeyAgg` + `Verify` with `(0, 0, omega)`.
- **`A01-F03` (`PPP-REP-CE-03`):** Issuing `Sign(TARGET_BLOCK)` after `Punc(TARGET_BLOCK)` returns `bot`, yet unpatched `def:fucma-pms` inserts `TARGET_BLOCK` into `S` (`botPollutedS == true`) and unpatched Appendix A Step 1 triggers premature abort (`spuriousAbortOnBot == true`) before Step 2 checks `T[H_j(m)] == 1`.
- **`A04-F02` (`PPP-REP-CE-04`, `PPP-REP-CE-05`):** After canonical slots 1 and 2 puncture `{1, 2, 3, 4}`, a malicious proposer at signable slot 3 grinds payload `3` (`H(3, 3) = {1, 3} subset T`), causing 100% of synchronized validators to return `bot` simultaneously; meanwhile an unsynced late joiner on `(3, 2)` (`{1, 5}`) picks `omega = 1` vs. synchronized `omega = 2`, failing `SigAgg`.
- **`A04-F03` (`PPP-REP-CE-06`):** After certifying and puncturing canonical `(slot=1, payload=1)` (`{1, 2}`), posterior corruption still holds `sk_3` and validly certifies conflicting `(slot=1, payload=2)` (`H_1(1, 2) = 3`) at the same slot 1.

### 4.2 Fixed Protocol Positive Verification (`repaired_pixelpp_fixed`, `--max-samples=5000 --max-steps=25`)

All 5 fixes enabled simultaneously:
1. `ENFORCE_DISTINCT_VALID_KEYS = true`: `KeyAgg` requires `n >= 1`, pairwise-distinct keys, and `pk != 1_{G2}` with valid PoP.
2. `RECORD_ONLY_NONBOT_S = true`: `S` records `m` iff `sigma != bot`, and Appendix A checks `BF.Check(T, m) == 1` (returning `bot`) before checking `m == m_{i*}`.
3. `USE_SLOT_TAG_PUNCTURING = true`: `l' = H_omega(t)` binds Bloom-filter indices to public slot tag `t` while `H_3(t || m)` binds `(slot, payload)`.
4. `REQUIRE_STATE_SYNC_FOR_AGG = true`: late-joining validators must synchronize to the committee's punctured-slot prefix before participating in `SigAgg`.
5. `ENFORCE_L_EQUALS_H_OMEGA = true`: core Repaired Pixel++ `Verify` check enforcing `l' = H_omega(tag)`.

- **Receipt ID:** `PPP-FIXED-POS-01`
- **Command:** `quint run formal/quint/repaired_pixelpp_audit.qnt --main=repaired_pixelpp_fixed --invariants inv_keyagg_and_extraction_sound inv_duplicate_pk_extraction_sound inv_no_empty_or_identity_key_forgery inv_s_only_nonbot_and_no_spurious_abort inv_no_same_slot_equivocation inv_no_proposer_grinding_dos inv_no_late_joiner_sync_desync inv_fixed_post_puncture_unforgeable --witnesses witness_valid_extraction_reached witness_dup_key_rejected_cleanly witness_bot_sign_query_after_punc witness_honest_committee_certifies witness_late_joiner_synced_and_signed witness_corrupted_after_punc --max-samples=5000 --max-steps=25 --seed=0x2026c2 --verbosity=2`
- **Result:** Exit `0`, `0` violations across **5,000 traces × 25 steps** (`passed`, final seed `0x3ea9b2`).
- **Witness Coverage (out of 5,000 traces):**
  - `witness_valid_extraction_reached`: **4,146 / 5,000 (82.92%)**
  - `witness_dup_key_rejected_cleanly`: **4,135 / 5,000 (82.70%)**
  - `witness_bot_sign_query_after_punc`: **5,000 / 5,000 (100.00%)**
  - `witness_honest_committee_certifies`: **4,320 / 5,000 (86.40%)**
  - `witness_late_joiner_synced_and_signed`: **3,174 / 5,000 (63.48%)**
  - `witness_corrupted_after_punc`: **4,993 / 5,000 (99.86%)**

### 4.3 Residual Limitation Note on Shared `{H_j}` (`A04-F02`)
Slot-tag puncturing (`l' = H_omega(t)`) eliminates *adversarial proposer payload grinding* and *fork-payload divergence*, and mandatory prefix catch-up eliminates *late-joiner `omega`-mismatch*. Because all synchronized validators share public `{H_j}` and identical `T`, a *non-adversarial* false positive on a deterministic future slot number `t` beyond safe filter capacity still affects all synchronized validators simultaneously; deployments must therefore bound epoch puncture counts `c` (via epoch key rotation or larger `(ell, k)`) to keep correlated slot false-positive probability negligible.

---

## 5. Negative-Control Mutant Kill Matrix (`repaired_pixelpp_audit.qnt`)

Every single fix is independently disabled in its own concrete mutant module while keeping all other 4 fixes enabled (`--max-samples=2000 --max-steps=25 --seed=0x2026d1`). All 7 checks (5 distinct mutant modules) are killed with independently replayed counterexamples:

| Receipt ID | Mutant Module (Single Fix Disabled) | Killed By Invariant | Repro Seed | Steps | Replay | Exit | Sec. 8 Status |
|---|---|---|---|---:|---|---:|---|
| `MUT-01` | `mutant_no_distinct_valid_keys` (`ENFORCE_DISTINCT_VALID_KEYS=false`) | `inv_duplicate_pk_extraction_sound` | `0x202861` | 6 | Confirmed | 1 | `counterexample` |
| `MUT-02` | `mutant_no_distinct_valid_keys` (`ENFORCE_DISTINCT_VALID_KEYS=false`) | `inv_no_empty_or_identity_key_forgery` | `0x202861` | 22 | Confirmed | 1 | `counterexample` |
| `MUT-03` | `mutant_bot_in_S` (`RECORD_ONLY_NONBOT_S=false`) | `inv_s_only_nonbot_and_no_spurious_abort` | `0x2026d1` | 11 | Confirmed | 1 | `counterexample` |
| `MUT-04` | `mutant_full_msg_puncture` (`USE_SLOT_TAG_PUNCTURING=false`) | `inv_no_same_slot_equivocation` | `0x205101` | 9 | Confirmed | 1 | `counterexample` |
| `MUT-05` | `mutant_full_msg_puncture` (`USE_SLOT_TAG_PUNCTURING=false`) | `inv_no_proposer_grinding_dos` | `0x203671` | 15 | Confirmed | 1 | `counterexample` |
| `MUT-06` | `mutant_no_sync_gate` (`REQUIRE_STATE_SYNC_FOR_AGG=false`) | `inv_no_late_joiner_sync_desync` | `0x2029f1` | 2 | Confirmed | 1 | `counterexample` |
| `MUT-07` | `mutant_unpatched_verify_skip_l_check` (`ENFORCE_L_EQUALS_H_OMEGA=false`) | `inv_fixed_post_puncture_unforgeable` | `0x202861` | 16 | Confirmed | 1 | `counterexample` |

---

## 6. Finding-to-Quint Traceability Matrix (Agents 01–05 & 09)

| Audit Finding(s) | Protocol Defect / Claim | Quint Spec & Receipt(s) | Confirmed Status |
|---|---|---|---|
| `A01-F01`, `A04-F01`, `A05-F01` | Duplicate `(pk*, pk*)` breaks Appendix A extraction (`50 != 67`); empty `[]` and identity `[0]` pass `KeyAgg` + `Verify` | `repaired_pixelpp_audit.qnt`: `PPP-REP-CE-01`, `PPP-REP-CE-02`, `PPP-FIXED-POS-01`, `MUT-01`, `MUT-02` | `counterexample` (unpatched/mutant) / `passed` (fixed) |
| `A01-F03` | Failed (`bot`) `Sign` query inserted into `S` & Appendix A Step 1 premature abort | `repaired_pixelpp_audit.qnt`: `PPP-REP-CE-03`, `PPP-FIXED-POS-01`, `MUT-03` | `counterexample` (unpatched/mutant) / `passed` (fixed) |
| `A02-F01` | Wei et al.'s one-time-per-period & ephemeral-`vk` transform broken on 1 query | `pixelplus_audit.qnt`: `PPLUS-CE-03`, `oneTimeEphemeralVkBrokenTest` | `counterexample` |
| `A02-F02` | Non-invertible rogue `pk_2 in {0, p}` breaks negative-exponent Shamir formula | `pixelplus_audit.qnt`: `PPLUS-CE-04`, `rogueKeyNonInvertibleCounterexampleTest` | `counterexample` |
| `A02-F03`, `IACR-01` | Wei et al. Thm 1 `R=1` signing simulation solves RSA challenge on 1 query; no nonzero multiple of `e_t` in `[1, 2^lambda-1]` | `pixelplus_audit.qnt`: `PPLUS-CE-07`, `PPLUS-POS-01`, `weiThm1R1SimulationContradictionTest` | `counterexample` / `passed` |
| `A02-F05`, `A02-F06` | `e_t \| r` (incl. `r = 0`) yields deterministic 0-query forgery (`sigma* = 1`) | `pixelplus_audit.qnt`: `PPLUS-CE-06`, `zeroQueryDivisibleForgeryTest` | `counterexample` |
| `A02-F07` | Single individual signature leaks exact `u_{i,t}`, enabling cross-committee forgery | `pixelplus_audit.qnt`: `PPLUS-CE-05`, `PPLUS-POS-01`, `individualSigPeriodKeyRecoveryCrossCommitteeTest` | `counterexample` / `passed` |
| `A03-F01`, `A03-F02` | Original Pixel++ per-signer `BF.Gen` fails honest aggregation; late joiner fails even with shared `{H_j}` | `pixelpp_original_audit.qnt`: `PPP-ORIG-CE-02`, `PPP-ORIG-CE-03` | `counterexample` |
| `A03-F07`, `IACR-02` | Wei et al. Thm 2 impossibility (`T[l*]=1 /\ T[l']=0 /\ l*=l'` unsatisfiable) | `pixelpp_original_audit.qnt`: `PPP-ORIG-POS-01` (`inv_wei_thm2_contradiction`), `weiThm2ContradictionTest` | `passed` (non-vacuous: 1,231 forgery traces) |
| `A03-F08` | Multi-puncture & multi-signer post-puncture `Sign_skip` forgery in original Pixel++ | `pixelpp_original_audit.qnt`: `PPP-ORIG-CE-01`, `multiPunctureAndMultiSignerForgeryTest` | `counterexample` |
| `A04-F02` | Shared `{H_j}` correlated 100% committee halt, proposer payload grinding DoS, late-joiner sync failure | `repaired_pixelpp_audit.qnt`: `PPP-REP-CE-04`, `PPP-REP-CE-05`, `PPP-FIXED-POS-01`, `MUT-05`, `MUT-06` | `counterexample` (unpatched/mutant) / `passed` (fixed) |
| `A04-F03` | Same-slot block equivocation under full-message puncturing | `repaired_pixelpp_audit.qnt`: `PPP-REP-CE-06`, `PPP-FIXED-POS-01`, `MUT-04` | `counterexample` (unpatched/mutant) / `passed` (fixed) |
| Core Sec. 4.3 repair | `l' = H_omega(tag)` enforcement prevents exact-message post-puncture forgery | `repaired_pixelpp_audit.qnt`: `PPP-FIXED-POS-01`, `MUT-07` | `passed` (fixed) / `counterexample` (mutant) |
