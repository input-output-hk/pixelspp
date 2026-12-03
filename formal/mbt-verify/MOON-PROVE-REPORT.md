# MoonBit 1.0 RC1 `moon prove` & Native Oracle Verification Report

**Package:** `pixel_audit/mbt_verify` (`formal/mbt-verify/`)  
**Target Manuscript:** *Cryptanalysis of Pixel+ and Pixel++* (`Cryptanalysis-of-Pixel+.tex`)  
**Verification Date (UTC):** `2026-12-02T23:34:48Z`  
**Trust Base (Independent of Lean 4):** MoonBit 1.0 RC1 (`moon 0.1.20261126`, commit `ccd306a`) -> Why3 VC generator -> **Z3 5.3.3** + **cvc5 1.4.2** (`MoonBit_Auto` strategy, zero `proof_axiomatized` assumptions)

---

## 1. Executive Summary (Selûne Sec 8 Evidence Verdicts)

| Gate | Command | Verdict | Goals / Tests | Exit Code |
|---|---|---|---|---|
| Static Check | `moon check --deny-warn` | `passed` | 4 build tasks, 0 warnings | `0` |
| Native Oracles | `moon test --target native --deny-warn -v` | `passed` | `5 / 5` suites passed (`0` failed) | `0` |
| Formal Proofs (Math Int) | `moon prove --deny-warn -v` (`prelude_proof`) | `proved` | `162 / 162` goals proved (`0` invalid, `0` timeout) | `0` |
| Formal Proofs (Machine Int) | `MOON_PROVE_PRELUDE_OVERRIDE=~/.moon/lib/prelude_proof_machine_int moon prove --deny-warn -v` | `proved` | `232 / 232` goals proved (`0` invalid, `0` timeout) | `0` |

- **Custom Axioms / `proof_axiomatized`:** `0` (verified by source scan and generated WhyML inspection).
- **WhyML Emitter Precedence Audit:** Audited all disjunctions (`\/`) and implications (`->`) in `_build/verif/pkg_12_pixel_uaudit_11_mbt_uverify.mlw`. All conditional conjuncts use parenthesized `if ... then ... else ...` so no `requires` or `returns` clause is weakened by WhyML operator precedence.
- **Machine-Integer Overflow Audit:** All 27 kernels discharge under `prelude_proof_machine_int`, certifying zero 32-bit `Int` or 64-bit `Int64` signed overflow across all intermediate terms, loop counters, and modular products.

---

## 2. Formally Proved Kernels (`pixel_kernels.mbt`, 27 Kernels)

### Section 1: Bloom-Filter Survival, Pixel++ Forgery, Wei Thm. 2 Contradiction, & Sync Failure
Covers findings `A01-F08`, `A03-F01`, `A03-F02`, `A03-F06`, `A03-F07`, `A03-F08`, `A04-F04`, `A04-F09`.

| Kernel (`pixel_kernels.mbt`) | Proved Property | Verdict |
|---|---|---|
| `bf_puncture_guarantees_unpunctured_slot` | Constructive pigeonhole via pairwise-distinct surviving pool: for `1 <= ell <= 200000` and `hits.length() = k < ell`, puncturing leaves `rem >= ell - k >= 1` unpunctured slots and returns concrete `l_surv` with `T[l_surv] == 0` and `∀ j, T[hits[j]] == 1 && l_surv != hits[j]` (Pixel++ post-puncture forgery prob = 1; multi-puncture prob = 1 whenever `q_p * k < ell`). | `proved` |
| `pixelpp_sign_skip_scan_bound` | Proves `Sign_skip`'s smallest unpunctured index satisfies `0 <= l_min <= k` (i.e., `<= k + 1` in 1-based indexing, tightening paper's `O(ell)` bound in `A03-F06`), `T[l_min] == 0`, `∀ i < l_min, T[i] == 1`, and `∀ j, l_min != hits[j]`. | `proved` |
| `wei_thm2_impossibility` | Proves `T[l_star] == 1 && T[l_prime] == 0 => l_star != l_prime`, refuting Wei et al. Theorem 2's reduction (`A03-F07`). | `proved` |
| `pixelpp_find_common_surviving_slot` | Exact scan returning either the least common unpunctured slot `j` (`T1[j] == 0 && T2[j] == 0`) or `-1` with universal disjointness witness. | `proved` |
| `pixelpp_disjoint_surviving_implies_sync_failure` | Proves that two signers with disjoint surviving slot sets cannot produce any common valid index `j` (`returns -1`), certifying original Pixel++ `SigAgg` failure (`A03-F01`, `A03-F02`). | `proved` |
| `repaired_select_omega_index` | Single-pass `omega`-selection scan returning least `w in [0, k)` with `T[hits[w]] == 0`, or `(-1, -1)` iff all `k` hits are punctured (`A04-F09`). | `proved` |
| `repaired_synced_signers_agree` | Proves two Repaired Pixel++ signers with identical Bloom-filter state `T1 == T2` and shared `hits[0..k)` agree identically on `(omega, l_prime)` (`A04-F04`). | `proved` |

### Section 2: Duplicate-Key `KeyAgg` Uniqueness, Appendix A Extraction, & RSA Guards
Covers findings `A01-F01`, `A01-F05`, `A02`, `A04-F01`, `A05-F01`.

| Kernel (`pixel_kernels.mbt`) | Proved Property | Verdict |
|---|---|---|
| `keyagg_validate_distinct_nonempty` | Exact equivalence to `n >= 1 && (∀ i, pks[i] != id_elem) && (∀ i < j, pks[i] != pks[j])`, blocking empty-set, identity-key, and duplicate-key attacks (`A01-F01`, `A04-F01`). | `proved` |
| `count_pk_star_distinct_equals_one` | Proves pairwise-distinct `KeyAgg` with `pk_star in PK*` forces exact multiplicity `count_pk_star(PK*) == 1`. | `proved` |
| `count_pk_star_duplicate_ge_two` | Proves any two distinct occurrences `i1 < i2` of `pk_star` yield multiplicity `c >= 2`. | `proved` |
| `mod_mul_unit_nonzero` | Modular unit-cancellation lemma: for `2 <= p <= 10^6`, `(a * a_inv) % p == 1` and `1 <= b < p` imply `1 <= (a * b) % p < p`. | `proved` |
| `appendix_a_extraction_exact_algebra` | Exact ring identity over arbitrary multiplicity `c >= 1`: unpatched extraction yields `gamma * alpha^3 + (c - 1) * gamma * alpha * (alpha^2 + nu)`; `c*nu`-subtracted extraction yields `c * gamma * alpha^3 = gamma * alpha^3 + (c - 1) * gamma * alpha^3`; when `c == 1`, both recover exact target `1 * gamma * alpha^3`. | `proved` |
| `appendix_a_duplicate_residual_nonzero_mod_p` | For `2 <= c < p` with units `c - 1, alpha, gamma in Z_p^*`, proves residual exponent `(c - 1) * gamma * alpha^3 mod p` lies strictly in `[1, p - 1]` (non-zero). | `proved` |
| `appendix_a_unpatched_residual_nonzero_mod_p` | For `2 <= c < p` and `h != 1_{G_1}` (`(alpha^2 + nu) % p in Z_p^*`), proves unpatched Appendix A L1033–1034 residual `(c - 1) * gamma * alpha * (alpha^2 + nu) mod p` lies strictly in `[1, p - 1]`. | `proved` |
| `appendix_a_multiset_c_inv_recovery` | Proves Option B multiset patch: multiplying `c * target mod p` by `c_inv` (`(c * c_inv) % p == 1`) recovers exact `target mod p` for all `1 <= c < p`. | `proved` |
| `rsa_noninvertible_apk_blocks_shamir` | Proves for `N = p * q` (`2 <= p, q <= 30000`) that whenever `p | apk` (e.g., `pk_2 = 0` or `pk_2 = p`), NO `inv_cand in [0, N)` satisfies `(apk * inv_cand) % N == 1`, blocking Shamir's Bezout step with negative exponent (`A02`). | `proved` |
| `rsaseq_t1_zero_bound_contradiction` | Proves at `T = 1`, `2 * ceil_log2(1) == 0`, while for every `N >= 3` there exist two distinct units `1 != N - 1` in `Z_N^*` (both squaring to `1 mod N`), refuting the `<= 2 log_2 T` state-size bound at `T = 1` (`A01-F05`). | `proved` |

### Section 3: Wei et al. Table 3 Signature Bit-Length Savings
Covers finding `A04-F08` (`Cryptanalysis-of-Pixel+.tex:185,735`). Note: Wei et al. (USENIX 2024) Table 3 evaluates all 9 rows spanning `ell in {480, 4796, 47928, 959, 9590, 95851, 1440, 14380, 143780}` and `k in {4, 7, 10}`.

| Kernel (`pixel_kernels.mbt`) | Proved Property | Verdict |
|---|---|---|
| `ceil_log2_exact` | Exact 0-based `ceil(log_2(n))` for `1 <= n <= 10^6`, proving exact power-of-two bijection `p_hi == 2^bits` and `2^(bits - 1) < n <= 2^bits` (for `n >= 2`). | `proved` |
| `bit_length_1based_exact` | Exact 1-based bit width `floor(log_2(n)) + 1` for `1 <= n <= 10^6`, proving `p_hi == 2^bits` and `2^(bits - 1) <= n < 2^bits`. | `proved` |
| `table3_row_bit_savings` | Proves exact bit widths and savings across ALL 9 rows of Wei et al. Table 3: 0-based `[7, 11, 14, 7, 11, 14, 7, 10, 14]` (`7 <= save0 <= 14`, featured row 7 `(14380, 10) -> 14 - 4 = 10`); 1-based `[6, 10, 13, 7, 11, 14, 7, 10, 14]` (`6 <= save1 <= 14`, exact off-by-1 at `k = 4`). | `proved` |
| `pow2_one_based_off_by_one` | Proves `bit_length_1based(n) == ceil_log2(n) + 1` for powers of two `n in {2, 4, 8, 16, 32}`. | `proved` |

### Section 4: Game-Hop, `⊥` Signing-Set, Slot-Tag Equivocation, & TV-Distance Chain
Covers findings `A01-F03`, `A04-F03`, `A05-F02`, `A05-F07`.

| Kernel (`pixel_kernels.mbt`) | Proved Property | Verdict |
|---|---|---|
| `sign_oracle_record_fixed` | Proves `S_fixed` (recording `msg` iff `!sig_is_bot`) preserves `∀ i, S[i] != m_star` across `Sign(m_star) = ⊥` queries (`A01-F03`). | `proved` |
| `sign_oracle_unconditional_violates_invariant` | Proves unconditional recording injects `m_star` into `S` (`∃ i, S_next[i] == m_star`) even when `Sign` returns `⊥` (`A01-F03`). | `proved` |
| `slot_tag_puncture_forbids_equivocation` | Proves slot-tag puncturing `H_omega(slot_tag)` sets all `k` positions `T[slot_hits[w]] == 1`, forcing `repaired_select_omega_index` to return `(-1, -1)` (`⊥`) for any conflicting block at the same slot (`A04-F03`). | `proved` |
| `full_message_punc_allows_conflicting_block` | Proves full-message puncturing on `m1` leaves any conflicting block `m2` with at least one non-colliding hash slot `w_free` signable (`omega >= 0`, `A04-F03`). | `proved` |
| `game_hop_tv_triangle_chain_scaled` | Proves exact scaled-integer game-hop and hybrid `Game_{1.5}` TV triangle chain `Pr[W_0] <= q_msg * k * (Pr[W_2] + delta)` with `delta = d1 + d2 + d3 + d4 + d5` (`A05-F02`). | `proved` |
| `appendix_a_delta_bound_scaled` | Proves over common denominator `p * (p - 1)` (`p >= 3`) both the paper's bound `delta_paper <= (ell + Q_msg + Q_pk + 1) / (p - 1)` (including the challenge-secret `x*` shift `(p - 1)/(p(p - 1))`, positive slack `(Q_pk + 2)/(p(p - 1))`) and `A05-F07`'s strict tightening `delta_tight < delta_paper` and `delta_tight <= (ell + Q_msg + Q_pk - 1) / (p - 1)`. | `proved` |

---

## 3. Missing Hypotheses & Manuscript Gaps Explicitly Flagged by Formalization

1. **Duplicate-key & identity-key preconditions (`A01-F01`, `A04-F01`, `A05-F01`):** `appendix_a_extraction_exact_algebra` recovers `1 * gamma * alpha^3` only under `c == 1` (requiring pairwise distinct non-empty `PK*` in `KeyAgg` and `def:fucma-pms`), or via `c_inv mod p` (requiring `1 <= c < p` and `appendix_a_multiset_c_inv_recovery`).
2. **Prime-order & unit preconditions (`A05-F03`):** `appendix_a_delta_bound_scaled` requires `p >= 3` (at `p = 2`, `Z_p^* \ {b*}` is empty), and `appendix_a_duplicate_residual_nonzero_mod_p` requires `c < p` and `alpha, gamma in Z_p^*`.
3. **Synchronized Bloom-filter precondition (`A01-F09`, `A03-F01`, `A04-F04`):** `repaired_synced_signers_agree` requires identical `T1 == T2` and shared `hits[0..k)` in `pp`; without it, `pixelpp_disjoint_surviving_implies_sync_failure` certifies `SigAgg` failure.
4. **0-based encoding assumption (`A04-F08`):** `table3_row_bit_savings` matches the paper's claimed `7..14` bit savings only under 0-based encoding (`omega - 1`); 1-based unsigned encoding yields `6..14` bits (off-by-1 at `k = 4`).
5. **Hybrid `Game_{1.5}` coupling & independence preconditions (`A05-F02`):** `game_hop_tv_triangle_chain_scaled` explicitly separates `Pr[W_1] == Pr[W_{1.5}]` (abort coupling `W => not Abort`) from `|Pr[W_{1.5}] - Pr[W_2]| <= d1 + d2 + d3 + d4 + d5` (product-measure TV subadditivity over 5 independent blocks).
6. **RSA `Z_N^*` membership & coprimality (`A01-F04`, `A02`):** `rsa_noninvertible_apk_blocks_shamir` proves `apk in Z_N^*` is strictly required for Shamir's Bezout extraction.

---

## 4. Native Executable Oracle Suite (`pixel_oracles_wbtest.mbt`, `5 / 5 passed`)

1. `duplicate_key_counterexample_mod_p101_and_keyagg_guards` (`passed`): Concrete `p = 101` (`alpha=17, gamma=29, nu=7, kappa*=50, R=41`) confirms `Verify == 1`, target `67`, unpatched `c = 2` output `50 != 67` (residual `84`), partial-patch residual `67`, Option B `c^{-1} = 51` recovery `67`, and `KeyAgg` rejection of `[]`, `[0]`, `[pk*, pk*]`.
2. `rsa_noninvertible_pk2_mod_N_and_bijectivity_and_t1_counterexamples` (`passed`): Concrete `N = 47 * 59 = 2773` exhaustively verifies non-invertibility of `apk = 0` and `apk = 5 * 47 = 235` over all `0 <= inv < 2773`, `gcd(235, 2773) = 47` factoring `N`, `e = 23 | phi(2773)` yielding `23` distinct 23rd roots of `1` in `QR_N` (`A01-F04`), and `T = 1` bound contradiction (`A01-F05`).
3. `table3_all_9_rows_exact_bit_savings_and_pow2_off_by_one` (`passed`): Verifies all 9 Wei et al. Table 3 rows (`0`-based `[7..14]`, `1`-based `[6..14]`), featured `(14380, 10) -> (14, 4, save=10)`, and powers of two `{2, 4, 8, 16, 32}`.
4. `bloom_filter_survival_wei_thm2_and_sync_failure_witnesses` (`passed`): Confirms `ell = 2, k = 1`, worst-case `ell = 480, k = 4` prefix hit `l_min = 4`, hash-collision survival, multi-puncture survival (`16 < 20`), disjoint-filter sync failure (`-1`), `l'_1 = 2 != l'_2 = 0` divergence, synchronized `(omega, l') = (2, 4)` agreement, and full false-positive `(-1, -1)` negative control.
5. `s_fixed_slot_tag_equivocation_and_game_hop_tv_chain` (`passed`): Confirms `S_fixed` vs `S_unconditional` bug, slot-tag equivocation refusal `(-1, -1)` vs full-message equivocation `(1, 7)`, and scaled Theorem 1 / `A05-F07` delta tightening (`tv_paper - tv_tight = 201` at `p = 101`).
