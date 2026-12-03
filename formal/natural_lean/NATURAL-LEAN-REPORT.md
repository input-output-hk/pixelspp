# Natural Lean Formal Verification Report: Cryptanalysis of Pixel+ and Pixel++

## 1. Executive Verification Summary

- **Toolchain:** Lean `v4.37.0-rc1` with Natural Lean (`import Natural`), zero Mathlib dependencies (`aesop` and `batteries` only).
- **Build Target:** `lake build PixelProofs` (wrapped in `systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=2G`).
- **Build Status:** **PASS** — `Build completed successfully (368 jobs)`, exit code `0`, zero errors, zero warnings, zero panics.
- **Verified Declarations:** **58 Natural Lean blocks comprising 61 named theorems/lemmas/corollaries** (`15` in `PixelProofs/PixelPlus.lean`, `14` in `PixelProofs/PixelPP.lean`, `32` in `PixelProofs/RepairedPixelPP.lean`), plus **2 constructive non-vacuity witnesses** (`PixelPP.canonicalPairing` and `RepairedPixelPP.primeFinField`).
- **Axiom Hygiene:** `#print axioms` verified on all **63** top-level entries: **zero `sorryAx`**, **zero custom axioms** — every entry uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) or no axioms at all.
- **Deterministic 1:1 LaTeX Extraction:** `extract_latex_proofs.py` deterministically extracts all 58 Natural Lean blocks (61 named theorems) 1:1 into `extracted_proofs.tex` (`604` lines, 100% pure 7-bit ASCII LaTeX, zero leaked Lean tactics, zero banned handwave words, verified clean under two-pass `pdflatex -halt-on-error` with zero warnings and zero undefined references).

---

## 2. Explicit Missing-Hypothesis & Paper-Repair Audit

Every theorem below is machine-checked `proved` in Lean's kernel. Where the unpatched manuscript omitted a necessary hypothesis or contained an algebraic/probabilistic gap, the Natural Lean suite explicitly formalizes **both** (a) the concrete counterexample showing necessity of the missing hypothesis and (b) the repaired theorem with the missing hypothesis stated explicitly.

| Audit ID | Manuscript Gap / Missing Hypothesis | Necessity Counterexample (Proved) | Repaired Theorem (Proved) |
| :--- | :--- | :--- | :--- |
| `A02-F02` | Pixel+ Shamir extraction omits the unit hypothesis $\gcd(\mathrm{apk}, N) = 1$ in $\mathbb{Z}_N^*$ (required because Bézout exponents satisfy $\gamma < 0 \lor \beta < 0$ for $r, e \ge 2$). | `bezout_requires_negative_exponent`, `six_not_unit_mod_15`, `counterexample_non_unit_mod_15` ($6^5 \equiv 6^3 \pmod{15}$ with $6 \notin \mathbb{Z}_{15}^*$) | `unit_of_verify_eq`, `shamir_root_extraction`, `pixelplus_zmod_forgery_end_to_end` |
| `A02-F03` | Wei et al. Theorem 1 (Pixel+ reduction) sets GQ commitment $R = 1$; unblinded signing at period $t^*$ is algebraically equivalent to RSA root extraction. | `wei_thm1_unblinded_gq_equivalence` ($\mathsf{HasUnblindedSig} \iff \mathsf{HasRSARoot}$) | — (refutes Wei et al. Theorem 1) |
| `A02-F06` | Original forgery claim assumed ROM range $r \in \{1, \dots, 2^\lambda - 1\}$; in the standard model, the prime dichotomy $e \mid r \lor e \nmid r$ gives deterministic probability $1$. | — | `deterministic_prob_one_forgery` |
| `A02-F07` | Observing a single individual signature $\sigma_i = u_{i,t}^{r \cdot a_i}$ recovers $u_{i,t}$ and enables arbitrary cross-committee forgery. | — | `individual_period_key_recovery`, `cross_committee_forgery` |
| `A03-F07`, `A04-F04` | Original Pixel++ per-signer independent Bloom-filter hashes $\{H_{i,j}\}$ break honest multi-signer aggregation because surviving indices mismatch; Repaired Pixel++ requires shared $\{H_j\}$ in `pp` and history-order-independent deterministic $\omega$ selection. | `pixelpp_mismatched_index_fails_verify`, `pixelpp_sync_agg_none_witness`, `pixelpp_sync_failure_witness` ($\ell = 2, k = 1$) | `repaired_select_valid_omega`, `repaired_sync_agreement`, `repaired_multisig_correctness`, `repaired_sigagg_rejects_mismatch` |
| `A04-F01`, `A05-F01` | Unpatched Repaired Pixel++ `KeyAgg` allows duplicate `pk*` (multiplicity $m \ge 2$), breaking literal Appendix A extraction ($2\gamma\alpha^3 + \gamma\alpha\nu \neq \gamma\alpha^3 \pmod p$). Hardening `KeyAgg` to require non-empty, pairwise-distinct, non-identity prime-order keys enforces multiplicity $1$. | `red_duplicate_pkstar_breaks_literal_extraction`, `red_duplicate_pkstar_concrete_Z5` ($\mathbb{Z}_5$ witness) | `distinct_keyagg_multiplicity_one`, `red_fixed_target_extraction`, `red_generalized_multiplicity_extraction` |
| `A04-F03` | Full-message puncturing $H_\omega(m)$ allows conflicting-block equivocation $(t, b_1)$ vs. $(t, b_2)$ at the same slot $t$; slot-tag puncturing $H_\omega(t)$ prevents same-slot equivocation. | `full_message_puncturing_allows_equivocation` | `slot_tag_puncturing_anti_equivocation` |
| `A04-F08` | Table 3 signature-compression savings depend on 0-based vs. 1-based unsigned encoding of $\omega$ ($7\text{--}14$ bits for 0-based; $6\text{--}14$ bits for 1-based). | — | `bitWidth0_spec`, `bitWidth1_spec`, `table3_signature_compression_savings` |
| `A05-F07` | Appendix A RO sampling from $\mathbb{Z}_p \setminus \{0, b^*\}$ is empty when $p = 2, b^* = 1$; requires odd-prime precondition $p \ge 3$. | `red_p_eq_2_sampling_empty` | `red_p_ge_3_sampling_nonempty` |
| `A05-F02`, `A05-F03`, `A05-F04` | Appendix A hybrid jump requires intermediate $\mathsf{Game}_{1.5}$ (recording only non-$\bot$ signing outputs in $S$), exact conditional TV identity $\mathrm{TV}(P, P(\cdot \mid \neg E)) = \Pr_P[E]$, 5-block product-measure subadditivity, and Item-4 conditional shift bound $\le (Q_{\mathrm{pk}}+1)/p$. | — | `tv_conditioning_identity`, `tv_product_subadditivity`, `tv_five_block_bound`, `item4_conditional_tv_bound`, `sign_set_ignores_bot`, `sign_set_records_some`, `game1_to_game15_coupling`, `appendixA_delta_bound`, `thm_pixelpp_repair_advantage` |

---

## 3. Complete 1:1 Theorem Registry

### 3.1 `PixelProofs/PixelPlus.lean` (15 Natural Lean Theorems)

| # | Line | Lean Identifier | LaTeX Label | Axioms |
| :-: | :-: | :--- | :--- | :--- |
| 1 | 566 | `PixelPlus.bezout_of_coprime` | `nl:bezout_of_coprime` | `[propext, Classical.choice, Quot.sound]` |
| 2 | 577 | `PixelPlus.coprime_of_prime_not_dvd` | `nl:coprime_of_prime_not_dvd` | `[propext, Classical.choice, Quot.sound]` |
| 3 | 592 | `PixelPlus.pixelplus_challenge_coprime` | `nl:pixelplus_challenge_coprime` | `[propext, Classical.choice, Quot.sound]` |
| 4 | 606 | `PixelPlus.bezout_requires_negative_exponent` | `nl:bezout_requires_negative_exponent` | `[propext, Classical.choice, Quot.sound]` |
| 5 | 630 | `PixelPlus.unit_of_verify_eq` | `nl:unit_of_verify_eq` | `[propext, Classical.choice, Quot.sound]` |
| 6 | 654 | `PixelPlus.shamir_root_extraction` | `nl:shamir_root_extraction` | `[propext, Classical.choice, Quot.sound]` |
| 7 | 673 | `PixelPlus.multisig_verify_correctness` | `nl:multisig_verify_correctness` | `[propext, Classical.choice, Quot.sound]` |
| 8 | 682 | `PixelPlus.forgery_validity` | `nl:forgery_validity` | `[propext, Classical.choice, Quot.sound]` |
| 9 | 698 | `PixelPlus.deterministic_prob_one_forgery` | `nl:deterministic_prob_one_forgery` | `[propext, Classical.choice, Quot.sound]` |
| 10 | 716 | `PixelPlus.individual_period_key_recovery` | `nl:individual_period_key_recovery` | `[propext, Classical.choice, Quot.sound]` |
| 11 | 738 | `PixelPlus.cross_committee_forgery` | `nl:cross_committee_forgery` | none |
| 12 | 750 | `PixelPlus.wei_thm1_unblinded_gq_equivalence` | `nl:wei_thm1_unblinded_gq_equivalence` | `[propext, Classical.choice, Quot.sound]` |
| 13 | 781 | `PixelPlus.pixelplus_zmod_forgery_end_to_end` | `nl:pixelplus_zmod_forgery_end_to_end` | `[propext, Classical.choice, Quot.sound]` |
| 14 | 800 | `PixelPlus.six_not_unit_mod_15` | `nl:six_not_unit_mod_15` | `[propext, Classical.choice, Quot.sound]` |
| 15 | 809 | `PixelPlus.counterexample_non_unit_mod_15` | `nl:counterexample_non_unit_mod_15` | `[propext, Classical.choice, Quot.sound]` |

### 3.2 `PixelProofs/PixelPP.lean` (14 Natural Lean Theorems + 1 Non-Vacuity Witness)

- Constructive witness: `PixelPP.canonicalPairing` — axioms `[propext, Classical.choice, Quot.sound]`.

| # | Line | Lean Identifier | LaTeX Label | Axioms |
| :-: | :-: | :--- | :--- | :--- |
| 16 | 642 | `PixelPP.bf_check_after_update` | `nl:bf_check_after_update` | `[propext, Classical.choice, Quot.sound]` |
| 17 | 654 | `PixelPP.bf_update_monotone` | `nl:bf_update_monotone` | `[propext, Classical.choice, Quot.sound]` |
| 18 | 667 | `PixelPP.bf_update_comm` | `nl:bf_update_comm` | `[propext, Classical.choice, Quot.sound]` |
| 19 | 667 | `PixelPP.bf_update_idem` | `nl:bf_update_idem` | `[propext, Classical.choice, Quot.sound]` |
| 20 | 681 | `PixelPP.bf_pigeonhole_survival` | `nl:bf_pigeonhole_survival` | `[propext, Classical.choice, Quot.sound]` |
| 21 | 697 | `PixelPP.bf_surviving_not_in_positions` | `nl:bf_surviving_not_in_positions` | `[propext, Classical.choice, Quot.sound]` |
| 22 | 713 | `PixelPP.pixelpp_membership_blocks_forgery` | `nl:pixelpp_membership_blocks_forgery` | `[propext, Classical.choice, Quot.sound]` |
| 23 | 727 | `PixelPP.wei_thm2_index_disjointness` | `nl:wei_thm2_index_disjointness` | none |
| 24 | 739 | `PixelPP.pixelpp_keyverify_valid` | `nl:pixelpp_keyverify_valid` | none |
| 25 | 750 | `PixelPP.pixelpp_forgery_and_thm2_refutation` | `nl:pixelpp_forgery_and_thm2_refutation` | `[propext, Classical.choice, Quot.sound]` |
| 26 | 771 | `PixelPP.pixelpp_multisig_correctness` | `nl:pixelpp_multisig_correctness` | `[propext, Classical.choice, Quot.sound]` |
| 27 | 784 | `PixelPP.pixelpp_mismatched_index_fails_verify` | `nl:pixelpp_mismatched_index_fails_verify` | `[propext, Classical.choice, Quot.sound]` |
| 28 | 800 | `PixelPP.pixelpp_sync_agg_none_witness` | `nl:pixelpp_sync_agg_none_witness` | `[propext]` |
| 29 | 811 | `PixelPP.pixelpp_sync_failure_witness` | `nl:pixelpp_sync_failure_witness` | `[propext, Classical.choice, Quot.sound]` |

### 3.3 `PixelProofs/RepairedPixelPP.lean` (32 Natural Lean Theorems + 1 Non-Vacuity Witness)

- Constructive witness: `RepairedPixelPP.primeFinField` — axioms `[propext, Classical.choice, Quot.sound]`.

| # | Line | Lean Identifier | LaTeX Label | Axioms |
| :-: | :-: | :--- | :--- | :--- |
| 30 | 1682 | `RepairedPixelPP.red_p_eq_2_sampling_empty` | `nl:red_p_eq_2_sampling_empty` | `[propext, Classical.choice, Quot.sound]` |
| 31 | 1691 | `RepairedPixelPP.red_p_ge_3_sampling_nonempty` | `nl:red_p_ge_3_sampling_nonempty` | `[propext, Classical.choice, Quot.sound]` |
| 32 | 1704 | `RepairedPixelPP.repaired_post_puncture_refusal` | `nl:repaired_post_puncture_refusal` | `[propext, Classical.choice, Quot.sound]` |
| 33 | 1717 | `RepairedPixelPP.repaired_select_valid_omega` | `nl:repaired_select_valid_omega` | `[propext, Quot.sound]` |
| 34 | 1729 | `RepairedPixelPP.repaired_multisig_correctness` | `nl:repaired_multisig_correctness` | `[propext, Classical.choice, Quot.sound]` |
| 35 | 1745 | `RepairedPixelPP.repaired_sigagg_rejects_mismatch` | `nl:repaired_sigagg_rejects_mismatch` | `[propext, Classical.choice, Quot.sound]` |
| 36 | 1761 | `RepairedPixelPP.repaired_sync_agreement` | `nl:repaired_sync_agreement` | `[propext, Classical.choice, Quot.sound]` |
| 37 | 1775 | `RepairedPixelPP.red_setup_bijection` | `nl:red_setup_bijection` | `[propext, Classical.choice, Quot.sound]` |
| 38 | 1783 | `RepairedPixelPP.red_key_identities` | `nl:red_key_identities` | `[propext, Classical.choice, Quot.sound]` |
| 39 | 1792 | `RepairedPixelPP.red_pop_extraction` | `nl:red_pop_extraction` | `[propext, Classical.choice, Quot.sound]` |
| 40 | 1800 | `RepairedPixelPP.red_forged_sigma1_structure` | `nl:red_forged_sigma1_structure` | `[propext, Classical.choice, Quot.sound]` |
| 41 | 1808 | `RepairedPixelPP.red_sim_key_components_correct` | `nl:red_sim_key_components_correct` | `[propext, Classical.choice, Quot.sound]` |
| 42 | 1818 | `RepairedPixelPP.red_sim_sign_at_lstar_correct` | `nl:red_sim_sign_at_lstar_correct` | `[propext, Classical.choice, Quot.sound]` |
| 43 | 1828 | `RepairedPixelPP.red_duplicate_pkstar_breaks_literal_extraction` | `nl:red_duplicate_pkstar_breaks_literal_extraction` | `[propext, Classical.choice, Quot.sound]` |
| 44 | 1845 | `RepairedPixelPP.red_duplicate_pkstar_concrete_Z5` | `nl:red_duplicate_pkstar_concrete_Z5` | `[propext, Classical.choice, Quot.sound]` |
| 45 | 1851 | `RepairedPixelPP.distinct_keyagg_multiplicity_one` | `nl:distinct_keyagg_multiplicity_one` | `[propext, Classical.choice, Quot.sound]` |
| 46 | 1862 | `RepairedPixelPP.red_fixed_target_extraction` | `nl:red_fixed_target_extraction` | `[propext, Classical.choice, Quot.sound]` |
| 47 | 1878 | `RepairedPixelPP.red_generalized_multiplicity_extraction` | `nl:red_generalized_multiplicity_extraction` | `[propext, Classical.choice, Quot.sound]` |
| 48 | 1898 | `RepairedPixelPP.tv_conditioning_identity` | `nl:tv_conditioning_identity` | `[propext, Classical.choice, Quot.sound]` |
| 49 | 1912 | `RepairedPixelPP.tv_product_subadditivity` | `nl:tv_product_subadditivity` | `[propext, Classical.choice, Quot.sound]` |
| 50 | 1924 | `RepairedPixelPP.tv_five_block_bound` | `nl:tv_five_block_bound` | `[propext, Classical.choice, Quot.sound]` |
| 51 | 1936 | `RepairedPixelPP.item4_conditional_tv_bound` | `nl:item4_conditional_tv_bound` | `[propext, Classical.choice, Quot.sound]` |
| 52 | 1945 | `RepairedPixelPP.sign_set_ignores_bot` | `nl:sign_set_ignores_bot` | none |
| 53 | 1945 | `RepairedPixelPP.sign_set_records_some` | `nl:sign_set_records_some` | none |
| 54 | 1958 | `RepairedPixelPP.game1_to_game15_coupling` | `nl:game1_to_game15_coupling` | `[propext, Classical.choice, Quot.sound]` |
| 55 | 1968 | `RepairedPixelPP.appendixA_delta_bound` | `nl:appendixA_delta_bound` | `[propext, Classical.choice, Quot.sound]` |
| 56 | 1979 | `RepairedPixelPP.thm_pixelpp_repair_advantage` | `nl:thm_pixelpp_repair_advantage` | `[propext, Classical.choice, Quot.sound]` |
| 57 | 1997 | `RepairedPixelPP.bitWidth0_spec` | `nl:bitWidth0_spec` | `[propext, Classical.choice, Quot.sound]` |
| 58 | 1997 | `RepairedPixelPP.bitWidth1_spec` | `nl:bitWidth1_spec` | `[propext, Classical.choice, Quot.sound]` |
| 59 | 2007 | `RepairedPixelPP.table3_signature_compression_savings` | `nl:table3_signature_compression_savings` | none |
| 60 | 2019 | `RepairedPixelPP.slot_tag_puncturing_anti_equivocation` | `nl:slot_tag_puncturing_anti_equivocation` | `[propext, Classical.choice, Quot.sound]` |
| 61 | 2036 | `RepairedPixelPP.full_message_puncturing_allows_equivocation` | `nl:full_message_puncturing_allows_equivocation` | `[propext, Classical.choice, Quot.sound]` |

---

## 4. Deliverable Files & SHA-256 Checksums

| File | Lines | SHA-256 |
| :--- | :-: | :--- |
| `PixelProofs.lean` | 3 | `7cb283d9397904d4f6b161595373bdc8eb278c9301496b5db712820944596aa8` |
| `PixelProofs/PixelPlus.lean` | 836 | `6aa842d7017c7731585ebb81cbdedd61159306fd13790592ad17cc7b963ffac1` |
| `PixelProofs/PixelPP.lean` | 839 | `a801c5649997e53181da12aaa35554d4fcb21a802e9406a797c97e8049eb6ba2` |
| `PixelProofs/RepairedPixelPP.lean` | 2080 | `36dc761b988538928e00aaf447b55262cbeb958b42beee0b94e5e1ca5a11cae6` |
| `extract_latex_proofs.py` | 1246 | `bd274974d2268b1dc994a34039f8288f732b0a2b1828e737a7657f154eb6e96e` |
| `extracted_proofs.tex` | 604 | `73fe8fb4f0c93a6a308ec1472365995fc1e246c60f2e4c0a028abd7b1741e4f1` |
