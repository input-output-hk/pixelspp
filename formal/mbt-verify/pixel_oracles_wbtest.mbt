///|
/// Native executable oracle whitebox test suite for `pixel_audit/mbt_verify`.
/// Runs under `moon test --target native --deny-warn`, confirming concrete
/// counterexamples, exact Table 3 arithmetic, and negative controls for all
/// formal kernels in `pixel_kernels.mbt`.

fn mod_pos(x : Int64, m : Int64) -> Int64 {
  let r = x % m
  if r < 0L { r + m } else { r }
}

fn mod_pow(base : Int64, exp : Int64, m : Int64) -> Int64 {
  let mut acc = 1L % m
  let mut b = mod_pos(base, m)
  let mut e = exp
  while e > 0L {
    if e % 2L == 1L {
      acc = (acc * b) % m
    }
    b = (b * b) % m
    e = e / 2L
  }
  acc
}

fn gcd_i64(a : Int64, b : Int64) -> Int64 {
  let mut x = if a < 0L { -a } else { a }
  let mut y = if b < 0L { -b } else { b }
  while y != 0L {
    let t = x % y
    x = y
    y = t
  }
  x
}

fn mod_inv_bruteforce(a : Int64, m : Int64) -> Int64 {
  let aa = mod_pos(a, m)
  let mut inv = -1L
  for x = 1L; x < m; x = x + 1L {
    if inv < 0L && (aa * x) % m == 1L {
      inv = x
    }
  }
  inv
}

///|
/// Counterexample Oracle 1 (`A01-F01`, `A04-F01`, `A05-F01`):
/// Concrete duplicate-key failure mod prime `p = 101` with
/// `(alpha=17, gamma=29, nu=7, kappa*=50, R=41)`.
test "duplicate_key_counterexample_mod_p101_and_keyagg_guards" {
  let p = 101L
  let alpha = 17L
  let gamma = 29L
  let nu = 7L
  let kappa_star = 50L
  let r_sig = 41L
  let sum_other_x = 0L

  // Single-signer forgery (c = 1): exponent of h = alpha^2 + nu = 296 == 94 (mod 101)
  let h_exp = mod_pos(alpha * alpha + nu, p)
  assert_eq(h_exp, 94L)
  // Verification equation holds in exponent for both c = 1 and c = 2:
  // sigma_1_exp(c) = c * alpha * h_exp + kappa_star * r_sig_c
  let sig1_c1 = mod_pos(alpha * h_exp + kappa_star * r_sig, p)
  let apk_c1 = alpha
  let verify_c1_lhs = sig1_c1
  let verify_c1_rhs = mod_pos(apk_c1 * h_exp + kappa_star * r_sig, p)
  assert_eq(verify_c1_lhs, verify_c1_rhs)

  // Duplicate PK* = (pk*, pk*) with squared signature (sigma_1^2, sigma_2^2):
  let sig1_c2 = mod_pos(2L * sig1_c1, p)
  let r_sig_c2 = mod_pos(2L * r_sig, p)
  let apk_c2 = mod_pos(2L * alpha, p)
  let verify_c2_rhs = mod_pos(apk_c2 * h_exp + kappa_star * r_sig_c2, p)
  assert_eq(sig1_c2, verify_c2_rhs)

  // Exact target exponent gamma * alpha^3 mod 101 == 67:
  let (target_c1, unpatched_c1, cnu_c1) = appendix_a_extraction_exact_algebra(
    alpha, gamma, nu, kappa_star, r_sig, sum_other_x, 1L,
  )
  let target_mod = mod_pos(target_c1, p)
  assert_eq(target_mod, 67L)
  assert_eq(mod_pos(unpatched_c1, p), 67L)
  assert_eq(mod_pos(cnu_c1, p), 67L)

  // Duplicate-key c = 2: unpatched Appendix A outputs 50 != 67!
  let (target_c2, unpatched_c2, cnu_c2) = appendix_a_extraction_exact_algebra(
    alpha, gamma, nu, kappa_star, r_sig_c2, sum_other_x, 2L,
  )
  assert_eq(mod_pos(target_c2, p), 67L)
  assert_eq(mod_pos(unpatched_c2, p), 50L)
  assert_true(mod_pos(unpatched_c2, p) != target_mod)

  // Verify formal non-zero residual theorems mod p = 101:
  let cm1_inv = mod_inv_bruteforce(1L, p)
  let alpha_inv = mod_inv_bruteforce(alpha, p)
  let gamma_inv = mod_inv_bruteforce(gamma, p)
  let h_exp_inv = mod_inv_bruteforce(h_exp, p)
  let c2_inv = mod_inv_bruteforce(2L, p)
  assert_eq(c2_inv, 51L)

  // Residual of c*nu-subtracted extraction: (2 - 1) * gamma * alpha^3 mod 101 == 67 != 0
  let res_partial = appendix_a_duplicate_residual_nonzero_mod_p(
    p, 2L, cm1_inv, alpha, alpha_inv, gamma, gamma_inv,
  )
  assert_eq(res_partial, 67L)
  assert_eq(mod_pos(cnu_c2 - target_c2, p), res_partial)

  // Residual of unpatched Appendix A: (2 - 1) * gamma * alpha * (alpha^2 + nu) mod 101 == 84 != 0
  // Note: (67 + 84) mod 101 == 50!
  let res_unpatched = appendix_a_unpatched_residual_nonzero_mod_p(
    p, 2L, cm1_inv, alpha, alpha_inv, gamma, gamma_inv, h_exp, h_exp_inv,
  )
  assert_eq(res_unpatched, 84L)
  assert_eq(mod_pos(target_mod + res_unpatched, p), 50L)

  // Option B patched multiset extraction raises c*target to c^{-1} = 51 mod 101 -> recovers 67!
  let recovered = appendix_a_multiset_c_inv_recovery(p, 2L, c2_inv, target_mod)
  assert_eq(recovered, 67L)

  // Hardened KeyAgg negative & positive controls:
  let id_elem = 0L
  let pk_star = 17L
  let pk_other = 42L
  assert_true(keyagg_validate_distinct_nonempty([pk_star], id_elem))
  assert_true(keyagg_validate_distinct_nonempty([pk_star, pk_other], id_elem))
  assert_eq(count_pk_star_distinct_equals_one([pk_star, pk_other], pk_star, 0), 1)
  // Negative controls: empty set, identity key, duplicate key ALL rejected!
  assert_false(keyagg_validate_distinct_nonempty([], id_elem))
  assert_false(keyagg_validate_distinct_nonempty([id_elem], id_elem))
  assert_false(keyagg_validate_distinct_nonempty([pk_star, id_elem], id_elem))
  assert_false(keyagg_validate_distinct_nonempty([pk_star, pk_star], id_elem))
  assert_eq(count_pk_star_duplicate_ge_two([pk_star, pk_other, pk_star], pk_star, 0, 2), 2)
}

///|
/// Counterexample Oracle 2 (`A02`, `A01-F04`, `A01-F05`):
/// Non-invertible `pk_2` mod `N = p * q` (`p = 47, q = 59, N = 2773`),
/// RSA prime-length coprimality failure (`e = 23 | phi(N)`), and RSA Sequencer `T = 1` bound.
test "rsa_noninvertible_pk2_mod_N_and_bijectivity_and_t1_counterexamples" {
  let p = 47L
  let q = 59L
  let n = p * q
  assert_eq(n, 2773L)

  // Case 1: pk_2 = 0 -> apk = 0 (apk_div_p = 0) has NO inverse mod N
  // Case 2: pk_2 = p = 47 -> apk = 47 * 5 mod N = 235 (apk_div_p = 5) has gcd(apk, N) = 47
  assert_eq(gcd_i64(0L, n), 2773L)
  assert_eq(gcd_i64(5L * p, n), p) // factors N!
  for inv = 0L; inv < n; inv = inv + 1L {
    assert_true(rsa_noninvertible_apk_blocks_shamir(p, q, 0L, inv))
    assert_true(rsa_noninvertible_apk_blocks_shamir(p, q, 5L, inv))
  }
  assert_eq(mod_inv_bruteforce(0L, n), -1L)
  assert_eq(mod_inv_bruteforce(5L * p, n), -1L)

  // Positive control: unit apk in Z_N^* (e.g., apk = 4) IS invertible mod N
  let inv_unit = mod_inv_bruteforce(4L, n)
  assert_true(inv_unit > 0L)
  assert_eq((4L * inv_unit) % n, 1L)

  // A01-F04 counterexample: safe primes p=47 (p'=23), q=59 (q'=29), e=23 in Primes(4)=[16,32)
  let phi_n = (p - 1L) * (q - 1L)
  let e_bad = 23L
  assert_eq(gcd_i64(e_bad, phi_n), 23L)
  // Count distinct 23rd roots of 1 in QR_N (every QR is x^2 mod N; count distinct y in QR_N with y^23 == 1 mod N):
  let is_qr : FixedArray[Bool] = FixedArray::make(2773, false)
  for x = 1L; x < n; x = x + 1L {
    if gcd_i64(x, n) == 1L {
      let sq = (x * x) % n
      is_qr[sq.to_int()] = true
    }
  }
  let mut root_count = 0
  for y = 1L; y < n; y = y + 1L {
    if is_qr[y.to_int()] && mod_pow(y, e_bad, n) == 1L {
      root_count = root_count + 1
    }
  }
  assert_eq(root_count, 23)

  // A01-F05 RSA Sequencer T = 1 state-size bound counterexample:
  let (claimed_bound, u1, u2) = rsaseq_t1_zero_bound_contradiction(n)
  assert_eq(claimed_bound, 0)
  assert_eq(u1, 1L)
  assert_eq(u2, 2772L)
  assert_true(u1 != u2)
}

///|
/// Counterexample & Exactness Oracle 3 (`A04-F08`):
/// Verifies ALL 9 rows of Wei et al. (USENIX 2024) Table 3 under both 0-based and 1-based encoding.
test "table3_all_9_rows_exact_bit_savings_and_pow2_off_by_one" {
  let expected_0 : FixedArray[Int] = [7, 11, 14, 7, 11, 14, 7, 10, 14]
  let expected_1 : FixedArray[Int] = [6, 10, 13, 7, 11, 14, 7, 10, 14]
  let mut min0 = 100
  let mut max0 = 0
  let mut min1 = 100
  let mut max1 = 0
  for row = 0; row < 9; row = row + 1 {
    let (b_l0, b_k0, save0, save1) = table3_row_bit_savings(row)
    assert_eq(save0, b_l0 - b_k0)
    assert_eq(save0, expected_0[row])
    assert_eq(save1, expected_1[row])
    if save0 < min0 { min0 = save0 }
    if save0 > max0 { max0 = save0 }
    if save1 < min1 { min1 = save1 }
    if save1 > max1 { max1 = save1 }
  }
  assert_eq(min0, 7)
  assert_eq(max0, 14)
  assert_eq(min1, 6)
  assert_eq(max1, 14)

  // Featured paper example (row 7: ell=14380, k=10 -> 14 to 4 bits, saving 10):
  let (b_l_feat, b_k_feat, s0_feat, s1_feat) = table3_row_bit_savings(7)
  assert_eq((b_l_feat, b_k_feat, s0_feat, s1_feat), (14, 4, 10, 10))

  // Exact power-of-two 1-based off-by-1 check (explaining k = 4):
  assert_eq(pow2_one_based_off_by_one(2), (1, 2))
  assert_eq(pow2_one_based_off_by_one(4), (2, 3))
  assert_eq(pow2_one_based_off_by_one(8), (3, 4))
  assert_eq(pow2_one_based_off_by_one(16), (4, 5))
  assert_eq(pow2_one_based_off_by_one(32), (5, 6))
}

///|
/// Counterexample Oracle 4 (`A03-F01`, `A03-F02`, `A03-F06`, `A03-F07`, `A03-F08`):
/// Bloom-filter survival, Pixel++ `Sign_skip` scan bound, Wei Thm. 2 impossibility,
/// and concrete multi-signer synchronization failure vs synchronized repair agreement.
test "bloom_filter_survival_wei_thm2_and_sync_failure_witnesses" {
  // Minimal Wei Thm. 2 counterexample (ell = 2, k = 1):
  let (t_min, rem_min, l_surv_min) = bf_puncture_guarantees_unpunctured_slot(2, [0])
  assert_eq(rem_min, 1)
  assert_eq(l_surv_min, 1)
  assert_true(wei_thm2_impossibility(t_min, 2, 0, l_surv_min))

  // Worst-case prefix hits [0, 1, 2, 3] for ell = 480, k = 4 -> exact scan bound l_min = 4 = k (5th slot, 1-based):
  let hits_prefix : FixedArray[Int] = [0, 1, 2, 3]
  let (t_480, l_min_480) = pixelpp_sign_skip_scan_bound(480, hits_prefix)
  assert_eq(l_min_480, 4)
  assert_eq(t_480[4], 0)
  for j = 0; j < 4; j = j + 1 {
    assert_true(wei_thm2_impossibility(t_480, 480, hits_prefix[j], l_min_480))
  }

  // Hash-collision case: [2, 2, 5, 5] in ell = 10 -> only 2 bits set, 8 survive, l_min = 0:
  let (t_coll, rem_coll, _) = bf_puncture_guarantees_unpunctured_slot(10, [2, 2, 5, 5])
  assert_eq(rem_coll, 8)
  assert_eq(t_coll[0], 0)
  let (_, l_min_coll) = pixelpp_sign_skip_scan_bound(10, [2, 2, 5, 5])
  assert_eq(l_min_coll, 0)

  // Multi-puncture survival (q_p = 4 punctures * k = 4 hits = 16 < ell = 20):
  let multi_hits : FixedArray[Int] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  ]
  let (t_multi, rem_multi, l_multi) = bf_puncture_guarantees_unpunctured_slot(20, multi_hits)
  assert_eq(rem_multi, 4)
  assert_eq(t_multi[l_multi], 0)
  assert_true(l_multi >= 16)

  // Original Pixel++ sync failure witness 1: completely disjoint surviving sets -> NO common valid index j!
  let s1_disjoint : FixedArray[Int] = [1, 0, 1, 0, 1, 0]
  let s2_disjoint : FixedArray[Int] = [0, 1, 0, 1, 0, 1]
  assert_eq(pixelpp_find_common_surviving_slot(s1_disjoint, s2_disjoint, 6), -1)
  assert_true(pixelpp_disjoint_surviving_implies_sync_failure(s1_disjoint, s2_disjoint, 6))

  // Original Pixel++ sync failure witness 2 (Agent 03 POC Test 4: l'_1 = 2 (1-based 3) != l'_2 = 0 (1-based 1)):
  let (_, l1_unsync) = pixelpp_sign_skip_scan_bound(8, [0, 1])
  let (_, l2_unsync) = pixelpp_sign_skip_scan_bound(8, [2, 3])
  assert_eq(l1_unsync, 2)
  assert_eq(l2_unsync, 0)
  assert_true(l1_unsync != l2_unsync)

  // Repaired Pixel++ positive control: synchronized signers agree identically on (omega, l_prime):
  let t_sync1 : FixedArray[Int] = [1, 1, 0, 1, 0, 0, 1, 0]
  let t_sync2 : FixedArray[Int] = [1, 1, 0, 1, 0, 0, 1, 0]
  let msg_hits : FixedArray[Int] = [0, 3, 4, 2]
  assert_true(repaired_synced_signers_agree(t_sync1, t_sync2, 8, msg_hits))
  assert_eq(repaired_select_omega_index(t_sync1, 8, msg_hits), (2, 4))

  // Repaired Pixel++ negative control: full false positive returns (-1, -1) (bot):
  assert_eq(repaired_select_omega_index(t_sync1, 8, [0, 1, 3, 6]), (-1, -1))
}

///|
/// Counterexample Oracle 5 (`A01-F03`, `A04-F03`, `A05-F02`, `A05-F07`):
/// `S_fixed` vs `S_unconditional`, slot-tag equivocation refusal vs full-message equivocation,
/// and exact scaled game-hop TV-distance chain.
test "s_fixed_slot_tag_equivocation_and_game_hop_tv_chain" {
  // A01-F03: S_fixed ignores Sign(m*) = bot and preserves m* not in S; unconditional bug fails!
  let m_star = 999L
  let s0 : FixedArray[Int64] = [10L, 20L]
  let s1 = sign_oracle_record_fixed(s0, 30L, false, m_star)
  assert_eq(s1.length(), 3)
  assert_eq(s1[2], 30L)
  let s2 = sign_oracle_record_fixed(s1, m_star, true, m_star)
  assert_eq(s2.length(), 3)
  for i = 0; i < s2.length(); i = i + 1 {
    assert_true(s2[i] != m_star)
  }
  // Negative control: unconditional recording injects m_star at index 3!
  let s_bug = sign_oracle_unconditional_violates_invariant(s1, m_star)
  assert_eq(s_bug.length(), 4)
  assert_eq(s_bug[3], m_star)

  // A04-F03: Slot-tag puncturing blocks ANY conflicting block at the same slot:
  let t_fresh : FixedArray[Int] = FixedArray::make(16, 0)
  let slot_hits : FixedArray[Int] = [1, 5, 9, 13]
  let (t_punc, w_conf, l_conf) = slot_tag_puncture_forbids_equivocation(t_fresh, 16, slot_hits)
  assert_eq((w_conf, l_conf), (-1, -1))
  assert_eq(t_punc[1], 1)
  assert_eq(t_punc[13], 1)
  // Contrast: full-message puncturing on m1 leaves conflicting block m2 signable!
  let hits_m2 : FixedArray[Int] = [1, 7, 9, 14]
  let (w_equiv, l_equiv) = full_message_punc_allows_conflicting_block(16, slot_hits, hits_m2, 1)
  assert_eq((w_equiv, l_equiv), (1, 7))

  // A05-F02 & A05-F07: Scaled game-hop triangle-inequality chain & exact delta tightening:
  let rhs = game_hop_tv_triangle_chain_scaled(
    1000L, 10L, 5000000L, 500L, 500L, 420L, 0L, 20L, 30L, 30L, 0L,
  )
  assert_eq(rhs, 5000000L)
  let (tv_paper, bound_paper, tv_tight, bound_tight) = appendix_a_delta_bound_scaled(
    101L, 14380L, 1000L, 500L,
  )
  assert_true(tv_tight < tv_paper)
  assert_true(tv_paper <= bound_paper)
  assert_true(tv_tight <= bound_tight)
  assert_eq(tv_paper - tv_tight, 201L)
}
