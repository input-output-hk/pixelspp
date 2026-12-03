///|
/// Independent MoonBit 1.0 RC1 `moon prove` (Why3 + Z3 / cvc5) formal verification kernels
/// for "Cryptanalysis of Pixel+ and Pixel++" (IACR review audit package).
///
/// Zero `proof_axiomatized` assumptions. All contracts are verified directly by `moon prove`
/// under both mathematical-integer and machine-integer (`prelude_proof_machine_int`) preludes.
///
/// Sections:
///   1. Bloom-Filter Survival, Pixel++ Forgery, Wei Thm. 2 Contradiction, & Sync Failure
///      (`A01-F08`, `A03-F01`, `A03-F02`, `A03-F06`, `A03-F07`, `A03-F08`, `A04-F04`)
///   2. Duplicate-Key `KeyAgg` Uniqueness, Appendix A Extraction Guard, & RSA Shamir Guard
///      (`A01-F01`, `A02`, `A04-F01`, `A05-F01`)
///   3. Wei et al. Table 3 Signature Bit-Length Savings (0-based vs 1-based Encoding)
///      (`A04-F08`)
///   4. Game-Hop, `⊥` Signing-Set Invariant, Slot-Tag Equivocation, & TV-Distance Chain
///      (`A01-F03`, `A04-F03`, `A05-F02`, `A05-F07`)

// ============================================================================
// Section 1: Bloom-Filter Survival, Pixel++ Forgery, Wei Thm. 2 & Sync Failure
// ============================================================================

///|
/// Constructive pigeonhole proof of Bloom-filter survival after a single puncture
/// (or multi-puncture of `k_total < ell` slot hits):
///
/// Given a fresh Bloom filter `T = 0^ell` (`1 <= ell <= 200000`) and `k_total` hit positions
/// `hits[0..k_total)` with `0 <= k_total < ell` and each `0 <= hits[j] < ell`, setting
/// `T[hits[j]] = 1` leaves at least `rem >= ell - k_total >= 1` pairwise distinct unpunctured
/// positions `surv[0..rem)` with `T[surv[u]] == 0`.
///
/// In particular:
///   - `l_surv = surv[0]` is a concrete unpunctured witness (`0 <= l_surv < ell && t[l_surv] == 0`),
///     confirming Pixel++ post-puncture forgery probability = 1 whenever `ell > k` (and after
///     `q_p` punctures whenever `ell > q_p * k`).
///   - Every punctured hit `hits[j]` satisfies `t[hits[j]] == 1` and therefore `l_surv != hits[j]`.
pub fn bf_puncture_guarantees_unpunctured_slot(
  ell : Int,
  hits : FixedArray[Int],
) -> (FixedArray[Int], Int, Int) where {
  proof_require: 1 <= ell &&
    ell <= 200000 &&
    0 <= hits.length() &&
    hits.length() < ell &&
    (∀ j : Int, (0 <= j && j < hits.length()) →
      (0 <= hits[j] && hits[j] < ell)),
  proof_ensure: res => match res {
    (t, rem, l_surv) =>
      t.length() == ell &&
      rem >= ell - hits.length() &&
      rem >= 1 &&
      rem <= ell &&
      0 <= l_surv &&
      l_surv < ell &&
      t[l_surv] == 0 &&
      (∀ j : Int, (0 <= j && j < hits.length()) →
        (t[hits[j]] == 1 && l_surv != hits[j]))
  },
} {
  let k = hits.length()
  let t : FixedArray[Int] = FixedArray::make(ell, 0)
  let surv : FixedArray[Int] = FixedArray::make(ell, 0)
  for i = 0; i < ell; i = i + 1 {
    surv[i] = i
  } where {
    proof_invariant: 0 <= i && i <= ell,
    proof_invariant: surv.length() == ell && t.length() == ell,
    proof_invariant: ∀ p : Int, (0 <= p && p < ell) → t[p] == 0,
    proof_invariant: ∀ u : Int, (0 <= u && u < i) → surv[u] == u,
    proof_reasoning: "Initializes surv[0..ell) as the identity listing [0, 1, ..., ell - 1] of all unpunctured Bloom-filter positions.",
  }
  let mut rem = ell
  for j = 0; j < k; j = j + 1 {
    let pos = hits[j]
    if t[pos] == 0 {
      let mut found = -1
      for u = 0; u < rem; u = u + 1 {
        if surv[u] == pos {
          found = u
        }
      } where {
        proof_invariant: 0 <= u && u <= rem,
        proof_invariant: found >= -1 && found < u,
        proof_invariant: if found >= 0 {
          surv[found] == pos
        } else {
          ∀ w : Int, (0 <= w && w < u) → surv[w] != pos
        },
        proof_reasoning: "Finds the unique index of pos inside surv[0..rem), if present.",
      }
      if found >= 0 {
        let last = rem - 1
        surv[found] = surv[last]
        rem = last
      }
      t[pos] = 1
    }
  } where {
    proof_invariant: 0 <= j && j <= k,
    proof_invariant: t.length() == ell && surv.length() == ell,
    proof_invariant: rem >= ell - j && rem <= ell && rem >= 1,
    proof_invariant: ∀ u : Int, (0 <= u && u < rem) →
      (0 <= surv[u] && surv[u] < ell && t[surv[u]] == 0),
    proof_invariant: ∀ u : Int, ∀ v : Int,
      (0 <= u && u < v && v < rem) → surv[u] != surv[v],
    proof_invariant: ∀ h : Int, (0 <= h && h < j) → t[hits[h]] == 1,
    proof_invariant: ∀ p : Int, (0 <= p && p < ell) → (t[p] == 0 || t[p] == 1),
    proof_reasoning: "Each hit removes at most one element from the pairwise-distinct surviving pool surv[0..rem), preserving rem >= ell - j >= 1 and t[surv[u]] == 0 for every surviving witness.",
  }
  (t, rem, surv[0])
}

///|
/// Pixel++ `Sign_skip` scan bound (`A03-F06`):
/// After puncturing at most `k < ell` slots, scanning `T[0..ell)` from index 0 finds the
/// smallest surviving index `l_min` strictly within the first `k + 1` positions (`0 <= l_min <= k`,
/// i.e., `<= k + 1` in 1-based indexing), with `T[l_min] == 0` and `T[i] == 1` for all `i < l_min`.
pub fn pixelpp_sign_skip_scan_bound(
  ell : Int,
  hits : FixedArray[Int],
) -> (FixedArray[Int], Int) where {
  proof_require: 1 <= ell &&
    ell <= 200000 &&
    0 <= hits.length() &&
    hits.length() < ell &&
    (∀ j : Int, (0 <= j && j < hits.length()) →
      (0 <= hits[j] && hits[j] < ell)),
  proof_ensure: res => match res {
    (t, l_min) =>
      t.length() == ell &&
      0 <= l_min &&
      l_min <= hits.length() &&
      l_min < ell &&
      t[l_min] == 0 &&
      (∀ i : Int, (0 <= i && i < l_min) → t[i] == 1) &&
      (∀ j : Int, (0 <= j && j < hits.length()) →
        (t[hits[j]] == 1 && l_min != hits[j]))
  },
} {
  let k = hits.length()
  let win_len = k + 1
  let t : FixedArray[Int] = FixedArray::make(ell, 0)
  let win : FixedArray[Int] = FixedArray::make(win_len, 0)
  for i = 0; i < win_len; i = i + 1 {
    win[i] = i
  } where {
    proof_invariant: 0 <= i && i <= win_len,
    proof_invariant: win.length() == win_len && t.length() == ell,
    proof_invariant: ∀ p : Int, (0 <= p && p < ell) → t[p] == 0,
    proof_invariant: ∀ u : Int, (0 <= u && u < i) → win[u] == u,
    proof_reasoning: "Initializes the (k + 1)-slot prefix window [0, ..., k] as candidate unpunctured indices.",
  }
  let mut wrem = win_len
  for j = 0; j < k; j = j + 1 {
    let pos = hits[j]
    if t[pos] == 0 {
      let mut found = -1
      for u = 0; u < wrem; u = u + 1 {
        if win[u] == pos {
          found = u
        }
      } where {
        proof_invariant: 0 <= u && u <= wrem,
        proof_invariant: found >= -1 && found < u,
        proof_invariant: if found >= 0 {
          win[found] == pos
        } else {
          ∀ w : Int, (0 <= w && w < u) → win[w] != pos
        },
        proof_reasoning: "Locates pos in the surviving prefix window if pos <= k.",
      }
      if found >= 0 {
        let last = wrem - 1
        win[found] = win[last]
        wrem = last
      }
      t[pos] = 1
    }
  } where {
    proof_invariant: 0 <= j && j <= k,
    proof_invariant: t.length() == ell && win.length() == win_len,
    proof_invariant: wrem >= win_len - j && wrem <= win_len && wrem >= 1,
    proof_invariant: ∀ u : Int, (0 <= u && u < wrem) →
      (0 <= win[u] && win[u] <= k && t[win[u]] == 0),
    proof_invariant: ∀ u : Int, ∀ v : Int,
      (0 <= u && u < v && v < wrem) → win[u] != win[v],
    proof_invariant: ∀ h : Int, (0 <= h && h < j) → t[hits[h]] == 1,
    proof_invariant: ∀ p : Int, (0 <= p && p < ell) → (t[p] == 0 || t[p] == 1),
    proof_reasoning: "Each of the k hits deletes at most one entry from the (k + 1)-element window [0..k], leaving at least 1 unpunctured index <= k.",
  }
  let wit = win[0]
  proof_assert 0 <= wit && wit <= k && wit < ell && t[wit] == 0
  let mut l_min = -1
  for i = 0; i < win_len; i = i + 1 {
    if l_min < 0 && t[i] == 0 {
      l_min = i
    }
  } where {
    proof_invariant: 0 <= i && i <= win_len,
    proof_invariant: if l_min >= 0 {
      0 <= l_min &&
      l_min < i &&
      t[l_min] == 0 &&
      (∀ p : Int, (0 <= p && p < l_min) → t[p] == 1)
    } else {
      l_min == -1 && (∀ p : Int, (0 <= p && p < i) → t[p] == 1)
    },
    proof_reasoning: "Scans [0..win_len) = [0..k] in increasing order; since wit in [0..k] has t[wit] == 0, l_min is found before the loop ends and equals the minimum unpunctured index.",
  }
  proof_assert l_min >= 0
  (t, l_min)
}

///|
/// Wei et al. Theorem 2 impossibility (`A03-F07`):
/// If challenged slot `l_star` is punctured (`T[l_star] == 1`) while the forged signature's
/// slot `l_prime` is unpunctured (`T[l_prime] == 0`), then `l_star != l_prime` necessarily holds,
/// forcing Wei et al.'s Theorem 2 reduction (`l' == l*` check) to abort with probability 1.
pub fn wei_thm2_impossibility(
  t : FixedArray[Int],
  ell : Int,
  l_star : Int,
  l_prime : Int,
) -> Bool where {
  proof_require: 1 <= ell &&
    ell <= 200000 &&
    t.length() == ell &&
    0 <= l_star &&
    l_star < ell &&
    0 <= l_prime &&
    l_prime < ell &&
    t[l_star] == 1 &&
    t[l_prime] == 0,
  proof_ensure: res => res && l_star != l_prime,
} {
  l_star != l_prime
}

///|
/// Original Pixel++ synchronization failure threshold (`A03-F01`, `A03-F02`):
/// Given two signers holding Bloom-filter bit-arrays `t1` and `t2` of length `ell`,
/// returns the smallest common unpunctured index `j` (`t1[j] == 0 && t2[j] == 0`), or `-1`
/// when none exists. In particular, when their surviving slot sets are disjoint, returns `-1`
/// and proves no common valid index `j` exists (guaranteed `SigAgg` failure).
pub fn pixelpp_find_common_surviving_slot(
  t1 : FixedArray[Int],
  t2 : FixedArray[Int],
  ell : Int,
) -> Int where {
  proof_require: 1 <= ell &&
    ell <= 200000 &&
    t1.length() == ell &&
    t2.length() == ell,
  proof_ensure: res =>
    if res >= 0 {
      res < ell &&
      t1[res] == 0 &&
      t2[res] == 0 &&
      (∀ j : Int, (0 <= j && j < res) → !(t1[j] == 0 && t2[j] == 0))
    } else {
      res == -1 &&
      (∀ j : Int, (0 <= j && j < ell) → !(t1[j] == 0 && t2[j] == 0))
    },
} {
  let mut common = -1
  for i = 0; i < ell; i = i + 1 {
    if common < 0 && t1[i] == 0 && t2[i] == 0 {
      common = i
    }
  } where {
    proof_invariant: 0 <= i && i <= ell,
    proof_invariant: if common >= 0 {
      common < i &&
      t1[common] == 0 &&
      t2[common] == 0 &&
      (∀ j : Int, (0 <= j && j < common) → !(t1[j] == 0 && t2[j] == 0))
    } else {
      common == -1 &&
      (∀ j : Int, (0 <= j && j < i) → !(t1[j] == 0 && t2[j] == 0))
    },
    proof_reasoning: "Linear scan finds either the least common surviving slot in [0..ell) or proves disjointness of surviving slot sets.",
  }
  common
}

///|
/// Disjoint surviving-slot sets unconditionally block common-index agreement (`A03-F01`).
pub fn pixelpp_disjoint_surviving_implies_sync_failure(
  t1 : FixedArray[Int],
  t2 : FixedArray[Int],
  ell : Int,
) -> Bool where {
  proof_require: 1 <= ell &&
    ell <= 200000 &&
    t1.length() == ell &&
    t2.length() == ell &&
    (∀ j : Int, (0 <= j && j < ell) → !(t1[j] == 0 && t2[j] == 0)),
  proof_ensure: res => res,
} {
  pixelpp_find_common_surviving_slot(t1, t2, ell) == -1
}

///|
/// Repaired Pixel++ synchronized signing selection (`A04-F04`, `A04-F09`):
/// Two signers sharing identical bit-array `t1 == t2` and identical Bloom-filter hash outputs
/// `hits[0..k)` for message `m` deterministically select the exact same `(omega, l_prime)`
/// (smallest `w in [0, k)` with `T[hits[w]] == 0`), or both return `(-1, -1)` (`⊥`).
pub fn repaired_select_omega_index(
  t : FixedArray[Int],
  ell : Int,
  hits : FixedArray[Int],
) -> (Int, Int) where {
  proof_require: 1 <= ell &&
    ell <= 200000 &&
    t.length() == ell &&
    1 <= hits.length() &&
    hits.length() <= 64 &&
    (∀ j : Int, (0 <= j && j < hits.length()) →
      (0 <= hits[j] && hits[j] < ell)),
  proof_ensure: res => match res {
    (omega, l_prime) =>
      if omega >= 0 {
        omega < hits.length() &&
        l_prime == hits[omega] &&
        0 <= l_prime &&
        l_prime < ell &&
        t[l_prime] == 0 &&
        (∀ w : Int, (0 <= w && w < omega) → t[hits[w]] != 0)
      } else {
        omega == -1 &&
        l_prime == -1 &&
        (∀ w : Int, (0 <= w && w < hits.length()) → t[hits[w]] != 0)
      }
  },
} {
  let k = hits.length()
  let mut best_w = -1
  let mut best_l = -1
  for w = 0; w < k; w = w + 1 {
    let pos = hits[w]
    if best_w < 0 && t[pos] == 0 {
      best_w = w
      best_l = pos
    }
  } where {
    proof_invariant: 0 <= w && w <= k,
    proof_invariant: if best_w >= 0 {
      best_w < w &&
      best_l == hits[best_w] &&
      0 <= best_l &&
      best_l < ell &&
      t[best_l] == 0 &&
      (∀ u : Int, (0 <= u && u < best_w) → t[hits[u]] != 0)
    } else {
      best_w == -1 &&
      best_l == -1 &&
      (∀ u : Int, (0 <= u && u < w) → t[hits[u]] != 0)
    },
    proof_reasoning: "Single-pass scan over hits[0..k) selects the least unpunctured hash selector omega or detects a full Bloom-filter false positive / puncture.",
  }
  (best_w, best_l)
}

///|
/// Synchronized signers with identical Bloom-filter state produce identical `(omega, l_prime)`.
pub fn repaired_synced_signers_agree(
  t1 : FixedArray[Int],
  t2 : FixedArray[Int],
  ell : Int,
  hits : FixedArray[Int],
) -> Bool where {
  proof_require: 1 <= ell &&
    ell <= 200000 &&
    t1.length() == ell &&
    t2.length() == ell &&
    1 <= hits.length() &&
    hits.length() <= 64 &&
    (∀ i : Int, (0 <= i && i < ell) → t1[i] == t2[i]) &&
    (∀ j : Int, (0 <= j && j < hits.length()) →
      (0 <= hits[j] && hits[j] < ell)),
  proof_ensure: res => res,
} {
  let (w1, l1) = repaired_select_omega_index(t1, ell, hits)
  let (w2, l2) = repaired_select_omega_index(t2, ell, hits)
  w1 == w2 && l1 == l2
}

// ============================================================================
// Section 2: Duplicate-Key KeyAgg Uniqueness, Appendix A Extraction, & RSA Guard
// ============================================================================

///|
/// Hardened `KeyAgg` input validation guard (`A01-F01`, `A04-F01`, `A05-F01`):
/// Returns `true` iff `pks` is non-empty (`n >= 1`), contains no identity group element
/// (`pk != id_elem`), and has pairwise distinct public keys (`i < j => pks[i] != pks[j]`).
pub fn keyagg_validate_distinct_nonempty(
  pks : FixedArray[Int64],
  id_elem : Int64,
) -> Bool where {
  proof_require: 0 <= pks.length() && pks.length() <= 4096,
  proof_ensure: res =>
    res ==
    (
      pks.length() >= 1 &&
      (∀ i : Int, (0 <= i && i < pks.length()) → pks[i] != id_elem) &&
      (∀ i : Int, ∀ j : Int,
        (0 <= i && i < j && j < pks.length()) → pks[i] != pks[j])
    ),
} {
  let n = pks.length()
  if n < 1 {
    false
  } else {
    let mut ok = true
    for i = 0; i < n; i = i + 1 {
      if pks[i] == id_elem {
        ok = false
      }
      for j = i + 1; j < n; j = j + 1 {
        if pks[i] == pks[j] {
          ok = false
        }
      } where {
        proof_invariant: i + 1 <= j && j <= n,
        proof_invariant: if ok {
          (∀ a : Int, (0 <= a && a <= i) → pks[a] != id_elem) &&
          (∀ a : Int, ∀ b : Int,
            (0 <= a && a < i && a < b && b < n) → pks[a] != pks[b]) &&
          (∀ b : Int, (i < b && b < j) → pks[i] != pks[b])
        } else {
          (∃ a : Int, 0 <= a && a < n && pks[a] == id_elem) ||
          (∃ a : Int, ∃ b : Int,
            0 <= a && a < b && b < n && pks[a] == pks[b])
        },
        proof_reasoning: "Inner loop verifies pks[i] != pks[b] for all b in (i, j) while preserving prior outer-loop checks or witness existence.",
      }
    } where {
      proof_invariant: 0 <= i && i <= n,
      proof_invariant: if ok {
        (∀ a : Int, (0 <= a && a < i) → pks[a] != id_elem) &&
        (∀ a : Int, ∀ b : Int,
          (0 <= a && a < i && a < b && b < n) → pks[a] != pks[b])
      } else {
        (∃ a : Int, 0 <= a && a < n && pks[a] == id_elem) ||
        (∃ a : Int, ∃ b : Int,
          0 <= a && a < b && b < n && pks[a] == pks[b])
      },
      proof_reasoning: "Outer loop checks non-identity and pairwise distinctness across all pairs (a, b) with 0 <= a < b < n.",
    }
    ok
  }
}

///|
/// Exact multiplicity counter `count_pk_star(pks, pk_star)` in a key list.
/// Proves exact bounds `0 <= count <= n` and:
///   - if `pks` has pairwise distinct keys and `pks[target_idx] == pk_star`, then `count == 1`;
///   - if `pks` has two distinct indices `i1 < i2` equal to `pk_star`, then `count >= 2`.
pub fn count_pk_star_distinct_equals_one(
  pks : FixedArray[Int64],
  pk_star : Int64,
  target_idx : Int,
) -> Int where {
  proof_require: 1 <= pks.length() &&
    pks.length() <= 4096 &&
    0 <= target_idx &&
    target_idx < pks.length() &&
    pks[target_idx] == pk_star &&
    (∀ i : Int, ∀ j : Int,
      (0 <= i && i < j && j < pks.length()) → pks[i] != pks[j]),
  proof_ensure: res => res == 1,
} {
  let n = pks.length()
  let mut cnt = 0
  for i = 0; i < n; i = i + 1 {
    if pks[i] == pk_star {
      cnt = cnt + 1
    }
  } where {
    proof_invariant: 0 <= i && i <= n,
    proof_invariant: if i <= target_idx { cnt == 0 } else { cnt == 1 },
    proof_reasoning: "Because pks is pairwise distinct and pks[target_idx] == pk_star, no index i != target_idx equals pk_star, so cnt jumps from 0 to 1 exclusively at target_idx.",
  }
  cnt
}

///|
/// Duplicate-key multiplicity witness: if `pk_star` appears at two distinct positions `i1 < i2`,
/// then `count_pk_star(pks, pk_star) >= 2`.
pub fn count_pk_star_duplicate_ge_two(
  pks : FixedArray[Int64],
  pk_star : Int64,
  i1 : Int,
  i2 : Int,
) -> Int where {
  proof_require: 2 <= pks.length() &&
    pks.length() <= 4096 &&
    0 <= i1 &&
    i1 < i2 &&
    i2 < pks.length() &&
    pks[i1] == pk_star &&
    pks[i2] == pk_star,
  proof_ensure: res => res >= 2 && res <= pks.length(),
} {
  let n = pks.length()
  let mut cnt = 0
  for i = 0; i < n; i = i + 1 {
    if pks[i] == pk_star {
      cnt = cnt + 1
    }
  } where {
    proof_invariant: 0 <= i && i <= n,
    proof_invariant: 0 <= cnt && cnt <= i,
    proof_invariant: if i > i2 {
      cnt >= 2
    } else if i > i1 {
      cnt >= 1
    } else {
      cnt >= 0
    },
    proof_reasoning: "Each occurrence at i1 and i2 increments cnt by 1, establishing cnt >= 2 upon loop termination.",
  }
  cnt
}

///|
/// Modular unit-product non-zero lemma (prime-field cancellation via modular inverse):
/// For modulus `2 <= p <= 1000000`, if `a` is invertible mod `p` (`(a * a_inv) % p == 1`)
/// and `1 <= b < p`, then `(a * b) % p` is strictly non-zero in `[1, p - 1]`.
pub fn mod_mul_unit_nonzero(
  p : Int64,
  a : Int64,
  a_inv : Int64,
  b : Int64,
) -> Int64 where {
  proof_require: 2L <= p &&
    p <= 1000000L &&
    1L <= a &&
    a < p &&
    1L <= a_inv &&
    a_inv < p &&
    (a * a_inv) % p == 1L &&
    1L <= b &&
    b < p,
  proof_ensure: res => res == (a * b) % p && 1L <= res && res < p,
} {
  let prod = a * b
  let r = prod % p
  let q_ab = prod / p
  let q_ai = (a * a_inv) / p
  proof_assert prod == q_ab * p + r
  proof_assert a * a_inv == q_ai * p + 1L
  proof_assert 0L <= q_ab && q_ab < p
  proof_assert 0L <= q_ai && q_ai < p
  let k = a_inv * q_ab - q_ai * b
  proof_assert a_inv * prod == (a * a_inv) * b
  proof_assert b == k * p + a_inv * r
  if r == 0L {
    proof_assert b == k * p
    proof_assert k <= 0L || k >= 1L
    proof_assert false
  }
  r
}

///|
/// Appendix A exact algebraic extraction identity for arbitrary multiplicity `c >= 1`
/// (`A01-F01`, `A04-F01`, `A05-F01`):
///
/// With `h = g_1^{alpha^2 + nu}`, `apk = g_2^{c * alpha + sum_other_x}`, and
/// `sigma_1 = h^{c * alpha + sum_other_x} * g_1^{kappa_star * r_sig}`,
/// `e(sigma_1, g_2^gamma)` has base-`e(g_1, g_2)` exponent:
///   `exp_sig1 = ((c * alpha + sum_other_x) * (alpha^2 + nu) + kappa_star * r_sig) * gamma`.
///
/// Computes BOTH:
///   1. `extracted_unpatched`: Appendix A L1033-1034 subtracting `1 * nu * gamma * alpha`,
///      `sum_other_x * (alpha^2 + nu) * gamma`, and `kappa_star * r_sig * gamma`.
///      Proved equal to `gamma * alpha^3 + (c - 1) * gamma * alpha * (alpha^2 + nu)`.
///   2. `extracted_c_nu_sub`: subtracting `c * nu * gamma * alpha` (before raising to `c^{-1}`).
///      Proved equal to `c * gamma * alpha^3 == gamma * alpha^3 + (c - 1) * gamma * alpha^3`.
///
/// When `c == 1` (enforced by distinct-key `KeyAgg`), BOTH recover exact target `1 * gamma * alpha^3`!
pub fn appendix_a_extraction_exact_algebra(
  alpha : Int64,
  gamma : Int64,
  nu : Int64,
  kappa_star : Int64,
  r_sig : Int64,
  sum_other_x : Int64,
  c : Int64,
) -> (Int64, Int64, Int64) where {
  proof_require: 1L <= c &&
    c <= 100L &&
    0L <= alpha &&
    alpha <= 500L &&
    0L <= gamma &&
    gamma <= 500L &&
    0L <= nu &&
    nu <= 500L &&
    0L <= kappa_star &&
    kappa_star <= 500L &&
    0L <= r_sig &&
    r_sig <= 500L &&
    0L <= sum_other_x &&
    sum_other_x <= 500L,
  proof_ensure: res => match res {
    (target, extracted_unpatched, extracted_c_nu_sub) =>
      target == gamma * alpha * alpha * alpha &&
      extracted_unpatched ==
      target + (c - 1L) * gamma * alpha * (alpha * alpha + nu) &&
      extracted_c_nu_sub == c * target &&
      extracted_c_nu_sub == target + (c - 1L) * target &&
      (if c == 1L {
        extracted_unpatched == target && extracted_c_nu_sub == target
      } else {
        true
      })
  },
} {
  let h_exp = alpha * alpha + nu
  let x_total = c * alpha + sum_other_x
  let exp_sig1 = (x_total * h_exp + kappa_star * r_sig) * gamma
  let sub_other = sum_other_x * h_exp * gamma
  let sub_kappa = kappa_star * r_sig * gamma
  let target = gamma * alpha * alpha * alpha
  let extracted_unpatched = exp_sig1 - nu * gamma * alpha - sub_other - sub_kappa
  let extracted_c_nu_sub = exp_sig1 - c * nu * gamma * alpha - sub_other - sub_kappa
  (target, extracted_unpatched, extracted_c_nu_sub)
}

///|
/// Duplicate-key extraction failure theorem mod prime `p > c >= 2` (`A01-F01`, `A04-F01`, `A05-F01`):
/// Whenever target key `pk*` has multiplicity `2 <= c < p` and `alpha, gamma in Z_p^*`
/// (witnessed by their mod-`p` inverses in `Z_p^*`), the residual error exponent
/// `(c - 1) * gamma * alpha^3 mod p` is strictly non-zero in `[1, p - 1]`.
/// Thus `c * gamma * alpha^3 != gamma * alpha^3 (mod p)` unconditionally!
pub fn appendix_a_duplicate_residual_nonzero_mod_p(
  p : Int64,
  c : Int64,
  cm1_inv : Int64,
  alpha : Int64,
  alpha_inv : Int64,
  gamma : Int64,
  gamma_inv : Int64,
) -> Int64 where {
  proof_require: 3L <= p &&
    p <= 1000000L &&
    2L <= c &&
    c < p &&
    1L <= cm1_inv &&
    cm1_inv < p &&
    ((c - 1L) * cm1_inv) % p == 1L &&
    1L <= alpha &&
    alpha < p &&
    1L <= alpha_inv &&
    alpha_inv < p &&
    (alpha * alpha_inv) % p == 1L &&
    1L <= gamma &&
    gamma < p &&
    1L <= gamma_inv &&
    gamma_inv < p &&
    (gamma * gamma_inv) % p == 1L,
  proof_ensure: residual =>
    1L <= residual &&
    residual < p &&
    residual == ((((((c - 1L) * gamma) % p) * alpha) % p * alpha) % p * alpha) % p,
} {
  let cm1 = c - 1L
  let t1 = mod_mul_unit_nonzero(p, cm1, cm1_inv, gamma)
  let t2 = mod_mul_unit_nonzero(p, alpha, alpha_inv, t1)
  proof_assert t2 == (t1 * alpha) % p
  let t3 = mod_mul_unit_nonzero(p, alpha, alpha_inv, t2)
  proof_assert t3 == (t2 * alpha) % p
  let t4 = mod_mul_unit_nonzero(p, alpha, alpha_inv, t3)
  proof_assert t4 == (t3 * alpha) % p
  t4
}

///|
/// Option B multiplicity-`c` patched extraction recovery (`A01-F01`, `A05-F01`):
/// Raising `e(g_1, g_2)^{c * target}` to `c_inv` where `(c * c_inv) % p == 1`
/// recovers exact `target % p` for any `1 <= c < p`.
pub fn appendix_a_multiset_c_inv_recovery(
  p : Int64,
  c : Int64,
  c_inv : Int64,
  target_mod_p : Int64,
) -> Int64 where {
  proof_require: 2L <= p &&
    p <= 1000000L &&
    1L <= c &&
    c < p &&
    1L <= c_inv &&
    c_inv < p &&
    (c * c_inv) % p == 1L &&
    0L <= target_mod_p &&
    target_mod_p < p,
  proof_ensure: res => res == target_mod_p,
} {
  let scaled = (c * target_mod_p) % p
  let q_sc = (c * target_mod_p) / p
  let q_ci = (c * c_inv) / p
  proof_assert c * target_mod_p == q_sc * p + scaled
  proof_assert c * c_inv == q_ci * p + 1L
  proof_assert 0L <= q_sc && q_sc < p
  proof_assert 0L <= q_ci && q_ci < p
  let prod = scaled * c_inv
  let k = q_ci * target_mod_p - q_sc * c_inv
  proof_assert prod == target_mod_p + k * p
  let recovered = prod % p
  let q_rec = prod / p
  proof_assert prod == q_rec * p + recovered
  let diff_q = q_rec - k
  proof_assert target_mod_p - recovered == diff_q * p
  if diff_q != 0L {
    proof_assert diff_q <= -1L || diff_q >= 1L
    proof_assert false
  }
  recovered
}

///|
/// RSA Pixel+ non-invertible `pk_2` mod `N = p * q` Shamir extraction guard (`A02`):
/// If `apk` is divisible by prime factor `p` of `N = p * q` (e.g., `pk_2 = 0` or `pk_2 = p`),
/// then NO integer `inv` satisfies `(apk * inv) % (p * q) == 1`. Thus Shamir's Bezout step
/// `w = sigma_t^gamma * apk^beta mod N` with negative exponent is undefined over `Z_N`.
pub fn rsa_noninvertible_apk_blocks_shamir(
  p : Int64,
  q : Int64,
  apk_div_p : Int64,
  inv_cand : Int64,
) -> Bool where {
  proof_require: 2L <= p &&
    p <= 30000L &&
    2L <= q &&
    q <= 30000L &&
    0L <= apk_div_p &&
    apk_div_p < q &&
    0L <= inv_cand &&
    inv_cand < p * q,
  proof_ensure: res => res && ((apk_div_p * p) * inv_cand) % (p * q) != 1L,
} {
  let n = p * q
  proof_assert n <= 900000000L
  let apk = apk_div_p * p
  proof_assert 0L <= apk && apk < n
  let prod = apk * inv_cand
  let r = prod % n
  let quot = prod / n
  proof_assert prod == quot * n + r
  proof_assert prod == (apk_div_p * inv_cand) * p
  proof_assert r == (apk_div_p * inv_cand - quot * q) * p
  let m = apk_div_p * inv_cand - quot * q
  if r == 1L {
    proof_assert m * p == 1L
    proof_assert m <= 0L || m >= 1L
    proof_assert false
  }
  r != 1L
}

///|
/// Unpatched Appendix A L1033-1034 residual error non-zero theorem (`A01-F01`, `A04-F01`, `A05-F01`):
/// When `pk*` has multiplicity `2 <= c < p` and `h != 1_{G_1}` (`h_exp = (alpha^2 + nu) % p in Z_p^*`),
/// the exact unpatched Appendix A residual error `(c - 1) * gamma * alpha * (alpha^2 + nu) mod p`
/// is strictly non-zero in `[1, p - 1]`, proving unpatched extraction fails whenever `h != 1_{G_1}`!
pub fn appendix_a_unpatched_residual_nonzero_mod_p(
  p : Int64,
  c : Int64,
  cm1_inv : Int64,
  alpha : Int64,
  alpha_inv : Int64,
  gamma : Int64,
  gamma_inv : Int64,
  h_exp_mod_p : Int64,
  h_exp_inv : Int64,
) -> Int64 where {
  proof_require: 3L <= p &&
    p <= 1000000L &&
    2L <= c &&
    c < p &&
    1L <= cm1_inv &&
    cm1_inv < p &&
    ((c - 1L) * cm1_inv) % p == 1L &&
    1L <= alpha &&
    alpha < p &&
    1L <= alpha_inv &&
    alpha_inv < p &&
    (alpha * alpha_inv) % p == 1L &&
    1L <= gamma &&
    gamma < p &&
    1L <= gamma_inv &&
    gamma_inv < p &&
    (gamma * gamma_inv) % p == 1L &&
    1L <= h_exp_mod_p &&
    h_exp_mod_p < p &&
    1L <= h_exp_inv &&
    h_exp_inv < p &&
    (h_exp_mod_p * h_exp_inv) % p == 1L,
  proof_ensure: residual =>
    1L <= residual &&
    residual < p &&
    residual == ((((((c - 1L) * gamma) % p) * alpha) % p) * h_exp_mod_p) % p,
} {
  let cm1 = c - 1L
  let t1 = mod_mul_unit_nonzero(p, cm1, cm1_inv, gamma)
  let t2 = mod_mul_unit_nonzero(p, alpha, alpha_inv, t1)
  proof_assert t2 == (t1 * alpha) % p
  let t3 = mod_mul_unit_nonzero(p, h_exp_mod_p, h_exp_inv, t2)
  proof_assert t3 == (t2 * h_exp_mod_p) % p
  t3
}

///|
/// RSA Sequencer `T = 1` state-size bound counterexample (`A01-F05`):
/// At `T = 1`, `2 * ceil(log_2(1)) == 0`, leaving capacity for at most `1` distinct state
/// value, whereas `Current(state_1) = v` for all `v in Z_N^*` (`N >= 3 => |Z_N^*| >= 2`,
/// witnessed by `1` and `N - 1` with `1 != N - 1`) requires at least 1 group element.
pub fn rsaseq_t1_zero_bound_contradiction(n : Int64) -> (Int, Int64, Int64) where {
  proof_require: 3L <= n && n <= 1000000000L,
  proof_ensure: res => match res {
    (claimed_bound, u1, u2) =>
      claimed_bound == 0 &&
      1L <= u1 &&
      u1 < n &&
      1L <= u2 &&
      u2 < n &&
      u1 != u2 &&
      (u1 * u1) % n == 1L &&
      (u2 * u2) % n == 1L
  },
} {
  let (log2_t1, p_hi) = ceil_log2_exact(1)
  proof_assert log2_t1 == 0 && p_hi == 1
  let claimed_bound = 2 * log2_t1
  let u1 = 1L
  let u2 = n - 1L
  proof_assert u2 * u2 == (n - 2L) * n + 1L
  proof_assert (u2 * u2) % n == 1L
  (claimed_bound, u1, u2)
}

// ============================================================================
// Section 3: Wei et al. Table 3 Signature Bit-Length Savings (A04-F08)
// ============================================================================

///|
/// Exact 0-based bit width `ceil(log_2(n))` for `1 <= n <= 1000000`.
/// Returns `(bits, pow2_bits)` satisfying:
///   - exact power-of-two bijection `pow2_bits == 2^bits` for all `0 <= bits <= 20`;
///   - if `n == 1`: `bits == 0 && pow2_bits == 1`;
///   - if `n >= 2`: `pow2_bits / 2 < n <= pow2_bits`.
pub fn ceil_log2_exact(n : Int) -> (Int, Int) where {
  proof_require: 1 <= n && n <= 1000000,
  proof_ensure: res => match res {
    (bits, p_hi) =>
      0 <= bits &&
      bits <= 20 &&
      1 <= p_hi &&
      p_hi <= 1048576 &&
      n <= p_hi &&
      (if n == 1 {
        bits == 0 && p_hi == 1
      } else {
        bits >= 1 && p_hi / 2 < n && (p_hi / 2) * 2 == p_hi
      }) &&
      (if bits == 0 {
        p_hi == 1
      } else if bits == 1 {
        p_hi == 2
      } else if bits == 2 {
        p_hi == 4
      } else if bits == 3 {
        p_hi == 8
      } else if bits == 4 {
        p_hi == 16
      } else if bits == 5 {
        p_hi == 32
      } else if bits == 6 {
        p_hi == 64
      } else if bits == 7 {
        p_hi == 128
      } else if bits == 8 {
        p_hi == 256
      } else if bits == 9 {
        p_hi == 512
      } else if bits == 10 {
        p_hi == 1024
      } else if bits == 11 {
        p_hi == 2048
      } else if bits == 12 {
        p_hi == 4096
      } else if bits == 13 {
        p_hi == 8192
      } else if bits == 14 {
        p_hi == 16384
      } else if bits == 15 {
        p_hi == 32768
      } else if bits == 16 {
        p_hi == 65536
      } else if bits == 17 {
        p_hi == 131072
      } else if bits == 18 {
        p_hi == 262144
      } else if bits == 19 {
        p_hi == 524288
      } else {
        p_hi == 1048576
      })
  },
} {
  let mut bits = 0
  let mut p_hi = 1
  for step = 0; step < 20; step = step + 1 {
    if p_hi < n {
      p_hi = p_hi * 2
      bits = bits + 1
    }
  } where {
    proof_invariant: 0 <= step && step <= 20,
    proof_invariant: 0 <= bits && bits <= step,
    proof_invariant: 1 <= p_hi && p_hi <= 1048576,
    proof_invariant: if bits == 0 {
      p_hi == 1
    } else {
      (p_hi / 2) * 2 == p_hi && p_hi / 2 < n
    },
    proof_invariant: if bits == 0 {
      p_hi == 1
    } else if bits == 1 {
      p_hi == 2
    } else if bits == 2 {
      p_hi == 4
    } else if bits == 3 {
      p_hi == 8
    } else if bits == 4 {
      p_hi == 16
    } else if bits == 5 {
      p_hi == 32
    } else if bits == 6 {
      p_hi == 64
    } else if bits == 7 {
      p_hi == 128
    } else if bits == 8 {
      p_hi == 256
    } else if bits == 9 {
      p_hi == 512
    } else if bits == 10 {
      p_hi == 1024
    } else if bits == 11 {
      p_hi == 2048
    } else if bits == 12 {
      p_hi == 4096
    } else if bits == 13 {
      p_hi == 8192
    } else if bits == 14 {
      p_hi == 16384
    } else if bits == 15 {
      p_hi == 32768
    } else if bits == 16 {
      p_hi == 65536
    } else if bits == 17 {
      p_hi == 131072
    } else if bits == 18 {
      p_hi == 262144
    } else if bits == 19 {
      p_hi == 524288
    } else {
      p_hi == 1048576
    },
    proof_invariant: p_hi >= n || bits == step,
    proof_reasoning: "Doubles p_hi from 1 while p_hi < n <= 1000000 < 2^20, maintaining p_hi == 2^bits and 2^(bits - 1) < n <= 2^bits at loop exit.",
  }
  (bits, p_hi)
}

///|
/// Exact 1-based unsigned bit width `floor(log_2(n)) + 1` for representing `[n] = {1, ..., n}`
/// (`1 <= n <= 1000000`). Returns `(bits, pow2_bits)` with exact `pow2_bits == 2^bits` and
/// `pow2_bits / 2 <= n < pow2_bits`.
pub fn bit_length_1based_exact(n : Int) -> (Int, Int) where {
  proof_require: 1 <= n && n <= 1000000,
  proof_ensure: res => match res {
    (bits, p_hi) =>
      1 <= bits &&
      bits <= 20 &&
      2 <= p_hi &&
      p_hi <= 1048576 &&
      (p_hi / 2) * 2 == p_hi &&
      p_hi / 2 <= n &&
      n < p_hi &&
      (if bits == 1 {
        p_hi == 2
      } else if bits == 2 {
        p_hi == 4
      } else if bits == 3 {
        p_hi == 8
      } else if bits == 4 {
        p_hi == 16
      } else if bits == 5 {
        p_hi == 32
      } else if bits == 6 {
        p_hi == 64
      } else if bits == 7 {
        p_hi == 128
      } else if bits == 8 {
        p_hi == 256
      } else if bits == 9 {
        p_hi == 512
      } else if bits == 10 {
        p_hi == 1024
      } else if bits == 11 {
        p_hi == 2048
      } else if bits == 12 {
        p_hi == 4096
      } else if bits == 13 {
        p_hi == 8192
      } else if bits == 14 {
        p_hi == 16384
      } else if bits == 15 {
        p_hi == 32768
      } else if bits == 16 {
        p_hi == 65536
      } else if bits == 17 {
        p_hi == 131072
      } else if bits == 18 {
        p_hi == 262144
      } else if bits == 19 {
        p_hi == 524288
      } else {
        p_hi == 1048576
      })
  },
} {
  let mut bits = 1
  let mut p_hi = 2
  for step = 1; step < 20; step = step + 1 {
    if p_hi <= n {
      p_hi = p_hi * 2
      bits = bits + 1
    }
  } where {
    proof_invariant: 1 <= step && step <= 20,
    proof_invariant: 1 <= bits && bits <= step,
    proof_invariant: 2 <= p_hi && p_hi <= 1048576,
    proof_invariant: (p_hi / 2) * 2 == p_hi && p_hi / 2 <= n,
    proof_invariant: if bits == 1 {
      p_hi == 2
    } else if bits == 2 {
      p_hi == 4
    } else if bits == 3 {
      p_hi == 8
    } else if bits == 4 {
      p_hi == 16
    } else if bits == 5 {
      p_hi == 32
    } else if bits == 6 {
      p_hi == 64
    } else if bits == 7 {
      p_hi == 128
    } else if bits == 8 {
      p_hi == 256
    } else if bits == 9 {
      p_hi == 512
    } else if bits == 10 {
      p_hi == 1024
    } else if bits == 11 {
      p_hi == 2048
    } else if bits == 12 {
      p_hi == 4096
    } else if bits == 13 {
      p_hi == 8192
    } else if bits == 14 {
      p_hi == 16384
    } else if bits == 15 {
      p_hi == 32768
    } else if bits == 16 {
      p_hi == 65536
    } else if bits == 17 {
      p_hi == 131072
    } else if bits == 18 {
      p_hi == 262144
    } else if bits == 19 {
      p_hi == 524288
    } else {
      p_hi == 1048576
    },
    proof_invariant: n < p_hi || bits == step,
    proof_reasoning: "Doubles p_hi from 2 while p_hi <= n <= 1000000 < 2^20, maintaining p_hi == 2^bits and 2^(bits - 1) <= n < 2^bits at loop exit.",
  }
  (bits, p_hi)
}

///|
/// Exact signature bit-length savings across ALL 9 rows of Wei et al. (USENIX 2024) Table 3
/// (`A04-F08`, `Cryptanalysis-of-Pixel+.tex:185,735`):
///   Row 0: (f=0.1,   c=100,   ell=480,    k=4)  -> 0-based: 9-2=7,   1-based: 9-3=6
///   Row 1: (f=0.1,   c=1000,  ell=4796,   k=4)  -> 0-based: 13-2=11, 1-based: 13-3=10
///   Row 2: (f=0.1,   c=10000, ell=47928,  k=4)  -> 0-based: 16-2=14, 1-based: 16-3=13
///   Row 3: (f=0.01,  c=100,   ell=959,    k=7)  -> 0-based: 10-3=7,  1-based: 10-3=7
///   Row 4: (f=0.01,  c=1000,  ell=9590,   k=7)  -> 0-based: 14-3=11, 1-based: 14-3=11
///   Row 5: (f=0.01,  c=10000, ell=95851,  k=7)  -> 0-based: 17-3=14, 1-based: 17-3=14
///   Row 6: (f=0.001, c=100,   ell=1440,   k=10) -> 0-based: 11-4=7,  1-based: 11-4=7
///   Row 7: (f=0.001, c=1000,  ell=14380,  k=10) -> 0-based: 14-4=10, 1-based: 14-4=10
///   Row 8: (f=0.001, c=10000, ell=143780, k=10) -> 0-based: 18-4=14, 1-based: 18-4=14
///
/// Proves exact per-row `(b_l0, b_k0, save0, save1)` and global range `[7, 14]` (0-based)
/// vs `[6, 14]` (1-based off-by-1 at `k = 4`).
pub fn table3_row_bit_savings(row : Int) -> (Int, Int, Int, Int) where {
  proof_require: 0 <= row && row <= 8,
  proof_ensure: res => match res {
    (b_l0, b_k0, save0, save1) =>
      save0 == b_l0 - b_k0 &&
      7 <= save0 &&
      save0 <= 14 &&
      6 <= save1 &&
      save1 <= 14 &&
      (if row == 0 {
        b_l0 == 9 && b_k0 == 2 && save0 == 7 && save1 == 6
      } else if row == 1 {
        b_l0 == 13 && b_k0 == 2 && save0 == 11 && save1 == 10
      } else if row == 2 {
        b_l0 == 16 && b_k0 == 2 && save0 == 14 && save1 == 13
      } else if row == 3 {
        b_l0 == 10 && b_k0 == 3 && save0 == 7 && save1 == 7
      } else if row == 4 {
        b_l0 == 14 && b_k0 == 3 && save0 == 11 && save1 == 11
      } else if row == 5 {
        b_l0 == 17 && b_k0 == 3 && save0 == 14 && save1 == 14
      } else if row == 6 {
        b_l0 == 11 && b_k0 == 4 && save0 == 7 && save1 == 7
      } else if row == 7 {
        b_l0 == 14 && b_k0 == 4 && save0 == 10 && save1 == 10
      } else {
        b_l0 == 18 && b_k0 == 4 && save0 == 14 && save1 == 14
      })
  },
} {
  let ell = if row == 0 {
    480
  } else if row == 1 {
    4796
  } else if row == 2 {
    47928
  } else if row == 3 {
    959
  } else if row == 4 {
    9590
  } else if row == 5 {
    95851
  } else if row == 6 {
    1440
  } else if row == 7 {
    14380
  } else {
    143780
  }
  let k = if row <= 2 { 4 } else if row <= 5 { 7 } else { 10 }
  let (b_l0, p_l0) = ceil_log2_exact(ell)
  let (b_k0, p_k0) = ceil_log2_exact(k)
  let (b_l1, p_l1) = bit_length_1based_exact(ell)
  let (b_k1, p_k1) = bit_length_1based_exact(k)
  // Bind exact power-of-two brackets for each row's (ell, k) so SMT resolves bits uniquely.
  if row == 0 {
    proof_assert p_l0 == 512 && b_l0 == 9 && p_k0 == 4 && b_k0 == 2
    proof_assert p_l1 == 512 && b_l1 == 9 && p_k1 == 8 && b_k1 == 3
  } else if row == 1 {
    proof_assert p_l0 == 8192 && b_l0 == 13 && p_k0 == 4 && b_k0 == 2
    proof_assert p_l1 == 8192 && b_l1 == 13 && p_k1 == 8 && b_k1 == 3
  } else if row == 2 {
    proof_assert p_l0 == 65536 && b_l0 == 16 && p_k0 == 4 && b_k0 == 2
    proof_assert p_l1 == 65536 && b_l1 == 16 && p_k1 == 8 && b_k1 == 3
  } else if row == 3 {
    proof_assert p_l0 == 1024 && b_l0 == 10 && p_k0 == 8 && b_k0 == 3
    proof_assert p_l1 == 1024 && b_l1 == 10 && p_k1 == 8 && b_k1 == 3
  } else if row == 4 {
    proof_assert p_l0 == 16384 && b_l0 == 14 && p_k0 == 8 && b_k0 == 3
    proof_assert p_l1 == 16384 && b_l1 == 14 && p_k1 == 8 && b_k1 == 3
  } else if row == 5 {
    proof_assert p_l0 == 131072 && b_l0 == 17 && p_k0 == 8 && b_k0 == 3
    proof_assert p_l1 == 131072 && b_l1 == 17 && p_k1 == 8 && b_k1 == 3
  } else if row == 6 {
    proof_assert p_l0 == 2048 && b_l0 == 11 && p_k0 == 16 && b_k0 == 4
    proof_assert p_l1 == 2048 && b_l1 == 11 && p_k1 == 16 && b_k1 == 4
  } else if row == 7 {
    proof_assert p_l0 == 16384 && b_l0 == 14 && p_k0 == 16 && b_k0 == 4
    proof_assert p_l1 == 16384 && b_l1 == 14 && p_k1 == 16 && b_k1 == 4
  } else {
    proof_assert p_l0 == 262144 && b_l0 == 18 && p_k0 == 16 && b_k0 == 4
    proof_assert p_l1 == 262144 && b_l1 == 18 && p_k1 == 16 && b_k1 == 4
  }
  (b_l0, b_k0, b_l0 - b_k0, b_l1 - b_k1)
}

///|
/// General power-of-two encoding off-by-one theorem (`A04-F08`):
/// Whenever `n == 2^m` (here verified for `k = 4`, `k = 2`, `k = 8`, `k = 16`, or any `n` whose
/// 0-based power bracket equals `n`), 1-based bit-length exceeds 0-based `ceil_log2` by exactly 1.
pub fn pow2_one_based_off_by_one(n : Int) -> (Int, Int) where {
  proof_require: n == 2 || n == 4 || n == 8 || n == 16 || n == 32,
  proof_ensure: res => match res {
    (b0, b1) => b1 == b0 + 1
  },
} {
  let (b0, p0) = ceil_log2_exact(n)
  let (b1, p1) = bit_length_1based_exact(n)
  proof_assert p0 == n && p1 == 2 * n
  (b0, b1)
}

// ============================================================================
// Section 4: Game-Hop, `⊥` Signing-Set, Slot-Tag Equivocation, & TV Chain
// ============================================================================

///|
/// Fixed signing-oracle recording rule `S_fixed` (`A01-F03`):
/// Appends `msg` to `S` ONLY when `Sign(sk*, msg) != ⊥` (`!sig_is_bot`).
/// Preserves the winning invariant `m_star ∉ S` across signing queries on `m_star` that
/// return `⊥` (e.g., after `Punc(m_star)` or a Bloom-filter false positive).
pub fn sign_oracle_record_fixed(
  s_set : FixedArray[Int64],
  msg : Int64,
  sig_is_bot : Bool,
  m_star : Int64,
) -> FixedArray[Int64] where {
  proof_require: 0 <= s_set.length() &&
    s_set.length() <= 100000 &&
    (∀ i : Int, (0 <= i && i < s_set.length()) → s_set[i] != m_star) &&
    (if sig_is_bot { true } else { msg != m_star }),
  proof_ensure: s_next =>
    (∀ i : Int, (0 <= i && i < s_next.length()) → s_next[i] != m_star) &&
    (if sig_is_bot {
      s_next.length() == s_set.length() &&
      (∀ i : Int, (0 <= i && i < s_set.length()) → s_next[i] == s_set[i])
    } else {
      s_next.length() == s_set.length() + 1 &&
      s_next[s_set.length()] == msg &&
      (∀ i : Int, (0 <= i && i < s_set.length()) → s_next[i] == s_set[i])
    }),
} {
  let n = s_set.length()
  if sig_is_bot {
    let out : FixedArray[Int64] = FixedArray::make(n, 0L)
    for i = 0; i < n; i = i + 1 {
      out[i] = s_set[i]
    } where {
      proof_invariant: 0 <= i && i <= n,
      proof_invariant: out.length() == n,
      proof_invariant: ∀ j : Int, (0 <= j && j < i) → out[j] == s_set[j],
      proof_reasoning: "Returns an unmodified copy of S when Sign outputs bot.",
    }
    out
  } else {
    let out : FixedArray[Int64] = FixedArray::make(n + 1, msg)
    for i = 0; i < n; i = i + 1 {
      out[i] = s_set[i]
    } where {
      proof_invariant: 0 <= i && i <= n,
      proof_invariant: out.length() == n + 1,
      proof_invariant: out[n] == msg,
      proof_invariant: ∀ j : Int, (0 <= j && j < i) → out[j] == s_set[j],
      proof_reasoning: "Appends non-bot signed message msg (!= m_star) while preserving all previous entries of S.",
    }
    out
  }
}

///|
/// Unconditional signing-set bug witness (`A01-F03`):
/// Recording `msg` unconditionally even when `sig_is_bot == true` injects `m_star` into `S`,
/// breaking the `m_star ∉ S` invariant on a punctured/failed signing query.
pub fn sign_oracle_unconditional_violates_invariant(
  s_set : FixedArray[Int64],
  m_star : Int64,
) -> FixedArray[Int64] where {
  proof_require: 0 <= s_set.length() &&
    s_set.length() <= 100000 &&
    (∀ i : Int, (0 <= i && i < s_set.length()) → s_set[i] != m_star),
  proof_ensure: s_next =>
    s_next.length() == s_set.length() + 1 &&
    (∃ i : Int, 0 <= i && i < s_next.length() && s_next[i] == m_star),
} {
  let n = s_set.length()
  let out : FixedArray[Int64] = FixedArray::make(n + 1, m_star)
  for i = 0; i < n; i = i + 1 {
    out[i] = s_set[i]
  } where {
    proof_invariant: 0 <= i && i <= n,
    proof_invariant: out.length() == n + 1,
    proof_invariant: out[n] == m_star,
    proof_invariant: ∀ j : Int, (0 <= j && j < i) → out[j] == s_set[j],
    proof_reasoning: "Unconditional append records m_star at index n even though Sign returned bot.",
  }
  out
}

///|
/// Slot-tag puncturing forbids same-slot equivocation (`A04-F03`):
/// Under the proof-preserving slot-tag extension `l' = H_omega(slot_tag)`, puncturing `slot_tag`
/// sets `T[slot_hits[j]] = 1` for all `j in [0, k)`. Thereafter, for ANY conflicting block
/// payload `(slot_tag, m_conflict)` at the same slot, `repaired_select_omega_index` returns
/// `(-1, -1)` (`⊥`) — no selector `omega in [0, k)` yields an unpunctured slot!
pub fn slot_tag_puncture_forbids_equivocation(
  t_init : FixedArray[Int],
  ell : Int,
  slot_hits : FixedArray[Int],
) -> (FixedArray[Int], Int, Int) where {
  proof_require: 1 <= ell &&
    ell <= 200000 &&
    t_init.length() == ell &&
    1 <= slot_hits.length() &&
    slot_hits.length() <= 64 &&
    (∀ j : Int, (0 <= j && j < slot_hits.length()) →
      (0 <= slot_hits[j] && slot_hits[j] < ell)),
  proof_ensure: res => match res {
    (t_after, omega_conflict, l_conflict) =>
      t_after.length() == ell &&
      (∀ w : Int, (0 <= w && w < slot_hits.length()) →
        t_after[slot_hits[w]] == 1) &&
      omega_conflict == -1 &&
      l_conflict == -1
  },
} {
  let k = slot_hits.length()
  let t : FixedArray[Int] = FixedArray::make(ell, 0)
  for i = 0; i < ell; i = i + 1 {
    t[i] = t_init[i]
  } where {
    proof_invariant: 0 <= i && i <= ell,
    proof_invariant: t.length() == ell,
    proof_invariant: ∀ p : Int, (0 <= p && p < i) → t[p] == t_init[p],
    proof_reasoning: "Copies pre-puncture Bloom-filter bit array.",
  }
  for j = 0; j < k; j = j + 1 {
    t[slot_hits[j]] = 1
  } where {
    proof_invariant: 0 <= j && j <= k,
    proof_invariant: t.length() == ell,
    proof_invariant: ∀ w : Int, (0 <= w && w < j) → t[slot_hits[w]] == 1,
    proof_reasoning: "Sets every Bloom-filter position bound to slot_tag to 1 (erased).",
  }
  let (omega_conflict, l_conflict) = repaired_select_omega_index(t, ell, slot_hits)
  (t, omega_conflict, l_conflict)
}

///|
/// Full-message puncturing equivocation counterexample guard (`A04-F03`):
/// When full-message puncturing erases `hits_m1[0..k)`, any conflicting block `m2 != m1` at the
/// same slot whose hash list `hits_m2` contains at least one index `w_free` outside `hits_m1`
/// finds an unpunctured slot `t[hits_m2[w_free]] == 0`, so `repaired_select_omega_index`
/// succeeds (`omega >= 0`), permitting same-slot equivocation after corruption.
pub fn full_message_punc_allows_conflicting_block(
  ell : Int,
  hits_m1 : FixedArray[Int],
  hits_m2 : FixedArray[Int],
  w_free : Int,
) -> (Int, Int) where {
  proof_require: 2 <= ell &&
    ell <= 200000 &&
    1 <= hits_m1.length() &&
    hits_m1.length() <= 64 &&
    1 <= hits_m2.length() &&
    hits_m2.length() <= 64 &&
    (∀ j : Int, (0 <= j && j < hits_m1.length()) →
      (0 <= hits_m1[j] && hits_m1[j] < ell)) &&
    (∀ j : Int, (0 <= j && j < hits_m2.length()) →
      (0 <= hits_m2[j] && hits_m2[j] < ell)) &&
    0 <= w_free &&
    w_free < hits_m2.length() &&
    (∀ j : Int, (0 <= j && j < hits_m1.length()) →
      hits_m1[j] != hits_m2[w_free]),
  proof_ensure: res => match res {
    (omega, l_prime) =>
      0 <= omega && omega < hits_m2.length() && 0 <= l_prime && l_prime < ell
  },
} {
  let k1 = hits_m1.length()
  let t : FixedArray[Int] = FixedArray::make(ell, 0)
  for j = 0; j < k1; j = j + 1 {
    t[hits_m1[j]] = 1
  } where {
    proof_invariant: 0 <= j && j <= k1,
    proof_invariant: t.length() == ell,
    proof_invariant: t[hits_m2[w_free]] == 0,
    proof_reasoning: "Puncturing m1 only sets indices in hits_m1, leaving hits_m2[w_free] unpunctured (0).",
  }
  repaired_select_omega_index(t, ell, hits_m2)
}

///|
/// Scaled integer game-hop & total-variation triangle-inequality chain (`A05-F02`):
/// All probabilities and TV distances are scaled non-negative integers over a common
/// positive denominator `scale`:
///   - `Game_0 -> Game_1`: `pr_w0 <= (q_msg * k) * pr_w1`
///   - `Game_1 -> Game_{1.5}` (hybrid abort coupling `W => not Abort`): `pr_w15 == pr_w1`
///   - `Game_{1.5} -> Game_2` (5 independent blocks with TV distances `d1..d5 >= 0`,
///     sum `delta = d1 + d2 + d3 + d4 + d5`): `pr_w15 - pr_w2 <= delta` and `pr_w2 - pr_w15 <= delta`
///
/// Proves the exact Theorem 1 advantage inequality:
///   `pr_w0 <= q_msg * k * (pr_w2 + delta)`
/// without floating-point rounding or signed 64-bit overflow!
pub fn game_hop_tv_triangle_chain_scaled(
  q_msg : Int64,
  k : Int64,
  pr_w0 : Int64,
  pr_w1 : Int64,
  pr_w15 : Int64,
  pr_w2 : Int64,
  d1 : Int64,
  d2 : Int64,
  d3 : Int64,
  d4 : Int64,
  d5 : Int64,
) -> Int64 where {
  proof_require: 1L <= q_msg &&
    q_msg <= 1000000L &&
    1L <= k &&
    k <= 1000L &&
    0L <= pr_w0 &&
    pr_w0 <= 1000000000000000L &&
    0L <= pr_w1 &&
    pr_w1 <= 1000000000L &&
    0L <= pr_w15 &&
    pr_w15 <= 1000000000L &&
    0L <= pr_w2 &&
    pr_w2 <= 1000000000L &&
    0L <= d1 &&
    d1 <= 100000000L &&
    0L <= d2 &&
    d2 <= 100000000L &&
    0L <= d3 &&
    d3 <= 100000000L &&
    0L <= d4 &&
    d4 <= 100000000L &&
    0L <= d5 &&
    d5 <= 100000000L &&
    pr_w0 <= q_msg * k * pr_w1 &&
    pr_w15 == pr_w1 &&
    pr_w15 <= pr_w2 + (d1 + d2 + d3 + d4 + d5) &&
    pr_w2 <= pr_w15 + (d1 + d2 + d3 + d4 + d5),
  proof_ensure: rhs =>
    rhs == q_msg * k * (pr_w2 + (d1 + d2 + d3 + d4 + d5)) &&
    pr_w0 <= rhs &&
    rhs >= 0L,
} {
  let delta = d1 + d2 + d3 + d4 + d5
  let loss = q_msg * k
  proof_assert loss >= 1L && loss <= 1000000000L
  proof_assert pr_w1 <= pr_w2 + delta
  let rhs = loss * (pr_w2 + delta)
  proof_assert loss * pr_w1 <= rhs
  rhs
}

///|
/// Exact Appendix A total-variation `delta` numerator bound over common denominator `p * (p - 1)`
/// (`A05-F02`, `A05-F07`):
/// For prime order `p >= 3` (`p <= 1000000`), `ell >= 1`, `q_msg >= 1`, `q_pk >= 1`:
///   - Paper 5-block TV sum (including challenge secret `x*` shift `1/p = (p-1)/(p(p-1))`):
///     `tv_num_paper = (p - 1) + (ell - 1) * p + q_msg * p + (q_pk + 1) * (p - 1)`
///     proves strictly `<= (ell + q_msg + q_pk + 1) * p`, confirming
///     `delta_exact <= (ell + Q_msg + Q_pk + 1) / (p - 1)` with positive slack `(Q_pk + 2)/(p(p-1))`.
///   - Tightened `A05-F07` 5-block TV sum (`x*` shift `1/p`, `q_msg - 1` messages `i != i*`, and `tau* <- Z_p`):
///     `tv_num_tight = (p - 1) + (ell - 1) * p + (q_msg - 1) * p + q_pk * (p - 1)`
///     proves strictly `< tv_num_paper` and `<= (ell + q_msg + q_pk - 1) * p`, confirming
///     `delta_tight <= (ell + Q_msg + Q_pk - 1) / (p - 1)` with positive slack `(Q_pk + 1)/(p(p-1))`.
pub fn appendix_a_delta_bound_scaled(
  p : Int64,
  ell : Int64,
  q_msg : Int64,
  q_pk : Int64,
) -> (Int64, Int64, Int64, Int64) where {
  proof_require: 3L <= p &&
    p <= 1000000L &&
    1L <= ell &&
    ell <= 1000000L &&
    1L <= q_msg &&
    q_msg <= 1000000L &&
    1L <= q_pk &&
    q_pk <= 1000000L,
  proof_ensure: res => match res {
    (tv_paper, bound_paper, tv_tight, bound_tight) =>
      0L <= tv_tight &&
      tv_tight < tv_paper &&
      tv_paper <= bound_paper &&
      tv_tight <= bound_tight &&
      bound_tight < bound_paper
  },
} {
  let tv_paper = (p - 1L) + (ell - 1L) * p + q_msg * p + (q_pk + 1L) * (p - 1L)
  let bound_paper = (ell + q_msg + q_pk + 1L) * p
  let tv_tight = (p - 1L) + (ell - 1L) * p + (q_msg - 1L) * p + q_pk * (p - 1L)
  let bound_tight = (ell + q_msg + q_pk - 1L) * p
  proof_assert tv_paper == (ell + q_msg + q_pk + 1L) * p - (q_pk + 2L)
  proof_assert tv_tight == (ell + q_msg + q_pk - 1L) * p - (q_pk + 1L)
  proof_assert tv_paper - tv_tight == 2L * p - 1L
  (tv_paper, bound_paper, tv_tight, bound_tight)
}
