/-
  PixelPlus.lean
  Machine-checked formalization of Section 2.1–2.2 and Section 3 of
  "Cryptanalysis of Pixel+ and Pixel++" (Cryptanalysis-of-Pixel+.tex):
    - Constructive extended Euclidean algorithm and Bézout's identity
    - Necessity of negative Bézout exponents when r ≥ 2 and e ≥ 2
    - Primality and coprimality bounds (0 < r < 2^λ ≤ e_t, gcd(e_t, φ(N)) = 1)
    - Abstract commutative group + concrete (ℤ/Nℤ)ˣ and QR_N instantiation
    - RSA Sequencer (Def. 2) correctness and canonical model
    - Pixel+ single-signer & multi-signer correctness (Eqs. 1–3, 14–15)
    - Shamir's trick root extraction and Pixel+ forgery validity (Eqs. 4–12, 16–20)
    - Concrete edge-case counterexamples (r = 0, λ = 0, e ≤ r, non-unit in ℤ/Nℤ)
    - Exact finite success probability identity (Eq. 13: 1 - 2^{-λ})
  Standalone Lean 4.36.0 — zero external dependencies, zero sorry, standard axioms only.
-/

namespace PixelPlus

/-! ### 1. Constructive Extended Euclidean Algorithm & Bézout's Identity -/

/-- Extended Euclidean algorithm returning `(g, u, v)` such that `g = gcd(a, b)`
and `u * a + v * b = g`. Models Step 6 of Fig. 1 (`fig:pixelplus-adv`). -/
def extGcd (a b : Nat) : Nat × Int × Int :=
  if h : b = 0 then
    (a, 1, 0)
  else
    have _ : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero h)
    let (g, u, v) := extGcd b (a % b)
    (g, v, u - ((a / b : Nat) : Int) * v)
termination_by b

theorem extGcd_fst (a b : Nat) : (extGcd a b).1 = Nat.gcd a b := by
  unfold extGcd
  split
  · rename_i hb
    subst hb
    simp
  · rename_i hb
    have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    have hih := extGcd_fst b (a % b)
    have hgcd : Nat.gcd b (a % b) = Nat.gcd a b := by
      rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hih.trans hgcd
termination_by b

theorem extGcd_bezout (a b : Nat) :
    (extGcd a b).2.1 * (a : Int) + (extGcd a b).2.2 * (b : Int) = (Nat.gcd a b : Int) := by
  unfold extGcd
  split
  · rename_i hb
    subst hb
    simp
  · rename_i hb
    have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    have hih := extGcd_bezout b (a % b)
    have hdiv : (a : Int) = ((a / b : Nat) : Int) * (b : Int) + ((a % b : Nat) : Int) := by
      have hnat := Nat.div_add_mod a b
      have hint : ((b * (a / b) + a % b : Nat) : Int) = (a : Int) := congrArg Int.ofNat hnat
      grind
    have hgcd : Nat.gcd b (a % b) = Nat.gcd a b := by
      rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    rw [← hgcd, ← hih]
    have hstep :
        (extGcd b (a % b)).2.2 * (a : Int) +
          ((extGcd b (a % b)).2.1 - ((a / b : Nat) : Int) * (extGcd b (a % b)).2.2) * (b : Int) =
        (extGcd b (a % b)).2.1 * (b : Int) +
          (extGcd b (a % b)).2.2 * ((a % b : Nat) : Int) := by
      rw [hdiv]
      grind
    exact hstep
termination_by b

/-- Constructive Bézout's identity for coprime natural numbers (Eqs. `pixelplus-bezout`,
`pixelplus-general-bezout`). -/
theorem bezout_of_coprime {a b : Nat} (h : Nat.gcd a b = 1) :
    ∃ γ β : Int, γ * (a : Int) + β * (b : Int) = 1 := by
  refine ⟨(extGcd a b).2.1, (extGcd a b).2.2, ?_⟩
  have hb := extGcd_bezout a b
  rw [h] at hb
  exact hb

/-- Whenever `r ≥ 2` and `e ≥ 2`, any Bézout pair `(γ, β)` with `γ * r + β * e = 1`
MUST have at least one strictly negative integer. This proves that negative modular
exponentiation (and hence invertibility in `ℤ_N^*`) is algebraically unavoidable in
Shamir's trick for all `r ≥ 2`. -/
theorem bezout_requires_negative_exponent {r e : Nat} (hr : 2 ≤ r) (he : 2 ≤ e)
    {γ β : Int} (h : γ * (r : Int) + β * (e : Int) = 1) :
    γ < 0 ∨ β < 0 := by
  by_cases hγ : γ < 0
  · exact Or.inl hγ
  · by_cases hβ : β < 0
    · exact Or.inr hβ
    · exfalso
      have hγ0 : 0 ≤ γ := by omega
      have hβ0 : 0 ≤ β := by omega
      by_cases hγz : γ = 0
      · subst hγz
        simp only [Int.zero_mul, Int.zero_add] at h
        have hβ_pos : 1 ≤ β := by
          by_cases hβz : β = 0
          · subst hβz; simp at h
          · omega
        have h2 : (2 : Int) ≤ β * (e : Int) := by
          calc (2 : Int) = 1 * 2 := by decide
          _ ≤ β * 2 := Int.mul_le_mul_of_nonneg_right hβ_pos (by omega)
          _ ≤ β * (e : Int) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · have hγ_ge : 1 ≤ γ := by omega
        have h1 : (2 : Int) ≤ γ * (r : Int) := by
          calc (2 : Int) = 1 * 2 := by decide
          _ ≤ γ * 2 := Int.mul_le_mul_of_nonneg_right hγ_ge (by omega)
          _ ≤ γ * (r : Int) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have h2 : 0 ≤ β * (e : Int) := Int.mul_nonneg hβ0 (by omega)
        omega

/-! ### 2. Primality, Coprimality, and Message Freshness in Pixel+ -/

/-- Elementary definition of primality on `Nat`. -/
def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

/-- Section 3.2 (L314, L434): If `e` is prime and `0 < r < e`, then `gcd(r, e) = 1`. -/
theorem coprime_of_pos_lt_prime {r e : Nat} (he : IsPrime e) (hr0 : 0 < r) (hre : r < e) :
    Nat.gcd r e = 1 := by
  have hdvd_e : Nat.gcd r e ∣ e := Nat.gcd_dvd_right r e
  have hdvd_r : Nat.gcd r e ∣ r := Nat.gcd_dvd_left r e
  rcases he.2 (Nat.gcd r e) hdvd_e with h1 | h2
  · exact h1
  · rw [h2] at hdvd_r
    have hle : e ≤ r := Nat.le_of_dvd hr0 hdvd_r
    omega

/-- In Pixel+, `0 < r < 2^λ ≤ e_t` with `e_t` prime implies `gcd(r, e_t) = 1`. -/
theorem pixelplus_r_coprime_e {lam r e : Nat} (he : IsPrime e)
    (hr_pos : 0 < r) (hr_lt : r < 2 ^ lam) (he_ge : 2 ^ lam ≤ e) :
    Nat.gcd r e = 1 :=
  coprime_of_pos_lt_prime he hr_pos (Nat.lt_of_lt_of_le hr_lt he_ge)

/-- Auxiliary lemma: if `e` is prime and strictly larger than `a, b, c`, then `e` is
coprime to `a * b * c` provided `a, b, c` are prime or `4 = 2 * 2`. -/
private theorem coprime_mul_of_coprime {e a b : Nat}
    (ha : Nat.gcd e a = 1) (hb : Nat.gcd e b = 1) :
    Nat.gcd e (a * b) = 1 := by
  have hca : Nat.Coprime e a := ha
  have hcb : Nat.Coprime e b := hb
  exact Nat.Coprime.mul_right hca hcb

/-- Under Wei et al.'s Pixel+ setup (`2^λ < φ(N) = 4 p' q' < 2^{λ+1}` with safe primes
`p = 2p'+1, q = 2q'+1`) and `e ∈ Primes(λ)` (i.e. `2^λ ≤ e` prime), `gcd(e, φ(N)) = 1`. -/
theorem pixelplus_coprime_e_phi {lam p' q' e : Nat} (hlam : 2 ≤ lam)
    (hp' : IsPrime p') (hq' : IsPrime q') (he : IsPrime e)
    (he_lo : 2 ^ lam ≤ e) (hphi_hi : 4 * p' * q' < 2 ^ (lam + 1)) :
    Nat.gcd e (4 * p' * q') = 1 := by
  have h2pow : 4 ≤ 2 ^ lam := by
    have : 2 ^ 2 ≤ 2 ^ lam := Nat.pow_le_pow_right (by omega) hlam
    simpa using this
  have he_gt_2 : 2 < e := by omega
  have hp'_lt : p' < e := by
    have hq'_ge : 2 ≤ q' := hq'.1
    have hpow : 2 ^ (lam + 1) = 2 * 2 ^ lam := by rw [Nat.pow_succ]; omega
    have : 8 * p' ≤ 4 * p' * q' := by
      calc 8 * p' = 4 * p' * 2 := by omega
      _ ≤ 4 * p' * q' := Nat.mul_le_mul_left (4 * p') hq'_ge
    omega
  have hq'_lt : q' < e := by
    have hp'_ge : 2 ≤ p' := hp'.1
    have hpow : 2 ^ (lam + 1) = 2 * 2 ^ lam := by rw [Nat.pow_succ]; omega
    have : 8 * q' ≤ 4 * p' * q' := by
      calc 8 * q' = 4 * 2 * q' := by omega
      _ ≤ 4 * p' * q' := Nat.mul_le_mul_right q' (Nat.mul_le_mul_left 4 hp'_ge)
    omega
  have hgcd2 : Nat.gcd e 2 = 1 := by
    rw [Nat.gcd_comm]
    exact coprime_of_pos_lt_prime he (by omega) he_gt_2
  have hgcd4 : Nat.gcd e 4 = 1 := by
    have : (4 : Nat) = 2 * 2 := rfl
    rw [this]
    exact coprime_mul_of_coprime hgcd2 hgcd2
  have hgcdp' : Nat.gcd e p' = 1 := by
    rw [Nat.gcd_comm]
    exact coprime_of_pos_lt_prime he (by have := hp'.1; omega) hp'_lt
  have hgcdq' : Nat.gcd e q' = 1 := by
    rw [Nat.gcd_comm]
    exact coprime_of_pos_lt_prime he (by have := hq'.1; omega) hq'_lt
  have h1 : Nat.gcd e (4 * p') = 1 := coprime_mul_of_coprime hgcd4 hgcdp'
  exact coprime_mul_of_coprime h1 hgcdq'

/-- Under Definition 5 (`λ`-bit safe primes `p = 2p'+1 < 2^λ`, `q = 2q'+1 < 2^λ`)
and `e ∈ Primes(λ)` (`2^λ ≤ e` prime), `gcd(e, φ(N)) = 1` also holds. -/
theorem rsa_def5_coprime_e_phi {lam p' q' e : Nat} (hlam : 2 ≤ lam)
    (hp' : IsPrime p') (hq' : IsPrime q') (he : IsPrime e)
    (he_lo : 2 ^ lam ≤ e) (hp_hi : 2 * p' + 1 < 2 ^ lam) (hq_hi : 2 * q' + 1 < 2 ^ lam) :
    Nat.gcd e (4 * p' * q') = 1 := by
  have h2pow : 4 ≤ 2 ^ lam := by
    have : 2 ^ 2 ≤ 2 ^ lam := Nat.pow_le_pow_right (by omega) hlam
    simpa using this
  have hgcd2 : Nat.gcd e 2 = 1 := by
    rw [Nat.gcd_comm]
    exact coprime_of_pos_lt_prime he (by omega) (by omega)
  have hgcd4 : Nat.gcd e 4 = 1 := coprime_mul_of_coprime hgcd2 hgcd2
  have hgcdp' : Nat.gcd e p' = 1 := by
    rw [Nat.gcd_comm]
    exact coprime_of_pos_lt_prime he (by have := hp'.1; omega) (by omega)
  have hgcdq' : Nat.gcd e q' = 1 := by
    rw [Nat.gcd_comm]
    exact coprime_of_pos_lt_prime he (by have := hq'.1; omega) (by omega)
  exact coprime_mul_of_coprime (coprime_mul_of_coprime hgcd4 hgcdp') hgcdq'

/-- Eq. `pixelplus-fresh-message` (L354, L422): For `λ ≥ 1` and `m < 2^λ`,
`m' = (m + 1) mod 2^λ` is strictly distinct from `m`. -/
theorem fresh_message_ne {lam m : Nat} (hlam : 1 ≤ lam) (hm : m < 2 ^ lam) :
    (m + 1) % (2 ^ lam) ≠ m := by
  have hpow : 2 ≤ 2 ^ lam := by
    have : 2 ^ 1 ≤ 2 ^ lam := Nat.pow_le_pow_right (by omega) hlam
    simpa using this
  by_cases hlast : m + 1 = 2 ^ lam
  · rw [hlast, Nat.mod_self]
    omega
  · have hlt : m + 1 < 2 ^ lam := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

/-- Edge-case counterexample: `fresh_message_ne` FAILS when `λ = 0`, confirming
why the hypothesis `λ ≥ 1` (L356, L422) is strictly necessary. -/
theorem fresh_message_fails_at_lam_zero :
    ∃ m : Nat, m < 2 ^ 0 ∧ (m + 1) % (2 ^ 0) = m :=
  ⟨0, by decide, by decide⟩

/-! ### 3. Abstract Commutative Group and Integer Exponentiation -/

/-- A multiplicative commutative group (models `ℤ_N^*` and `QR_N`). -/
structure CommGroup (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : G, mul a b = mul b a
  one_mul : ∀ a : G, mul one a = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one

namespace CommGroup

variable {G : Type} (cg : CommGroup G)

theorem mul_one (a : G) : cg.mul a cg.one = a := by
  rw [cg.mul_comm, cg.one_mul]

theorem mul_inv_cancel (a : G) : cg.mul a (cg.inv a) = cg.one := by
  rw [cg.mul_comm, cg.inv_mul_cancel]

theorem mul_left_cancel {a b c : G} (h : cg.mul a b = cg.mul a c) : b = c := by
  have h1 := congrArg (cg.mul (cg.inv a)) h
  rw [← cg.mul_assoc, ← cg.mul_assoc, cg.inv_mul_cancel, cg.one_mul, cg.one_mul] at h1
  exact h1

theorem inv_unique {a b : G} (h : cg.mul a b = cg.one) : b = cg.inv a := by
  apply cg.mul_left_cancel (a := a)
  rw [h, cg.mul_inv_cancel]

theorem inv_one : cg.inv cg.one = cg.one := by
  symm
  exact cg.inv_unique (cg.one_mul cg.one)

theorem inv_inv (a : G) : cg.inv (cg.inv a) = a := by
  symm
  exact cg.inv_unique (cg.inv_mul_cancel a)

theorem inv_mul (a b : G) : cg.inv (cg.mul a b) = cg.mul (cg.inv a) (cg.inv b) := by
  symm
  apply cg.inv_unique
  calc cg.mul (cg.mul a b) (cg.mul (cg.inv a) (cg.inv b))
      = cg.mul (cg.mul a (cg.inv a)) (cg.mul b (cg.inv b)) := by
        rw [cg.mul_assoc, ← cg.mul_assoc b, cg.mul_comm b (cg.inv a),
            cg.mul_assoc (cg.inv a), ← cg.mul_assoc]
    _ = cg.mul cg.one cg.one := by rw [cg.mul_inv_cancel, cg.mul_inv_cancel]
    _ = cg.one := cg.one_mul cg.one

/-- Natural-number exponentiation in a commutative group. -/
def npow (a : G) : Nat → G
  | 0 => cg.one
  | n + 1 => cg.mul (npow a n) a

theorem npow_zero (a : G) : cg.npow a 0 = cg.one := rfl

theorem npow_one (a : G) : cg.npow a 1 = a := by
  show cg.mul cg.one a = a
  exact cg.one_mul a

theorem one_npow : ∀ n : Nat, cg.npow cg.one n = cg.one
  | 0 => rfl
  | n + 1 => by
    show cg.mul (cg.npow cg.one n) cg.one = cg.one
    rw [one_npow n, cg.one_mul]

theorem npow_add (a : G) (m n : Nat) :
    cg.npow a (m + n) = cg.mul (cg.npow a m) (cg.npow a n) := by
  induction n with
  | zero => simp [npow, cg.mul_one]
  | succ n ih =>
    rw [Nat.add_succ, npow, npow, ih, cg.mul_assoc]

theorem npow_mul (a : G) (m n : Nat) :
    cg.npow a (m * n) = cg.npow (cg.npow a m) n := by
  induction n with
  | zero => simp [npow]
  | succ n ih =>
    rw [Nat.mul_succ, cg.npow_add, ih, npow]

theorem mul_npow (a b : G) (n : Nat) :
    cg.npow (cg.mul a b) n = cg.mul (cg.npow a n) (cg.npow b n) := by
  induction n with
  | zero => simp [npow, cg.one_mul]
  | succ n ih =>
    simp only [npow, ih]
    rw [cg.mul_assoc, ← cg.mul_assoc (cg.npow b n) a b, cg.mul_comm (cg.npow b n) a,
        cg.mul_assoc a (cg.npow b n) b, ← cg.mul_assoc]

theorem inv_npow (a : G) (n : Nat) :
    cg.npow (cg.inv a) n = cg.inv (cg.npow a n) := by
  induction n with
  | zero => simp [npow, cg.inv_one]
  | succ n ih =>
    simp only [npow, ih, cg.inv_mul]

/-- Exact integer exponentiation in a commutative group, evaluating negative exponents
via group inverses (L350, L485). -/
def zpow (a : G) : Int → G
  | Int.ofNat n => cg.npow a n
  | Int.negSucc n => cg.inv (cg.npow a (n + 1))

theorem zpow_ofNat (a : G) (n : Nat) : cg.zpow a (n : Int) = cg.npow a n := rfl

theorem zpow_zero (a : G) : cg.zpow a 0 = cg.one := rfl

theorem zpow_one (a : G) : cg.zpow a 1 = a := cg.npow_one a

theorem zpow_neg (a : G) (k : Int) : cg.zpow a (-k) = cg.inv (cg.zpow a k) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => simp [zpow, cg.inv_one, npow]
    | succ n =>
      show cg.zpow a (Int.negSucc n) = cg.inv (cg.npow a (n + 1))
      rfl
  | negSucc n =>
    show cg.npow a (n + 1) = cg.inv (cg.inv (cg.npow a (n + 1)))
    exact (cg.inv_inv _).symm

theorem inv_zpow (a : G) (k : Int) : cg.zpow (cg.inv a) k = cg.inv (cg.zpow a k) := by
  cases k with
  | ofNat n => exact cg.inv_npow a n
  | negSucc n =>
    show cg.inv (cg.npow (cg.inv a) (n + 1)) = cg.inv (cg.inv (cg.npow a (n + 1)))
    rw [cg.inv_npow]

private theorem npow_sub_pos (a : G) {m n : Nat} (h : n ≤ m) :
    cg.mul (cg.npow a m) (cg.inv (cg.npow a n)) = cg.npow a (m - n) := by
  have hm : m = (m - n) + n := by omega
  conv => lhs; rw [hm]
  rw [cg.npow_add, cg.mul_assoc, cg.mul_inv_cancel, cg.mul_one]

theorem zpow_add (a : G) (k l : Int) :
    cg.zpow a (k + l) = cg.mul (cg.zpow a k) (cg.zpow a l) := by
  cases k with
  | ofNat m =>
    cases l with
    | ofNat n => exact cg.npow_add a m n
    | negSucc n =>
      by_cases h : n + 1 ≤ m
      · have heq : (Int.ofNat m) + (Int.negSucc n) = Int.ofNat (m - (n + 1)) := by
          rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.negSucc_eq]
          omega
        rw [heq, zpow, zpow, zpow]
        exact (cg.npow_sub_pos a h).symm
      · have hlt : m < n + 1 := by omega
        have heq : (Int.ofNat m) + (Int.negSucc n) = Int.negSucc (n - m) := by
          rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.negSucc_eq]
          omega
        rw [heq, zpow, zpow, zpow]
        have hsub : n - m + 1 = (n + 1) - m := by omega
        rw [hsub]
        have h1 := cg.npow_sub_pos a (Nat.le_of_lt hlt)
        have h2 := congrArg cg.inv h1
        rw [cg.inv_mul, cg.inv_inv, cg.mul_comm] at h2
        exact h2.symm
  | negSucc m =>
    cases l with
    | ofNat n =>
      by_cases h : m + 1 ≤ n
      · have heq : (Int.negSucc m) + (Int.ofNat n) = Int.ofNat (n - (m + 1)) := by
          rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.negSucc_eq]
          omega
        rw [heq, zpow, zpow, zpow, cg.mul_comm]
        exact (cg.npow_sub_pos a h).symm
      · have hlt : n < m + 1 := by omega
        have heq : (Int.negSucc m) + (Int.ofNat n) = Int.negSucc (m - n) := by
          rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.negSucc_eq]
          omega
        rw [heq, zpow, zpow, zpow]
        have hsub : m - n + 1 = (m + 1) - n := by omega
        rw [hsub]
        have h1 := cg.npow_sub_pos a (Nat.le_of_lt hlt)
        have h2 := congrArg cg.inv h1
        rw [cg.inv_mul, cg.inv_inv] at h2
        exact h2.symm
    | negSucc n =>
      have heq : (Int.negSucc m) + (Int.negSucc n) = Int.negSucc (m + n + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]
        omega
      rw [heq, zpow, zpow, zpow]
      have hsum : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hsum, cg.npow_add, cg.inv_mul]

theorem mul_zpow (a b : G) (k : Int) :
    cg.zpow (cg.mul a b) k = cg.mul (cg.zpow a k) (cg.zpow b k) := by
  cases k with
  | ofNat n => exact cg.mul_npow a b n
  | negSucc n =>
    simp only [zpow, cg.mul_npow, cg.inv_mul]

theorem zpow_mul (a : G) (k l : Int) :
    cg.zpow a (k * l) = cg.zpow (cg.zpow a k) l := by
  cases k with
  | ofNat m =>
    cases l with
    | ofNat n => exact cg.npow_mul a m n
    | negSucc n =>
      have heq : (Int.ofNat m) * (Int.negSucc n) = -((m * (n + 1) : Nat) : Int) := by
        have hneg : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
        rw [hneg]
        grind
      rw [heq, cg.zpow_neg, zpow_ofNat, cg.npow_mul]
      rfl
  | negSucc m =>
    cases l with
    | ofNat n =>
      have heq : (Int.negSucc m) * (Int.ofNat n) = -(((m + 1) * n : Nat) : Int) := by
        have hneg : Int.negSucc m = -((m + 1 : Nat) : Int) := by omega
        rw [hneg]
        grind
      rw [heq, cg.zpow_neg, zpow_ofNat, cg.npow_mul]
      show cg.inv (cg.npow (cg.npow a (m + 1)) n) = cg.npow (cg.inv (cg.npow a (m + 1))) n
      exact (cg.inv_npow _ n).symm
    | negSucc n =>
      have heq : (Int.negSucc m) * (Int.negSucc n) = (((m + 1) * (n + 1) : Nat) : Int) := by
        have h1 : Int.negSucc m = -((m + 1 : Nat) : Int) := by omega
        have h2 : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
        rw [h1, h2]
        grind
      rw [heq, zpow_ofNat, cg.npow_mul]
      show cg.npow (cg.npow a (m + 1)) (n + 1) = cg.inv (cg.npow (cg.inv (cg.npow a (m + 1))) (n + 1))
      rw [cg.inv_npow, cg.inv_inv]

/-- Product of a list of group elements. -/
def prodList : List G → G
  | [] => cg.one
  | x :: xs => cg.mul x (prodList xs)

theorem prodList_npow (xs : List G) (n : Nat) :
    cg.npow (cg.prodList xs) n = cg.prodList (xs.map (fun x ↦ cg.npow x n)) := by
  induction xs with
  | nil => simp [prodList, cg.one_npow]
  | cons x xs ih =>
    simp only [prodList, List.map_cons, cg.mul_npow, ih]

end CommGroup

/-! ### 4. Concrete Instantiation: `(ℤ/Nℤ)ˣ` and `QR_N` -/

/-- Elements of the multiplicative unit group `(ℤ/Nℤ)ˣ`, represented canonically in `[0, N)`. -/
structure ZModUnit (N : Nat) where
  val : Nat
  lt : val < N
  coprime : Nat.gcd val N = 1

theorem ZModUnit.ext {N : Nat} {a b : ZModUnit N} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

private theorem gcd_mod_eq_one {x N : Nat} (h : Nat.gcd x N = 1) :
    Nat.gcd (x % N) N = 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec] at h
  exact h

private theorem mod_mul_bezout_one {a N : Nat} (hN : 2 ≤ N) (hcop : Nat.gcd a N = 1) :
    let u := (extGcd a N).2.1
    let v := (u % (N : Int) + (N : Int)) % (N : Int)
    (v.toNat * a) % N = 1 := by
  intro u v
  have hbez := extGcd_bezout a N
  rw [hcop] at hbez
  have hv_nonneg : 0 ≤ v := Int.emod_nonneg _ (by omega)
  have hvNat_eq : (v.toNat : Int) = v := Int.toNat_of_nonneg hv_nonneg
  have hu_mod : v % (N : Int) = u % (N : Int) := by
    simp only [v]
    rw [Int.emod_emod, Int.add_emod_right, Int.emod_emod]
  have h1 : (u * (a : Int)) % (N : Int) = 1 % (N : Int) := by
    have h2 : u * (a : Int) = 1 + (-(extGcd a N).2.2) * (N : Int) := by
      have : u = (extGcd a N).2.1 := rfl
      grind
    rw [h2, Int.add_mul_emod_self_right]
  have h3 : (v * (a : Int)) % (N : Int) = ((v % (N : Int)) * ((a : Int) % (N : Int))) % (N : Int) :=
    Int.mul_emod v (a : Int) (N : Int)
  have h4 : (u * (a : Int)) % (N : Int) = ((u % (N : Int)) * ((a : Int) % (N : Int))) % (N : Int) :=
    Int.mul_emod u (a : Int) (N : Int)
  have hmul_mod : ((v.toNat : Int) * (a : Int)) % (N : Int) = 1 := by
    rw [hvNat_eq, h3, hu_mod, ← h4, h1]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hcast : (((v.toNat * a) % N : Nat) : Int) = ((v.toNat : Int) * (a : Int)) % (N : Int) := by
    rw [Int.natCast_emod, Int.natCast_mul]
  rw [hmul_mod] at hcast
  exact Int.ofNat.inj hcast

/-- Constructive modular inverse in `(ℤ/Nℤ)ˣ` using `extGcd`. -/
def ZModUnit.inv {N : Nat} (hN : 2 ≤ N) (a : ZModUnit N) : ZModUnit N :=
  let u := (extGcd a.val N).2.1
  let v := (u % (N : Int) + (N : Int)) % (N : Int)
  have hNpos : (0 : Int) < (N : Int) := by omega
  have hv_nonneg : 0 ≤ v := Int.emod_nonneg _ (by omega)
  have hv_lt : v < (N : Int) := Int.emod_lt_of_pos _ hNpos
  let vNat : Nat := v.toNat
  have hvNat_eq : (vNat : Int) = v := Int.toNat_of_nonneg hv_nonneg
  have hvNat_lt : vNat < N := by omega
  have hprod : (vNat * a.val) % N = 1 := mod_mul_bezout_one hN a.coprime
  have hcop : Nat.gcd vNat N = 1 := by
    let d := Nat.gcd vNat N
    have hd_v : d ∣ vNat := Nat.gcd_dvd_left vNat N
    have hd_N : d ∣ N := Nat.gcd_dvd_right vNat N
    have hd_prod : d ∣ vNat * a.val := Nat.dvd_trans hd_v (Nat.dvd_mul_right vNat a.val)
    have hdiv_mod : vNat * a.val = N * (vNat * a.val / N) + (vNat * a.val) % N :=
      (Nat.div_add_mod (vNat * a.val) N).symm
    rw [hprod] at hdiv_mod
    have hd_q : d ∣ N * (vNat * a.val / N) := Nat.dvd_trans hd_N (Nat.dvd_mul_right N _)
    have hd_1 : d ∣ 1 := by
      have hsub : 1 = vNat * a.val - N * (vNat * a.val / N) := by omega
      rw [hsub]
      exact Nat.dvd_sub hd_prod hd_q
    exact Nat.dvd_one.mp hd_1
  ⟨vNat, hvNat_lt, hcop⟩

/-- Concrete `CommGroup` structure on `(ℤ/Nℤ)ˣ` for every modulus `N ≥ 2`. -/
def zmodUnitGroup (N : Nat) (hN : 2 ≤ N) : CommGroup (ZModUnit N) where
  mul a b :=
    ⟨(a.val * b.val) % N,
     Nat.mod_lt _ (by omega),
     gcd_mod_eq_one (by
       rw [Nat.gcd_comm]
       have h1 : Nat.gcd N a.val = 1 := by rw [Nat.gcd_comm]; exact a.coprime
       have h2 : Nat.gcd N b.val = 1 := by rw [Nat.gcd_comm]; exact b.coprime
       rw [Nat.gcd_comm]
       exact (Nat.Coprime.mul_right h1 h2).symm)⟩
  one := ⟨1, by omega, by simp⟩
  inv := ZModUnit.inv hN
  mul_assoc a b c := by
    apply ZModUnit.ext
    show ((a.val * b.val) % N * c.val) % N = (a.val * ((b.val * c.val) % N)) % N
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  mul_comm a b := by
    apply ZModUnit.ext
    show (a.val * b.val) % N = (b.val * a.val) % N
    rw [Nat.mul_comm]
  one_mul a := by
    apply ZModUnit.ext
    show (1 * a.val) % N = a.val
    rw [Nat.one_mul, Nat.mod_eq_of_lt a.lt]
  inv_mul_cancel a := by
    apply ZModUnit.ext
    exact mod_mul_bezout_one hN a.coprime

/-- Quadratic residues `QR_N ⊆ (ℤ/Nℤ)ˣ`: elements expressible as `y^2 mod N` for `y ∈ (ℤ/Nℤ)ˣ`. -/
def IsQR {N : Nat} (hN : 2 ≤ N) (x : ZModUnit N) : Prop :=
  ∃ y : ZModUnit N, (zmodUnitGroup N hN).mul y y = x

/-- Closure of `QR_N` under multiplication, inversion, and arbitrary integer exponentiation
(justifying L350 & L485: `σ_t, apk ∈ QR_N ⊆ ℤ_N^*`). -/
theorem isQR_zpow {N : Nat} (hN : 2 ≤ N) {x : ZModUnit N} (hx : IsQR hN x) (k : Int) :
    IsQR hN ((zmodUnitGroup N hN).zpow x k) := by
  let G := zmodUnitGroup N hN
  rcases hx with ⟨y, rfl⟩
  refine ⟨G.zpow y k, ?_⟩
  exact (G.mul_zpow y y k).symm

/-! ### 5. RSA Sequencer (Def. 2) and Pixel+ Correctness -/

/-- Product of natural numbers over a list. -/
def natProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * natProd xs

theorem natProd_append (xs ys : List Nat) :
    natProd (xs ++ ys) = natProd xs * natProd ys := by
  induction xs with
  | nil => simp [natProd]
  | cons x xs ih => simp [natProd, ih, Nat.mul_assoc]

/-- Product of `e i` over all `i ∈ Fin T` except `t`. -/
def prodExcept {T : Nat} (e : Fin T → Nat) (t : Fin T) : Nat :=
  natProd ((List.finRange T).filter (fun i ↦ i != t) |>.map e)

/-- Product of `e i` over all `i ∈ Fin T`. -/
def prodAll {T : Nat} (e : Fin T → Nat) : Nat :=
  natProd ((List.finRange T).map e)

private theorem prod_eq_mul_filter {α : Type} [BEq α] [LawfulBEq α]
    (f : α → Nat) (xs : List α) (t : α) (hmem : t ∈ xs) (hnodup : xs.Nodup) :
    natProd (xs.map f) = f t * natProd ((xs.filter (fun i ↦ i != t)).map f) := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hx_not_mem, hxs_nodup⟩
    by_cases hxt : x = t
    · subst hxt
      simp only [List.map_cons, natProd, List.filter_cons, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte]
      have hfilt : xs.filter (fun i ↦ i != x) = xs := by
        apply List.filter_eq_self.mpr
        intro y hy
        simp only [bne_iff_ne, ne_eq]
        intro hEq
        subst hEq
        exact hx_not_mem hy
      rw [hfilt]
    · have ht_xs : t ∈ xs := by
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact absurd rfl hxt
        · exact hrest
      have hbne : (x != t) = true := bne_iff_ne.mpr hxt
      simp only [List.map_cons, natProd, List.filter_cons, hbne, ↓reduceIte]
      rw [ih ht_xs hxs_nodup]
      rw [← Nat.mul_assoc, Nat.mul_comm (f x) (f t), Nat.mul_assoc]

/-- Exact exponent decomposition for the RSA Sequencer (Eq. `rsaseq-current`, L134):
`prodAll e = e t * prodExcept e t`. -/
theorem prodAll_eq_mul_prodExcept {T : Nat} (e : Fin T → Nat) (t : Fin T) :
    prodAll e = e t * prodExcept e t := by
  unfold prodAll prodExcept
  exact prod_eq_mul_filter e (List.finRange T) t (List.mem_finRange t) (List.nodup_finRange T)

/-- Abstract RSA Sequencer specification (Definition 2, scalar specialization, L116–140). -/
structure RSASequencer (G : Type) (cg : CommGroup G) (T : Nat) (e : Fin T → Nat) where
  State : Type
  setup : G → State
  update : State → State
  current : State → G
  shift : State → Int → State
  update_correct : ∀ (v : G) (t : Fin T),
    current (Nat.repeat update t.val (setup v)) = cg.npow v (prodExcept e t)
  shift_correct : ∀ (v : G) (z : Int),
    shift (setup v) z = setup (cg.zpow v z)

/-- Constructive canonical model of `RSASequencer`, certifying that Definition 2 is
consistent and non-vacuous. -/
def canonicalRSASeq (G : Type) (cg : CommGroup G) (T : Nat) (e : Fin T → Nat) :
    RSASequencer G cg T e where
  State := G × Nat
  setup v := (v, 0)
  update st := (st.1, st.2 + 1)
  current st :=
    if h : st.2 < T then cg.npow st.1 (prodExcept e ⟨st.2, h⟩) else cg.one
  shift st z := (cg.zpow st.1 z, st.2)
  update_correct v t := by
    have hrep : ∀ k : Nat, Nat.repeat (fun st : G × Nat ↦ (st.1, st.2 + 1)) k (v, 0) = (v, k) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp only [Nat.repeat, ih]
    rw [hrep t.val]
    simp [t.isLt]
  shift_correct v z := rfl

/-- L134: With `U = v^{\prod_{i=1}^T e_i}`, `Current(state_t)^{e_t} = U`. -/
theorem rsaseq_current_root {G : Type} {cg : CommGroup G} {T : Nat} {e : Fin T → Nat}
    (seq : RSASequencer G cg T e) (v : G) (t : Fin T) :
    cg.npow (seq.current (Nat.repeat seq.update t.val (seq.setup v))) (e t) =
      cg.npow v (prodAll e) := by
  rw [seq.update_correct v t, ← cg.npow_mul, Nat.mul_comm, ← prodAll_eq_mul_prodExcept]

/-- L293 (Pixel+ signer root property): For signer `i` with secret shift `s_i : Int`,
`pk_i = U^{s_i}`, and `u_{i,t} = Current(Update^t(Shift(state_pp, s_i)))`,
we have `u_{i,t}^{e_t} = pk_i`. -/
theorem pixelplus_signer_root {G : Type} {cg : CommGroup G} {T : Nat} {e : Fin T → Nat}
    (seq : RSASequencer G cg T e) (g : G) (s : Int) (t : Fin T) :
    let U := cg.npow g (prodAll e)
    let pk := cg.zpow U s
    let state1 := seq.shift (seq.setup g) s
    let u_t := seq.current (Nat.repeat seq.update t.val state1)
    cg.npow u_t (e t) = pk := by
  dsimp only
  rw [seq.shift_correct, rsaseq_current_root]
  rw [← cg.zpow_ofNat, ← cg.zpow_ofNat, ← cg.zpow_mul, ← cg.zpow_mul, Int.mul_comm]

/-- Multi-signer Pixel+ correctness (Eqs. `pixelplus-general-aggregate` and
`pixelplus-general-verify`, L448–460): For any list of honest signers whose period keys
satisfy `u_i^{e_t} = pk_i`, the aggregate signature `σ_t = ∏ u_i^{r * a_i}` and aggregate
public key `apk = ∏ pk_i^{a_i}` satisfy `σ_t^{e_t} = apk^r`. -/
theorem pixelplus_multisig_correctness {G : Type} (cg : CommGroup G)
    (e_t r : Nat) (signers : List (G × G × Nat))
    (hroots : ∀ s ∈ signers, cg.npow s.1 e_t = s.2.1) :
    let σ_t := cg.prodList (signers.map (fun s ↦ cg.npow s.1 (r * s.2.2)))
    let apk := cg.prodList (signers.map (fun s ↦ cg.npow s.2.1 s.2.2))
    cg.npow σ_t e_t = cg.npow apk r := by
  induction signers with
  | nil => simp [CommGroup.prodList, cg.one_npow]
  | cons hd tl ih =>
    have hhd : cg.npow hd.1 e_t = hd.2.1 := hroots hd (by simp)
    have htl : ∀ s ∈ tl, cg.npow s.1 e_t = s.2.1 := fun s hs ↦ hroots s (by simp [hs])
    have ih' := ih htl
    dsimp only at ih' ⊢
    simp only [List.map_cons, CommGroup.prodList, cg.mul_npow]
    rw [ih']
    congr 1
    rw [← cg.npow_mul, ← cg.npow_mul, ← hhd, ← cg.npow_mul]
    have hexp : r * hd.2.2 * e_t = e_t * (hd.2.2 * r) := by grind
    rw [hexp]

/-! ### 6. Shamir's Trick & Pixel+ Forgery Validity -/

/-- Shamir's trick root extraction in any commutative group `G`
(Eqs. `pixelplus-root-correctness` & `pixelplus-general-root-correctness`, L339–349, L474–484):
Given `σ^{e_t} = apk^r` and Bézout integers `γ * r + β * e_t = 1`,
the recovered element `w = σ^γ · apk^β` satisfies `w^{e_t} = apk`. -/
theorem shamir_root_extraction {G : Type} (cg : CommGroup G)
    (σ apk : G) (r e_t : Nat) (γ β : Int)
    (hver : cg.npow σ e_t = cg.npow apk r)
    (hbez : γ * (r : Int) + β * (e_t : Int) = 1) :
    let w := cg.mul (cg.zpow σ γ) (cg.zpow apk β)
    cg.npow w e_t = apk := by
  dsimp only
  rw [← cg.zpow_ofNat, cg.mul_zpow, ← cg.zpow_mul, ← cg.zpow_mul]
  rw [Int.mul_comm γ (e_t : Int), cg.zpow_mul, cg.zpow_ofNat, hver]
  rw [← cg.zpow_ofNat, ← cg.zpow_mul, ← cg.zpow_add]
  have hexp : (r : Int) * γ + β * (e_t : Int) = 1 := by grind
  rw [hexp, cg.zpow_one]

/-- Pixel+ forgery verification identity (Eqs. `pixelplus-forgery-correctness` &
`pixelplus-general-forgery-correctness`, L361–369, L492–500):
Given an `e_t`-th root `w` of `apk`, for ANY target hash `r' : Nat`
(explicitly including `r' = 0` and `r' = r`, L441), `σ' = w^{r'}` satisfies `(σ')^{e_t} = apk^{r'}`. -/
theorem pixelplus_forgery_valid {G : Type} (cg : CommGroup G)
    (w apk : G) (e_t r' : Nat) (hw : cg.npow w e_t = apk) :
    let σ' := cg.npow w r'
    cg.npow σ' e_t = cg.npow apk r' := by
  dsimp only
  rw [← cg.npow_mul, Nat.mul_comm, cg.npow_mul, hw]

/-- End-to-end concrete Pixel+ multi-signer forgery theorem directly in `(ℤ/Nℤ)ˣ`:
Given `N ≥ 2`, prime `e_t ≥ 2^λ`, nonzero `r < 2^λ`, and ANY valid aggregate signature
`σ_t ∈ (ℤ/Nℤ)ˣ` verifying under `apk ∈ (ℤ/Nℤ)ˣ` (`σ_t^{e_t} = apk^r`), computing `(γ, β)`
via `extGcd r e_t`, `w = σ_t^γ · apk^β`, and `σ' = w^{r'}` produces a valid forgery
`(σ')^{e_t} = apk^{r'}` for EVERY message hash `r' : Nat`. -/
theorem pixelplus_zmod_forgery_end_to_end {N lam r e_t r' : Nat}
    (hN : 2 ≤ N) (he : IsPrime e_t) (hr_pos : 0 < r) (hr_lt : r < 2 ^ lam) (he_ge : 2 ^ lam ≤ e_t)
    (σ_t apk : ZModUnit N)
    (hver : (zmodUnitGroup N hN).npow σ_t e_t = (zmodUnitGroup N hN).npow apk r) :
    let G := zmodUnitGroup N hN
    let γ := (extGcd r e_t).2.1
    let β := (extGcd r e_t).2.2
    let w := G.mul (G.zpow σ_t γ) (G.zpow apk β)
    let σ' := G.npow w r'
    G.npow σ' e_t = G.npow apk r' := by
  have hcop : Nat.gcd r e_t = 1 := pixelplus_r_coprime_e he hr_pos hr_lt he_ge
  have hbez : (extGcd r e_t).2.1 * (r : Int) + (extGcd r e_t).2.2 * (e_t : Int) = 1 := by
    have h := extGcd_bezout r e_t
    rw [hcop] at h
    exact h
  have hw := shamir_root_extraction (zmodUnitGroup N hN) σ_t apk r e_t
    (extGcd r e_t).2.1 (extGcd r e_t).2.2 hver hbez
  exact pixelplus_forgery_valid (zmodUnitGroup N hN) _ apk e_t r' hw

/-! ### 7. Exact Success Probability & Necessary-Hypothesis Counterexamples -/

/-- Eq. `pixelplus-success` (L438–440): On `2^λ` equiprobable hash outputs in
`{0, ..., 2^λ - 1}`, the non-abort probability `(2^λ - 1) / 2^λ` equals `1 - 1 / 2^λ`. -/
theorem pixelplus_success_prob_exact (lam : Nat) :
    ((2 ^ lam - 1 : Nat) : Rat) / ((2 ^ lam : Nat) : Rat) =
      1 - (1 : Rat) / ((2 ^ lam : Nat) : Rat) := by
  have hpos : 1 ≤ 2 ^ lam := Nat.one_le_pow lam 2 (by omega)
  have hcast : ((2 ^ lam - 1 : Nat) : Rat) = ((2 ^ lam : Nat) : Rat) - 1 := by
    have hnat : (2 ^ lam - 1) + 1 = 2 ^ lam := Nat.sub_add_cancel hpos
    have hadd : (((2 ^ lam - 1) + 1 : Nat) : Rat) = ((2 ^ lam - 1 : Nat) : Rat) + 1 := by
      exact Rat.natCast_add (2 ^ lam - 1) 1
    rw [hnat] at hadd
    grind
  have hne : ((2 ^ lam : Nat) : Rat) ≠ 0 := by
    intro h0
    have hnum := congrArg Rat.num h0
    change ((2 ^ lam : Nat) : Int) = 0 at hnum
    have : 2 ^ lam = 0 := Int.ofNat.inj hnum
    omega
  rw [hcast]
  grind

/-- Counterexample 1 (necessity of `r ≠ 0`, Step 3 of Fig. 1): When `r = 0` and `e_t ≥ 2`,
no Bézout integers `(γ, β)` satisfy `γ * 0 + β * e_t = 1`. -/
theorem counterexample_r_eq_zero {e_t : Nat} (he : 2 ≤ e_t) :
    ¬ ∃ γ β : Int, γ * (0 : Int) + β * (e_t : Int) = 1 := by
  rintro ⟨γ, β, h⟩
  simp only [Int.mul_zero, Int.zero_add] at h
  by_cases hβ : β ≤ 0
  · have : β * (e_t : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hβ (by omega)
    omega
  · have hβ_pos : 1 ≤ β := by omega
    have hge2 : (2 : Int) ≤ β * (e_t : Int) := by
      calc (2 : Int) = 1 * 2 := by decide
      _ ≤ β * 2 := Int.mul_le_mul_of_nonneg_right hβ_pos (by omega)
      _ ≤ β * (e_t : Int) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- Counterexample 2 (necessity of `r < e_t` / coprimality): If `r = e_t ≥ 2` (violating
`r < 2^λ ≤ e_t`), then `gcd(r, e_t) = e_t ≠ 1`, so no Bézout integers exist. -/
theorem counterexample_coprimality_fails_if_e_eq_r {e_t : Nat} (he : 2 ≤ e_t) :
    ¬ ∃ γ β : Int, γ * (e_t : Int) + β * (e_t : Int) = 1 := by
  rintro ⟨γ, β, h⟩
  have hfac : (γ + β) * (e_t : Int) = 1 := by grind
  by_cases hk : γ + β ≤ 0
  · have : (γ + β) * (e_t : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hk (by omega)
    omega
  · have hk_pos : 1 ≤ γ + β := by omega
    have hge2 : (2 : Int) ≤ (γ + β) * (e_t : Int) := by
      calc (2 : Int) = 1 * 2 := by decide
      _ ≤ (γ + β) * 2 := Int.mul_le_mul_of_nonneg_right hk_pos (by omega)
      _ ≤ (γ + β) * (e_t : Int) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- Counterexample 3 (necessity of invertibility `σ, apk ∈ ℤ_N^*`, L350 & L485):
In `ℤ/15ℤ` (`N = 3 * 5`), `σ = 6` and `apk = 6` satisfy the Pixel+ verification equation
`σ^5 ≡ apk^3 (mod 15)` (both equal `6 mod 15`) with `gcd(3, 5) = 1` (Bézout `2*3 + (-1)*5 = 1`),
yet `apk = 6` has NO multiplicative inverse modulo `15`, so `apk^{-1} mod 15` in Shamir's trick
is undefined! This shows why honest-key membership in `QR_N ⊆ ℤ_N^*` is essential (and why
`Verify` alone does not enforce invertibility of malicious keys). -/
theorem counterexample_non_unit_mod_N :
    (6 ^ 5) % 15 = (6 ^ 3) % 15 ∧
    Nat.gcd 3 5 = 1 ∧
    (2 : Int) * 3 + (-1 : Int) * 5 = 1 ∧
    ∀ y : Nat, (6 * y) % 15 ≠ 1 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro y hy
  have h1 : (6 * y) % 15 % 3 = 0 := by omega
  rw [hy] at h1
  omega

end PixelPlus

/-! ### Axiom Verification -/
#print axioms PixelPlus.extGcd_fst
#print axioms PixelPlus.extGcd_bezout
#print axioms PixelPlus.bezout_of_coprime
#print axioms PixelPlus.bezout_requires_negative_exponent
#print axioms PixelPlus.coprime_of_pos_lt_prime
#print axioms PixelPlus.pixelplus_r_coprime_e
#print axioms PixelPlus.pixelplus_coprime_e_phi
#print axioms PixelPlus.rsa_def5_coprime_e_phi
#print axioms PixelPlus.fresh_message_ne
#print axioms PixelPlus.fresh_message_fails_at_lam_zero
#print axioms PixelPlus.zmodUnitGroup
#print axioms PixelPlus.isQR_zpow
#print axioms PixelPlus.prodAll_eq_mul_prodExcept
#print axioms PixelPlus.canonicalRSASeq
#print axioms PixelPlus.rsaseq_current_root
#print axioms PixelPlus.pixelplus_signer_root
#print axioms PixelPlus.pixelplus_multisig_correctness
#print axioms PixelPlus.shamir_root_extraction
#print axioms PixelPlus.pixelplus_forgery_valid
#print axioms PixelPlus.pixelplus_zmod_forgery_end_to_end
#print axioms PixelPlus.pixelplus_success_prob_exact
#print axioms PixelPlus.counterexample_r_eq_zero
#print axioms PixelPlus.counterexample_coprimality_fails_if_e_eq_r
#print axioms PixelPlus.counterexample_non_unit_mod_N
