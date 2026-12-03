import Natural

/-!
# Pixel+ Formal Proofs in Natural Lean

Machine-checked proofs in Natural Lean for Section 2.1–2.2 and Section 3 of
*Cryptanalysis of Pixel+ and Pixel++*, incorporating all audit repairs:
1. Constructive extended Euclidean algorithm and Bézout's identity.
2. Coprimality below prime exponents and necessity of negative Bézout exponents.
3. Unit closure of the Pixel+ verification equation modulo `N` (fixing `A02-F02`).
4. Shamir's trick root extraction in any commutative group and concretely in `(ℤ/Nℤ)^*`.
5. Concrete non-unit counterexample in `ℤ/15ℤ`.
6. Honest multi-signer aggregate verification and arbitrary-committee Pixel+ forgery.
7. Deterministic probability-1 forgery in the standard model (fixing `A02-F06`).
8. Individual-signature period-key recovery enabling cross-committee forgery (`A02-F07`).
9. Algebraic diagnosis of Wei et al. Theorem 1: unblinded GQ (`R = 1`) signing equivalence (`A02-F03`).
-/

namespace PixelPlus

/-! ## Native Lean Algebraic Foundations -/

abbrev ℕ := Nat
abbrev ℤ := Int

/-- Elementary primality predicate on natural numbers. -/
def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

attribute [natural property "prime"] IsPrime

/-- Uncurried greatest common divisor so Natural Lean expressions read `gcd(a, b)`. -/
abbrev gcd (p : Nat × Nat) : Nat := Nat.gcd p.1 p.2

/-- Constructive extended Euclidean algorithm returning `(g, u, v)` with
`g = gcd(a, b)` and `u * a + v * b = g`. -/
def extGcd (a b : Nat) : Nat × Int × Int :=
  if h : b = 0 then
    (a, 1, 0)
  else
    have _ : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero h)
    let (g, u, v) := extGcd b (a % b)
    (g, v, u - ((a / b : Nat) : Int) * v)
termination_by b

def bezoutLeft (p : Nat × Nat) : Int := (extGcd p.1 p.2).2.1
def bezoutRight (p : Nat × Nat) : Int := (extGcd p.1 p.2).2.2

private theorem extGcd_fst_aux (a b : Nat) : (extGcd a b).1 = Nat.gcd a b := by
  unfold extGcd
  split
  · rename_i hb
    subst hb
    simp
  · rename_i hb
    have _ : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    have hih := extGcd_fst_aux b (a % b)
    have hgcd : Nat.gcd b (a % b) = Nat.gcd a b := by
      rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hih.trans hgcd
termination_by b

private theorem extGcd_bezout_aux (a b : Nat) :
    (extGcd a b).2.1 * (a : Int) + (extGcd a b).2.2 * (b : Int) = (Nat.gcd a b : Int) := by
  unfold extGcd
  split
  · rename_i hb
    subst hb
    simp
  · rename_i hb
    have _ : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    have hih := extGcd_bezout_aux b (a % b)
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

private theorem dvd_mod_of_dvd_mod_eq {a b d N : Nat}
    (heq : a % N = b % N) (hdN : d ∣ N) (hda : d ∣ a) : d ∣ b := by
  have h1 : a = N * (a / N) + a % N := (Nat.div_add_mod a N).symm
  have h2 : b = N * (b / N) + b % N := (Nat.div_add_mod b N).symm
  have hd_Na : d ∣ N * (a / N) := Nat.dvd_mul_right_of_dvd hdN (a / N)
  have hd_Nb : d ∣ N * (b / N) := Nat.dvd_mul_right_of_dvd hdN (b / N)
  have hd_mod : d ∣ a % N := by
    have : d ∣ N * (a / N) + a % N := by rw [← h1]; exact hda
    exact (Nat.dvd_add_right hd_Na).mp this
  rw [heq] at hd_mod
  rw [h2]
  exact Nat.dvd_add hd_Nb hd_mod

private theorem gcd_pow_left_eq_one {a N : Nat} (h : Nat.gcd a N = 1) :
    ∀ r : Nat, Nat.gcd (a ^ r) N = 1
  | 0 => by simp
  | r + 1 => by
    rw [Nat.pow_succ]
    have ih := gcd_pow_left_eq_one h r
    have hcop : Nat.Coprime (a ^ r * a) N := Nat.Coprime.mul_left ih h
    exact hcop

private theorem dvd_pow_of_pos {d s e : Nat} (he : 1 ≤ e) (hds : d ∣ s) : d ∣ s ^ e := by
  cases e with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ]
    exact Nat.dvd_mul_left_of_dvd hds _

private theorem int_mul_nonneg_ge_two {x : Int} {y : Nat} (hx : 1 ≤ x) (hy : 2 ≤ y) :
    2 ≤ x * (y : Int) := by
  have h1 : (2 : Int) ≤ x * 2 := by omega
  have h2 : x * 2 ≤ x * (y : Int) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

private theorem int_mul_zero_or_ge_two {x : Int} {y : Nat} (hx : 0 ≤ x) (hy : 2 ≤ y) :
    x * (y : Int) = 0 ∨ 2 ≤ x * (y : Int) := by
  by_cases h0 : x = 0
  · left; simp [h0]
  · right; exact int_mul_nonneg_ge_two (by omega) hy

private theorem prime_not_dvd_mul {e r a : Nat} (he : IsPrime e)
    (hr : ¬ e ∣ r) (ha : ¬ e ∣ a) : ¬ e ∣ r * a := by
  intro hdvd
  have hcop_r : Nat.gcd r e = 1 := by
    rcases he.2 (Nat.gcd r e) (Nat.gcd_dvd_right r e) with h1 | h2
    · exact h1
    · exfalso; apply hr; rw [← h2]; exact Nat.gcd_dvd_left r e
  have hcop_a : Nat.gcd a e = 1 := by
    rcases he.2 (Nat.gcd a e) (Nat.gcd_dvd_right a e) with h1 | h2
    · exact h1
    · exfalso; apply ha; rw [← h2]; exact Nat.gcd_dvd_left a e
  have hcop_ra : Nat.gcd (r * a) e = 1 := Nat.Coprime.mul_left hcop_r hcop_a
  have hge : e ∣ Nat.gcd (r * a) e := Nat.dvd_gcd hdvd (Nat.dvd_refl e)
  rw [hcop_ra] at hge
  have : e ≤ 1 := Nat.le_of_dvd (by decide) hge
  have := he.1
  omega

/-- Commutative multiplicative group equipped with `Nat` and `Int` exponentiation. -/
class CommUnitGroup (G : Type) extends Mul G, One G, Inv G where
  npow : G → Nat → G
  zpow : G → Int → G
  mul_assoc : ∀ a b c : G, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : G, a * b = b * a
  one_mul : ∀ a : G, 1 * a = a
  inv_mul_cancel : ∀ a : G, a⁻¹ * a = 1
  npow_zero : ∀ a : G, npow a 0 = 1
  npow_succ : ∀ a : G, ∀ n : Nat, npow a (n + 1) = npow a n * a
  zpow_ofNat : ∀ a : G, ∀ n : Nat, zpow a (Int.ofNat n) = npow a n
  zpow_negSucc : ∀ a : G, ∀ n : Nat, zpow a (Int.negSucc n) = (npow a (n + 1))⁻¹

instance {G : Type} [CommUnitGroup G] : HPow G Nat G := ⟨CommUnitGroup.npow⟩
instance {G : Type} [CommUnitGroup G] : HPow G Int G := ⟨CommUnitGroup.zpow⟩

namespace CommUnitGroup

variable {G : Type} [CommUnitGroup G]

theorem hpow_nat_zero (a : G) : a ^ (0 : Nat) = 1 := npow_zero a
theorem hpow_nat_succ (a : G) (n : Nat) : a ^ (n + 1) = a ^ n * a := npow_succ a n
theorem hpow_z_ofNat (a : G) (n : Nat) : a ^ (Int.ofNat n) = a ^ n := zpow_ofNat a n
theorem hpow_z_cast (a : G) (n : Nat) : a ^ (n : Int) = a ^ n := zpow_ofNat a n
theorem hpow_z_negSucc (a : G) (n : Nat) : a ^ (Int.negSucc n) = (a ^ (n + 1))⁻¹ := zpow_negSucc a n

theorem mul_one (a : G) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem mul_inv_cancel (a : G) : a * a⁻¹ = 1 := by
  rw [mul_comm, inv_mul_cancel]

theorem mul_left_cancel {a b c : G} (h : a * b = a * c) : b = c := by
  have h1 : a⁻¹ * (a * b) = a⁻¹ * (a * c) := congrArg (a⁻¹ * ·) h
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, one_mul] at h1
  exact h1

theorem inv_unique {a b : G} (h : a * b = 1) : b = a⁻¹ :=
  mul_left_cancel (h.trans (mul_inv_cancel a).symm)

theorem inv_one : (1 : G)⁻¹ = 1 :=
  (inv_unique (mul_one (1 : G))).symm

theorem inv_inv (a : G) : (a⁻¹)⁻¹ = a :=
  (inv_unique (inv_mul_cancel a)).symm

theorem inv_mul (a b : G) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  symm
  apply inv_unique
  calc (a * b) * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by
        rw [mul_assoc, ← mul_assoc b a⁻¹, mul_comm b a⁻¹, mul_assoc a⁻¹, ← mul_assoc]
    _ = 1 * 1 := by rw [mul_inv_cancel, mul_inv_cancel]
    _ = 1 := one_mul 1

theorem npow_one (a : G) : a ^ (1 : Nat) = a := by
  rw [hpow_nat_succ, hpow_nat_zero, one_mul]

theorem one_npow : ∀ n : Nat, (1 : G) ^ n = 1
  | 0 => hpow_nat_zero 1
  | n + 1 => by rw [hpow_nat_succ, one_npow n, one_mul]

theorem npow_add (a : G) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, hpow_nat_zero, mul_one]
  | succ k ih => rw [Nat.add_succ, hpow_nat_succ, hpow_nat_succ, ih, mul_assoc]

theorem npow_mul (a : G) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, hpow_nat_zero, hpow_nat_zero]
  | succ k ih => rw [Nat.mul_succ, npow_add, hpow_nat_succ, ih]

theorem mul_npow (a b : G) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rw [hpow_nat_zero, hpow_nat_zero, hpow_nat_zero, one_mul]
  | succ k ih =>
    rw [hpow_nat_succ, hpow_nat_succ, hpow_nat_succ, ih]
    calc (a ^ k * b ^ k) * (a * b) = a ^ k * (b ^ k * a) * b := by rw [mul_assoc, mul_assoc, mul_assoc]
      _ = a ^ k * (a * b ^ k) * b := by rw [mul_comm (b ^ k) a]
      _ = (a ^ k * a) * (b ^ k * b) := by rw [mul_assoc, mul_assoc, mul_assoc]

theorem inv_npow (a : G) (n : Nat) : (a⁻¹) ^ n = (a ^ n)⁻¹ := by
  induction n with
  | zero => rw [hpow_nat_zero, hpow_nat_zero, inv_one]
  | succ k ih => rw [hpow_nat_succ, hpow_nat_succ, ih, inv_mul]

theorem zpow_zero (a : G) : a ^ (0 : Int) = 1 := by
  change a ^ (Int.ofNat 0) = 1
  rw [hpow_z_ofNat, hpow_nat_zero]

theorem zpow_one (a : G) : a ^ (1 : Int) = a := by
  change a ^ (Int.ofNat 1) = a
  rw [hpow_z_ofNat, npow_one]

theorem zpow_neg (a : G) (k : Int) : a ^ (-k) = (a ^ k)⁻¹ := by
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      change a ^ (0 : Int) = (a ^ (0 : Int))⁻¹
      rw [zpow_zero, inv_one]
    | succ m =>
      have hneg : -(Int.ofNat (m + 1)) = Int.negSucc m := rfl
      rw [hneg, hpow_z_negSucc, hpow_z_ofNat]
  | negSucc m =>
    have hneg : -(Int.negSucc m) = Int.ofNat (m + 1) := rfl
    rw [hneg, hpow_z_negSucc, hpow_z_ofNat, inv_inv]

theorem inv_zpow (a : G) (k : Int) : (a⁻¹) ^ k = (a ^ k)⁻¹ := by
  cases k with
  | ofNat n => rw [hpow_z_ofNat, hpow_z_ofNat, inv_npow]
  | negSucc m => rw [hpow_z_negSucc, hpow_z_negSucc, inv_npow]

private theorem npow_sub_of_le (a : G) {m n : Nat} (h : n ≤ m) :
    a ^ m * (a ^ n)⁻¹ = a ^ (m - n) := by
  have hsum : (m - n) + n = m := Nat.sub_add_cancel h
  calc a ^ m * (a ^ n)⁻¹ = a ^ ((m - n) + n) * (a ^ n)⁻¹ := by rw [hsum]
    _ = (a ^ (m - n) * a ^ n) * (a ^ n)⁻¹ := by rw [npow_add]
    _ = a ^ (m - n) * (a ^ n * (a ^ n)⁻¹) := by rw [mul_assoc]
    _ = a ^ (m - n) * 1 := by rw [mul_inv_cancel]
    _ = a ^ (m - n) := mul_one _

theorem zpow_add (a : G) (k l : Int) : a ^ (k + l) = a ^ k * a ^ l := by
  cases k with
  | ofNat m =>
    cases l with
    | ofNat n =>
      have h : Int.ofNat m + Int.ofNat n = Int.ofNat (m + n) := rfl
      rw [h, hpow_z_ofNat, hpow_z_ofNat, hpow_z_ofNat, npow_add]
    | negSucc n =>
      rw [hpow_z_ofNat, hpow_z_negSucc]
      by_cases hle : n + 1 ≤ m
      · have hsum : Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := by
          change (m : Int) + -((n + 1 : Nat) : Int) = ((m - (n + 1) : Nat) : Int)
          omega
        rw [hsum, hpow_z_ofNat, npow_sub_of_le a hle]
      · have hlt : m < n + 1 := by omega
        have hpos : 1 ≤ (n + 1) - m := by omega
        have hsum : Int.ofNat m + Int.negSucc n = Int.negSucc ((n + 1) - m - 1) := by
          change (m : Int) + -((n + 1 : Nat) : Int) = -((((n + 1) - m - 1) + 1 : Nat) : Int)
          omega
        rw [hsum, hpow_z_negSucc]
        have heq : (n + 1) - m - 1 + 1 = (n + 1) - m := Nat.sub_add_cancel hpos
        rw [heq]
        symm
        apply inv_unique
        calc a ^ ((n + 1) - m) * (a ^ m * (a ^ (n + 1))⁻¹)
            = (a ^ ((n + 1) - m) * a ^ m) * (a ^ (n + 1))⁻¹ := by rw [mul_assoc]
          _ = a ^ (((n + 1) - m) + m) * (a ^ (n + 1))⁻¹ := by rw [← npow_add]
          _ = a ^ (n + 1) * (a ^ (n + 1))⁻¹ := by rw [Nat.sub_add_cancel (Nat.le_of_lt hlt)]
          _ = 1 := mul_inv_cancel _
  | negSucc m =>
    cases l with
    | ofNat n =>
      rw [Int.add_comm, mul_comm]
      by_cases hle : m + 1 ≤ n
      · have hsum : Int.ofNat n + Int.negSucc m = Int.ofNat (n - (m + 1)) := by
          change (n : Int) + -((m + 1 : Nat) : Int) = ((n - (m + 1) : Nat) : Int)
          omega
        rw [hsum, hpow_z_ofNat, hpow_z_ofNat, hpow_z_negSucc, npow_sub_of_le a hle]
      · have hlt : n < m + 1 := by omega
        have hpos : 1 ≤ (m + 1) - n := by omega
        have hsum : Int.ofNat n + Int.negSucc m = Int.negSucc ((m + 1) - n - 1) := by
          change (n : Int) + -((m + 1 : Nat) : Int) = -((((m + 1) - n - 1) + 1 : Nat) : Int)
          omega
        rw [hsum, hpow_z_negSucc, hpow_z_ofNat, hpow_z_negSucc]
        have heq : (m + 1) - n - 1 + 1 = (m + 1) - n := Nat.sub_add_cancel hpos
        rw [heq]
        symm
        apply inv_unique
        calc a ^ ((m + 1) - n) * (a ^ n * (a ^ (m + 1))⁻¹)
            = (a ^ ((m + 1) - n) * a ^ n) * (a ^ (m + 1))⁻¹ := by rw [mul_assoc]
          _ = a ^ (((m + 1) - n) + n) * (a ^ (m + 1))⁻¹ := by rw [← npow_add]
          _ = a ^ (m + 1) * (a ^ (m + 1))⁻¹ := by rw [Nat.sub_add_cancel (Nat.le_of_lt hlt)]
          _ = 1 := mul_inv_cancel _
    | negSucc n =>
      have hsum : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        change -((m + 1 : Nat) : Int) + -((n + 1 : Nat) : Int) = -(((m + n + 1) + 1 : Nat) : Int)
        omega
      rw [hsum, hpow_z_negSucc, hpow_z_negSucc, hpow_z_negSucc]
      have hidx : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hidx, npow_add, inv_mul]

theorem mul_zpow (a b : G) (k : Int) : (a * b) ^ k = a ^ k * b ^ k := by
  cases k with
  | ofNat n => rw [hpow_z_ofNat, hpow_z_ofNat, hpow_z_ofNat, mul_npow]
  | negSucc m => rw [hpow_z_negSucc, hpow_z_negSucc, hpow_z_negSucc, mul_npow, inv_mul]

theorem zpow_mul (a : G) (k l : Int) : a ^ (k * l) = (a ^ k) ^ l := by
  cases k with
  | ofNat m =>
    cases l with
    | ofNat n =>
      have h : Int.ofNat m * Int.ofNat n = Int.ofNat (m * n) := rfl
      rw [h, hpow_z_ofNat, hpow_z_ofNat, hpow_z_ofNat, npow_mul]
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        change (m : Int) * -((n + 1 : Nat) : Int) = -((m * (n + 1) : Nat) : Int)
        grind
      rw [h, zpow_neg, hpow_z_ofNat, hpow_z_ofNat, hpow_z_negSucc, npow_mul]
  | negSucc m =>
    cases l with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        change -((m + 1 : Nat) : Int) * (n : Int) = -(((m + 1) * n : Nat) : Int)
        grind
      rw [h, zpow_neg, hpow_z_ofNat, hpow_z_negSucc, hpow_z_ofNat, inv_npow, npow_mul]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        change -((m + 1 : Nat) : Int) * -((n + 1 : Nat) : Int) = (((m + 1) * (n + 1) : Nat) : Int)
        grind
      rw [h, hpow_z_ofNat, hpow_z_negSucc, hpow_z_negSucc, inv_npow, inv_inv, npow_mul]

theorem zpow_nat_comm (a : G) (k : Int) (n : Nat) : (a ^ k) ^ n = (a ^ n) ^ k := by
  rw [← hpow_z_cast (a ^ k) n, ← zpow_mul, Int.mul_comm, zpow_mul, hpow_z_cast]

theorem zpow_nat_mul_right (a : G) (k : Int) (n : Nat) : (a ^ k) ^ n = a ^ (k * (n : Int)) := by
  rw [← hpow_z_cast (a ^ k) n, ← zpow_mul]

theorem npow_zpow (a : G) (n : Nat) (k : Int) : (a ^ n) ^ k = a ^ (k * (n : Int)) := by
  rw [← hpow_z_cast a n, ← zpow_mul, Int.mul_comm]

theorem npow_zpow_mul_cast (a : G) (m n : Nat) (k : Int) :
    (a ^ (m * n)) ^ k = a ^ (k * ((m : Int) * (n : Int))) := by
  rw [npow_zpow, Int.natCast_mul]

theorem npow_comm_exponents (a : G) (m n : Nat) : (a ^ m) ^ n = (a ^ n) ^ m := by
  rw [← npow_mul, Nat.mul_comm, npow_mul]

/-- Finite product of a list of elements in `G`. -/
def prodList : List G → G
  | [] => 1
  | x :: xs => x * prodList xs

end CommUnitGroup

abbrev SignerList (G : Type) := List (G × G × Nat)

/-- Aggregate signature `∏ u_i^{r * a_i}` for a signer list `(u_i, pk_i, a_i)`. -/
def aggSig {G : Type} (p : Nat × SignerList G) [CommUnitGroup G] : G :=
  CommUnitGroup.prodList (p.2.map (fun s ↦ s.1 ^ (p.1 * s.2.2)))

/-- Aggregate public key `∏ pk_i^{a_i}` for a signer list `(u_i, pk_i, a_i)`. -/
def aggPk {G : Type} (signers : SignerList G) [CommUnitGroup G] : G :=
  CommUnitGroup.prodList (signers.map (fun s ↦ s.2.1 ^ s.2.2))

/-- Predicate asserting every signer's period key satisfies `u_i^{e} = pk_i`. -/
def ValidRoots {G : Type} (p : Nat × SignerList G) [CommUnitGroup G] : Prop :=
  ∀ s ∈ p.2, s.1 ^ p.1 = s.2.1

/-- Unblinded GQ signature existence (`R = 1`): `∃ σ, σ^e = 1 * pk^r`. -/
def HasUnblindedSig {G : Type} (p : G × Nat × Nat) [CommUnitGroup G] : Prop :=
  ∃ σ : G, σ ^ p.2.2 = 1 * p.1 ^ p.2.1

/-- Existence of an `e`-th RSA root of `pk`: `∃ w, w^e = pk`. -/
def HasRSARoot {G : Type} (p : G × Nat) [CommUnitGroup G] : Prop :=
  ∃ w : G, w ^ p.2 = p.1

/-! ### Concrete Unit Group `(ℤ/Nℤ)^*` for Every Modulus `N ≥ 2` -/

/-- Elements of the multiplicative unit group `(ℤ/Nℤ)^*`. -/
structure ZModUnit (N : Nat) where
  val : Nat
  lt : val < N
  coprime : Nat.gcd val N = 1

theorem ZModUnit.ext {N : Nat} {a b : ZModUnit N} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

def zmodUnitOne (N : Nat) (hN : 2 ≤ N) : ZModUnit N :=
  ⟨1, by omega, by simp⟩

def zmodUnitMul {N : Nat} (a b : ZModUnit N) : ZModUnit N :=
  ⟨(a.val * b.val) % N,
   Nat.mod_lt _ (by have := a.lt; omega),
   by
     have h1 : Nat.gcd ((a.val * b.val) % N) N = Nat.gcd (a.val * b.val) N := by
       rw [← Nat.gcd_rec, Nat.gcd_comm]
     rw [h1]
     exact Nat.Coprime.mul_left a.coprime b.coprime⟩

def zmodUnitInv {N : Nat} (hN : 2 ≤ N) (a : ZModUnit N) : ZModUnit N :=
  let u : Int := (extGcd a.val N).2.1
  let invVal : Nat := ((u % (N : Int) + (N : Int)) % (N : Int)).toNat
  have hNpos : (0 : Int) < (N : Int) := by omega
  have hmod_nonneg : 0 ≤ (u % (N : Int) + (N : Int)) % (N : Int) := Int.emod_nonneg _ (by omega)
  have hmod_lt : (u % (N : Int) + (N : Int)) % (N : Int) < (N : Int) := Int.emod_lt_of_pos _ hNpos
  have hinv_lt : invVal < N := by
    dsimp only [invVal]
    omega
  have hinv_cast : (invVal : Int) = (u % (N : Int) + (N : Int)) % (N : Int) :=
    Int.toNat_of_nonneg hmod_nonneg
  have hbez : u * (a.val : Int) + (extGcd a.val N).2.2 * (N : Int) = 1 := by
    have h := extGcd_bezout_aux a.val N
    rw [a.coprime] at h
    exact h
  have hprod_mod : (invVal * a.val) % N = 1 := by
    have hint : ((invVal * a.val : Nat) : Int) % (N : Int) = 1 := by
      have h1 : (invVal : Int) % (N : Int) = u % (N : Int) := by
        rw [hinv_cast]; simp
      have h2 : ((invVal * a.val : Nat) : Int) % (N : Int) =
          (u * (a.val : Int)) % (N : Int) := by
        rw [Int.natCast_mul, Int.mul_emod, h1, ← Int.mul_emod]
      rw [h2]
      have h3 : u * (a.val : Int) = 1 - (extGcd a.val N).2.2 * (N : Int) := by omega
      rw [h3]
      have h4 : (1 - (extGcd a.val N).2.2 * (N : Int)) % (N : Int) = (1 : Int) % (N : Int) := by
        have : 1 - (extGcd a.val N).2.2 * (N : Int) = 1 + (-(extGcd a.val N).2.2) * (N : Int) := by
          grind
        rw [this, Int.add_mul_emod_self_right]
      rw [h4]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hcast : (((invVal * a.val) % N : Nat) : Int) = (1 : Int) := by
      rw [Int.natCast_emod]
      exact hint
    exact Int.ofNat.inj hcast
  have hcop : Nat.gcd invVal N = 1 := by
    have hd : Nat.gcd invVal N ∣ (invVal * a.val) % N := by
      have h_mul : Nat.gcd invVal N ∣ invVal * a.val :=
        Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left invVal N) a.val
      have h_N : Nat.gcd invVal N ∣ N := Nat.gcd_dvd_right invVal N
      have hdiv : invVal * a.val = N * ((invVal * a.val) / N) + (invVal * a.val) % N :=
        (Nat.div_add_mod (invVal * a.val) N).symm
      have h_qN : Nat.gcd invVal N ∣ N * ((invVal * a.val) / N) :=
        Nat.dvd_mul_right_of_dvd h_N _
      rw [hdiv] at h_mul
      exact (Nat.dvd_add_right h_qN).mp h_mul
    rw [hprod_mod] at hd
    exact Nat.dvd_one.mp hd
  ⟨invVal, hinv_lt, hcop⟩

def zmodUnitNPow {N : Nat} (hN : 2 ≤ N) (a : ZModUnit N) : Nat → ZModUnit N
  | 0 => zmodUnitOne N hN
  | n + 1 => zmodUnitMul (zmodUnitNPow hN a n) a

def zmodUnitZPow {N : Nat} (hN : 2 ≤ N) (a : ZModUnit N) : Int → ZModUnit N
  | Int.ofNat n => zmodUnitNPow hN a n
  | Int.negSucc n => zmodUnitInv hN (zmodUnitNPow hN a (n + 1))

/-- Every modulus `N ≥ 2` equips `(ℤ/Nℤ)^*` with a constructive `CommUnitGroup` structure. -/
@[instance_reducible]
def zmodUnitGroup (N : Nat) (hN : 2 ≤ N) : CommUnitGroup (ZModUnit N) :=
  { toMul := ⟨zmodUnitMul⟩
    toOne := ⟨zmodUnitOne N hN⟩
    toInv := ⟨zmodUnitInv hN⟩
    npow := zmodUnitNPow hN
    zpow := zmodUnitZPow hN
    mul_assoc := fun a b c ↦ by
      apply ZModUnit.ext
      change ((a.val * b.val) % N * c.val) % N = (a.val * ((b.val * c.val) % N)) % N
      rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
    mul_comm := fun a b ↦ by
      apply ZModUnit.ext
      change (a.val * b.val) % N = (b.val * a.val) % N
      rw [Nat.mul_comm]
    one_mul := fun a ↦ by
      apply ZModUnit.ext
      change (1 * a.val) % N = a.val
      rw [Nat.one_mul, Nat.mod_eq_of_lt a.lt]
    inv_mul_cancel := fun a ↦ by
      apply ZModUnit.ext
      change ((zmodUnitInv hN a).val * a.val) % N = 1
      dsimp only [zmodUnitInv]
      let u : Int := (extGcd a.val N).2.1
      let invVal : Nat := ((u % (N : Int) + (N : Int)) % (N : Int)).toNat
      have hNpos : (0 : Int) < (N : Int) := by omega
      have hmod_nonneg : 0 ≤ (u % (N : Int) + (N : Int)) % (N : Int) := Int.emod_nonneg _ (by omega)
      have hinv_cast : (invVal : Int) = (u % (N : Int) + (N : Int)) % (N : Int) :=
        Int.toNat_of_nonneg hmod_nonneg
      have hbez : u * (a.val : Int) + (extGcd a.val N).2.2 * (N : Int) = 1 := by
        have h := extGcd_bezout_aux a.val N
        rw [a.coprime] at h
        exact h
      have hint : ((invVal * a.val : Nat) : Int) % (N : Int) = 1 := by
        have h1 : (invVal : Int) % (N : Int) = u % (N : Int) := by
          rw [hinv_cast]; simp
        have h2 : ((invVal * a.val : Nat) : Int) % (N : Int) =
            (u * (a.val : Int)) % (N : Int) := by
          rw [Int.natCast_mul, Int.mul_emod, h1, ← Int.mul_emod]
        rw [h2]
        have h3 : u * (a.val : Int) = 1 - (extGcd a.val N).2.2 * (N : Int) := by omega
        rw [h3]
        have h4 : (1 - (extGcd a.val N).2.2 * (N : Int)) % (N : Int) = (1 : Int) % (N : Int) := by
          have : 1 - (extGcd a.val N).2.2 * (N : Int) = 1 + (-(extGcd a.val N).2.2) * (N : Int) := by
            grind
          rw [this, Int.add_mul_emod_self_right]
        rw [h4]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have hcast : (((invVal * a.val) % N : Nat) : Int) = (1 : Int) := by
        rw [Int.natCast_emod]
        exact hint
      exact Int.ofNat.inj hcast
    npow_zero := fun _ ↦ rfl
    npow_succ := fun _ _ ↦ rfl
    zpow_ofNat := fun _ _ ↦ rfl
    zpow_negSucc := fun _ _ ↦ rfl }

private theorem multisig_verify_aux {G : Type} [CommUnitGroup G]
    (e r : Nat) (signers : SignerList G)
    (hroots : ValidRoots (e, signers)) :
    (aggSig (r, signers)) ^ e = (aggPk signers) ^ r := by
  induction signers with
  | nil =>
    simp [aggSig, aggPk, CommUnitGroup.prodList, CommUnitGroup.one_npow]
  | cons hd tl ih =>
    have hhd : hd.1 ^ e = hd.2.1 := hroots hd (by simp)
    have htl : ValidRoots (e, tl) := fun s hs ↦ hroots s (by simp [hs])
    have ih' := ih htl
    simp only [aggSig, aggPk, List.map_cons,
      CommUnitGroup.prodList, CommUnitGroup.mul_npow] at ih' ⊢
    rw [ih']
    congr 1
    rw [← CommUnitGroup.npow_mul, ← CommUnitGroup.npow_mul, ← hhd, ← CommUnitGroup.npow_mul]
    have hexp : r * hd.2.2 * e = e * (hd.2.2 * r) := by grind
    rw [hexp]

/-! ## Natural Lean Theorems and Proofs for Pixel+ -/

Lemma "Bézout's Identity for Coprime Natural Numbers".
  Let a, b : ℕ.
  Assume that gcd(a, b) = 1.
  Then there exist γ, β : ℤ such that γ · a + β · b = 1.  [bezout_of_coprime]

Proof.
  Let γ = bezoutLeft(a, b) and let β = bezoutRight(a, b).
  We know that γ · a + β · b = gcd(a, b) by [exact extGcd_bezout_aux a b].
  Since gcd(a, b) = 1, it follows that γ · a + β · b = 1.
  Therefore there exist γ, β : ℤ such that γ · a + β · b = 1.

Lemma "Coprimality Below a Prime Exponent".
  Let r, e : ℕ.
  Assume that e is prime.
  Assume that e ∤ r.
  Then gcd(r, e) = 1.  [coprime_of_prime_not_dvd]

Proof.
  Let d = gcd(r, e).
  We know that d | e by [exact Nat.gcd_dvd_right r e].
  Also we know that d | r by [exact Nat.gcd_dvd_left r e].
  Since e is prime and d | e, either d = 1 or d = e by [exact ‹IsPrime e›.2 d (Nat.gcd_dvd_right r e)].
  If d = e then e | r, which is a contradiction.
  Hence d ≠ e, so d = 1.
  Therefore gcd(r, e) = 1.

Lemma "Pixel+ Challenge Coprimality".
  Let lam, r, e : ℕ.
  Assume that e is prime.
  Assume that 0 < r.
  Assume that r < 2 ^ lam.
  Assume that 2 ^ lam ≤ e.
  Then gcd(r, e) = 1.  [pixelplus_challenge_coprime]

Proof.
  We see that r < e by [exact Nat.lt_of_lt_of_le ‹r < 2 ^ lam› ‹2 ^ lam ≤ e›].
  If e | r then e ≤ r by [exact Nat.le_of_dvd (by omega) ‹e ∣ r›], which is a contradiction.
  Hence e ∤ r.
  Therefore gcd(r, e) = 1 by coprime_of_prime_not_dvd.

Lemma "Necessity of Negative Bézout Exponents".
  Let r, e : ℕ.
  Let γ, β : ℤ.
  Assume that 2 ≤ r.
  Assume that 2 ≤ e.
  Assume that γ · r + β · e = 1.
  Then γ < 0 or β < 0.  [bezout_requires_negative_exponent]

Proof.
  Case 1: γ < 0.
    Then γ < 0 or β < 0.
  Case 2: γ = 0.
    Then β · e = 1 by [grind].
    Suppose that β ≥ 0.
    Then β · e = 0 or 2 ≤ β · e by [exact int_mul_zero_or_ge_two (by grind) (by grind)], which is a contradiction.
    Hence β < 0, so γ < 0 or β < 0.
  Case 3: γ ≥ 1.
    Then 2 ≤ γ · r by [exact int_mul_nonneg_ge_two (by grind) (by grind)].
    Suppose that β ≥ 0.
    Then 0 ≤ β · e by [exact Int.mul_nonneg (by grind) (by grind)].
    Hence 2 ≤ γ · r + β · e by [grind], which is a contradiction.
    Thus β < 0, so γ < 0 or β < 0.
  In all cases γ < 0 or β < 0.

Lemma "Unit Closure of Pixel+ Verification Modulo N".
  Let N, s, apk, e, r : ℕ.
  Assume that 1 ≤ e.
  Assume that gcd(apk, N) = 1.
  Assume that (s ^ e) % N = (apk ^ r) % N.
  Then gcd(s, N) = 1.  [unit_of_verify_eq]

Proof.
  Let d = gcd(s, N).
  We know that d | s by [exact Nat.gcd_dvd_left s N].
  Also we know that d | N by [exact Nat.gcd_dvd_right s N].
  Since 1 ≤ e and d | s, we deduce that d | (s ^ e) by [exact dvd_pow_of_pos ‹1 ≤ e› ‹d ∣ s›].
  Because (s ^ e) % N = (apk ^ r) % N and d | N, it follows that d | (apk ^ r) by [exact dvd_mod_of_dvd_mod_eq ‹(s ^ e) % N = (apk ^ r) % N› ‹d ∣ N› ‹d ∣ s ^ e›].
  Since gcd(apk, N) = 1, we have gcd(apk ^ r, N) = 1 by [exact gcd_pow_left_eq_one ‹gcd (apk, N) = 1› r].
  Because d | (apk ^ r) and d | N, we deduce that d | gcd(apk ^ r, N) by [exact Nat.dvd_gcd ‹d ∣ apk ^ r› ‹d ∣ N›].
  Hence d | 1, so d = 1 by [exact Nat.dvd_one.mp ‹d ∣ 1›].
  Therefore gcd(s, N) = 1.

section GroupTheorems

open CommUnitGroup

variable {G : Type} [CommUnitGroup G]

Theorem "Shamir's Trick Root Extraction".
  Let σ, apk : G.
  Let r, e : ℕ.
  Let γ, β : ℤ.
  Assume that σ ^ e = apk ^ r.
  Assume that γ · r + β · e = 1.
  Then (σ ^ γ · apk ^ β) ^ e = apk.  [shamir_root_extraction]

Proof.
  Note that
    (σ ^ γ · apk ^ β) ^ e
      = (σ ^ γ) ^ e · (apk ^ β) ^ e by [rw [mul_npow]]
      = (σ ^ e) ^ γ · apk ^ (β · e) by [rw [zpow_nat_comm, zpow_nat_mul_right]]
      = (apk ^ r) ^ γ · apk ^ (β · e) by [rw [‹σ ^ e = apk ^ r›]]
      = apk ^ (γ · r) · apk ^ (β · e) by [rw [npow_zpow]]
      = apk ^ (γ · r + β · e) by [rw [← zpow_add]]
      = apk by [rw [‹γ * (r : Int) + β * (e : Int) = 1›, zpow_one]].
  Therefore (σ ^ γ · apk ^ β) ^ e = apk.

Lemma "Multi-Signer Pixel+ Aggregate Verification".
  Let e, r : ℕ.
  Let signers : SignerList(G).
  Assume that ValidRoots(e, signers) is true.
  Then (aggSig(r, signers)) ^ e = (aggPk(signers)) ^ r.  [multisig_verify_correctness]

Proof.
  We deduce that (aggSig(r, signers)) ^ e = (aggPk(signers)) ^ r by [exact multisig_verify_aux e r signers ‹ValidRoots (e, signers)›].

Theorem "Pixel+ Single-Signer and Arbitrary-Committee Forgery Validity".
  Let σ, apk : G.
  Let r, e, r' : ℕ.
  Assume that σ ^ e = apk ^ r.
  Assume that gcd(r, e) = 1.
  Then there exists w : G such that w ^ e = apk and (w ^ r') ^ e = apk ^ r'.  [forgery_validity]

Proof.
  Since gcd(r, e) = 1, by bezout_of_coprime there exist γ, β : ℤ such that γ · r + β · e = 1.
  By shamir_root_extraction we deduce that (σ ^ γ · apk ^ β) ^ e = apk.
  Then
    ((σ ^ γ · apk ^ β) ^ r') ^ e
      = ((σ ^ γ · apk ^ β) ^ e) ^ r' by [rw [npow_comm_exponents]]
      = apk ^ r' by [rw [‹(σ ^ γ * apk ^ β) ^ e = apk›]].
  Therefore there exists w : G such that w ^ e = apk and (w ^ r') ^ e = apk ^ r' by [exact ⟨σ ^ γ * apk ^ β, ‹(σ ^ γ * apk ^ β) ^ e = apk›, ‹((σ ^ γ * apk ^ β) ^ r') ^ e = apk ^ r'›⟩].

Theorem "Deterministic Probability-1 Pixel+ Forgery (Standard Model)".
  Let apk : G.
  Let e, r, r' : ℕ.
  Assume that e is prime.
  Then either (apk ^ (r / e)) ^ e = apk ^ r, or for every σ : G, σ ^ e = apk ^ r implies there exists σ' : G such that σ' ^ e = apk ^ r'.  [deterministic_prob_one_forgery]

Proof.
  Case 1: e | r.
    Then (r / e) · e = r by [exact Nat.div_mul_cancel ‹e ∣ r›].
    Hence
      (apk ^ (r / e)) ^ e
        = apk ^ ((r / e) · e) by [rw [← npow_mul]]
        = apk ^ r by [rw [‹r / e * e = r›]].
  Case 2: e ∤ r.
    Since e is prime and e ∤ r, it follows by coprime_of_prime_not_dvd that gcd(r, e) = 1.
    Then for every σ : G, σ ^ e = apk ^ r implies there exists σ' : G such that σ' ^ e = apk ^ r' by [exact fun σ hσ ↦ let ⟨w, _, hforg⟩ := forgery_validity σ apk r e r' hσ ‹gcd (r, e) = 1›; ⟨w ^ r', hforg⟩].
  In all cases either (apk ^ (r / e)) ^ e = apk ^ r, or for every σ : G, σ ^ e = apk ^ r implies there exists σ' : G such that σ' ^ e = apk ^ r'.

Theorem "Period-Key Recovery from an Individual Signature".
  Let u, pk, σ : G.
  Let e, r, a : ℕ.
  Assume that e is prime.
  Assume that e ∤ r.
  Assume that e ∤ a.
  Assume that u ^ e = pk.
  Assume that σ = u ^ (r · a).
  Then gcd(r · a, e) = 1 and there exist γ, β : ℤ such that σ ^ γ · pk ^ β = u.  [individual_period_key_recovery]

Proof.
  Since e is prime and e ∤ r and e ∤ a, we deduce that e ∤ (r · a) by [exact prime_not_dvd_mul ‹IsPrime e› ‹¬e ∣ r› ‹¬e ∣ a›].
  Hence by coprime_of_prime_not_dvd we have gcd(r · a, e) = 1.
  By bezout_of_coprime there exist γ, β : ℤ such that γ · (r · a) + β · e = 1.
  Observe that
    σ ^ γ · pk ^ β
      = (u ^ (r · a)) ^ γ · (u ^ e) ^ β by [rw [‹σ = u ^ (r * a)›, ‹u ^ e = pk›]]
      = u ^ (γ · (r · a)) · u ^ (β · e) by [rw [npow_zpow_mul_cast, npow_zpow]]
      = u ^ (γ · (r · a) + β · e) by [rw [← zpow_add]]
      = u by [rw [‹γ * ((r : Int) * (a : Int)) + β * (e : Int) = 1›, zpow_one]].
  Therefore gcd(r · a, e) = 1 and there exist γ, β : ℤ such that σ ^ γ · pk ^ β = u.

Corollary "Cross-Committee Forgery from a Recovered Period Key".
  Let u, pk : G.
  Let e, r', a' : ℕ.
  Assume that u ^ e = pk.
  Then (u ^ (r' · a')) ^ e = pk ^ (r' · a').  [cross_committee_forgery]

Proof.
  Note that
    (u ^ (r' · a')) ^ e
      = (u ^ e) ^ (r' · a') by [rw [npow_comm_exponents]]
      = pk ^ (r' · a') by [rw [‹u ^ e = pk›]].

Theorem "Failure of Wei et al. Theorem 1 (Unblinded GQ Signing Equivalence)".
  Let pk : G.
  Let r, e : ℕ.
  Assume that gcd(r, e) = 1.
  Then HasUnblindedSig(pk, (r, e)) is true iff HasRSARoot(pk, e) is true.  [wei_thm1_unblinded_gq_equivalence]

Proof.
  Assume that HasUnblindedSig(pk, (r, e)) is true.
  Then there exists σ : G such that σ ^ e = 1 · pk ^ r by [exact ‹HasUnblindedSig (pk, r, e)›].
  Hence σ ^ e = pk ^ r by [simpa [one_mul] using ‹σ ^ e = 1 * pk ^ r›].
  Since gcd(r, e) = 1, by bezout_of_coprime there exist γ, β : ℤ such that γ · r + β · e = 1.
  By shamir_root_extraction we deduce that (σ ^ γ · pk ^ β) ^ e = pk.
  Therefore HasRSARoot(pk, e) is true by [exact ⟨σ ^ γ * pk ^ β, ‹(σ ^ γ * pk ^ β) ^ e = pk›⟩].

  Conversely, assume that HasRSARoot(pk, e) is true.
  Then there exists w : G such that w ^ e = pk by [exact ‹HasRSARoot (pk, e)›].
  Note that
    (w ^ r) ^ e
      = (w ^ e) ^ r by [rw [npow_comm_exponents]]
      = pk ^ r by [rw [‹w ^ e = pk›]]
      = 1 · pk ^ r by [rw [one_mul]].
  Therefore HasUnblindedSig(pk, (r, e)) is true by [exact ⟨w ^ r, ‹(w ^ r) ^ e = 1 * pk ^ r›⟩].

end GroupTheorems

/-- Unit group `(ℤ/(N + 2)ℤ)^*` covering every modulus `M = N + 2 ≥ 2`. -/
abbrev UnitMod (N : Nat) := ZModUnit (N + 2)

instance (N : Nat) : CommUnitGroup (UnitMod N) :=
  zmodUnitGroup (N + 2) (by omega)

Theorem "End-to-End Pixel+ Forgery in the Unit Group (ℤ/(N + 2)ℤ)^*".
  Let N : ℕ.
  Let σ, apk : UnitMod(N).
  Let lam, r, e, r' : ℕ.
  Assume that e is prime.
  Assume that 0 < r.
  Assume that r < 2 ^ lam.
  Assume that 2 ^ lam ≤ e.
  Assume that σ ^ e = apk ^ r.
  Then there exists w : UnitMod(N) such that w ^ e = apk and (w ^ r') ^ e = apk ^ r'.  [pixelplus_zmod_forgery_end_to_end]

Proof.
  By pixelplus_challenge_coprime we deduce that gcd(r, e) = 1.
  Then by forgery_validity there exists w : UnitMod(N) such that w ^ e = apk and (w ^ r') ^ e = apk ^ r'.

private theorem six_mul_mod15_mod3 (y : Nat) : ((6 * y) % 15) % 3 = 0 := by
  rw [Nat.mod_mod_of_dvd (6 * y) (by decide : 3 ∣ 15)]
  omega

Lemma "Non-Invertibility of 6 Modulo 15".
  Let y : ℕ.
  Then (6 · y) % 15 ≠ 1.  [six_not_unit_mod_15]

Proof.
  Suppose that (6 · y) % 15 = 1.
  Observe that ((6 · y) % 15) % 3 = 0 by six_mul_mod15_mod3.
  Also ((6 · y) % 15) % 3 = 1 % 3, which is a contradiction.

Theorem "Counterexample: Non-Unit Public Key in ℤ/15ℤ Breaks Modular Inversion".
  (6 ^ 5) % 15 = (6 ^ 3) % 15 and gcd(3, 5) = 1 and (-1) · 5 + 2 · 3 = 1 and for all y : ℕ, (6 · y) % 15 ≠ 1.  [counterexample_non_unit_mod_15]

Proof.
  First, (6 ^ 5) % 15 = (6 ^ 3) % 15 by [decide].
  Second, gcd(3, 5) = 1 by [decide].
  Also (-1) · 5 + 2 · 3 = 1 by [decide].
  By six_not_unit_mod_15 we know that (6 · y) % 15 ≠ 1 for all y : ℕ.
  Therefore (6 ^ 5) % 15 = (6 ^ 3) % 15 and gcd(3, 5) = 1 and (-1) · 5 + 2 · 3 = 1 and for all y : ℕ, (6 · y) % 15 ≠ 1.

end PixelPlus

/-! ## Axiom Verification -/
#print axioms PixelPlus.bezout_of_coprime
#print axioms PixelPlus.coprime_of_prime_not_dvd
#print axioms PixelPlus.pixelplus_challenge_coprime
#print axioms PixelPlus.bezout_requires_negative_exponent
#print axioms PixelPlus.unit_of_verify_eq
#print axioms PixelPlus.shamir_root_extraction
#print axioms PixelPlus.multisig_verify_correctness
#print axioms PixelPlus.forgery_validity
#print axioms PixelPlus.deterministic_prob_one_forgery
#print axioms PixelPlus.individual_period_key_recovery
#print axioms PixelPlus.cross_committee_forgery
#print axioms PixelPlus.wei_thm1_unblinded_gq_equivalence
#print axioms PixelPlus.pixelplus_zmod_forgery_end_to_end
#print axioms PixelPlus.six_not_unit_mod_15
#print axioms PixelPlus.counterexample_non_unit_mod_15
