/-
  RepairedPixelPP.lean
  Machine-checked formalization of Section 2.3 (wBDHI*_3 vs BDHE*_3), Section 4.3–4.4,
  and Appendix A of "Cryptanalysis of Pixel+ and Pixel++" (Cryptanalysis-of-Pixel+.tex):
    - Concrete finite prime field `Fin p` (`ℤ_p`) implementing `Lean.Grind.Field`
    - Abstract Type-3 prime-order bilinear pairing model & canonical model
    - Repaired Pixel++ synchronization agreement (order-independent history -> identical ω)
    - Repaired Pixel++ single-signer and multi-signer correctness (Section 4.4.1, Eqs. 33–39)
    - Appendix A reduction to `2-wBDHI*_3`:
        * Setup parameter bijection & PoP validity (Eqs. 42–43)
        * Key identity `F(b, c)` and `h^{x*}` (Eq. 44)
        * Simulated key components at `l ≠ l*` (Eq. 46) & randomness bijection
        * Collapsed real signature (Eq. 47) & simulated signing at `l' = l*` (Eq. 49) & bijection
        * Proof-of-possession extraction `h^{x_i} = π_i^{1/τ_i}` (L1001–1004, valid even if h = 1)
        * Forged `σ̂_1` structure (Eq. 51) & final `e(g1, g2)^{γ α^3}` extraction (L1018–1036)
    - Missing-hypothesis & edge-case audit theorems:
        * Duplicate `pk*` multiplicity counterexample (literal L1034 fails for multiset `[pk*, pk*]`)
        * Generalized multiplicity-`m` extraction fix
        * `p = 2` empty-domain theorem (implicit hypothesis `p ≥ 3` for `ℤ_p^* \ {b*}`)
        * Corruption abort-free invariant (L1084–1088)
    - Probability & advantage bounds:
        * Exact total variation distance `TVD(Unif(n), Unif(n-1)) = 1/n` (Items 1–4, L1064–1067)
        * Exact Appendix A `δ` inequality (L1078–1079, strict `<` for `p ≥ 2`)
        * Exact advantage-chain inequality (Eq. 58, L1094–1098)
        * `2-wBDHI*_3` -> `2-BDHE*_3` solver lifting (Section 2.3, L170–171)
  Standalone Lean 4.36.0 — zero external dependencies, zero sorry, standard axioms only.
-/

namespace RepairedPixelPP

open Lean.Grind

/-! ### 1. Concrete Prime Field `Fin p` (`ℤ_p`) as a `Lean.Grind.Field` -/

/-- Elementary primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Extended Euclidean algorithm for modular inverses in `ℤ_p`. -/
def extGcd (a b : Nat) : Nat × Int × Int :=
  if h : b = 0 then
    (a, 1, 0)
  else
    have _ : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero h)
    let (g, u, v) := extGcd b (a % b)
    (g, v, u - ((a / b : Nat) : Int) * v)
termination_by b

private theorem extGcd_bezout (a b : Nat) :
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
      rw [hdiv]; grind
    exact hstep
termination_by b

private theorem coprime_of_pos_lt_prime {a p : Nat} (hp : IsPrime p) (ha0 : 0 < a) (hap : a < p) :
    Nat.gcd a p = 1 := by
  have hdvd_p : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  have hdvd_a : Nat.gcd a p ∣ a := Nat.gcd_dvd_left a p
  rcases hp.2 (Nat.gcd a p) hdvd_p with h1 | h2
  · exact h1
  · rw [h2] at hdvd_a
    have hle : p ≤ a := Nat.le_of_dvd ha0 hdvd_a
    omega

/-- Modular inverse in `Fin p` (returns `0` for `0`, exact modular inverse otherwise). -/
def finInv {p : Nat} (hp : 2 ≤ p) (a : Fin p) : Fin p :=
  if a.val = 0 then
    ⟨0, by omega⟩
  else
    let u := (extGcd a.val p).2.1
    let v := (u % (p : Int) + (p : Int)) % (p : Int)
    have hppos : (0 : Int) < (p : Int) := by omega
    have hv_nonneg : 0 ≤ v := Int.emod_nonneg _ (by omega)
    have hv_lt : v < (p : Int) := Int.emod_lt_of_pos _ hppos
    ⟨v.toNat, by omega⟩

private theorem finInv_mul_cancel {p : Nat} (hp : IsPrime p) (a : Fin p) (ha : a.val ≠ 0) :
    (a.val * (finInv hp.1 a).val) % p = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hcop : Nat.gcd a.val p = 1 := coprime_of_pos_lt_prime hp (Nat.pos_of_ne_zero ha) a.isLt
  unfold finInv
  simp only [ha, ↓reduceIte]
  let u := (extGcd a.val p).2.1
  let v := (u % (p : Int) + (p : Int)) % (p : Int)
  have hbez := extGcd_bezout a.val p
  rw [hcop] at hbez
  have hv_nonneg : 0 ≤ v := Int.emod_nonneg _ (by omega)
  have hvNat_eq : (v.toNat : Int) = v := Int.toNat_of_nonneg hv_nonneg
  have hu_mod : v % (p : Int) = u % (p : Int) := by
    simp only [v]
    rw [Int.emod_emod, Int.add_emod_right, Int.emod_emod]
  have h1 : (u * (a.val : Int)) % (p : Int) = 1 % (p : Int) := by
    have h2 : u * (a.val : Int) = 1 + (-(extGcd a.val p).2.2) * (p : Int) := by
      have : u = (extGcd a.val p).2.1 := rfl
      grind
    rw [h2, Int.add_mul_emod_self_right]
  have h3 : (v * (a.val : Int)) % (p : Int) = ((v % (p : Int)) * ((a.val : Int) % (p : Int))) % (p : Int) :=
    Int.mul_emod v (a.val : Int) (p : Int)
  have h4 : (u * (a.val : Int)) % (p : Int) = ((u % (p : Int)) * ((a.val : Int) % (p : Int))) % (p : Int) :=
    Int.mul_emod u (a.val : Int) (p : Int)
  have hmul_mod : ((v.toNat : Int) * (a.val : Int)) % (p : Int) = 1 := by
    rw [hvNat_eq, h3, hu_mod, ← h4, h1]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hcast : (((v.toNat * a.val) % p : Nat) : Int) = ((v.toNat : Int) * (a.val : Int)) % (p : Int) := by
    rw [Int.natCast_emod, Int.natCast_mul]
  rw [hmul_mod] at hcast
  rw [Nat.mul_comm]
  exact Int.ofNat.inj hcast

private def finNpow {p : Nat} [NeZero p] (a : Fin p) : Nat → Fin p
  | 0 => 1
  | n + 1 => finNpow a n * a

private def finZpow {p : Nat} (hp : 2 ≤ p) [NeZero p] (a : Fin p) : Int → Fin p
  | Int.ofNat n => finNpow a n
  | Int.negSucc n => finInv hp (finNpow a (n + 1))

/-- Constructive `Lean.Grind.Field` instance on `Fin p` (`ℤ_p`) for every prime `p`. -/
@[instance_reducible]
def primeFinField (p : Nat) (hp : IsPrime p) : Field (Fin p) :=
  letI : NeZero p := ⟨by have := hp.1; omega⟩
  letI : CommRing (Fin p) := Lean.Grind.Fin.instCommRingFinOfNeZeroNat p
  letI : Inv (Fin p) := ⟨finInv hp.1⟩
  letI : Div (Fin p) := ⟨fun a b ↦ a * finInv hp.1 b⟩
  letI : HPow (Fin p) Int (Fin p) := ⟨finZpow hp.1⟩
  have hp2 : 2 ≤ p := hp.1
  have h1val : (1 : Fin p).val = 1 := Nat.mod_eq_of_lt (show (1 : Nat) < p by omega)
  have h0val : (0 : Fin p).val = 0 := Nat.zero_mod p
  have hinv_inv : ∀ a : Fin p, finInv hp.1 (finInv hp.1 a) = a := by
    intro a
    by_cases ha : a.val = 0
    · apply Fin.ext
      show (finInv hp.1 (finInv hp.1 a)).val = a.val
      simp [finInv, ha]
    · have h1 := finInv_mul_cancel hp a ha
      have hb_ne : (finInv hp.1 a).val ≠ 0 := by
        intro hb0
        rw [hb0, Nat.mul_zero, Nat.zero_mod] at h1
        omega
      have h2 := finInv_mul_cancel hp (finInv hp.1 a) hb_ne
      apply Fin.ext
      have hmul : (((finInv hp.1 (finInv hp.1 a)).val * (finInv hp.1 a).val) * a.val) % p =
                  ((finInv hp.1 (finInv hp.1 a)).val * ((finInv hp.1 a).val * a.val)) % p := by
        rw [Nat.mul_assoc]
      rw [Nat.mul_mod, Nat.mul_comm (finInv hp.1 (finInv hp.1 a)).val, h2, Nat.one_mul,
          Nat.mod_mod, Nat.mod_eq_of_lt a.isLt] at hmul
      rw [Nat.mul_mod, Nat.mul_comm (finInv hp.1 a).val, h1, Nat.mul_one,
          Nat.mod_mod, Nat.mod_eq_of_lt (finInv hp.1 (finInv hp.1 a)).isLt] at hmul
      exact hmul.symm
  { toCommRing := inferInstance
    div_eq_mul_inv := fun _ _ ↦ rfl
    zero_ne_one := by
      intro h
      have hv := congrArg Fin.val h
      rw [h0val, h1val] at hv
      omega
    inv_zero := by
      apply Fin.ext
      show (finInv hp.1 (0 : Fin p)).val = (0 : Fin p).val
      simp [finInv]
    mul_inv_cancel := by
      intro a ha
      have ha_ne : a.val ≠ 0 := by
        intro h0
        apply ha
        apply Fin.ext
        rw [h0, h0val]
      apply Fin.ext
      show (a.val * (finInv hp.1 a).val) % p = (1 : Fin p).val
      rw [finInv_mul_cancel hp a ha_ne, h1val]
    zpow_zero := fun _ ↦ rfl
    zpow_succ := fun a n ↦ by
      have heq : ((n : Int) + 1) = Int.ofNat (n + 1) := by
        rw [Int.ofNat_eq_natCast]; omega
      show finZpow hp.1 a ((n : Int) + 1) = finZpow hp.1 a (Int.ofNat n) * a
      rw [heq]; rfl
    zpow_neg := fun a k ↦ by
      cases k with
      | ofNat n =>
        cases n with
        | zero =>
          show (1 : Fin p) = finInv hp.1 (1 : Fin p)
          apply Fin.ext
          have hmul := finInv_mul_cancel hp (1 : Fin p) (by omega)
          rw [h1val, Nat.one_mul, Nat.mod_eq_of_lt (finInv hp.1 (1 : Fin p)).isLt] at hmul
          rw [h1val, hmul]
        | succ n => rfl
      | negSucc n =>
        show finNpow a (n + 1) = finInv hp.1 (finInv hp.1 (finNpow a (n + 1)))
        exact (hinv_inv (finNpow a (n + 1))).symm }

theorem isPrime_two : IsPrime 2 := by
  refine ⟨by decide, fun d hd ↦ ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  rcases hd with ⟨k, hk⟩
  match d with
  | 0 => simp at hk
  | 1 => exact Or.inl rfl
  | 2 => exact Or.inr rfl
  | _ + 3 => omega

theorem isPrime_five : IsPrime 5 := by
  refine ⟨by decide, fun d hd ↦ ?_⟩
  have hle : d ≤ 5 := Nat.le_of_dvd (by decide) hd
  rcases hd with ⟨k, hk⟩
  match d with
  | 0 => simp at hk
  | 1 => exact Or.inl rfl
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact Or.inr rfl
  | _ + 6 => omega

/-! ### 2. Abstract Type-3 Prime-Order Bilinear Pairing & Bloom Filter -/

structure PrimeOrderGroup (G : Type) (F : Type) [Field F] where
  mul : G → G → G
  one : G
  pow : G → F → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : G, mul a b = mul b a
  one_mul : ∀ a : G, mul one a = a
  pow_zero : ∀ a : G, pow a 0 = one
  pow_one : ∀ a : G, pow a 1 = a
  pow_add : ∀ (a : G) (x y : F), pow a (x + y) = mul (pow a x) (pow a y)
  pow_mul : ∀ (a : G) (x y : F), pow a (x * y) = pow (pow a x) y
  mul_pow : ∀ (a b : G) (x : F), pow (mul a b) x = mul (pow a x) (pow b x)

namespace PrimeOrderGroup

variable {G F : Type} [Field F] (grp : PrimeOrderGroup G F)

theorem mul_one (a : G) : grp.mul a grp.one = a := by
  rw [grp.mul_comm, grp.one_mul]

def prod : List G → G
  | [] => grp.one
  | x :: xs => grp.mul x (prod xs)

def fsum : List F → F
  | [] => 0
  | x :: xs => x + fsum xs

theorem prod_pow_base (a : G) (xs : List F) :
    grp.prod (xs.map (fun x ↦ grp.pow a x)) = grp.pow a (fsum xs) := by
  induction xs with
  | nil => simp [prod, fsum, grp.pow_zero]
  | cons x xs ih => simp only [List.map_cons, prod, fsum, ih, grp.pow_add]

theorem prod_pow_exp (xs : List G) (c : F) :
    grp.pow (grp.prod xs) c = grp.prod (xs.map (fun x ↦ grp.pow x c)) := by
  induction xs with
  | nil =>
    simp only [prod, List.map_nil]
    rw [← grp.pow_zero grp.one, ← grp.pow_mul]
    have h0 : (0 : F) * c = 0 := by grind
    rw [h0, grp.pow_zero]
  | cons x xs ih =>
    simp only [prod, List.map_cons, grp.mul_pow, ih]

end PrimeOrderGroup

structure Type3Pairing (F : Type) [Field F] where
  G1 : Type
  G2 : Type
  GT : Type
  grp1 : PrimeOrderGroup G1 F
  grp2 : PrimeOrderGroup G2 F
  grpT : PrimeOrderGroup GT F
  g1 : G1
  g2 : G2
  gt : GT
  e : G1 → G2 → GT
  g1_gen : ∀ u : G1, ∃ a : F, u = grp1.pow g1 a
  g2_gen : ∀ v : G2, ∃ b : F, v = grp2.pow g2 b
  gt_faithful : ∀ a b : F, grpT.pow gt a = grpT.pow gt b → a = b
  e_gen : e g1 g2 = gt
  e_mul_left : ∀ u1 u2 : G1, ∀ v : G2, e (grp1.mul u1 u2) v = grpT.mul (e u1 v) (e u2 v)
  e_mul_right : ∀ u : G1, ∀ v1 v2 : G2, e u (grp2.mul v1 v2) = grpT.mul (e u v1) (e u v2)
  e_pow_left : ∀ (u : G1) (v : G2) (a : F), e (grp1.pow u a) v = grpT.pow (e u v) a
  e_pow_right : ∀ (u : G1) (v : G2) (b : F), e u (grp2.pow v b) = grpT.pow (e u v) b

/-- Canonical concrete Type-3 pairing over any field `F` (including `PrimeField p hp`). -/
def canonicalPairing (F : Type) [Field F] : Type3Pairing F where
  G1 := F; G2 := F; GT := F
  grp1 := {
    mul := (· + ·), one := 0, pow := fun x a ↦ a * x,
    mul_assoc := fun _ _ _ ↦ by grind, mul_comm := fun _ _ ↦ by grind,
    one_mul := fun _ ↦ by grind, pow_zero := fun _ ↦ by grind,
    pow_one := fun _ ↦ by grind, pow_add := fun _ _ _ ↦ by grind,
    pow_mul := fun _ _ _ ↦ by grind, mul_pow := fun _ _ _ ↦ by grind }
  grp2 := {
    mul := (· + ·), one := 0, pow := fun x a ↦ a * x,
    mul_assoc := fun _ _ _ ↦ by grind, mul_comm := fun _ _ ↦ by grind,
    one_mul := fun _ ↦ by grind, pow_zero := fun _ ↦ by grind,
    pow_one := fun _ ↦ by grind, pow_add := fun _ _ _ ↦ by grind,
    pow_mul := fun _ _ _ ↦ by grind, mul_pow := fun _ _ _ ↦ by grind }
  grpT := {
    mul := (· + ·), one := 0, pow := fun x a ↦ a * x,
    mul_assoc := fun _ _ _ ↦ by grind, mul_comm := fun _ _ ↦ by grind,
    one_mul := fun _ ↦ by grind, pow_zero := fun _ ↦ by grind,
    pow_one := fun _ ↦ by grind, pow_add := fun _ _ _ ↦ by grind,
    pow_mul := fun _ _ _ ↦ by grind, mul_pow := fun _ _ _ ↦ by grind }
  g1 := 1; g2 := 1; gt := 1; e := fun a b ↦ a * b
  g1_gen := fun u ↦ ⟨u, by grind⟩
  g2_gen := fun v ↦ ⟨v, by grind⟩
  gt_faithful := fun a b h ↦ by grind
  e_gen := by grind
  e_mul_left := fun _ _ _ ↦ by grind
  e_mul_right := fun _ _ _ ↦ by grind
  e_pow_left := fun _ _ _ ↦ by grind
  e_pow_right := fun _ _ _ ↦ by grind

namespace Type3Pairing

variable {F : Type} [Field F] (P : Type3Pairing F)

theorem e_gen_pow (a b : F) :
    P.e (P.grp1.pow P.g1 a) (P.grp2.pow P.g2 b) = P.grpT.pow P.gt (a * b) := by
  rw [P.e_pow_left, P.e_pow_right, P.e_gen, ← P.grpT.pow_mul]
  have hcomm : b * a = a * b := by grind
  rw [hcomm]

theorem e_pow_move (u : P.G1) (v : P.G2) (a : F) :
    P.e (P.grp1.pow u a) v = P.e u (P.grp2.pow v a) := by
  rw [P.e_pow_left, P.e_pow_right]

theorem e_injective_left {u1 u2 : P.G1} (h : P.e u1 P.g2 = P.e u2 P.g2) : u1 = u2 := by
  rcases P.g1_gen u1 with ⟨a1, rfl⟩
  rcases P.g1_gen u2 with ⟨a2, rfl⟩
  rw [P.e_pow_left, P.e_pow_left, P.e_gen] at h
  rw [P.gt_faithful a1 a2 h]

theorem e_prod_left (us : List P.G1) (v : P.G2) :
    P.e (P.grp1.prod us) v = P.grpT.prod (us.map (fun u ↦ P.e u v)) := by
  induction us with
  | nil =>
    simp only [PrimeOrderGroup.prod, List.map_nil]
    rw [← P.grp1.pow_zero P.g1, P.e_pow_left, P.grpT.pow_zero]
  | cons u us ih =>
    simp only [PrimeOrderGroup.prod, List.map_cons, P.e_mul_left, ih]

end Type3Pairing

/-! ### 3. Repaired Pixel++ Bloom Filter, Synchronization & Correctness (Sec. 4.3–4.4.1) -/

abbrev BFTable (l : Nat) := Fin l → Bool

def bfEmpty (l : Nat) : BFTable l := fun _ ↦ false

def bfHasPos {l k : Nat} {Msg : Type} (H : Fin k → Msg → Fin l) (m : Msg) (pos : Fin l) : Bool :=
  (List.finRange k).any (fun j ↦ H j m == pos)

theorem bfHasPos_eq_true_iff {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (m : Msg) (pos : Fin l) :
    bfHasPos H m pos = true ↔ ∃ j : Fin k, H j m = pos := by
  unfold bfHasPos
  simp only [List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq]

def bfUpdate {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (T : BFTable l) (m : Msg) : BFTable l :=
  fun pos ↦ T pos || bfHasPos H m pos

def bfCheck {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (T : BFTable l) (m : Msg) : Bool :=
  (List.finRange k).all (fun j ↦ T (H j m))

def bfUpdateHistory {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (T : BFTable l) : List Msg → BFTable l
  | [] => T
  | m :: ms => bfUpdateHistory H (bfUpdate H T m) ms

theorem bfUpdate_sets_positions {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (T : BFTable l) (m : Msg) (j : Fin k) :
    bfUpdate H T m (H j m) = true := by
  unfold bfUpdate
  have hj : bfHasPos H m (H j m) = true := (bfHasPos_eq_true_iff H m (H j m)).mpr ⟨j, rfl⟩
  rw [hj, Bool.or_true]

theorem bfUpdate_monotone {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (T : BFTable l) (m : Msg) (pos : Fin l)
    (h : T pos = true) : bfUpdate H T m pos = true := by
  unfold bfUpdate; rw [h, Bool.true_or]

theorem bfUpdateHistory_monotone {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (T : BFTable l) (ms : List Msg) (pos : Fin l)
    (h : T pos = true) : bfUpdateHistory H T ms pos = true := by
  induction ms generalizing T with
  | nil => exact h
  | cons m ms ih => exact ih (bfUpdate H T m) (bfUpdate_monotone H T m pos h)

theorem bfUpdate_comm {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (T : BFTable l) (m1 m2 : Msg) :
    bfUpdate H (bfUpdate H T m1) m2 = bfUpdate H (bfUpdate H T m2) m1 := by
  funext pos
  unfold bfUpdate
  cases T pos <;> cases bfHasPos H m1 pos <;> cases bfHasPos H m2 pos <;> rfl

/-- Repaired Pixel++ position selection (L698): smallest `l' ∈ { H_j(m) | j ∈ [k] }`
such that `T[l'] = 0`. -/
def repairedSelectPos {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (T : BFTable l) (m : Msg) : Option (Fin l) :=
  (List.finRange l).find? (fun pos ↦ bfHasPos H m pos && !T pos)

/-- Repaired Pixel++ hash-selector index selection (L708): smallest `ω ∈ [k]` such that
`H_ω(m) = l'`. -/
def repairedSelectOmega {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (T : BFTable l) (m : Msg) : Option (Fin k) :=
  match repairedSelectPos H T m with
  | none => none
  | some l' => (List.finRange k).find? (fun j ↦ H j m == l')

/-- Whenever `BF.Check(H, T, m) = false` (signing succeeds), `repairedSelectOmega` returns
`some ω` such that `H ω m` is unpunctured (`T (H ω m) = false`) and equals the selected
position `l'`. -/
theorem repaired_sign_selects_valid_omega {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (T : BFTable l) (m : Msg)
    (hnot : bfCheck H T m = false) :
    ∃ (l' : Fin l) (ω : Fin k),
      repairedSelectPos H T m = some l' ∧
      repairedSelectOmega H T m = some ω ∧
      H ω m = l' ∧
      T l' = false := by
  have hex_j : ∃ j : Fin k, T (H j m) = false := by
    unfold bfCheck at hnot
    rw [List.all_eq_false] at hnot
    rcases hnot with ⟨j, _, hj⟩
    simp only [Bool.not_eq_true] at hj
    exact ⟨j, hj⟩
  rcases hex_j with ⟨j0, hj0⟩
  have hsome_pos : (repairedSelectPos H T m).isSome = true := by
    unfold repairedSelectPos
    rw [List.find?_isSome]
    refine ⟨H j0 m, List.mem_finRange _, ?_⟩
    have hhas : bfHasPos H m (H j0 m) = true := (bfHasPos_eq_true_iff H m (H j0 m)).mpr ⟨j0, rfl⟩
    simp [hhas, hj0]
  cases hpos : repairedSelectPos H T m with
  | none => rw [hpos] at hsome_pos; cases hsome_pos
  | some l' =>
    have hpred := List.find?_some hpos
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpred
    rcases hpred with ⟨hhas, hTl'⟩
    rcases (bfHasPos_eq_true_iff H m l').mp hhas with ⟨j1, hj1⟩
    have hsome_om : ((List.finRange k).find? (fun j ↦ H j m == l')).isSome = true := by
      rw [List.find?_isSome]
      exact ⟨j1, List.mem_finRange j1, by simp [hj1]⟩
    cases hom : (List.finRange k).find? (fun j ↦ H j m == l') with
    | none => rw [hom] at hsome_om; cases hsome_om
    | some ω =>
      have hpred_om := List.find?_some hom
      simp only [beq_iff_eq] at hpred_om
      refine ⟨l', ω, rfl, ?_, hpred_om, hTl'⟩
      unfold repairedSelectOmega
      rw [hpos]
      exact hom

/-- Repaired Pixel++ Synchronization Theorem (Section 4.3, L731):
With shared Bloom-filter hash functions `H` in `pp`, two honest signers who start from `0^l`
and puncture the same set of messages — even in adjacent-swapped order `[m1, m2]` vs `[m2, m1]`
followed by any common tail `rest` — hold IDENTICAL bit tables and select IDENTICAL `(l', ω)`! -/
theorem repaired_sync_agreement {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (m1 m2 : Msg) (rest : List Msg) (m : Msg) :
    let T1 := bfUpdateHistory H (bfEmpty l) (m1 :: m2 :: rest)
    let T2 := bfUpdateHistory H (bfEmpty l) (m2 :: m1 :: rest)
    T1 = T2 ∧ repairedSelectOmega H T1 m = repairedSelectOmega H T2 m := by
  dsimp only [bfUpdateHistory]
  rw [bfUpdate_comm H (bfEmpty l) m1 m2]
  exact ⟨rfl, rfl⟩

/-- Extended public parameters of Repaired Pixel++ (Eq. `pixelpp-repair-pp`, L689–693). -/
structure RepairedPPParams (F : Type) [Field F] (P : Type3Pairing F) (l k : Nat) (Msg : Type) where
  h : P.G1
  h0 : P.G1
  h1 : P.G1
  h2 : P.G1
  H1 : Fin l → F
  H2 : P.G2 → P.G1
  H3 : Msg → F
  Hbf : Fin k → Msg → Fin l

/-- `F(b, c) = h_0 · h_1^b · h_2^c` (Appendix A, L898). -/
def Fmap {F : Type} [Field F] {P : Type3Pairing F} {l k : Nat} {Msg : Type}
    (pp : RepairedPPParams F P l k Msg) (b c : F) : P.G1 :=
  P.grp1.mul (P.grp1.mul pp.h0 (P.grp1.pow pp.h1 b)) (P.grp1.pow pp.h2 c)

structure KeyComp (F : Type) [Field F] (P : Type3Pairing F) where
  sk0 : P.G2
  sk1 : P.G1
  sk2 : P.G1

def honestKeyComp {F : Type} [Field F] {P : Type3Pairing F} {l k : Nat} {Msg : Type}
    (pp : RepairedPPParams F P l k Msg) (x r : F) (pos : Fin l) : KeyComp F P :=
  { sk0 := P.grp2.pow P.g2 r
    sk1 := P.grp1.pow pp.h2 r
    sk2 := P.grp1.mul (P.grp1.pow pp.h x)
             (P.grp1.pow (P.grp1.mul pp.h0 (P.grp1.pow pp.h1 (pp.H1 pos))) r) }

/-- Repaired Pixel++ signing core producing `(σ_{i,1}, σ_{i,2}, ω)` (Eq. 31, L699–708). -/
def repairedSignCore {F : Type} [Field F] {P : Type3Pairing F} {l k : Nat} {Msg : Type}
    (pp : RepairedPPParams F P l k Msg) (comp : KeyComp F P) (ω : Fin k)
    (m : Msg) (r' : F) : P.G1 × P.G2 × Fin k :=
  let l' := pp.Hbf ω m
  let a := pp.H1 l'
  let c := pp.H3 m
  let σ1 := P.grp1.mul (P.grp1.mul comp.sk2 (P.grp1.pow comp.sk1 c))
              (P.grp1.pow (Fmap pp a c) r')
  let σ2 := P.grp2.mul comp.sk0 (P.grp2.pow P.g2 r')
  (σ1, σ2, ω)

/-- Repaired Pixel++ `SigAgg` (L710–714): returns `none` (`⊥`) on empty input or any `ω` mismatch. -/
def repairedSigAgg {F : Type} [Field F] {P : Type3Pairing F} {k : Nat} :
    List (P.G1 × P.G2 × Fin k) → Option (P.G1 × P.G2 × Fin k)
  | [] => none
  | (s1, s2, ω) :: rest =>
    if rest.all (fun s ↦ s.2.2 == ω) then
      some (P.grp1.mul s1 (P.grp1.prod (rest.map (fun s ↦ s.1))),
            P.grp2.mul s2 (P.grp2.prod (rest.map (fun s ↦ s.2.1))),
            ω)
    else
      none

/-- Repaired Pixel++ `Verify(apk, sig, m)` (Eq. `pixelpp-repair-verify`, L716–726).
Rejects `none` (`⊥`), enforces `ω : Fin k`, recovers `l' = Hbf ω m`, and checks the pairing. -/
def repairedVerify {F : Type} [Field F] {P : Type3Pairing F} {l k : Nat} {Msg : Type}
    (pp : RepairedPPParams F P l k Msg) (apk : Option P.G2)
    (sig : Option (P.G1 × P.G2 × Fin k)) (m : Msg) : Prop :=
  match apk, sig with
  | some apkVal, some (σ1, σ2, ω) =>
    let l' := pp.Hbf ω m
    P.e σ1 P.g2 = P.grpT.mul (P.e pp.h apkVal) (P.e (Fmap pp (pp.H1 l') (pp.H3 m)) σ2)
  | _, _ => False

/-- Collapsing a single honest signature (Eq. `pixelpp-proof-real-sig`, L963–970):
`σ_1 = h^{x*} F(a_{l'}, c)^{r_{l'} + r'}` and `σ_2 = g_2^{r_{l'} + r'}`. -/
theorem red_real_sig_collapsed {F : Type} [Field F] {P : Type3Pairing F} {l k : Nat} {Msg : Type}
    (pp : RepairedPPParams F P l k Msg) (x r r' : F) (ω : Fin k) (m : Msg) :
    let l' := pp.Hbf ω m
    let sig := repairedSignCore pp (honestKeyComp pp x r l') ω m r'
    sig.1 = P.grp1.mul (P.grp1.pow pp.h x) (P.grp1.pow (Fmap pp (pp.H1 l') (pp.H3 m)) (r + r')) ∧
    sig.2.1 = P.grp2.pow P.g2 (r + r') := by
  dsimp only [honestKeyComp, repairedSignCore, Fmap]
  constructor
  · have h_h2 : P.grp1.pow (P.grp1.pow pp.h2 r) (pp.H3 m) =
        P.grp1.pow (P.grp1.pow pp.h2 (pp.H3 m)) r := by
      rw [← P.grp1.pow_mul, ← P.grp1.pow_mul]
      have hcomm : r * pp.H3 m = pp.H3 m * r := by grind
      rw [hcomm]
    rw [h_h2, P.grp1.mul_assoc (P.grp1.pow pp.h x), ← P.grp1.mul_pow,
        P.grp1.mul_assoc, ← P.grp1.pow_add]
  · rw [← P.grp2.pow_add]

private theorem repaired_verify_prod {F : Type} [Field F] {P : Type3Pairing F} {l k : Nat} {Msg : Type}
    (pp : RepairedPPParams F P l k Msg) (ω : Fin k) (m : Msg) (signers : List (F × F × F)) :
    let l' := pp.Hbf ω m
    let apk := P.grp2.prod (signers.map (fun s ↦ P.grp2.pow P.g2 s.1))
    let sigs := signers.map (fun s ↦
      repairedSignCore pp (honestKeyComp pp s.1 s.2.1 l') ω m s.2.2)
    P.e (P.grp1.prod (sigs.map (fun s ↦ s.1))) P.g2 =
      P.grpT.mul (P.e pp.h apk)
        (P.e (Fmap pp (pp.H1 l') (pp.H3 m)) (P.grp2.prod (sigs.map (fun s ↦ s.2.1)))) := by
  induction signers with
  | nil =>
    simp only [List.map_nil, PrimeOrderGroup.prod]
    have h1 : P.e P.grp1.one P.g2 = P.grpT.one := by
      rw [← P.grp1.pow_zero P.g1, P.e_pow_left, P.grpT.pow_zero]
    have h2 : ∀ u : P.G1, P.e u P.grp2.one = P.grpT.one := fun u ↦ by
      rw [← P.grp2.pow_zero P.g2, P.e_pow_right, P.grpT.pow_zero]
    rw [h1, h2, h2, P.grpT.one_mul]
  | cons hd tl ih =>
    simp only [List.map_cons, PrimeOrderGroup.prod] at ih ⊢
    rw [P.e_mul_left, ih, P.e_mul_right, P.e_mul_right]
    have hcol := red_real_sig_collapsed pp hd.1 hd.2.1 hd.2.2 ω m
    dsimp only at hcol
    rw [hcol.1, hcol.2, P.e_mul_left, P.e_pow_move, P.e_pow_move]
    let a := P.e pp.h (P.grp2.pow P.g2 hd.1)
    let b := P.e (Fmap pp (pp.H1 (pp.Hbf ω m)) (pp.H3 m)) (P.grp2.pow P.g2 (hd.2.1 + hd.2.2))
    let c := P.e pp.h (P.grp2.prod (tl.map (fun s ↦ P.grp2.pow P.g2 s.1)))
    let d := P.e (Fmap pp (pp.H1 (pp.Hbf ω m)) (pp.H3 m))
                 (P.grp2.prod ((tl.map (fun s ↦
                   repairedSignCore pp (honestKeyComp pp s.1 s.2.1 (pp.Hbf ω m)) ω m s.2.2)).map
                     (fun s ↦ s.2.1)))
    show P.grpT.mul (P.grpT.mul a b) (P.grpT.mul c d) =
         P.grpT.mul (P.grpT.mul a c) (P.grpT.mul b d)
    rw [P.grpT.mul_assoc, ← P.grpT.mul_assoc b c d, P.grpT.mul_comm b c,
        P.grpT.mul_assoc c b d, ← P.grpT.mul_assoc]

/-- Section 4.4.1 Multi-Signer Correctness (Eqs. 33–39):
For ANY nonempty list of honest signers (`hd :: tl`, i.e., `n ≥ 1`) signing `m` with a
common index `ω : Fin k` (at `l' = H_ω(m)`), `repairedSigAgg` succeeds (`some agg`) AND
`repairedVerify` accepts `agg` under `apk = ∏ g_2^{x_i}`! -/
theorem repaired_multisig_correctness {F : Type} [Field F] {P : Type3Pairing F} {l k : Nat} {Msg : Type}
    (pp : RepairedPPParams F P l k Msg) (ω : Fin k) (m : Msg)
    (hd : F × F × F) (tl : List (F × F × F)) :
    let signers := hd :: tl
    let l' := pp.Hbf ω m
    let apk := some (P.grp2.prod (signers.map (fun s ↦ P.grp2.pow P.g2 s.1)))
    let sigs := signers.map (fun s ↦
      repairedSignCore pp (honestKeyComp pp s.1 s.2.1 l') ω m s.2.2)
    repairedVerify pp apk (repairedSigAgg sigs) m := by
  dsimp only
  have hall : ((tl.map (fun s ↦
      repairedSignCore pp (honestKeyComp pp s.1 s.2.1 (pp.Hbf ω m)) ω m s.2.2)).all
        (fun s ↦ s.2.2 == ω)) = true := by
    rw [List.all_eq_true]
    intro s hs
    rcases List.mem_map.mp hs with ⟨_, _, rfl⟩
    simp [repairedSignCore]
  have hagg : repairedSigAgg (P := P)
      ((hd :: tl).map (fun s ↦
        repairedSignCore pp (honestKeyComp pp s.1 s.2.1 (pp.Hbf ω m)) ω m s.2.2)) =
      some (P.grp1.prod (((hd :: tl).map (fun s ↦
              repairedSignCore pp (honestKeyComp pp s.1 s.2.1 (pp.Hbf ω m)) ω m s.2.2)).map
                (fun s ↦ s.1)),
            P.grp2.prod (((hd :: tl).map (fun s ↦
              repairedSignCore pp (honestKeyComp pp s.1 s.2.1 (pp.Hbf ω m)) ω m s.2.2)).map
                (fun s ↦ s.2.1)),
            ω) := by
    simp only [List.map_cons, repairedSigAgg, repairedSignCore]
    have hall' : ((tl.map (fun s ↦
        (P.grp1.mul
           (P.grp1.mul (honestKeyComp pp s.1 s.2.1 (pp.Hbf ω m)).sk2
             (P.grp1.pow (honestKeyComp pp s.1 s.2.1 (pp.Hbf ω m)).sk1 (pp.H3 m)))
           (P.grp1.pow (Fmap pp (pp.H1 (pp.Hbf ω m)) (pp.H3 m)) s.2.2),
         P.grp2.mul (honestKeyComp pp s.1 s.2.1 (pp.Hbf ω m)).sk0 (P.grp2.pow P.g2 s.2.2),
         ω))).all (fun s ↦ s.2.2 == ω)) = true := hall
    rw [hall']
    rfl
  rw [hagg]
  unfold repairedVerify
  exact repaired_verify_prod pp ω m (hd :: tl)

/-- Section 4.4.1 Single-Signer Correctness (special case `n = 1`). -/
theorem repaired_single_signer_correctness {F : Type} [Field F] {P : Type3Pairing F} {l k : Nat} {Msg : Type}
    (pp : RepairedPPParams F P l k Msg) (ω : Fin k) (m : Msg) (x r r' : F) :
    let l' := pp.Hbf ω m
    let apk := some (P.grp2.pow P.g2 x)
    let sig := repairedSignCore pp (honestKeyComp pp x r l') ω m r'
    repairedVerify pp apk (some sig) m := by
  have h := repaired_multisig_correctness pp ω m (x, r, r') []
  unfold repairedSigAgg at h
  simp only [List.map_cons, List.map_nil, List.all_nil, ↓reduceIte,
             PrimeOrderGroup.prod, P.grp1.mul_one, P.grp2.mul_one] at h
  exact h

/-- Explicit rejection check in Repaired Pixel++ (L710–716):
If two signatures carry distinct indices `ω1 ≠ ω2`, `repairedSigAgg` outputs `none` (`⊥`),
and `repairedVerify` rejects `none`. -/
theorem repaired_sigagg_rejects_mismatch {F : Type} [Field F] {P : Type3Pairing F} {l k : Nat} {Msg : Type}
    (pp : RepairedPPParams F P l k Msg) (apk : Option P.G2) (m : Msg)
    (s1 s2 : P.G1 × P.G2) (ω1 ω2 : Fin k) (hne : ω1 ≠ ω2) :
    repairedSigAgg (P := P) [(s1.1, s1.2, ω1), (s2.1, s2.2, ω2)] = none ∧
    ¬ repairedVerify pp apk (repairedSigAgg (P := P) [(s1.1, s1.2, ω1), (s2.1, s2.2, ω2)]) m := by
  have hagg : repairedSigAgg (P := P) [(s1.1, s1.2, ω1), (s2.1, s2.2, ω2)] = none := by
    unfold repairedSigAgg
    have hbeq : (ω2 == ω1) = false := beq_false_of_ne hne.symm
    simp [hbeq]
  refine ⟨hagg, ?_⟩
  rw [hagg]
  unfold repairedVerify
  cases apk <;> exact id

/-! ### 4. Appendix A: Reduction to `2-wBDHI*_3` — Complete Algebraic Proofs -/

/-- The `2-wBDHI*_3` challenge instance given to reduction `B` (Eq. 40, L824–827, L898):
`g1, g1^α, g1^{α^2}, g1^γ, g2, g2^α, g2^{α^2}, g2^γ`. -/
structure WBDHI2Instance (F : Type) [Field F] (P : Type3Pairing F) (α γ : F) where
  g1_a1 : P.G1 := P.grp1.pow P.g1 α
  g1_a2 : P.G1 := P.grp1.pow P.g1 (α ^ 2)
  g1_g  : P.G1 := P.grp1.pow P.g1 γ
  g2_a1 : P.G2 := P.grp2.pow P.g2 α
  g2_a2 : P.G2 := P.grp2.pow P.g2 (α ^ 2)
  g2_g  : P.G2 := P.grp2.pow P.g2 γ

/-- Parameters constructed by reduction `B` in Setup (Eqs. 42–43, L907–919). -/
structure RedSetup (F : Type) [Field F] (P : Type3Pairing F) where
  α : F
  γ : F
  bStar : F
  cStar : F
  ν : F
  ν0 : F
  ν1 : F
  ν2 : F
  τStar : F

namespace RedSetup

variable {F : Type} [Field F] {P : Type3Pairing F} (S : RedSetup F P)

def h  : P.G1 := P.grp1.pow P.g1 (S.α ^ 2 + S.ν)
def h0 : P.G1 := P.grp1.pow P.g1 (S.ν0 - S.bStar * S.α ^ 2 - S.cStar * S.α)
def h1 : P.G1 := P.grp1.pow P.g1 (S.α ^ 2 + S.ν1)
def h2 : P.G1 := P.grp1.pow P.g1 (S.α + S.ν2)
def pkStar : P.G2 := P.grp2.pow P.g2 S.α
def H2_pkStar : P.G1 := P.grp1.pow P.g1 S.τStar
def piStar : P.G1 := P.grp1.pow (P.grp1.pow P.g1 S.α) S.τStar
def κ (b c : F) : F := S.ν0 + b * S.ν1 + c * S.ν2
def Fval (b c : F) : P.G1 :=
  P.grp1.mul (P.grp1.mul S.h0 (P.grp1.pow S.h1 b)) (P.grp1.pow S.h2 c)

/-- Setup Distribution Bijection (L920): For fixed `(α, b*, c*)`, the exponent map
`(ν, ν0, ν1, ν2) ↦ (α^2 + ν, ν0 - b* α^2 - c* α, α^2 + ν1, α + ν2)` is a bijection on `F^4`,
so uniform independent `(ν, ν0, ν1, ν2)` yield uniform independent `(h, h0, h1, h2)` revealing
nothing about `(b*, c*)`. -/
theorem red_setup_bijection (α bStar cStar : F) :
    let fwd := fun (t : F × F × F × F) ↦
      (α ^ 2 + t.1, t.2.1 - bStar * α ^ 2 - cStar * α, α ^ 2 + t.2.2.1, α + t.2.2.2)
    let inv := fun (t : F × F × F × F) ↦
      (t.1 - α ^ 2, t.2.1 + bStar * α ^ 2 + cStar * α, t.2.2.1 - α ^ 2, t.2.2.2 - α)
    (∀ t, inv (fwd t) = t) ∧ (∀ t, fwd (inv t) = t) := by
  constructor <;> (intro ⟨a, b, c, d⟩; dsimp only; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> grind)

/-- Challenge proof of possession `π* = (g_1^α)^{τ*}` passes `KeyVerify` (L916–920). -/
theorem red_challenge_pop_valid :
    P.e S.H2_pkStar S.pkStar = P.e S.piStar P.g2 := by
  unfold H2_pkStar pkStar piStar
  rw [P.e_gen_pow, ← P.grp1.pow_mul, P.e_pow_left, P.e_gen]
  have hcomm : S.τStar * S.α = S.α * S.τStar := by grind
  rw [hcomm]

/-- Key Identity 1 (Eq. `pixelpp-proof-identity`, L925):
`F(b, c) = g_1^{κ(b, c) + (b - b*) α^2 + (c - c*) α}`. -/
theorem red_key_identity_F (b c : F) :
    S.Fval b c = P.grp1.pow P.g1
      (S.κ b c + (b - S.bStar) * S.α ^ 2 + (c - S.cStar) * S.α) := by
  unfold Fval h0 h1 h2 κ
  rw [← P.grp1.pow_mul, ← P.grp1.pow_mul, ← P.grp1.pow_add, ← P.grp1.pow_add]
  congr 1
  grind

/-- Key Identity at target `(b*, c*)` (L929): both `α`-dependent terms vanish, leaving
`F(b*, c*) = g_1^{κ(b*, c*)}`. -/
theorem red_key_identity_F_target :
    S.Fval S.bStar S.cStar = P.grp1.pow P.g1 (S.κ S.bStar S.cStar) := by
  rw [S.red_key_identity_F]
  congr 1
  grind

/-- Key Identity 2 (Eq. `pixelpp-proof-identity`, L926): `h^{x*} = g_1^{α^3 + ν α}`. -/
theorem red_key_identity_hx :
    P.grp1.pow S.h S.α = P.grp1.pow P.g1 (S.α ^ 3 + S.ν * S.α) := by
  unfold h
  rw [← P.grp1.pow_mul]
  congr 1
  grind

/-- Simulated key components computed by `B` at any position `l ≠ l*` (Eq. 46, L950–957)
using ONLY `(g1, g1^α, g1^{α^2}, g2, g2^α)` — ZERO occurrences of `α^3`! -/
def simKeyComp (a_l rTilde : F) : KeyComp F P :=
  let D_l := a_l - S.bStar
  let κ_l := S.κ a_l 0
  let g1_a1 := P.grp1.pow P.g1 S.α
  let g1_a2 := P.grp1.pow P.g1 (S.α ^ 2)
  let g2_a1 := P.grp2.pow P.g2 S.α
  { sk0 := P.grp2.mul (P.grp2.pow P.g2 rTilde) (P.grp2.pow g2_a1 (-D_l⁻¹))
    sk1 := P.grp1.mul
             (P.grp1.mul (P.grp1.pow P.g1 (S.ν2 * rTilde))
                         (P.grp1.pow g1_a1 (rTilde - S.ν2 * D_l⁻¹)))
             (P.grp1.pow g1_a2 (-D_l⁻¹))
    sk2 := P.grp1.mul
             (P.grp1.mul (P.grp1.pow P.g1 (κ_l * rTilde))
                         (P.grp1.pow g1_a1 (S.ν - S.cStar * rTilde - κ_l * D_l⁻¹)))
             (P.grp1.pow g1_a2 (D_l * rTilde + S.cStar * D_l⁻¹)) }

/-- Exact Simulation Correctness for Key Components (Appendix A, Eq. 46, L938–958):
Whenever `D_l := a_l - b* ≠ 0`, `B`'s computable `simKeyComp a_l rTilde` EQUALS the genuine
`KeyGen` triple `(g_2^{r_l}, h_2^{r_l}, h^α · (h_0 h_1^{a_l})^{r_l})` with implicit
`r_l := rTilde - α / D_l`! -/
theorem red_sim_key_components_correct (a_l rTilde : F) (hD : a_l - S.bStar ≠ 0) :
    let D_l := a_l - S.bStar
    let r_l := rTilde - S.α * D_l⁻¹
    let sim := S.simKeyComp a_l rTilde
    sim.sk0 = P.grp2.pow P.g2 r_l ∧
    sim.sk1 = P.grp1.pow S.h2 r_l ∧
    sim.sk2 = P.grp1.mul (P.grp1.pow S.h S.α)
                (P.grp1.pow (P.grp1.mul S.h0 (P.grp1.pow S.h1 a_l)) r_l) := by
  dsimp only [simKeyComp, h, h0, h1, h2, κ]
  refine ⟨?_, ?_, ?_⟩
  · -- sk0 = g2^{rTilde - α / D_l}
    rw [← P.grp2.pow_mul, ← P.grp2.pow_add]
    congr 1; grind
  · -- sk1 = h2^{rTilde - α / D_l}
    rw [← P.grp1.pow_mul, ← P.grp1.pow_mul, ← P.grp1.pow_mul, ← P.grp1.pow_add, ← P.grp1.pow_add]
    congr 1; grind
  · -- sk2 = h^α * (h0 * h1^{a_l})^{rTilde - α / D_l}  (exact α^3 cancellation!)
    rw [← P.grp1.pow_mul, ← P.grp1.pow_mul, ← P.grp1.pow_mul, ← P.grp1.pow_mul,
        ← P.grp1.pow_add, ← P.grp1.pow_add, ← P.grp1.pow_add, ← P.grp1.pow_mul,
        ← P.grp1.pow_add]
    congr 1; grind

/-- Uniformity Bijection for Key Component Randomness (L958):
`rTilde ↦ rTilde - α / D_l` is a bijection on `F`. -/
theorem red_key_randomness_bijection (α D_l : F) :
    let fwd := fun rTilde : F ↦ rTilde - α * D_l⁻¹
    let inv := fun r_l : F ↦ r_l + α * D_l⁻¹
    (∀ x, inv (fwd x) = x) ∧ (∀ x, fwd (inv x) = x) := by
  constructor <;> (intro x; dsimp only; grind)

/-- Simulated signature computed by `B` at target position `l' = l*` for `m ≠ m_{i*}`
(Eq. 49, L987–993) using ONLY `(g1, g1^α, g1^{α^2}, g2, g2^{α^2})` — ZERO `α^3`! -/
def simSignAtTarget (c sTilde : F) : P.G1 × P.G2 :=
  let D' := c - S.cStar
  let κ' := S.κ S.bStar c
  let g1_a1 := P.grp1.pow P.g1 S.α
  let g1_a2 := P.grp1.pow P.g1 (S.α ^ 2)
  let g2_a2 := P.grp2.pow P.g2 (S.α ^ 2)
  (P.grp1.mul
     (P.grp1.mul (P.grp1.pow P.g1 (κ' * sTilde))
                 (P.grp1.pow g1_a1 (S.ν + D' * sTilde)))
     (P.grp1.pow g1_a2 (-(κ' * D'⁻¹))),
   P.grp2.mul (P.grp2.pow P.g2 sTilde) (P.grp2.pow g2_a2 (-D'⁻¹)))

/-- Exact Simulation Correctness for Signing at `l' = l*` (Appendix A, Eq. 49, L977–995):
Whenever `D' := c - c* ≠ 0`, `B`'s computable `simSignAtTarget c sTilde` EQUALS the genuine
collapsed signature `(h^α · F(b*, c)^s, g_2^s)` with implicit `s := sTilde - α^2 / D'`! -/
theorem red_sim_sign_at_lstar_correct (c sTilde : F) (hD' : c - S.cStar ≠ 0) :
    let D' := c - S.cStar
    let s := sTilde - (S.α ^ 2) * D'⁻¹
    let sig := S.simSignAtTarget c sTilde
    sig.1 = P.grp1.mul (P.grp1.pow S.h S.α) (P.grp1.pow (S.Fval S.bStar c) s) ∧
    sig.2 = P.grp2.pow P.g2 s := by
  dsimp only [simSignAtTarget]
  constructor
  · rw [S.red_key_identity_hx, S.red_key_identity_F]
    rw [← P.grp1.pow_mul, ← P.grp1.pow_mul, ← P.grp1.pow_mul,
        ← P.grp1.pow_add, ← P.grp1.pow_add, ← P.grp1.pow_add]
    congr 1; grind
  · rw [← P.grp2.pow_mul, ← P.grp2.pow_add]
    congr 1; grind

/-- Uniformity Bijection for Signing Randomness at `l' = l*` (L995):
`sTilde ↦ sTilde - α^2 / D'` is a bijection on `F`. -/
theorem red_sign_randomness_bijection (α D' : F) :
    let fwd := fun sTilde : F ↦ sTilde - (α ^ 2) * D'⁻¹
    let inv := fun s : F ↦ s + (α ^ 2) * D'⁻¹
    (∀ x, inv (fwd x) = x) ∧ (∀ x, fwd (inv x) = x) := by
  constructor <;> (intro x; dsimp only; grind)

/-- Proof-of-Possession Extraction (Appendix A, L1001–1004):
For any non-challenge key `pk_i = g_2^{x_i}` with `H_2(pk_i) = h^{τ_i}` and `τ_i ≠ 0`,
a valid PoP `e(h^{τ_i}, g_2^{x_i}) = e(π_i, g_2)` forces `π_i = h^{τ_i x_i}` AND
`π_i^{τ_i⁻¹} = h^{x_i}`. Notice this holds EVEN when `h = 1` (i.e. `α^2 + ν = 0`)! -/
theorem red_pop_extraction (hElem : P.G1) (x_i τ_i : F) (pi_i : P.G1)
    (hτ : τ_i ≠ 0)
    (hpop : P.e (P.grp1.pow hElem τ_i) (P.grp2.pow P.g2 x_i) = P.e pi_i P.g2) :
    pi_i = P.grp1.pow hElem (τ_i * x_i) ∧ P.grp1.pow pi_i τ_i⁻¹ = P.grp1.pow hElem x_i := by
  have hpi : pi_i = P.grp1.pow hElem (τ_i * x_i) := by
    apply P.e_injective_left
    rw [← hpop, P.e_pow_left, P.e_pow_right, P.e_pow_left, ← P.grpT.pow_mul]
    congr 1; grind
  refine ⟨hpi, ?_⟩
  rw [hpi, ← P.grp1.pow_mul]
  congr 1; grind

/-- Forged Signature Structure (Appendix A, Eq. `pixelpp-proof-sigma1`, L1005–1015):
From the verification equation at `(b*, c*)` with `apk = g_2^X` and `σ̂_2 = g_2^R`,
left-pairing injectivity yields `σ̂_1 = h^X · g_1^{κ* R}`. -/
theorem red_forged_sigma1_structure (σ1 : P.G1) (X R : F)
    (hver : P.e σ1 P.g2 =
      P.grpT.mul (P.e S.h (P.grp2.pow P.g2 X))
                 (P.e (S.Fval S.bStar S.cStar) (P.grp2.pow P.g2 R))) :
    σ1 = P.grp1.mul (P.grp1.pow S.h X) (P.grp1.pow P.g1 (S.κ S.bStar S.cStar * R)) := by
  apply P.e_injective_left
  rw [hver, S.red_key_identity_F_target, P.e_mul_left, P.e_pow_left, P.e_pow_right,
      P.e_pow_left, P.e_pow_right, P.e_pow_left, ← P.grpT.pow_mul]
  congr 2; grind

private theorem other_factor_eval (others : List (F × F × P.G1))
    (hτ_ne : ∀ o ∈ others, o.2.1 ≠ 0)
    (hpops : ∀ o ∈ others, P.e (P.grp1.pow S.h o.2.1) (P.grp2.pow P.g2 o.1) = P.e o.2.2 P.g2) :
    P.grpT.prod (others.map (fun o ↦
      P.grpT.pow (P.e (P.grp1.pow o.2.2 o.2.1⁻¹) (P.grp2.pow P.g2 S.γ)) (-1))) =
      P.grpT.pow P.gt (-(S.γ * (S.α ^ 2 + S.ν) * PrimeOrderGroup.fsum (others.map Prod.fst))) := by
  induction others with
  | nil =>
    simp only [List.map_nil, PrimeOrderGroup.prod, PrimeOrderGroup.fsum]
    have h0 : -(S.γ * (S.α ^ 2 + S.ν) * (0 : F)) = 0 := by grind
    rw [h0, P.grpT.pow_zero]
  | cons hd tl ih =>
    have hhd_τ := hτ_ne hd (by simp)
    have hhd_pop := hpops hd (by simp)
    have htl_τ : ∀ o ∈ tl, o.2.1 ≠ 0 := fun o ho ↦ hτ_ne o (by simp [ho])
    have htl_pop : ∀ o ∈ tl, P.e (P.grp1.pow S.h o.2.1) (P.grp2.pow P.g2 o.1) = P.e o.2.2 P.g2 :=
      fun o ho ↦ hpops o (by simp [ho])
    have hextr := (red_pop_extraction (P := P) S.h hd.1 hd.2.1 hd.2.2 hhd_τ hhd_pop).2
    simp only [List.map_cons, PrimeOrderGroup.prod, PrimeOrderGroup.fsum]
    rw [ih htl_τ htl_pop, hextr]
    unfold h
    rw [← P.grp1.pow_mul, P.e_gen_pow, ← P.grpT.pow_mul, ← P.grpT.pow_add]
    congr 1; grind

/-- Appendix A Final Target Extraction (L1018–1036):
Under the multiplicity-1 hypothesis `X = α + ∑_{i ∈ I} x_i` (i.e., `pk*` occurs once in
the set `PK*`), the exact expression computable by `B`:
  `e(σ̂_1, g_2^γ) · e(g_1^α, g_2^γ)^{-ν} · (∏_{i ∈ I} e(π_i^{τ_i⁻¹}, g_2^γ)^{-1}) · e(g_1^γ, σ̂_2)^{-κ*}`
EQUALS the `2-wBDHI*_3` target `e(g_1, g_2)^{γ α^3}`! -/
theorem red_target_extraction
    (σ1 : P.G1) (R : F) (others : List (F × F × P.G1))
    (hτ_ne : ∀ o ∈ others, o.2.1 ≠ 0)
    (hpops : ∀ o ∈ others, P.e (P.grp1.pow S.h o.2.1) (P.grp2.pow P.g2 o.1) = P.e o.2.2 P.g2)
    (hver : P.e σ1 P.g2 =
      P.grpT.mul (P.e S.h (P.grp2.pow P.g2 (S.α + PrimeOrderGroup.fsum (others.map Prod.fst))))
                 (P.e (S.Fval S.bStar S.cStar) (P.grp2.pow P.g2 R))) :
    let g1_a1 := P.grp1.pow P.g1 S.α
    let g1_g  := P.grp1.pow P.g1 S.γ
    let g2_g  := P.grp2.pow P.g2 S.γ
    let σ2    := P.grp2.pow P.g2 R
    let κStar := S.κ S.bStar S.cStar
    let otherFactor := P.grpT.prod (others.map (fun o ↦
      P.grpT.pow (P.e (P.grp1.pow o.2.2 o.2.1⁻¹) g2_g) (-1)))
    P.grpT.mul
      (P.grpT.mul
        (P.grpT.mul (P.e σ1 g2_g) (P.grpT.pow (P.e g1_a1 g2_g) (-S.ν)))
        otherFactor)
      (P.grpT.pow (P.e g1_g σ2) (-κStar))
    = P.grpT.pow P.gt (S.γ * S.α ^ 3) := by
  dsimp only
  have hσ1 := S.red_forged_sigma1_structure σ1 (S.α + PrimeOrderGroup.fsum (others.map Prod.fst)) R hver
  have hother := S.other_factor_eval others hτ_ne hpops
  rw [hσ1, hother]
  unfold h
  rw [P.e_mul_left, ← P.grp1.pow_mul, P.e_gen_pow, P.e_gen_pow, P.e_gen_pow, P.e_gen_pow,
      ← P.grpT.pow_mul, ← P.grpT.pow_mul, ← P.grpT.pow_add, ← P.grpT.pow_add, ← P.grpT.pow_add,
      ← P.grpT.pow_add]
  congr 1; grind

/-! ### 5. Missing-Hypothesis & Edge-Case Audit Theorems for Appendix A -/

/-- Missing-Hypothesis Finding 1 (Duplicate `pk*` Multiplicity in `PK*`):
If `PK*` is passed as a multiset containing `pk*` twice (`m = 2`, i.e., `X = 2α + ∑_{i ∈ I} x_i`)
without deduplication by `KeyAgg`, then Appendix A's literal extraction formula (L1034) outputs
`e(g_1, g_2)^{2 γ α^3 + ν γ α}`, which DIFFERS from `e(g_1, g_2)^{γ α^3}` whenever
`γ * α * (α^2 + ν) ≠ 0`!
This formally proves that L1005 & L1034 implicitly depend on `pk*` having multiplicity 1 in `PK*`
(enforced by set semantics / deduplication in `KeyAgg`). -/
theorem red_duplicate_pkstar_breaks_literal_extraction
    (σ1 : P.G1) (R : F) (hnonzero : S.γ * S.α * (S.α ^ 2 + S.ν) ≠ 0)
    (hver : P.e σ1 P.g2 =
      P.grpT.mul (P.e S.h (P.grp2.pow P.g2 (S.α + S.α)))
                 (P.e (S.Fval S.bStar S.cStar) (P.grp2.pow P.g2 R))) :
    let g1_a1 := P.grp1.pow P.g1 S.α
    let g1_g  := P.grp1.pow P.g1 S.γ
    let g2_g  := P.grp2.pow P.g2 S.γ
    let σ2    := P.grp2.pow P.g2 R
    let κStar := S.κ S.bStar S.cStar
    let literalOut := P.grpT.mul
      (P.grpT.mul (P.e σ1 g2_g) (P.grpT.pow (P.e g1_a1 g2_g) (-S.ν)))
      (P.grpT.pow (P.e g1_g σ2) (-κStar))
    literalOut = P.grpT.pow P.gt (2 * S.γ * S.α ^ 3 + S.ν * S.γ * S.α) ∧
    literalOut ≠ P.grpT.pow P.gt (S.γ * S.α ^ 3) := by
  dsimp only
  have hσ1 := S.red_forged_sigma1_structure σ1 (S.α + S.α) R hver
  have hval : P.grpT.mul
      (P.grpT.mul (P.e σ1 (P.grp2.pow P.g2 S.γ))
                  (P.grpT.pow (P.e (P.grp1.pow P.g1 S.α) (P.grp2.pow P.g2 S.γ)) (-S.ν)))
      (P.grpT.pow (P.e (P.grp1.pow P.g1 S.γ) (P.grp2.pow P.g2 R)) (-S.κ S.bStar S.cStar)) =
      P.grpT.pow P.gt (2 * S.γ * S.α ^ 3 + S.ν * S.γ * S.α) := by
    rw [hσ1]
    unfold h
    rw [P.e_mul_left, ← P.grp1.pow_mul, P.e_gen_pow, P.e_gen_pow, P.e_gen_pow, P.e_gen_pow,
        ← P.grpT.pow_mul, ← P.grpT.pow_mul, ← P.grpT.pow_add, ← P.grpT.pow_add, ← P.grpT.pow_add]
    congr 1; grind
  refine ⟨hval, ?_⟩
  rw [hval]
  intro heq
  have hexp := P.gt_faithful _ _ heq
  apply hnonzero
  grind

/-- Concrete finite-field witness over `ℤ_5` (`p = 5`) showing that `γ * α * (α^2 + ν) ≠ 0`
is satisfiable (e.g. `α = 1, γ = 1, ν = 1` gives `2*1 + 1 = 3 ≠ 1 mod 5`), confirming
`red_duplicate_pkstar_breaks_literal_extraction` is non-vacuous! -/
theorem red_duplicate_pkstar_concrete_Z5 :
    letI : Field (Fin 5) := primeFinField 5 isPrime_five
    let α : Fin 5 := 1
    let γ : Fin 5 := 1
    let ν : Fin 5 := 1
    γ * α * (α ^ 2 + ν) ≠ 0 ∧ (2 * γ * α ^ 3 + ν * γ * α) ≠ (γ * α ^ 3) := by
  letI : Field (Fin 5) := primeFinField 5 isPrime_five
  constructor <;> decide

/-- Generalized Multiplicity-`m` Extraction Repair:
If `PK*` is allowed to be a multiset containing `pk*` with multiplicity `m : F` (`m ≠ 0`),
then adjusting the `-ν` factor to `-(m * ν)` and raising the result to `m⁻¹` recovers the
exact `2-wBDHI*_3` target `e(g_1, g_2)^{γ α^3}`! -/
theorem red_generalized_multiplicity_extraction
    (m : F) (hm : m ≠ 0) (σ1 : P.G1) (R : F) (others : List (F × F × P.G1))
    (hτ_ne : ∀ o ∈ others, o.2.1 ≠ 0)
    (hpops : ∀ o ∈ others, P.e (P.grp1.pow S.h o.2.1) (P.grp2.pow P.g2 o.1) = P.e o.2.2 P.g2)
    (hver : P.e σ1 P.g2 =
      P.grpT.mul (P.e S.h (P.grp2.pow P.g2 (m * S.α + PrimeOrderGroup.fsum (others.map Prod.fst))))
                 (P.e (S.Fval S.bStar S.cStar) (P.grp2.pow P.g2 R))) :
    let g1_a1 := P.grp1.pow P.g1 S.α
    let g1_g  := P.grp1.pow P.g1 S.γ
    let g2_g  := P.grp2.pow P.g2 S.γ
    let σ2    := P.grp2.pow P.g2 R
    let κStar := S.κ S.bStar S.cStar
    let otherFactor := P.grpT.prod (others.map (fun o ↦
      P.grpT.pow (P.e (P.grp1.pow o.2.2 o.2.1⁻¹) g2_g) (-1)))
    P.grpT.pow
      (P.grpT.mul
        (P.grpT.mul
          (P.grpT.mul (P.e σ1 g2_g) (P.grpT.pow (P.e g1_a1 g2_g) (-(m * S.ν))))
          otherFactor)
        (P.grpT.pow (P.e g1_g σ2) (-κStar)))
      m⁻¹
    = P.grpT.pow P.gt (S.γ * S.α ^ 3) := by
  dsimp only
  have hσ1 := S.red_forged_sigma1_structure σ1 (m * S.α + PrimeOrderGroup.fsum (others.map Prod.fst)) R hver
  have hother := S.other_factor_eval others hτ_ne hpops
  rw [hσ1, hother]
  unfold h
  rw [P.e_mul_left, ← P.grp1.pow_mul, P.e_gen_pow, P.e_gen_pow, P.e_gen_pow, P.e_gen_pow,
      ← P.grpT.pow_mul, ← P.grpT.pow_mul, ← P.grpT.pow_add, ← P.grpT.pow_add, ← P.grpT.pow_add,
      ← P.grpT.pow_add, ← P.grpT.pow_mul]
  congr 1; grind

end RedSetup

/-- Missing-Hypothesis Finding 2 (`p ≥ 3` for Appendix A Random-Oracle Programming):
When `p = 2` (which IS a prime!), `ℤ_2^* = {1}`, so `ℤ_2^* \ {b*}` is EMPTY for `b* = 1`.
Hence Appendix A's sampling `a_l ←$ ℤ_p^* \ {b*}` (L933) and `H_3(m_i) ←$ ℤ_p^* \ {c*}` (L934)
implicitly requires `p ≥ 3`! -/
theorem red_p_eq_2_sampling_empty :
    IsPrime 2 ∧ ¬ ∃ a : Fin 2, a ≠ ⟨0, by decide⟩ ∧ a ≠ ⟨1, by decide⟩ := by
  refine ⟨isPrime_two, ?_⟩
  rintro ⟨⟨v, hv⟩, h0, h1⟩
  have hv0 : v ≠ 0 := fun h ↦ h0 (Fin.ext h)
  have hv1 : v ≠ 1 := fun h ↦ h1 (Fin.ext h)
  omega

/-- Appendix A Corruption Abort-Free Invariant (L1084–1088):
If the adversary punctured `m*` before corrupting (`T` was obtained by applying `bfUpdate`
on `m*` followed by any further puncturing history `after`) and `H j* m* = l*`,
then `T[l*] = true`, so `B` NEVER aborts on the corruption query! -/
theorem red_abort_invariant_corruption {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (T_before : BFTable l) (mStar : Msg) (after : List Msg)
    (jStar : Fin k) (lStar : Fin l) (hH : H jStar mStar = lStar) :
    bfUpdateHistory H (bfUpdate H T_before mStar) after lStar = true := by
  apply bfUpdateHistory_monotone
  rw [← hH]
  exact bfUpdate_sets_positions H T_before mStar jStar

/-! ### 6. Appendix A Statistical-Distance, Probability & Advantage Bounds -/

/-- Exact Total Variation Distance Identity (Appendix A Items 1–4, L1064–1067):
Between the uniform distribution on a finite set of size `n ≥ 2` and the uniform distribution
on a subset of size `n - 1` (omitting one element),
  `TVD = (1/n + (n - 1) * (1/(n - 1) - 1/n)) / 2 = 1 / n`. -/
theorem tvd_uniform_punctured (n : Nat) (hn : 2 ≤ n) :
    ((1 : Rat) / (n : Rat) +
      ((n : Rat) - 1) * ((1 : Rat) / ((n : Rat) - 1) - (1 : Rat) / (n : Rat))) / 2
    = (1 : Rat) / (n : Rat) := by
  have hn0 : (n : Rat) ≠ 0 := by
    intro h0
    have hnum := congrArg Rat.num h0
    change (n : Int) = 0 at hnum
    omega
  have hn1 : (n : Rat) - 1 ≠ 0 := by
    intro h0
    have h1 : (n : Rat) = 1 := by grind
    have hnum := congrArg Rat.num h1
    change (n : Int) = 1 at hnum
    omega
  grind

private theorem rat_nat_pos {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat) := by
  have h1 : (0 : Int) < (n : Int) := by omega
  exact Rat.intCast_lt_intCast.mpr h1

private theorem rat_nat_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  have h1 : (0 : Int) ≤ (n : Int) := by omega
  exact Rat.intCast_le_intCast.mpr h1

private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

/-- Exact Appendix A Statistical-Distance Bound `δ` (L1078–1079):
For all `p ≥ 2`, `l ≥ 1`, `Qm ≥ 0`, `Qpk ≥ 0`:
  `1/p + (l - 1)/(p - 1) + Qm/(p - 1) + (Qpk + 1)/p < (l + Qm + Qpk + 1)/(p - 1) = δ`,
and in particular `≤ δ` (with exact slack `(Qpk + 2) / (p * (p - 1)) > 0`). -/
theorem appendixA_delta_bound (p l Qm Qpk : Nat) (hp : 2 ≤ p) :
    let pr : Rat := (p : Rat)
    let lr : Rat := (l : Rat)
    let qmr : Rat := (Qm : Rat)
    let qpkr : Rat := (Qpk : Rat)
    let lhs := 1 / pr + (lr - 1) / (pr - 1) + qmr / (pr - 1) + (qpkr + 1) / pr
    let δ := (lr + qmr + qpkr + 1) / (pr - 1)
    δ - lhs = (qpkr + 2) / (pr * (pr - 1)) ∧ lhs < δ ∧ lhs ≤ δ := by
  dsimp only
  have hp_pos : (0 : Rat) < (p : Rat) := rat_nat_pos (by omega)
  have hpm1_eq : (p : Rat) - 1 = ((p - 1 : Nat) : Rat) := by
    have hnat : (p - 1) + 1 = p := by omega
    have hadd := Rat.natCast_add (p - 1) 1
    rw [hnat] at hadd
    grind
  have hpm1_pos : (0 : Rat) < (p : Rat) - 1 := by
    rw [hpm1_eq]
    exact rat_nat_pos (by omega)
  have hp_ne : (p : Rat) ≠ 0 := by grind
  have hpm1_ne : (p : Rat) - 1 ≠ 0 := by grind
  have hdiff : ((l : Rat) + (Qm : Rat) + (Qpk : Rat) + 1) / ((p : Rat) - 1) -
      (1 / (p : Rat) + ((l : Rat) - 1) / ((p : Rat) - 1) +
       (Qm : Rat) / ((p : Rat) - 1) + ((Qpk : Rat) + 1) / (p : Rat)) =
      ((Qpk : Rat) + 2) / ((p : Rat) * ((p : Rat) - 1)) := by
    grind
  have hnum_pos : (0 : Rat) < (Qpk : Rat) + 2 := by
    have h0 := rat_nat_nonneg Qpk
    grind
  have hden_pos : (0 : Rat) < (p : Rat) * ((p : Rat) - 1) := Rat.mul_pos hp_pos hpm1_pos
  have hslack_pos : (0 : Rat) < ((Qpk : Rat) + 2) / ((p : Rat) * ((p : Rat) - 1)) :=
    rat_div_pos hnum_pos hden_pos
  have hlt : 1 / (p : Rat) + ((l : Rat) - 1) / ((p : Rat) - 1) +
      (Qm : Rat) / ((p : Rat) - 1) + ((Qpk : Rat) + 1) / (p : Rat) <
      ((l : Rat) + (Qm : Rat) + (Qpk : Rat) + 1) / ((p : Rat) - 1) := by
    grind
  exact ⟨hdiff, hlt, Rat.le_of_lt hlt⟩

/-- Appendix A Final Advantage Chain (Eq. `pixelpp-proof-final`, L1094–1098):
Given `ε_B ≥ p2`, `p2 ≥ p1 - δ`, and `p1 = ε_A / (k * Qm)`, we obtain
`ε_B ≥ ε_A / (k * Qm) - δ`. -/
theorem appendixA_final_advantage_bound (εA εB p1 p2 δ : Rat) (k Qm : Nat)
    (h1 : p2 ≤ εB) (h2 : p1 - δ ≤ p2) (h3 : p1 = εA / ((k : Rat) * (Qm : Rat))) :
    εA / ((k : Rat) * (Qm : Rat)) - δ ≤ εB := by
  grind

/-- Section 2.3 Reduction Direction Check (L170–171):
Any solver for `2-wBDHI*_3` (given `g1^α, g1^{α^2}, g2^α, g2^{α^2}, g1^γ, g2^γ`)
immediately lifts to a solver for `2-BDHE*_3` (which additionally receives `g1^{α^4}, g2^{α^4}`)
by ignoring the two extra inputs, achieving the exact same target `e(g1, g2)^{γ α^3}`.
Contrapositively, hardness of `2-BDHE*_3` implies hardness of `2-wBDHI*_3`. -/
theorem reduction_2wbdhi_implies_2bdhe_solver {F : Type} [Field F] (P : Type3Pairing F)
    (solverWBDHI : P.G1 → P.G1 → P.G1 → P.G2 → P.G2 → P.G2 → P.GT) :
    let solverBDHE := fun (a1 a2 _a4 g1g : P.G1) (b1 b2 _b4 g2g : P.G2) ↦
      solverWBDHI a1 a2 g1g b1 b2 g2g
    ∀ α γ : F,
      (solverWBDHI (P.grp1.pow P.g1 α) (P.grp1.pow P.g1 (α ^ 2)) (P.grp1.pow P.g1 γ)
                   (P.grp2.pow P.g2 α) (P.grp2.pow P.g2 (α ^ 2)) (P.grp2.pow P.g2 γ) =
       P.grpT.pow P.gt (γ * α ^ 3))
      ↔
      (solverBDHE (P.grp1.pow P.g1 α) (P.grp1.pow P.g1 (α ^ 2)) (P.grp1.pow P.g1 (α ^ 4))
                  (P.grp1.pow P.g1 γ)
                  (P.grp2.pow P.g2 α) (P.grp2.pow P.g2 (α ^ 2)) (P.grp2.pow P.g2 (α ^ 4))
                  (P.grp2.pow P.g2 γ) =
       P.grpT.pow P.gt (γ * α ^ 3)) := by
  intro solverBDHE α γ
  exact Iff.rfl

end RepairedPixelPP

/-! ### Axiom Verification -/
#print axioms RepairedPixelPP.primeFinField
#print axioms RepairedPixelPP.isPrime_two
#print axioms RepairedPixelPP.isPrime_five
#print axioms RepairedPixelPP.canonicalPairing
#print axioms RepairedPixelPP.Type3Pairing.e_injective_left
#print axioms RepairedPixelPP.repaired_sign_selects_valid_omega
#print axioms RepairedPixelPP.repaired_sync_agreement
#print axioms RepairedPixelPP.red_real_sig_collapsed
#print axioms RepairedPixelPP.repaired_multisig_correctness
#print axioms RepairedPixelPP.repaired_single_signer_correctness
#print axioms RepairedPixelPP.repaired_sigagg_rejects_mismatch
#print axioms RepairedPixelPP.RedSetup.red_setup_bijection
#print axioms RepairedPixelPP.RedSetup.red_challenge_pop_valid
#print axioms RepairedPixelPP.RedSetup.red_key_identity_F
#print axioms RepairedPixelPP.RedSetup.red_key_identity_F_target
#print axioms RepairedPixelPP.RedSetup.red_key_identity_hx
#print axioms RepairedPixelPP.RedSetup.red_sim_key_components_correct
#print axioms RepairedPixelPP.RedSetup.red_key_randomness_bijection
#print axioms RepairedPixelPP.RedSetup.red_sim_sign_at_lstar_correct
#print axioms RepairedPixelPP.RedSetup.red_sign_randomness_bijection
#print axioms RepairedPixelPP.RedSetup.red_pop_extraction
#print axioms RepairedPixelPP.RedSetup.red_forged_sigma1_structure
#print axioms RepairedPixelPP.RedSetup.red_target_extraction
#print axioms RepairedPixelPP.RedSetup.red_duplicate_pkstar_breaks_literal_extraction
#print axioms RepairedPixelPP.RedSetup.red_duplicate_pkstar_concrete_Z5
#print axioms RepairedPixelPP.RedSetup.red_generalized_multiplicity_extraction
#print axioms RepairedPixelPP.red_p_eq_2_sampling_empty
#print axioms RepairedPixelPP.red_abort_invariant_corruption
#print axioms RepairedPixelPP.tvd_uniform_punctured
#print axioms RepairedPixelPP.appendixA_delta_bound
#print axioms RepairedPixelPP.appendixA_final_advantage_bound
#print axioms RepairedPixelPP.reduction_2wbdhi_implies_2bdhe_solver
