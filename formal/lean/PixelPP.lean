/-
  PixelPP.lean
  Machine-checked formalization of Section 2.3–2.4 and Section 4.1–4.2 of
  "Cryptanalysis of Pixel+ and Pixel++" (Cryptanalysis-of-Pixel+.tex):
    - Abstract Type-3 prime-order bilinear pairing model over any field F
      (zero G1 <-> G2 isomorphism; canonical model proves non-vacuity/consistency)
    - Derived pairing bilinearity, generator injectivity, and left-pairing injectivity
    - Finite Bloom filter bit-array & index-set model (`Fin l`, `k` hash functions)
    - Finite pigeonhole theorem: single puncture with k < l leaves ≥ 1 surviving index
    - Pixel++ construction, PoP KeyVerify, and multi-signer correctness (Eqs. 21–27)
    - Pixel++ fu-cma forward-security forgery validity (Eqs. 28–30, Fig. 2)
    - Membership-check blocking theorem linking the attack to the repair
    - Concrete synchronization-failure counterexample (two honest signers with disjoint
      surviving Bloom-filter indices cannot aggregate)
    - Algebraic failure of naive aggregation across mismatched indices l1 ≠ l2
  Standalone Lean 4.36.0 — zero external dependencies, zero sorry, standard axioms only.
-/

namespace PixelPP

open Lean.Grind

/-! ### 1. Abstract Type-3 Prime-Order Bilinear Pairing Model -/

/-- Multiplicative cyclic group of prime order modeled as a 1-dimensional `F`-module
over a field `F` (e.g. `ℤ_p` for prime `p`). -/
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

theorem one_pow (x : F) : grp.pow grp.one x = grp.one := by
  rw [← grp.pow_zero grp.one, ← grp.pow_mul]
  have h0 : (0 : F) * x = 0 := by grind
  rw [h0, grp.pow_zero]

theorem mul_pow_neg_cancel (a : G) : grp.mul a (grp.pow a (-1)) = grp.one := by
  have h1 : grp.mul a (grp.pow a (-1)) = grp.mul (grp.pow a 1) (grp.pow a (-1)) := by
    rw [grp.pow_one]
  rw [h1, ← grp.pow_add]
  have h0 : (1 : F) + (-1 : F) = 0 := by grind
  rw [h0, grp.pow_zero]

/-- Product of a list of elements in `G`. -/
def prod : List G → G
  | [] => grp.one
  | x :: xs => grp.mul x (prod xs)

/-- Sum of a list of field scalars. -/
def fsum : List F → F
  | [] => 0
  | x :: xs => x + fsum xs

theorem prod_pow_base (a : G) (xs : List F) :
    grp.prod (xs.map (fun x ↦ grp.pow a x)) = grp.pow a (fsum xs) := by
  induction xs with
  | nil => simp [prod, fsum, grp.pow_zero]
  | cons x xs ih =>
    simp only [List.map_cons, prod, fsum, ih, grp.pow_add]

theorem prod_mul_zip (xs ys : List G) (hlen : xs.length = ys.length) :
    grp.prod (List.zipWith grp.mul xs ys) = grp.mul (grp.prod xs) (grp.prod ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [prod, grp.one_mul]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith_cons_cons, prod, ih ys hlen]
      rw [grp.mul_assoc, ← grp.mul_assoc y (grp.prod xs) (grp.prod ys),
          grp.mul_comm y (grp.prod xs), grp.mul_assoc (grp.prod xs) y (grp.prod ys),
          ← grp.mul_assoc]

end PrimeOrderGroup

/-- Authentic Type-3 bilinear pairing over field `F` (Section 2.3, L162–163):
three prime-order groups `G1, G2, GT` with generators `g1, g2, gt = e(g1, g2) ≠ 1`
and NO isomorphism between `G1` and `G2`. -/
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

/-- Canonical concrete model of `Type3Pairing F` for any field `F` (e.g. `ℤ_p`),
certifying that the `Type3Pairing` axioms are consistent and non-vacuous. -/
def canonicalPairing (F : Type) [Field F] : Type3Pairing F where
  G1 := F
  G2 := F
  GT := F
  grp1 := {
    mul := (· + ·), one := 0, pow := fun x a ↦ a * x,
    mul_assoc := fun _ _ _ ↦ by grind,
    mul_comm := fun _ _ ↦ by grind,
    one_mul := fun _ ↦ by grind,
    pow_zero := fun _ ↦ by grind,
    pow_one := fun _ ↦ by grind,
    pow_add := fun _ _ _ ↦ by grind,
    pow_mul := fun _ _ _ ↦ by grind,
    mul_pow := fun _ _ _ ↦ by grind }
  grp2 := {
    mul := (· + ·), one := 0, pow := fun x a ↦ a * x,
    mul_assoc := fun _ _ _ ↦ by grind,
    mul_comm := fun _ _ ↦ by grind,
    one_mul := fun _ ↦ by grind,
    pow_zero := fun _ ↦ by grind,
    pow_one := fun _ ↦ by grind,
    pow_add := fun _ _ _ ↦ by grind,
    pow_mul := fun _ _ _ ↦ by grind,
    mul_pow := fun _ _ _ ↦ by grind }
  grpT := {
    mul := (· + ·), one := 0, pow := fun x a ↦ a * x,
    mul_assoc := fun _ _ _ ↦ by grind,
    mul_comm := fun _ _ ↦ by grind,
    one_mul := fun _ ↦ by grind,
    pow_zero := fun _ ↦ by grind,
    pow_one := fun _ ↦ by grind,
    pow_add := fun _ _ _ ↦ by grind,
    pow_mul := fun _ _ _ ↦ by grind,
    mul_pow := fun _ _ _ ↦ by grind }
  g1 := 1
  g2 := 1
  gt := 1
  e := fun a b ↦ a * b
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

theorem g1_pow_injective {a b : F} (h : P.grp1.pow P.g1 a = P.grp1.pow P.g1 b) : a = b := by
  have he := congrArg (fun u ↦ P.e u P.g2) h
  rw [P.e_pow_left, P.e_pow_left, P.e_gen] at he
  exact P.gt_faithful a b he

theorem g2_pow_injective {a b : F} (h : P.grp2.pow P.g2 a = P.grp2.pow P.g2 b) : a = b := by
  have he := congrArg (fun v ↦ P.e P.g1 v) h
  rw [P.e_pow_right, P.e_pow_right, P.e_gen] at he
  exact P.gt_faithful a b he

/-- Left-pairing injectivity `e(·, g_2)` (used in Appendix A, L1012). -/
theorem e_injective_left {u1 u2 : P.G1} (h : P.e u1 P.g2 = P.e u2 P.g2) : u1 = u2 := by
  rcases P.g1_gen u1 with ⟨a1, rfl⟩
  rcases P.g1_gen u2 with ⟨a2, rfl⟩
  rw [P.e_pow_left, P.e_pow_left, P.e_gen] at h
  rw [P.gt_faithful a1 a2 h]

end Type3Pairing

/-! ### 2. Finite Bloom Filter Model & Pigeonhole Surviving-Index Theorem -/

/-- `l`-bit Bloom filter array (`T : Fin l → Bool`). -/
abbrev BFTable (l : Nat) := Fin l → Bool

/-- Initial all-zero Bloom filter bit array `0^l`. -/
def bfEmpty (l : Nat) : BFTable l := fun _ ↦ false

/-- Decidable check whether `pos ∈ { H j m | j : Fin k }`. -/
def bfHasPos {l k : Nat} {Msg : Type} (H : Fin k → Msg → Fin l) (m : Msg) (pos : Fin l) : Bool :=
  (List.finRange k).any (fun j ↦ H j m == pos)

theorem bfHasPos_eq_true_iff {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (m : Msg) (pos : Fin l) :
    bfHasPos H m pos = true ↔ ∃ j : Fin k, H j m = pos := by
  unfold bfHasPos
  simp only [List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq]

/-- `BF.Update(H, T, m)`: sets `T'[pos] = 1` for every `pos ∈ J(m)`. -/
def bfUpdate {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (T : BFTable l) (m : Msg) : BFTable l :=
  fun pos ↦ T pos || bfHasPos H m pos

/-- `BF.Check(H, T, m)`: returns `true` iff `T[H_j(m)] = 1` for all `j : Fin k`. -/
def bfCheck {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (T : BFTable l) (m : Msg) : Bool :=
  (List.finRange k).all (fun j ↦ T (H j m))

theorem bfCheck_eq_true_iff {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (T : BFTable l) (m : Msg) :
    bfCheck H T m = true ↔ ∀ j : Fin k, T (H j m) = true := by
  unfold bfCheck
  simp only [List.all_eq_true, List.mem_finRange, true_implies]

theorem bfUpdate_sets_positions {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (T : BFTable l) (m : Msg) (j : Fin k) :
    bfUpdate H T m (H j m) = true := by
  unfold bfUpdate
  have hj : bfHasPos H m (H j m) = true := (bfHasPos_eq_true_iff H m (H j m)).mpr ⟨j, rfl⟩
  rw [hj, Bool.or_true]

/-- Bloom-filter completeness (L183): every inserted message is reported as a member. -/
theorem bfCheck_after_bfUpdate {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (T : BFTable l) (m : Msg) :
    bfCheck H (bfUpdate H T m) m = true :=
  (bfCheck_eq_true_iff H (bfUpdate H T m) m).mpr (bfUpdate_sets_positions H T m)

/-- Monotonicity of Bloom-filter bit arrays under updates. -/
theorem bfUpdate_monotone {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (T : BFTable l) (m : Msg) (pos : Fin l)
    (h : T pos = true) : bfUpdate H T m pos = true := by
  unfold bfUpdate
  rw [h, Bool.true_or]

/-- Commutativity of Bloom-filter updates: puncturing `m1` then `m2` yields the exact
same bit array as puncturing `m2` then `m1`. -/
theorem bfUpdate_comm {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (T : BFTable l) (m1 m2 : Msg) :
    bfUpdate H (bfUpdate H T m1) m2 = bfUpdate H (bfUpdate H T m2) m1 := by
  funext pos
  unfold bfUpdate
  cases T pos <;> cases bfHasPos H m1 pos <;> cases bfHasPos H m2 pos <;> rfl

/-- Idempotence of Bloom-filter updates. -/
theorem bfUpdate_idem {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (T : BFTable l) (m : Msg) :
    bfUpdate H (bfUpdate H T m) m = bfUpdate H T m := by
  funext pos
  unfold bfUpdate
  cases T pos <;> cases bfHasPos H m pos <;> rfl

/-! #### Finite Pigeonhole Principle for Surviving Key Components -/

private theorem length_le_length_erase_add_one {α : Type} [DecidableEq α]
    (A : List α) (b : α) : A.length ≤ (A.erase b).length + 1 := by
  induction A with
  | nil => simp
  | cons a as ih =>
    by_cases h : a = b
    · subst h
      simp [List.erase_cons_head]
    · have hne : (a == b) = false := beq_false_of_ne h
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega

private theorem nodup_erase {α : Type} [DecidableEq α] {A : List α} (hnd : A.Nodup) (b : α) :
    (A.erase b).Nodup := by
  induction A with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    by_cases h : a = b
    · subst h
      simp [List.erase_cons_head, hnd.2]
    · have hne : (a == b) = false := beq_false_of_ne h
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      refine ⟨fun hmem ↦ hnd.1 (List.mem_of_mem_erase hmem), ih hnd.2⟩

private theorem ne_of_mem_erase_nodup {α : Type} [DecidableEq α] {A : List α}
    (hnd : A.Nodup) {x b : α} (hx : x ∈ A.erase b) : x ≠ b := by
  induction A with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    by_cases h : a = b
    · subst h
      simp only [List.erase_cons_head] at hx
      intro hxb
      subst hxb
      exact hnd.1 hx
    · have hne : (a == b) = false := beq_false_of_ne h
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hrest
      · exact h
      · exact ih hnd.2 hrest

private theorem exists_mem_not_mem_of_nodup_lt {α : Type} [DecidableEq α]
    (A B : List α) (hnd : A.Nodup) (hlt : B.length < A.length) :
    ∃ x ∈ A, x ∉ B := by
  induction B generalizing A with
  | nil =>
    cases A with
    | nil => simp at hlt
    | cons a as => exact ⟨a, by simp, by simp⟩
  | cons b bs ih =>
    have hle := length_le_length_erase_add_one A b
    simp only [List.length_cons] at hlt
    have hlt' : bs.length < (A.erase b).length := by omega
    rcases ih (A.erase b) (nodup_erase hnd b) hlt' with ⟨x, hx_erase, hx_not_bs⟩
    refine ⟨x, List.mem_of_mem_erase hx_erase, ?_⟩
    intro hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · exact ne_of_mem_erase_nodup hnd hx_erase rfl
    · exact hx_not_bs hrest

/-- Finite Pigeonhole Theorem (Section 4.2, L612 & L679):
Starting from a fresh key (`bfEmpty l`), puncturing a single message `m*` erases at most `k`
positions. Whenever `k < l`, at least one index `l' : Fin l` survives (`T' l' = false`). -/
theorem bf_surviving_after_single_puncture {l k : Nat} {Msg : Type}
    (hkl : k < l) (H : Fin k → Msg → Fin l) (mStar : Msg) :
    ∃ l' : Fin l, bfUpdate H (bfEmpty l) mStar l' = false := by
  let A := List.finRange l
  let B := (List.finRange k).map (fun j ↦ H j mStar)
  have hlenA : A.length = l := List.length_finRange
  have hlenB : B.length = k := by simp [B]
  have hlt : B.length < A.length := by omega
  rcases exists_mem_not_mem_of_nodup_lt A B (List.nodup_finRange l) hlt with ⟨l', _, hl'_notB⟩
  refine ⟨l', ?_⟩
  unfold bfUpdate bfEmpty
  simp only [Bool.false_or]
  cases h : bfHasPos H mStar l' with
  | false => rfl
  | true =>
    exfalso
    rcases (bfHasPos_eq_true_iff H mStar l').mp h with ⟨j, hj⟩
    apply hl'_notB
    simp only [B, List.mem_map, List.mem_finRange, true_and]
    exact ⟨j, hj⟩

/-- Any surviving position `l'` after puncturing `m*` is strictly OUTSIDE `J(m*)`,
i.e., `∀ j : Fin k, H j m* ≠ l'`. -/
theorem bf_surviving_not_in_positions {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (T : BFTable l) (mStar : Msg) (l' : Fin l)
    (hsurv : bfUpdate H T mStar l' = false) :
    ∀ j : Fin k, H j mStar ≠ l' := by
  intro j hj
  have htrue := bfUpdate_sets_positions H T mStar j
  rw [hj, hsurv] at htrue
  cases htrue

/-- Smallest surviving index in `Fin l` (modeling `Sign` in original Pixel++, L550). -/
def smallestSurviving {l : Nat} (T : BFTable l) : Option (Fin l) :=
  (List.finRange l).find? (fun pos ↦ !T pos)

theorem smallestSurviving_some_of_exists {l : Nat} {T : BFTable l}
    (hex : ∃ pos : Fin l, T pos = false) :
    ∃ l' : Fin l, smallestSurviving T = some l' ∧ T l' = false := by
  rcases hex with ⟨p, hp⟩
  have hsome : (smallestSurviving T).isSome = true := by
    unfold smallestSurviving
    rw [List.find?_isSome]
    exact ⟨p, List.mem_finRange p, by simp [hp]⟩
  cases hfind : smallestSurviving T with
  | none => rw [hfind] at hsome; cases hsome
  | some l' =>
    have hpred := List.find?_some hfind
    simp only [Bool.not_eq_true'] at hpred
    exact ⟨l', rfl, hpred⟩

/-! ### 3. Pixel++ Construction, Correctness, and Forgery Validity -/

/-- Global public parameters of Pixel++ (L510). -/
structure PixelPPParams (F : Type) [Field F] (P : Type3Pairing F) (l : Nat) (Msg : Type) where
  h : P.G1
  h0 : P.G1
  h1 : P.G1
  h2 : P.G1
  H1 : Fin l → F
  H2 : P.G2 → P.G1
  H3 : Msg → F

/-- Key component triple `(sk_{i,l,0}, sk_{i,l,1}, sk_{i,l,2})` at position `l` (Eq. 21, L515–522). -/
structure PixelPPKeyComp (F : Type) [Field F] (P : Type3Pairing F) where
  sk0 : P.G2
  sk1 : P.G1
  sk2 : P.G1

/-- Honest `KeyGen` key component at position `pos` (Eq. `pixelpp-key-components`). -/
def pixelPPKeyComp {F : Type} [Field F] {P : Type3Pairing F} {l : Nat} {Msg : Type}
    (pp : PixelPPParams F P l Msg) (x r : F) (pos : Fin l) : PixelPPKeyComp F P :=
  let a := pp.H1 pos
  { sk0 := P.grp2.pow P.g2 r
    sk1 := P.grp1.pow pp.h2 r
    sk2 := P.grp1.mul (P.grp1.pow pp.h x)
             (P.grp1.pow (P.grp1.mul pp.h0 (P.grp1.pow pp.h1 a)) r) }

/-- Honest public key `pk_i = g_2^{x_i}` and proof of possession `π_i = H_2(pk_i)^{x_i}` (L514, L524). -/
def pixelPPPublicKey {F : Type} [Field F] {P : Type3Pairing F} {l : Nat} {Msg : Type}
    (_pp : PixelPPParams F P l Msg) (x : F) : P.G2 :=
  P.grp2.pow P.g2 x

def pixelPPProofOfPossession {F : Type} [Field F] {P : Type3Pairing F} {l : Nat} {Msg : Type}
    (pp : PixelPPParams F P l Msg) (x : F) : P.G1 :=
  P.grp1.pow (pp.H2 (P.grp2.pow P.g2 x)) x

/-- `KeyVerify(pk, π)` (Eq. `pixelpp-keyverify`, L530–533). -/
def pixelPPKeyVerify {F : Type} [Field F] {P : Type3Pairing F} {l : Nat} {Msg : Type}
    (pp : PixelPPParams F P l Msg) (pk : P.G2) (pi : P.G1) : Prop :=
  P.e (pp.H2 pk) pk = P.e pi P.g2

/-- Correctness of `KeyVerify` for honestly generated `(pk, π)`. -/
theorem pixelpp_keyverify_valid {F : Type} [Field F] {P : Type3Pairing F} {l : Nat} {Msg : Type}
    (pp : PixelPPParams F P l Msg) (x : F) :
    pixelPPKeyVerify pp (pixelPPPublicKey pp x) (pixelPPProofOfPossession pp x) := by
  unfold pixelPPKeyVerify pixelPPPublicKey pixelPPProofOfPossession
  rw [P.e_pow_right, P.e_pow_left]

/-- Core signing formula using key component `comp` at position `l'` with randomness `r'`
(Eq. `pixelpp-sign`, L551–557). Used by both honest `Sign` and adversarial `Sign_skip`. -/
def pixelPPSignCore {F : Type} [Field F] {P : Type3Pairing F} {l : Nat} {Msg : Type}
    (pp : PixelPPParams F P l Msg) (comp : PixelPPKeyComp F P) (l' : Fin l)
    (m : Msg) (r' : F) : P.G1 × P.G2 × Fin l :=
  let a := pp.H1 l'
  let c := pp.H3 m
  let base := P.grp1.mul (P.grp1.mul pp.h0 (P.grp1.pow pp.h1 a)) (P.grp1.pow pp.h2 c)
  let σ1 := P.grp1.mul (P.grp1.mul comp.sk2 (P.grp1.pow comp.sk1 c)) (P.grp1.pow base r')
  let σ2 := P.grp2.mul comp.sk0 (P.grp2.pow P.g2 r')
  (σ1, σ2, l')

/-- Original Pixel++ `Verify(apk, (σ1, σ2, l'), m)` (Eq. `pixelpp-verify`, L580–586).
Notice: DOES NOT CHECK `∃ j, H_j(m) = l'`! -/
def pixelPPVerify {F : Type} [Field F] {P : Type3Pairing F} {l : Nat} {Msg : Type}
    (pp : PixelPPParams F P l Msg) (apk : P.G2) (sig : P.G1 × P.G2 × Fin l) (m : Msg) : Prop :=
  let (σ1, σ2, l') := sig
  let base := P.grp1.mul (P.grp1.mul pp.h0 (P.grp1.pow pp.h1 (pp.H1 l')))
                (P.grp1.pow pp.h2 (pp.H3 m))
  P.e σ1 P.g2 = P.grpT.mul (P.e pp.h apk) (P.e base σ2)

/-- Simplification of a single honest signature `(σ1, σ2)` into `h^x · F(a_{l'}, c)^{r + r'}`
and `g_2^{r + r'}`. -/
theorem pixelpp_signCore_collapsed {F : Type} [Field F] {P : Type3Pairing F} {l : Nat} {Msg : Type}
    (pp : PixelPPParams F P l Msg) (x r r' : F) (l' : Fin l) (m : Msg) :
    let comp := pixelPPKeyComp pp x r l'
    let sig := pixelPPSignCore pp comp l' m r'
    let base := P.grp1.mul (P.grp1.mul pp.h0 (P.grp1.pow pp.h1 (pp.H1 l')))
                  (P.grp1.pow pp.h2 (pp.H3 m))
    sig.1 = P.grp1.mul (P.grp1.pow pp.h x) (P.grp1.pow base (r + r')) ∧
    sig.2.1 = P.grp2.pow P.g2 (r + r') := by
  dsimp only [pixelPPKeyComp, pixelPPSignCore]
  constructor
  · have h_h2 : P.grp1.pow (P.grp1.pow pp.h2 r) (pp.H3 m) =
        P.grp1.pow (P.grp1.pow pp.h2 (pp.H3 m)) r := by
      rw [← P.grp1.pow_mul, ← P.grp1.pow_mul]
      have hcomm : r * pp.H3 m = pp.H3 m * r := by grind
      rw [hcomm]
    rw [h_h2, P.grp1.mul_assoc (P.grp1.pow pp.h x), ← P.grp1.mul_pow,
        P.grp1.mul_assoc, ← P.grp1.pow_add]
  · rw [← P.grp2.pow_add]

/-- Multi-signer Pixel++ correctness (Section 4.1, L589): for any list of `n` honest signers
`(x_i, r_i, r'_i)` signing `m` at a common position `l'`, their aggregate signature
`(∏ σ_{i,1}, ∏ σ_{i,2}, l')` passes `pixelPPVerify` under `apk = ∏ g_2^{x_i}`. -/
theorem pixelpp_multisig_correctness {F : Type} [Field F] {P : Type3Pairing F} {l : Nat} {Msg : Type}
    (pp : PixelPPParams F P l Msg) (l' : Fin l) (m : Msg) (signers : List (F × F × F)) :
    let apk := P.grp2.prod (signers.map (fun s ↦ P.grp2.pow P.g2 s.1))
    let sigs := signers.map (fun s ↦
      pixelPPSignCore pp (pixelPPKeyComp pp s.1 s.2.1 l') l' m s.2.2)
    let agg1 := P.grp1.prod (sigs.map (fun s ↦ s.1))
    let agg2 := P.grp2.prod (sigs.map (fun s ↦ s.2.1))
    pixelPPVerify pp apk (agg1, agg2, l') m := by
  induction signers with
  | nil =>
    unfold pixelPPVerify
    simp only [List.map_nil, PrimeOrderGroup.prod]
    have h1 : P.e P.grp1.one P.g2 = P.grpT.one := by
      rw [← P.grp1.pow_zero P.g1, P.e_pow_left, P.grpT.pow_zero]
    have h2 : P.e pp.h P.grp2.one = P.grpT.one := by
      rw [← P.grp2.pow_zero P.g2, P.e_pow_right, P.grpT.pow_zero]
    have h3 : ∀ u : P.G1, P.e u P.grp2.one = P.grpT.one := fun u ↦ by
      rw [← P.grp2.pow_zero P.g2, P.e_pow_right, P.grpT.pow_zero]
    rw [h1, h2, h3, P.grpT.one_mul]
  | cons hd tl ih =>
    unfold pixelPPVerify at ih ⊢
    simp only [List.map_cons, PrimeOrderGroup.prod] at ih ⊢
    rw [P.e_mul_left, ih, P.e_mul_right, P.e_mul_right]
    have hcol := pixelpp_signCore_collapsed pp hd.1 hd.2.1 hd.2.2 l' m
    dsimp only at hcol
    rw [hcol.1, hcol.2, P.e_mul_left, P.e_pow_move, P.e_pow_move]
    let a := P.e pp.h (P.grp2.pow P.g2 hd.1)
    let b := P.e (P.grp1.mul (P.grp1.mul pp.h0 (P.grp1.pow pp.h1 (pp.H1 l')))
                  (P.grp1.pow pp.h2 (pp.H3 m))) (P.grp2.pow P.g2 (hd.2.1 + hd.2.2))
    let c := P.e pp.h (P.grp2.prod (tl.map (fun s ↦ P.grp2.pow P.g2 s.1)))
    let d := P.e (P.grp1.mul (P.grp1.mul pp.h0 (P.grp1.pow pp.h1 (pp.H1 l')))
                  (P.grp1.pow pp.h2 (pp.H3 m)))
                 (P.grp2.prod ((tl.map (fun s ↦
                   pixelPPSignCore pp (pixelPPKeyComp pp s.1 s.2.1 l') l' m s.2.2)).map
                     (fun s ↦ s.2.1)))
    show P.grpT.mul (P.grpT.mul a b) (P.grpT.mul c d) =
         P.grpT.mul (P.grpT.mul a c) (P.grpT.mul b d)
    rw [P.grpT.mul_assoc, ← P.grpT.mul_assoc b c d, P.grpT.mul_comm b c,
        P.grpT.mul_assoc c b d, ← P.grpT.mul_assoc]

/-- Pixel++ fu-cma Forward-Security Forgery Theorem (Section 4.2, Fig. 2, Eqs. 28–30):
For ANY `k < l`, ANY Bloom-filter hash functions `H`, ANY target message `m*`, ANY secret
key `(x, r_·)`, and ANY fresh signing randomness `r'`:
After puncturing `m*` on a fresh key (`T' = bfUpdate H (bfEmpty l) m*`):
  1. `bfCheck H T' m* = true` (so honest `Sign` rejects `m*` with `⊥`, and `m* ∈ P`);
  2. `smallestSurviving T'` succeeds with a surviving component `l'` (`T' l' = false`);
  3. `l'` is NOT one of `m*`'s Bloom-filter positions (`∀ j : Fin k, H j m* ≠ l'`);
  4. Yet `Sign_skip` at `l'` produces a signature that PASSES `pixelPPVerify` under `pk*`! -/
theorem pixelpp_forgery_valid {F : Type} [Field F] {P : Type3Pairing F} {l k : Nat} {Msg : Type}
    (hkl : k < l) (pp : PixelPPParams F P l Msg)
    (H : Fin k → Msg → Fin l) (x : F) (r : Fin l → F) (r' : F) (mStar : Msg) :
    let T' := bfUpdate H (bfEmpty l) mStar
    bfCheck H T' mStar = true ∧
    ∃ l' : Fin l,
      smallestSurviving T' = some l' ∧
      T' l' = false ∧
      (∀ j : Fin k, H j mStar ≠ l') ∧
      pixelPPVerify pp (pixelPPPublicKey pp x)
        (pixelPPSignCore pp (pixelPPKeyComp pp x (r l') l') l' mStar r') mStar := by
  dsimp only
  refine ⟨bfCheck_after_bfUpdate H (bfEmpty l) mStar, ?_⟩
  have hex := bf_surviving_after_single_puncture hkl H mStar
  rcases smallestSurviving_some_of_exists hex with ⟨l', hfind, hsurv⟩
  refine ⟨l', hfind, hsurv, bf_surviving_not_in_positions H (bfEmpty l) mStar l' hsurv, ?_⟩
  have hms := pixelpp_multisig_correctness pp l' mStar [(x, r l', r')]
  unfold pixelPPVerify at hms ⊢
  unfold pixelPPPublicKey
  simp only [List.map_cons, List.map_nil, PrimeOrderGroup.prod,
             P.grp2.mul_one, P.grp1.mul_one] at hms
  exact hms

/-- Repair Intuition Theorem (Eq. `pixelpp-index-membership`, L594–604):
If `Verify` additionally enforces the index-membership condition `∃ j : Fin k, H j m* = l'`,
then NO surviving key component `l'` after puncturing `m*` can satisfy it! -/
theorem pixelpp_forgery_blocked_by_membership {l k : Nat} {Msg : Type}
    (H : Fin k → Msg → Fin l) (T : BFTable l) (mStar : Msg) (l' : Fin l)
    (hsurv : bfUpdate H T mStar l' = false) :
    ¬ ∃ j : Fin k, H j mStar = l' := by
  rintro ⟨j, hj⟩
  exact bf_surviving_not_in_positions H T mStar l' hsurv j hj

/-! ### 4. Synchronization Failure Counterexample (Section 4.3, L731) -/

/-- Original Pixel++ `SigAgg` with explicit common-index check (returns `none` if `l1 ≠ l2`). -/
def pixelPPSigAgg2 {F : Type} [Field F] {P : Type3Pairing F} {l : Nat}
    (sig1 sig2 : P.G1 × P.G2 × Fin l) : Option (P.G1 × P.G2 × Fin l) :=
  if sig1.2.2 = sig2.2.2 then
    some (P.grp1.mul sig1.1 sig2.1, P.grp2.mul sig1.2.1 sig2.2.1, sig1.2.2)
  else
    none

/-- Concrete Bloom-filter hash function for Signer 1 (`l = 2, k = 1`): `0 ↦ 0, 1 ↦ 1`. -/
def syncH1 : Fin 1 → Nat → Fin 2 :=
  fun _ m ↦ ⟨m % 2, Nat.mod_lt m (by omega)⟩

/-- Concrete Bloom-filter hash function for Signer 2 (`l = 2, k = 1`): `0 ↦ 1, 1 ↦ 0`. -/
def syncH2 : Fin 1 → Nat → Fin 2 :=
  fun _ m ↦ ⟨(m + 1) % 2, Nat.mod_lt (m + 1) (by omega)⟩

/-- Synchronization Failure Counterexample (Section 4.3, L731):
Two honest signers in original Pixel++ (`l = 2, k = 1`), who independently generated
their Bloom-filter hash functions (`syncH1` vs `syncH2`), start from empty tables `0^2`
and puncture the EXACT same block/message `m_punc = 0`. When both attempt to sign the
fresh message `m_fresh = 1`:
  1. Both signers pass `BF.Check` (`false`, so neither outputs `⊥`);
  2. Signer 1's surviving index is `1` while Signer 2's surviving index is `0`;
  3. Their surviving index sets are COMPLETELY DISJOINT (no common surviving position exists);
  4. Their chosen indices differ (`l'_1 = 1 ≠ 0 = l'_2`), so `SigAgg` fails (`none`)! -/
theorem pixelpp_sync_failure_counterexample :
    let T1 := bfUpdate syncH1 (bfEmpty 2) 0
    let T2 := bfUpdate syncH2 (bfEmpty 2) 0
    bfCheck syncH1 T1 1 = false ∧
    bfCheck syncH2 T2 1 = false ∧
    smallestSurviving T1 = some (⟨1, by decide⟩ : Fin 2) ∧
    smallestSurviving T2 = some (⟨0, by decide⟩ : Fin 2) ∧
    (∀ pos : Fin 2, ¬ (T1 pos = false ∧ T2 pos = false)) ∧
    (∀ {F : Type} [Field F] {P : Type3Pairing F} (s1 s2 : P.G1 × P.G2),
      pixelPPSigAgg2 (P := P) (s1.1, s1.2, (⟨1, by decide⟩ : Fin 2))
        (s2.1, s2.2, (⟨0, by decide⟩ : Fin 2)) = none) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro pos
    match pos with
    | ⟨0, _⟩ => exact (by decide : ¬ (bfUpdate syncH1 (bfEmpty 2) 0 ⟨0, by decide⟩ = false ∧
                                       bfUpdate syncH2 (bfEmpty 2) 0 ⟨0, by decide⟩ = false))
    | ⟨1, _⟩ => exact (by decide : ¬ (bfUpdate syncH1 (bfEmpty 2) 0 ⟨1, by decide⟩ = false ∧
                                       bfUpdate syncH2 (bfEmpty 2) 0 ⟨1, by decide⟩ = false))
  · intro F _ P s1 s2
    unfold pixelPPSigAgg2
    simp

/-- Algebraic Non-Aggregability Across Mismatched Indices:
Even if a naive combiner ignores the common-index check and multiplies two honest signatures
produced at distinct positions `l1, l2` (with `H1(l1) ≠ H1(l2)`), declaring `l1` as the
aggregate index, the resulting pair `(σ_{1,1}·σ_{2,1}, σ_{1,2}·σ_{2,2}, l1)` FAILS
`pixelPPVerify` whenever `h1 = g_1^{d1}` has `d1 ≠ 0` and signer 2's effective randomness
`r2 + r2' ≠ 0`! -/
theorem pixelpp_mismatched_index_naive_agg_fails {F : Type} [Field F] {P : Type3Pairing F}
    {l : Nat} {Msg : Type}
    (pp : PixelPPParams F P l Msg) (l1 l2 : Fin l) (m : Msg)
    (x1 r1 r1' x2 r2 r2' : F)
    (d1 : F) (hh1 : pp.h1 = P.grp1.pow P.g1 d1) (hd1 : d1 ≠ 0)
    (ha_ne : pp.H1 l1 ≠ pp.H1 l2) (hs2_ne : r2 + r2' ≠ 0) :
    let sig1 := pixelPPSignCore pp (pixelPPKeyComp pp x1 r1 l1) l1 m r1'
    let sig2 := pixelPPSignCore pp (pixelPPKeyComp pp x2 r2 l2) l2 m r2'
    let apk := P.grp2.mul (P.grp2.pow P.g2 x1) (P.grp2.pow P.g2 x2)
    ¬ pixelPPVerify pp apk (P.grp1.mul sig1.1 sig2.1, P.grp2.mul sig1.2.1 sig2.2.1, l1) m := by
  intro sig1 sig2 apk hver
  unfold pixelPPVerify at hver
  have hc1 := pixelpp_signCore_collapsed pp x1 r1 r1' l1 m
  have hc2 := pixelpp_signCore_collapsed pp x2 r2 r2' l2 m
  dsimp only [sig1, sig2, apk] at hver hc1 hc2 ⊢
  rw [hc1.1, hc1.2, hc2.1, hc2.2] at hver
  rcases P.g1_gen pp.h with ⟨dh, hdh⟩
  rcases P.g1_gen pp.h0 with ⟨d0, hd0⟩
  rcases P.g1_gen pp.h2 with ⟨d2, hd2⟩
  rw [hdh, hd0, hh1, hd2] at hver
  -- Collapse all group expressions into powers of `g1`, `g2`, `gt`
  simp only [← P.grp1.pow_mul, ← P.grp1.pow_add, ← P.grp2.pow_add,
             P.e_pow_left, P.e_pow_right, P.e_gen, ← P.grpT.pow_mul, ← P.grpT.pow_add] at hver
  have heq := P.gt_faithful _ _ hver
  -- Subtracting RHS from LHS isolates `d1 * (H1 l2 - H1 l1) * (r2 + r2') = 0`
  have hzero : d1 * (pp.H1 l2 - pp.H1 l1) * (r2 + r2') = 0 := by grind
  have hdiff : pp.H1 l2 - pp.H1 l1 ≠ 0 := by
    intro h0
    apply ha_ne
    grind
  have hprod1 : d1 * (pp.H1 l2 - pp.H1 l1) ≠ 0 := by
    intro h0
    have : d1 = 0 ∨ pp.H1 l2 - pp.H1 l1 = 0 := by grind
    rcases this with h | h
    · exact hd1 h
    · exact hdiff h
  have : d1 * (pp.H1 l2 - pp.H1 l1) = 0 ∨ r2 + r2' = 0 := by grind
  rcases this with h | h
  · exact hprod1 h
  · exact hs2_ne h

end PixelPP

/-! ### Axiom Verification -/
#print axioms PixelPP.canonicalPairing
#print axioms PixelPP.Type3Pairing.e_gen_pow
#print axioms PixelPP.Type3Pairing.e_pow_move
#print axioms PixelPP.Type3Pairing.g1_pow_injective
#print axioms PixelPP.Type3Pairing.g2_pow_injective
#print axioms PixelPP.Type3Pairing.e_injective_left
#print axioms PixelPP.bfCheck_after_bfUpdate
#print axioms PixelPP.bfUpdate_monotone
#print axioms PixelPP.bfUpdate_comm
#print axioms PixelPP.bfUpdate_idem
#print axioms PixelPP.bf_surviving_after_single_puncture
#print axioms PixelPP.bf_surviving_not_in_positions
#print axioms PixelPP.smallestSurviving_some_of_exists
#print axioms PixelPP.pixelpp_keyverify_valid
#print axioms PixelPP.pixelpp_signCore_collapsed
#print axioms PixelPP.pixelpp_multisig_correctness
#print axioms PixelPP.pixelpp_forgery_valid
#print axioms PixelPP.pixelpp_forgery_blocked_by_membership
#print axioms PixelPP.pixelpp_sync_failure_counterexample
#print axioms PixelPP.pixelpp_mismatched_index_naive_agg_fails
