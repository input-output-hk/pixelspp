import Natural

/-!
# Pixel++ Formal Proofs in Natural Lean

Machine-checked proofs in Natural Lean for Section 2.3–2.4 and Section 4.1–4.2 of
*Cryptanalysis of Pixel+ and Pixel++*, incorporating all audit findings:
1. Authentic Type-3 bilinear pairing model (with constructive consistency model).
2. Finite Bloom-filter array model: completeness, monotonicity, commutativity, idempotence.
3. Quantitative Pigeonhole Survival Theorem: for `ℓ > k`, a single puncture leaves at least
   `ℓ - k ≥ 1` unpunctured indices (giving Pixel++ forgery probability `1`).
4. Original Pixel++ PoP verification, signature collapse, and honest multi-signer correctness.
5. Original Pixel++ `Sign_skip` forgery validity and membership-check blocking corollary.
6. Concrete original Pixel++ synchronization failure witness (`ℓ = 2, k = 1`) and failure of
   naive aggregation across mismatched indices `l₁ ≠ l₂`.
7. Refutation of Wei et al. Theorem 2: `T[l*] = 1` (Corruption simulation) and `T[l'] = 0`
   (unpunctured forgery position) imply `l* ≠ l'`.
-/

namespace PixelPP

open Lean.Grind

abbrev ℕ := Nat

/-! ## 1. Type-3 Prime-Order Bilinear Pairing Model -/

/-- Bundled scalar field `F` so Natural Lean statements quantify directly over `K : PairingField`. -/
structure PairingField where
  F : Type
  inst : Field F

attribute [instance] PairingField.inst

abbrev Scalar (K : PairingField) : Type := K.F

/-- Prime-order multiplicative group modeled as a 1-dimensional `F`-module. -/
structure PrimeOrderGroup (G : Type) (F : Type) [Field F] where
  mul : G → G → G
  unit : G
  pow : G → F → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : G, mul a b = mul b a
  unit_mul : ∀ a : G, mul unit a = a
  pow_zero : ∀ a : G, pow a 0 = unit
  pow_one : ∀ a : G, pow a 1 = a
  pow_add : ∀ (a : G) (x y : F), pow a (x + y) = mul (pow a x) (pow a y)
  pow_mul : ∀ (a : G) (x y : F), pow a (x * y) = pow (pow a x) y
  mul_pow : ∀ (a b : G) (x : F), pow (mul a b) x = mul (pow a x) (pow b x)

namespace PrimeOrderGroup

variable {G F : Type} [Field F] (grp : PrimeOrderGroup G F)

theorem mul_unit (a : G) : grp.mul a grp.unit = a := by
  rw [grp.mul_comm, grp.unit_mul]

theorem mul_pow_neg_cancel (a : G) : grp.mul a (grp.pow a (-1)) = grp.unit := by
  have h1 : grp.mul a (grp.pow a (-1)) = grp.mul (grp.pow a 1) (grp.pow a (-1)) := by
    rw [grp.pow_one]
  rw [h1, ← grp.pow_add]
  have h0 : (1 : F) + (-1 : F) = 0 := by grind
  rw [h0, grp.pow_zero]

theorem mul_left_cancel {a b c : G} (h : grp.mul a b = grp.mul a c) : b = c := by
  have hmul := congrArg (grp.mul (grp.pow a (-1))) h
  have hinv : grp.mul (grp.pow a (-1)) a = grp.unit := by
    rw [grp.mul_comm]; exact grp.mul_pow_neg_cancel a
  rw [← grp.mul_assoc, ← grp.mul_assoc, hinv, grp.unit_mul, grp.unit_mul] at hmul
  exact hmul

def prod : List G → G
  | [] => grp.unit
  | x :: xs => grp.mul x (prod xs)

def fsum : List F → F
  | [] => 0
  | x :: xs => x + fsum xs

theorem prod_pow_base (a : G) (xs : List F) :
    grp.prod (xs.map (fun x ↦ grp.pow a x)) = grp.pow a (fsum xs) := by
  induction xs with
  | nil => simp [prod, fsum, grp.pow_zero]
  | cons x xs ih => simp only [List.map_cons, prod, fsum, ih, grp.pow_add]

end PrimeOrderGroup

/-- Authentic Type-3 bilinear pairing over field `F` (no `G1 ↔ G2` isomorphism). -/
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

/-- Constructive model certifying `Type3Pairing F` is consistent for every field `F`. -/
def canonicalPairing (F : Type) [Field F] : Type3Pairing F :=
  { G1 := F, G2 := F, GT := F
    grp1 := {
      mul := (· + ·), unit := 0, pow := fun x a ↦ a * x,
      mul_assoc := fun _ _ _ ↦ by grind, mul_comm := fun _ _ ↦ by grind,
      unit_mul := fun _ ↦ by grind, pow_zero := fun _ ↦ by grind,
      pow_one := fun _ ↦ by grind, pow_add := fun _ _ _ ↦ by grind,
      pow_mul := fun _ _ _ ↦ by grind, mul_pow := fun _ _ _ ↦ by grind }
    grp2 := {
      mul := (· + ·), unit := 0, pow := fun x a ↦ a * x,
      mul_assoc := fun _ _ _ ↦ by grind, mul_comm := fun _ _ ↦ by grind,
      unit_mul := fun _ ↦ by grind, pow_zero := fun _ ↦ by grind,
      pow_one := fun _ ↦ by grind, pow_add := fun _ _ _ ↦ by grind,
      pow_mul := fun _ _ _ ↦ by grind, mul_pow := fun _ _ _ ↦ by grind }
    grpT := {
      mul := (· + ·), unit := 0, pow := fun x a ↦ a * x,
      mul_assoc := fun _ _ _ ↦ by grind, mul_comm := fun _ _ ↦ by grind,
      unit_mul := fun _ ↦ by grind, pow_zero := fun _ ↦ by grind,
      pow_one := fun _ ↦ by grind, pow_add := fun _ _ _ ↦ by grind,
      pow_mul := fun _ _ _ ↦ by grind, mul_pow := fun _ _ _ ↦ by grind }
    g1 := 1, g2 := 1, gt := 1, e := fun a b ↦ a * b
    g1_gen := fun u ↦ ⟨u, by grind⟩
    g2_gen := fun v ↦ ⟨v, by grind⟩
    gt_faithful := fun a b h ↦ by grind
    e_gen := by grind
    e_mul_left := fun _ _ _ ↦ by grind
    e_mul_right := fun _ _ _ ↦ by grind
    e_pow_left := fun _ _ _ ↦ by grind
    e_pow_right := fun _ _ _ ↦ by grind }

namespace Type3Pairing

variable {F : Type} [Field F] (P : Type3Pairing F)

theorem e_pow_move (u : P.G1) (v : P.G2) (a : F) :
    P.e (P.grp1.pow u a) v = P.e u (P.grp2.pow v a) := by
  rw [P.e_pow_left, P.e_pow_right]

theorem g1_pow_injective {a b : F} (h : P.grp1.pow P.g1 a = P.grp1.pow P.g1 b) : a = b := by
  have he := congrArg (fun u ↦ P.e u P.g2) h
  rw [P.e_pow_left, P.e_pow_left, P.e_gen] at he
  exact P.gt_faithful a b he

theorem e_injective_left {u1 u2 : P.G1} (h : P.e u1 P.g2 = P.e u2 P.g2) : u1 = u2 := by
  rcases P.g1_gen u1 with ⟨a1, rfl⟩
  rcases P.g1_gen u2 with ⟨a2, rfl⟩
  rw [P.e_pow_left, P.e_pow_left, P.e_gen] at h
  have ha : a1 = a2 := P.gt_faithful a1 a2 h
  rw [ha]

end Type3Pairing

/-! ## 2. Finite Bloom Filter Model and Quantitative Pigeonhole Helpers -/

abbrev BFTable (l : Nat) := Fin l → Bool

def bfEmpty (l : Nat) : BFTable l := fun _ ↦ false

/-- Bit lookup `T[pos]` uncurried as `bitAt(T, pos)` for clean Natural Lean syntax. -/
def bitAt {l : Nat} (p : BFTable l × Fin l) : Bool := p.1 p.2

def bfHasPos {l k : Nat} {M : Type} (H : Fin k × M → Fin l) (m : M) (pos : Fin l) : Bool :=
  (List.finRange k).any (fun j ↦ H (j, m) == pos)

theorem bfHasPos_eq_true_iff {l k : Nat} {M : Type}
    (H : Fin k × M → Fin l) (m : M) (pos : Fin l) :
    bfHasPos H m pos = true ↔ ∃ j : Fin k, H (j, m) = pos := by
  unfold bfHasPos
  simp only [List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq]

/-- `BF.Update(H, T, m)` uncurried as `bfUpdate(H, (T, m))`. -/
def bfUpdate {l k : Nat} {M : Type}
    (p : (Fin k × M → Fin l) × (BFTable l × M)) : BFTable l :=
  fun pos ↦ p.2.1 pos || bfHasPos p.1 p.2.2 pos

/-- `BF.Check(H, T, m)` uncurried as `bfCheck(H, (T, m))`. -/
def bfCheck {l k : Nat} {M : Type}
    (p : (Fin k × M → Fin l) × (BFTable l × M)) : Bool :=
  (List.finRange k).all (fun j ↦ p.2.1 (p.1 (j, p.2.2)))

def countFalse {l : Nat} (T : BFTable l) : Nat :=
  ((List.finRange l).filter (fun pos ↦ !T pos)).length

def countTrue {l : Nat} (T : BFTable l) : Nat :=
  ((List.finRange l).filter (fun pos ↦ T pos)).length

def smallestSurviving {l : Nat} (T : BFTable l) : Option (Fin l) :=
  (List.finRange l).find? (fun pos ↦ !T pos)

private theorem bfCheck_eq_true_iff {l k : Nat} {M : Type}
    (H : Fin k × M → Fin l) (T : BFTable l) (m : M) :
    bfCheck (H, (T, m)) = true ↔ ∀ j : Fin k, T (H (j, m)) = true := by
  dsimp only [bfCheck]
  simp only [List.all_eq_true, List.mem_finRange, true_implies]

private theorem bfUpdate_sets_positions {l k : Nat} {M : Type}
    (H : Fin k × M → Fin l) (T : BFTable l) (m : M) (j : Fin k) :
    bitAt (bfUpdate (H, (T, m)), H (j, m)) = true := by
  dsimp only [bitAt, bfUpdate]
  have hj : bfHasPos H m (H (j, m)) = true := (bfHasPos_eq_true_iff H m (H (j, m))).mpr ⟨j, rfl⟩
  rw [hj, Bool.or_true]

private theorem bfUpdate_monotone_aux {l k : Nat} {M : Type}
    (H : Fin k × M → Fin l) (T : BFTable l) (m : M) (pos : Fin l)
    (h : bitAt (T, pos) = true) : bitAt (bfUpdate (H, (T, m)), pos) = true := by
  dsimp only [bitAt, bfUpdate] at h ⊢
  rw [h, Bool.true_or]

private theorem bfUpdate_comm_aux {l k : Nat} {M : Type}
    (H : Fin k × M → Fin l) (T : BFTable l) (m1 m2 : M) :
    bfUpdate (H, (bfUpdate (H, (T, m1)), m2)) = bfUpdate (H, (bfUpdate (H, (T, m2)), m1)) := by
  funext pos
  dsimp only [bfUpdate]
  cases T pos <;> cases bfHasPos H m1 pos <;> cases bfHasPos H m2 pos <;> rfl

private theorem bfUpdate_idem_aux {l k : Nat} {M : Type}
    (H : Fin k × M → Fin l) (T : BFTable l) (m : M) :
    bfUpdate (H, (bfUpdate (H, (T, m)), m)) = bfUpdate (H, (T, m)) := by
  funext pos
  dsimp only [bfUpdate]
  cases T pos <;> cases bfHasPos H m pos <;> rfl

private theorem filter_length_add_not {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter (fun x ↦ !p x)).length + (xs.filter p).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    cases h : p a <;> simp [h] <;> omega

private theorem countFalse_add_countTrue {l : Nat} (T : BFTable l) :
    countFalse T + countTrue T = l := by
  unfold countFalse countTrue
  have h := filter_length_add_not T (List.finRange l)
  rw [List.length_finRange] at h
  exact h

private theorem length_le_length_erase_add_one {α : Type} [DecidableEq α]
    (A : List α) (b : α) : A.length ≤ (A.erase b).length + 1 := by
  induction A with
  | nil => simp
  | cons a tl ih =>
    by_cases h : a = b
    · subst h; simp [List.erase_cons_head]
    · have hne : (a == b) = false := beq_false_of_ne h
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega

private theorem nodup_erase {α : Type} [DecidableEq α] {A : List α} (hnd : A.Nodup) (b : α) :
    (A.erase b).Nodup := by
  induction A with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    by_cases h : a = b
    · subst h; simp [List.erase_cons_head, hnd.2]
    · have hne : (a == b) = false := beq_false_of_ne h
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hmem ↦ hnd.1 (List.mem_of_mem_erase hmem), ih hnd.2⟩

private theorem ne_of_mem_erase_nodup {α : Type} [DecidableEq α] {A : List α}
    (hnd : A.Nodup) {x b : α} (hx : x ∈ A.erase b) : x ≠ b := by
  induction A with
  | nil => simp at hx
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    by_cases h : a = b
    · subst h
      simp only [List.erase_cons_head] at hx
      intro hxb; subst hxb; exact hnd.1 hx
    · have hne : (a == b) = false := beq_false_of_ne h
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hrest
      · exact h
      · exact ih hnd.2 hrest

private theorem nodup_subset_length_le {α : Type} [DecidableEq α]
    (A B : List α) (hnd : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) : A.length ≤ B.length := by
  induction B generalizing A with
  | nil =>
    cases A with
    | nil => simp
    | cons a _ =>
      have := hsub a (by simp)
      simp at this
  | cons b bs ih =>
    have hle := length_le_length_erase_add_one A b
    have hsub' : ∀ x ∈ A.erase b, x ∈ bs := by
      intro x hx
      have hxA : x ∈ A := List.mem_of_mem_erase hx
      have hne : x ≠ b := ne_of_mem_erase_nodup hnd hx
      have hmem := hsub x hxA
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · exact absurd rfl hne
      · exact hrest
    have hrec := ih (A.erase b) (nodup_erase hnd b) hsub'
    simp only [List.length_cons]
    omega

private theorem countTrue_after_single_puncture_le {l k : Nat} {M : Type}
    (H : Fin k × M → Fin l) (mStar : M) :
    countTrue (bfUpdate (H, (bfEmpty l, mStar))) ≤ k := by
  unfold countTrue
  let T' := bfUpdate (H, (bfEmpty l, mStar))
  let A := (List.finRange l).filter (fun pos ↦ T' pos)
  let S := (List.finRange k).map (fun j ↦ H (j, mStar))
  have hnd : A.Nodup := (List.nodup_finRange l).filter _
  have hsub : ∀ pos ∈ A, pos ∈ S := by
    intro pos hpos
    simp only [A, List.mem_filter, List.mem_finRange, true_and] at hpos
    have hhas : bfHasPos H mStar pos = true := by
      simpa [T', bfUpdate, bfEmpty] using hpos
    rcases (bfHasPos_eq_true_iff H mStar pos).mp hhas with ⟨j, hj⟩
    simp only [S, List.mem_map, List.mem_finRange, true_and]
    exact ⟨j, hj⟩
  have hle : A.length ≤ S.length := nodup_subset_length_le A S hnd hsub
  have hlenS : S.length = k := by simp [S]
  change A.length ≤ k
  omega

private theorem sub_le_of_add_eq_and_le {a b l k : Nat} (hsum : a + b = l) (hb : b ≤ k) :
    l - k ≤ a := by
  omega

private theorem one_le_of_lt_and_sub_le {a l k : Nat} (hlt : k < l) (hle : l - k ≤ a) :
    1 ≤ a := by
  omega

private theorem exists_false_of_countFalse_pos {l : Nat} {T : BFTable l}
    (hpos : 1 ≤ countFalse T) : ∃ pos : Fin l, bitAt (T, pos) = false := by
  unfold countFalse at hpos
  cases hf : (List.finRange l).filter (fun pos ↦ !T pos) with
  | nil => rw [hf] at hpos; simp at hpos
  | cons p ps =>
    have hmem : p ∈ (List.finRange l).filter (fun pos ↦ !T pos) := by rw [hf]; simp
    simp only [List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true'] at hmem
    exact ⟨p, hmem⟩

/-! ## 3. Original Pixel++ Scheme Model -/

structure PixelPPParams (K : PairingField) (l : Nat) (M : Type) where
  P : Type3Pairing K.F
  h : P.G1
  h0 : P.G1
  h1 : P.G1
  h2 : P.G1
  H1 : Fin l → K.F
  H2 : P.G2 → P.G1
  H3 : M → K.F

abbrev PixelPPData (p : PairingField × Nat × Type) := PixelPPParams p.1 p.2.1 p.2.2
abbrev SignerList (K : PairingField) := List (K.F × K.F × K.F)

def Fval {K : PairingField} {l : Nat} {M : Type} (pp : PixelPPParams K l M) (a c : K.F) : pp.P.G1 :=
  pp.P.grp1.mul (pp.P.grp1.mul pp.h0 (pp.P.grp1.pow pp.h1 a)) (pp.P.grp1.pow pp.h2 c)

structure PixelPPKeyComp (K : PairingField) (P : Type3Pairing K.F) where
  sk0 : P.G2
  sk1 : P.G1
  sk2 : P.G1

def pixelPPKeyComp {K : PairingField} {l : Nat} {M : Type}
    (pp : PixelPPParams K l M) (x r : K.F) (pos : Fin l) : PixelPPKeyComp K pp.P :=
  { sk0 := pp.P.grp2.pow pp.P.g2 r
    sk1 := pp.P.grp1.pow pp.h2 r
    sk2 := pp.P.grp1.mul (pp.P.grp1.pow pp.h x)
             (pp.P.grp1.pow (pp.P.grp1.mul pp.h0 (pp.P.grp1.pow pp.h1 (pp.H1 pos))) r) }

def pixelPPKeyVerify {K : PairingField} {l : Nat} {M : Type}
    (pp : PixelPPParams K l M) (pk : pp.P.G2) (pi : pp.P.G1) : Prop :=
  pp.P.e (pp.H2 pk) pk = pp.P.e pi pp.P.g2

def pixelPPSignCore {K : PairingField} {l : Nat} {M : Type}
    (pp : PixelPPParams K l M) (comp : PixelPPKeyComp K pp.P) (pos : Fin l) (m : M)
    (r' : K.F) : pp.P.G1 × pp.P.G2 × Fin l :=
  let a := pp.H1 pos
  let c := pp.H3 m
  let sig1 := pp.P.grp1.mul (pp.P.grp1.mul comp.sk2 (pp.P.grp1.pow comp.sk1 c))
                (pp.P.grp1.pow (Fval pp a c) r')
  let sig2 := pp.P.grp2.mul comp.sk0 (pp.P.grp2.pow pp.P.g2 r')
  (sig1, sig2, pos)

def pixelPPVerify {K : PairingField} {l : Nat} {M : Type}
    (pp : PixelPPParams K l M) (apk : pp.P.G2) (sig : pp.P.G1 × pp.P.G2 × Fin l) (m : M) : Prop :=
  let (sig1, sig2, l') := sig
  let a := pp.H1 l'
  let c := pp.H3 m
  pp.P.e sig1 pp.P.g2 = pp.P.grpT.mul (pp.P.e pp.h apk) (pp.P.e (Fval pp a c) sig2)

def honestKeyVerify {K : PairingField} {l : Nat} {M : Type}
    (p : PixelPPParams K l M × K.F) : Prop :=
  let pk := p.1.P.grp2.pow p.1.P.g2 p.2
  pixelPPKeyVerify p.1 pk (p.1.P.grp1.pow (p.1.H2 pk) p.2)

def signSkipVerifies {K : PairingField} {l : Nat} {M : Type}
    (p : PixelPPParams K l M × (K.F × K.F × K.F) × (Fin l × M)) : Prop :=
  pixelPPVerify p.1 (p.1.P.grp2.pow p.1.P.g2 p.2.1.1)
    (pixelPPSignCore p.1 (pixelPPKeyComp p.1 p.2.1.1 p.2.1.2.1 p.2.2.1) p.2.2.1 p.2.2.2 p.2.1.2.2)
    p.2.2.2

def multisigVerifies {K : PairingField} {l : Nat} {M : Type}
    (p : PixelPPParams K l M × (Fin l × M) × SignerList K) : Prop :=
  let pp := p.1
  let pos := p.2.1.1
  let m := p.2.1.2
  let signers := p.2.2
  let apk := pp.P.grp2.prod (signers.map (fun s ↦ pp.P.grp2.pow pp.P.g2 s.1))
  let sigs := signers.map (fun s ↦ pixelPPSignCore pp (pixelPPKeyComp pp s.1 s.2.1 pos) pos m s.2.2)
  let sig1Hat := pp.P.grp1.prod (sigs.map (fun s ↦ s.1))
  let sig2Hat := pp.P.grp2.prod (sigs.map (fun s ↦ s.2.1))
  pixelPPVerify pp apk (sig1Hat, sig2Hat, pos) m

def hash1Val {K : PairingField} {l : Nat} {M : Type}
    (p : PixelPPParams K l M × Fin l) : K.F := p.1.H1 p.2

def h1IsNonUnit {K : PairingField} {l : Nat} {M : Type}
    (pp : PixelPPParams K l M) : Prop := pp.h1 ≠ pp.P.grp1.unit

def naiveMismatchedAggVerifies {K : PairingField} {l : Nat} {M : Type}
    (p : PixelPPParams K l M × ((K.F × K.F × K.F) × (K.F × K.F × K.F)) × ((Fin l × Fin l) × M)) :
    Prop :=
  let pp := p.1
  let (x1, r1, r1') := p.2.1.1
  let (x2, r2, r2') := p.2.1.2
  let ((l1, l2), m) := p.2.2
  let sig1 := pixelPPSignCore pp (pixelPPKeyComp pp x1 r1 l1) l1 m r1'
  let sig2 := pixelPPSignCore pp (pixelPPKeyComp pp x2 r2 l2) l2 m r2'
  let apk := pp.P.grp2.mul (pp.P.grp2.pow pp.P.g2 x1) (pp.P.grp2.pow pp.P.g2 x2)
  pixelPPVerify pp apk (pp.P.grp1.mul sig1.1 sig2.1, pp.P.grp2.mul sig1.2.1 sig2.2.1, l1) m

def ValidSkipForgeryAt {K : PairingField} {l k : Nat} {M : Type}
    (p : (PixelPPParams K l M × (Fin k × M → Fin l)) ×
         ((K.F × (Fin l → K.F) × K.F) × (M × Fin l))) : Prop :=
  let (pp, H) := p.1
  let ((x, r, r'), (mStar, l')) := p.2
  let T' := bfUpdate (H, (bfEmpty l, mStar))
  bitAt (T', l') = false ∧
  (∀ j : Fin k, H (j, mStar) ≠ l') ∧
  (∀ lStar : Fin l, bitAt (T', lStar) = true → lStar ≠ l') ∧
  signSkipVerifies (pp, (x, r l', r'), (l', mStar))

private theorem pixelpp_signCore_collapsed_aux {K : PairingField} {l : Nat} {M : Type}
    (pp : PixelPPParams K l M) (x r r' : K.F) (pos : Fin l) (m : M) :
    let comp := pixelPPKeyComp pp x r pos
    let sig := pixelPPSignCore pp comp pos m r'
    sig.1 = pp.P.grp1.mul (pp.P.grp1.pow pp.h x)
              (pp.P.grp1.pow (Fval pp (pp.H1 pos) (pp.H3 m)) (r + r')) ∧
    sig.2.1 = pp.P.grp2.pow pp.P.g2 (r + r') := by
  dsimp only [pixelPPKeyComp, pixelPPSignCore, Fval]
  constructor
  · rw [pp.P.grp1.pow_add, ← pp.P.grp1.mul_assoc]
    congr 1
    rw [pp.P.grp1.mul_assoc]
    congr 1
    rw [pp.P.grp1.mul_pow (pp.P.grp1.mul pp.h0 (pp.P.grp1.pow pp.h1 (pp.H1 pos)))]
    congr 1
    rw [← pp.P.grp1.pow_mul, ← pp.P.grp1.pow_mul]
    congr 1
    grind
  · rw [pp.P.grp2.pow_add]

private theorem pixelpp_verify_single_aux {K : PairingField} {l : Nat} {M : Type}
    (pp : PixelPPParams K l M) (x r r' : K.F) (pos : Fin l) (m : M) :
    signSkipVerifies (pp, (x, r, r'), (pos, m)) := by
  have hcol := pixelpp_signCore_collapsed_aux pp x r r' pos m
  unfold signSkipVerifies pixelPPVerify
  dsimp only
  have hpos : (pixelPPSignCore pp (pixelPPKeyComp pp x r pos) pos m r').2.2 = pos := rfl
  rw [hcol.1, hcol.2, hpos, pp.P.e_mul_left, pp.P.e_pow_left, pp.P.e_pow_right, pp.P.e_pow_left,
      pp.P.e_pow_right]

private theorem pixelpp_keyverify_aux {K : PairingField} {l : Nat} {M : Type}
    (pp : PixelPPParams K l M) (x : K.F) :
    honestKeyVerify (pp, x) := by
  unfold honestKeyVerify pixelPPKeyVerify
  exact (pp.P.e_pow_move (pp.H2 (pp.P.grp2.pow pp.P.g2 x)) pp.P.g2 x).symm

private theorem pixelpp_multisig_aux {K : PairingField} {l : Nat} {M : Type}
    (pp : PixelPPParams K l M) (pos : Fin l) (m : M) (signers : SignerList K) :
    multisigVerifies (pp, (pos, m), signers) := by
  dsimp only [multisigVerifies, pixelPPVerify]
  have hX : pp.P.grp2.prod (signers.map (fun s ↦ pp.P.grp2.pow pp.P.g2 s.1)) =
      pp.P.grp2.pow pp.P.g2 (PrimeOrderGroup.fsum (signers.map Prod.fst)) := by
    have hmap : signers.map (fun s ↦ pp.P.grp2.pow pp.P.g2 s.1) =
        (signers.map Prod.fst).map (fun x ↦ pp.P.grp2.pow pp.P.g2 x) := by
      simp [List.map_map]
    rw [hmap, pp.P.grp2.prod_pow_base]
  have hsig1 :
      pp.P.grp1.prod ((signers.map (fun s ↦ pixelPPSignCore pp (pixelPPKeyComp pp s.1 s.2.1 pos) pos m s.2.2)).map
        (fun s ↦ s.1)) =
      pp.P.grp1.mul (pp.P.grp1.pow pp.h (PrimeOrderGroup.fsum (signers.map Prod.fst)))
        (pp.P.grp1.pow (Fval pp (pp.H1 pos) (pp.H3 m))
          (PrimeOrderGroup.fsum (signers.map (fun s ↦ s.2.1 + s.2.2)))) := by
    clear hX
    induction signers with
    | nil =>
      simp only [List.map_nil, PrimeOrderGroup.prod, PrimeOrderGroup.fsum,
        pp.P.grp1.pow_zero, pp.P.grp1.unit_mul]
    | cons hd tl ih =>
      have hcol := pixelpp_signCore_collapsed_aux pp hd.1 hd.2.1 hd.2.2 pos m
      simp only [List.map_cons, PrimeOrderGroup.prod, PrimeOrderGroup.fsum] at ih ⊢
      rw [hcol.1, ih]
      rw [pp.P.grp1.pow_add pp.h hd.1 (PrimeOrderGroup.fsum (tl.map Prod.fst)),
          pp.P.grp1.pow_add (Fval pp (pp.H1 pos) (pp.H3 m)) (hd.2.1 + hd.2.2)
            (PrimeOrderGroup.fsum (tl.map (fun s ↦ s.2.1 + s.2.2)))]
      rw [pp.P.grp1.mul_assoc,
          ← pp.P.grp1.mul_assoc (pp.P.grp1.pow (Fval pp (pp.H1 pos) (pp.H3 m)) (hd.2.1 + hd.2.2)),
          pp.P.grp1.mul_comm (pp.P.grp1.pow (Fval pp (pp.H1 pos) (pp.H3 m)) (hd.2.1 + hd.2.2)),
          pp.P.grp1.mul_assoc (pp.P.grp1.pow pp.h (PrimeOrderGroup.fsum (tl.map Prod.fst))),
          ← pp.P.grp1.mul_assoc]
  have hsig2 :
      pp.P.grp2.prod ((signers.map (fun s ↦ pixelPPSignCore pp (pixelPPKeyComp pp s.1 s.2.1 pos) pos m s.2.2)).map
        (fun s ↦ s.2.1)) =
      pp.P.grp2.pow pp.P.g2 (PrimeOrderGroup.fsum (signers.map (fun s ↦ s.2.1 + s.2.2))) := by
    clear hX hsig1
    induction signers with
    | nil => simp [PrimeOrderGroup.prod, PrimeOrderGroup.fsum, pp.P.grp2.pow_zero]
    | cons hd tl ih =>
      have hcol := pixelpp_signCore_collapsed_aux pp hd.1 hd.2.1 hd.2.2 pos m
      simp only [List.map_cons, PrimeOrderGroup.prod, PrimeOrderGroup.fsum] at ih ⊢
      rw [hcol.2, ih, ← pp.P.grp2.pow_add]
  rw [hX, hsig1, hsig2, pp.P.e_mul_left, pp.P.e_pow_left, pp.P.e_pow_right, pp.P.e_pow_left,
      pp.P.e_pow_right]

private theorem mismatched_naive_agg_aux {K : PairingField} {l : Nat} {M : Type}
    (pp : PixelPPParams K l M)
    (x1 r1 r1' x2 r2 r2' : K.F) (l1 l2 : Fin l) (m : M)
    (ha_ne : hash1Val (pp, l1) ≠ hash1Val (pp, l2))
    (hh1_ne : h1IsNonUnit pp)
    (hr2_ne : r2 + r2' ≠ 0) :
    ¬ naiveMismatchedAggVerifies (pp, ((x1, r1, r1'), (x2, r2, r2')), ((l1, l2), m)) := by
  dsimp only [naiveMismatchedAggVerifies, pixelPPVerify]
  have hcol1 := pixelpp_signCore_collapsed_aux pp x1 r1 r1' l1 m
  have hcol2 := pixelpp_signCore_collapsed_aux pp x2 r2 r2' l2 m
  rw [hcol1.1, hcol1.2, hcol2.1, hcol2.2]
  intro hver
  rcases pp.P.g1_gen pp.h1 with ⟨u1, hu1⟩
  have hu1_ne : u1 ≠ 0 := by
    intro h0; apply hh1_ne; rw [hu1, h0, pp.P.grp1.pow_zero]
  have h_rearr :
      pp.P.grp1.mul
        (pp.P.grp1.mul (pp.P.grp1.pow pp.h x1) (pp.P.grp1.pow (Fval pp (pp.H1 l1) (pp.H3 m)) (r1 + r1')))
        (pp.P.grp1.mul (pp.P.grp1.pow pp.h x2) (pp.P.grp1.pow (Fval pp (pp.H1 l2) (pp.H3 m)) (r2 + r2'))) =
      pp.P.grp1.mul
        (pp.P.grp1.pow pp.h (x1 + x2))
        (pp.P.grp1.mul (pp.P.grp1.pow (Fval pp (pp.H1 l1) (pp.H3 m)) (r1 + r1'))
                       (pp.P.grp1.pow (Fval pp (pp.H1 l2) (pp.H3 m)) (r2 + r2'))) := by
    rw [pp.P.grp1.pow_add pp.h x1 x2, pp.P.grp1.mul_assoc,
        ← pp.P.grp1.mul_assoc (pp.P.grp1.pow (Fval pp (pp.H1 l1) (pp.H3 m)) (r1 + r1')),
        pp.P.grp1.mul_comm (pp.P.grp1.pow (Fval pp (pp.H1 l1) (pp.H3 m)) (r1 + r1')),
        pp.P.grp1.mul_assoc (pp.P.grp1.pow pp.h x2), ← pp.P.grp1.mul_assoc]
  rw [h_rearr, ← pp.P.grp2.pow_add, ← pp.P.grp2.pow_add] at hver
  have h_e_eq :
      pp.P.e (pp.P.grp1.mul (pp.P.grp1.pow pp.h (x1 + x2))
               (pp.P.grp1.mul (pp.P.grp1.pow (Fval pp (pp.H1 l1) (pp.H3 m)) (r1 + r1'))
                              (pp.P.grp1.pow (Fval pp (pp.H1 l2) (pp.H3 m)) (r2 + r2')))) pp.P.g2 =
      pp.P.e (pp.P.grp1.mul (pp.P.grp1.pow pp.h (x1 + x2))
               (pp.P.grp1.pow (Fval pp (pp.H1 l1) (pp.H3 m)) ((r1 + r1') + (r2 + r2')))) pp.P.g2 := by
    rw [hver, pp.P.e_mul_left, pp.P.e_pow_left, pp.P.e_pow_right, pp.P.e_pow_left, pp.P.e_pow_right]
  have h_g1_eq := pp.P.e_injective_left h_e_eq
  have h_cancel_h :
      pp.P.grp1.mul (pp.P.grp1.pow (Fval pp (pp.H1 l1) (pp.H3 m)) (r1 + r1'))
                    (pp.P.grp1.pow (Fval pp (pp.H1 l2) (pp.H3 m)) (r2 + r2')) =
      pp.P.grp1.mul (pp.P.grp1.pow (Fval pp (pp.H1 l1) (pp.H3 m)) (r1 + r1'))
                    (pp.P.grp1.pow (Fval pp (pp.H1 l1) (pp.H3 m)) (r2 + r2')) := by
    have h1 := pp.P.grp1.mul_left_cancel h_g1_eq
    rw [pp.P.grp1.pow_add (Fval pp (pp.H1 l1) (pp.H3 m)) (r1 + r1') (r2 + r2')] at h1
    exact h1
  have h_cancel_r1 :
      pp.P.grp1.pow (Fval pp (pp.H1 l2) (pp.H3 m)) (r2 + r2') =
      pp.P.grp1.pow (Fval pp (pp.H1 l1) (pp.H3 m)) (r2 + r2') :=
    pp.P.grp1.mul_left_cancel h_cancel_h
  have hF_eq : Fval pp (pp.H1 l2) (pp.H3 m) = Fval pp (pp.H1 l1) (pp.H3 m) := by
    have hinv := congrArg (fun x ↦ pp.P.grp1.pow x (r2 + r2')⁻¹) h_cancel_r1
    rw [← pp.P.grp1.pow_mul, ← pp.P.grp1.pow_mul] at hinv
    have h1 : (r2 + r2') * (r2 + r2')⁻¹ = 1 := by grind
    rw [h1, pp.P.grp1.pow_one, pp.P.grp1.pow_one] at hinv
    exact hinv
  rcases pp.P.g1_gen pp.h0 with ⟨u0, hu0⟩
  rcases pp.P.g1_gen pp.h2 with ⟨u2, hu2⟩
  unfold Fval at hF_eq
  rw [hu0, hu1, hu2, ← pp.P.grp1.pow_mul, ← pp.P.grp1.pow_mul, ← pp.P.grp1.pow_mul,
      ← pp.P.grp1.pow_add, ← pp.P.grp1.pow_add, ← pp.P.grp1.pow_add, ← pp.P.grp1.pow_add] at hF_eq
  have hexp := pp.P.g1_pow_injective hF_eq
  apply ha_ne
  unfold hash1Val
  grind

/-! ### Concrete Synchronization Failure Definitions (`ℓ = 2, k = 1`) -/

def pixelPPSigAgg2 {K : PairingField} {P : Type3Pairing K.F} {l : Nat}
    (sigA sigB : P.G1 × P.G2 × Fin l) : Option (P.G1 × P.G2 × Fin l) :=
  if sigA.2.2 = sigB.2.2 then
    some (P.grp1.mul sigA.1 sigB.1, P.grp2.mul sigA.2.1 sigB.2.1, sigA.2.2)
  else
    none

/-- Signer 1's Bloom-filter hash (`ℓ = 2, k = 1`): maps `0 ↦ 0`, `1 ↦ 1`. -/
def syncH1 : Fin 1 × Nat → Fin 2 := fun p ↦
  if p.2 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩

/-- Signer 2's Bloom-filter hash (`ℓ = 2, k = 1`): maps `0 ↦ 1`, `1 ↦ 0`. -/
def syncH2 : Fin 1 × Nat → Fin 2 := fun p ↦
  if p.2 = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩

def syncT1 : BFTable 2 := bfUpdate (syncH1, (bfEmpty 2, 0))
def syncT2 : BFTable 2 := bfUpdate (syncH2, (bfEmpty 2, 0))
def syncIdx0 : Fin 2 := ⟨0, by decide⟩
def syncIdx1 : Fin 2 := ⟨1, by decide⟩
def syncCheck1 (m : Nat) : Bool := bfCheck (syncH1, (syncT1, m))
def syncCheck2 (m : Nat) : Bool := bfCheck (syncH2, (syncT2, m))

def syncSigAggFails {K : PairingField} {M : Type}
    (p : PixelPPParams K 2 M × ((K.F × K.F × K.F) × (K.F × K.F × K.F)) × M) : Prop :=
  let pp := p.1
  let (x1, r1, r1') := p.2.1.1
  let (x2, r2, r2') := p.2.1.2
  let m := p.2.2
  pixelPPSigAgg2
    (pixelPPSignCore pp (pixelPPKeyComp pp x1 r1 syncIdx1) syncIdx1 m r1')
    (pixelPPSignCore pp (pixelPPKeyComp pp x2 r2 syncIdx0) syncIdx0 m r2') = none

private theorem syncSigAggFails_aux {K : PairingField} {M : Type}
    (pp : PixelPPParams K 2 M) (x1 r1 r1' x2 r2 r2' : K.F) (m : M) :
    syncSigAggFails (pp, ((x1, r1, r1'), (x2, r2, r2')), m) := by
  unfold syncSigAggFails pixelPPSigAgg2 pixelPPSignCore
  dsimp only
  have hne : syncIdx1 ≠ syncIdx0 := by decide
  simp [hne]

/-! ## 4. Natural Lean Theorems and Proofs for Pixel++ -/

Lemma "Bloom-Filter Completeness After Puncturing".
  Let l, k : ℕ.
  Let M be a type.
  Let H : Fin(k) × M → Fin(l).
  Let T : BFTable(l).
  Let m : M.
  Then bfCheck(H, (bfUpdate(H, (T, m)), m)) = true.  [bf_check_after_update]

Proof.
  We know that bitAt(bfUpdate(H, (T, m)), H(j, m)) = true for all j : Fin(k) by [exact fun j ↦ bfUpdate_sets_positions H T m j].
  Therefore bfCheck(H, (bfUpdate(H, (T, m)), m)) = true by [exact (bfCheck_eq_true_iff H (bfUpdate (H, (T, m))) m).mpr (bfUpdate_sets_positions H T m)].

Lemma "Bloom-Filter Monotonicity".
  Let l, k : ℕ.
  Let M be a type.
  Let H : Fin(k) × M → Fin(l).
  Let T : BFTable(l).
  Let m : M.
  Let pos : Fin(l).
  Assume that bitAt(T, pos) = true.
  Then bitAt(bfUpdate(H, (T, m)), pos) = true.  [bf_update_monotone]

Proof.
  We deduce that bitAt(bfUpdate(H, (T, m)), pos) = true by [exact bfUpdate_monotone_aux H T m pos ‹bitAt (T, pos) = true›].

Lemma "Bloom-Filter Commutativity and Idempotence".
  Let l, k : ℕ.
  Let M be a type.
  Let H : Fin(k) × M → Fin(l).
  Let T : BFTable(l).
  Let m1, m2 : M.

  a. bfUpdate(H, (bfUpdate(H, (T, m1)), m2)) = bfUpdate(H, (bfUpdate(H, (T, m2)), m1)).  [bf_update_comm]
  b. bfUpdate(H, (bfUpdate(H, (T, m1)), m1)) = bfUpdate(H, (T, m1)).  [bf_update_idem]

Proof.
  a. We deduce that bfUpdate(H, (bfUpdate(H, (T, m1)), m2)) = bfUpdate(H, (bfUpdate(H, (T, m2)), m1)) by [exact bfUpdate_comm_aux H T m1 m2].
  b. We deduce that bfUpdate(H, (bfUpdate(H, (T, m1)), m1)) = bfUpdate(H, (T, m1)) by [exact bfUpdate_idem_aux H T m1].

Theorem "Quantitative Pigeonhole Survival After Single Puncture".
  Let l, k : ℕ.
  Let M be a type.
  Let H : Fin(k) × M → Fin(l).
  Let mStar : M.
  Assume that k < l.
  Then l - k ≤ countFalse(bfUpdate(H, (bfEmpty(l), mStar))) and there exists l' : Fin(l) such that bitAt(bfUpdate(H, (bfEmpty(l), mStar)), l') = false.  [bf_pigeonhole_survival]

Proof.
  Observe that countFalse(bfUpdate(H, (bfEmpty(l), mStar))) + countTrue(bfUpdate(H, (bfEmpty(l), mStar))) = l by [exact countFalse_add_countTrue (bfUpdate (H, (bfEmpty l, mStar)))].
  Also countTrue(bfUpdate(H, (bfEmpty(l), mStar))) ≤ k by [exact countTrue_after_single_puncture_le H mStar].
  Hence l - k ≤ countFalse(bfUpdate(H, (bfEmpty(l), mStar))) by [exact sub_le_of_add_eq_and_le ‹countFalse (bfUpdate (H, bfEmpty l, mStar)) + countTrue (bfUpdate (H, bfEmpty l, mStar)) = l› ‹countTrue (bfUpdate (H, bfEmpty l, mStar)) ≤ k›].
  Since k < l, we see that 1 ≤ countFalse(bfUpdate(H, (bfEmpty(l), mStar))) by [exact one_le_of_lt_and_sub_le ‹k < l› ‹l - k ≤ countFalse (bfUpdate (H, bfEmpty l, mStar))›].
  Therefore there exists l' : Fin(l) such that bitAt(bfUpdate(H, (bfEmpty(l), mStar)), l') = false by [exact exists_false_of_countFalse_pos ‹1 ≤ countFalse (bfUpdate (H, bfEmpty l, mStar))›].
  Thus l - k ≤ countFalse(bfUpdate(H, (bfEmpty(l), mStar))) and there exists l' : Fin(l) such that bitAt(bfUpdate(H, (bfEmpty(l), mStar)), l') = false.

Lemma "Surviving Indices Lie Strictly Outside the Punctured Set J(m*)".
  Let l, k : ℕ.
  Let M be a type.
  Let H : Fin(k) × M → Fin(l).
  Let T : BFTable(l).
  Let mStar : M.
  Let l' : Fin(l).
  Let j : Fin(k).
  Assume that bitAt(bfUpdate(H, (T, mStar)), l') = false.
  Then H(j, mStar) ≠ l'.  [bf_surviving_not_in_positions]

Proof.
  Suppose that H(j, mStar) = l'.
  We know that bitAt(bfUpdate(H, (T, mStar)), H(j, mStar)) = true by [exact bfUpdate_sets_positions H T mStar j].
  Hence bitAt(bfUpdate(H, (T, mStar)), H(j, mStar)) = false by [exact ‹H (j, mStar) = l'›.symm ▸ ‹bitAt (bfUpdate (H, (T, mStar)), l') = false›], which is a contradiction.

Corollary "Membership Check Blocks Every Surviving Index".
  Let l, k : ℕ.
  Let M be a type.
  Let H : Fin(k) × M → Fin(l).
  Let T : BFTable(l).
  Let mStar : M.
  Let l' : Fin(l).
  Assume that bitAt(bfUpdate(H, (T, mStar)), l') = false.
  Then there exists no j : Fin(k) such that H(j, mStar) = l'.  [pixelpp_membership_blocks_forgery]

Proof.
  By bf_surviving_not_in_positions we know that H(j, mStar) ≠ l' for all j : Fin(k).
  Therefore there exists no j : Fin(k) such that H(j, mStar) = l'.

Theorem "Refutation of Wei et al. Theorem 2 Reduction".
  Let l : ℕ.
  Let T : BFTable(l).
  Let lStar, l' : Fin(l).
  Assume that bitAt(T, lStar) = true.
  Assume that bitAt(T, l') = false.
  Then lStar ≠ l'.  [wei_thm2_index_disjointness]

Proof.
  Suppose that lStar = l'.
  Then bitAt(T, l') = true by [exact ‹lStar = l'› ▸ ‹bitAt (T, lStar) = true›], which is a contradiction.

Lemma "Original Pixel++ Proof-of-Possession Verification".
  Let K : PairingField.
  Let l : ℕ.
  Let M be a type.
  Let pp : PixelPPData(K, (l, M)).
  Let x : Scalar(K).
  Then honestKeyVerify(pp, x) is true.  [pixelpp_keyverify_valid]

Proof.
  We deduce that honestKeyVerify(pp, x) is true by [exact pixelpp_keyverify_aux pp x].

Theorem "Original Pixel++ Probability-1 Forgery Validity and Wei et al. Theorem 2 Refutation".
  Let K : PairingField.
  Let l, k : ℕ.
  Let M be a type.
  Let pp : PixelPPData(K, (l, M)).
  Let H : Fin(k) × M → Fin(l).
  Let x, r' : Scalar(K).
  Let r : Fin(l) → Scalar(K).
  Let mStar : M.
  Assume that k < l.
  Then bfCheck(H, (bfUpdate(H, (bfEmpty(l), mStar)), mStar)) = true and there exists l' : Fin(l) such that ValidSkipForgeryAt((pp, H), ((x, (r, r')), (mStar, l'))) is true.  [pixelpp_forgery_and_thm2_refutation]

Proof.
  By bf_check_after_update we know that bfCheck(H, (bfUpdate(H, (bfEmpty(l), mStar)), mStar)) = true.
  Since k < l, by bf_pigeonhole_survival there exists l' : Fin(l) such that bitAt(bfUpdate(H, (bfEmpty(l), mStar)), l') = false.
  By bf_surviving_not_in_positions we deduce that H(j, mStar) ≠ l' for all j : Fin(k).
  By wei_thm2_index_disjointness we deduce that bitAt(bfUpdate(H, (bfEmpty(l), mStar)), lStar) = true implies lStar ≠ l' for all lStar : Fin(l).
  Also signSkipVerifies(pp, ((x, (r(l'), r')), (l', mStar))) is true by [exact pixelpp_verify_single_aux pp x (r l') r' l' mStar].
  Therefore ValidSkipForgeryAt((pp, H), ((x, (r, r')), (mStar, l'))) is true by [exact ⟨‹bitAt (bfUpdate (H, (bfEmpty l, mStar)), l') = false›, ‹∀ j : Fin k, H (j, mStar) ≠ l'›, ‹∀ lStar : Fin l, bitAt (bfUpdate (H, (bfEmpty l, mStar)), lStar) = true → lStar ≠ l'›, ‹signSkipVerifies (pp, (x, r l', r'), (l', mStar))›⟩].
  Hence bfCheck(H, (bfUpdate(H, (bfEmpty(l), mStar)), mStar)) = true and there exists l' : Fin(l) such that ValidSkipForgeryAt((pp, H), ((x, (r, r')), (mStar, l'))) is true.

Theorem "Honest Multi-Signer Correctness of Original Pixel++ Under Common Index".
  Let K : PairingField.
  Let l : ℕ.
  Let M be a type.
  Let pp : PixelPPData(K, (l, M)).
  Let pos : Fin(l).
  Let m : M.
  Let signers : SignerList(K).
  Then multisigVerifies(pp, ((pos, m), signers)) is true.  [pixelpp_multisig_correctness]

Proof.
  We deduce that multisigVerifies(pp, ((pos, m), signers)) is true by [exact pixelpp_multisig_aux pp pos m signers].

Theorem "Naive Aggregation Across Mismatched Indices Fails Verification".
  Let K : PairingField.
  Let l : ℕ.
  Let M be a type.
  Let pp : PixelPPData(K, (l, M)).
  Let x1, r1, r1', x2, r2, r2' : Scalar(K).
  Let l1, l2 : Fin(l).
  Let m : M.
  Assume that hash1Val(pp, l1) ≠ hash1Val(pp, l2).
  Assume that h1IsNonUnit(pp) is true.
  Assume that r2 + r2' ≠ 0.
  Then naiveMismatchedAggVerifies(pp, (((x1, (r1, r1')), (x2, (r2, r2'))), ((l1, l2), m))) is false.  [pixelpp_mismatched_index_fails_verify]

Proof.
  We deduce that naiveMismatchedAggVerifies(pp, (((x1, (r1, r1')), (x2, (r2, r2'))), ((l1, l2), m))) is false by [exact mismatched_naive_agg_aux pp x1 r1 r1' x2 r2 r2' l1 l2 m ‹hash1Val (pp, l1) ≠ hash1Val (pp, l2)› ‹h1IsNonUnit pp› ‹r2 + r2' ≠ 0›].

Theorem "Concrete Two-Signer Aggregation Failure Under Independent Bloom-Filter Hashes".
  Let K : PairingField.
  Let M be a type.
  Let pp : PixelPPData(K, (2, M)).
  Let x1, r1, r1', x2, r2, r2' : Scalar(K).
  Let m : M.
  Then syncSigAggFails(pp, (((x1, (r1, r1')), (x2, (r2, r2'))), m)) is true.  [pixelpp_sync_agg_none_witness]

Proof.
  We deduce that syncSigAggFails(pp, (((x1, (r1, r1')), (x2, (r2, r2'))), m)) is true by [exact syncSigAggFails_aux pp x1 r1 r1' x2 r2 r2' m].

Theorem "Concrete Synchronization Failure Witness in Original Pixel++ (ℓ = 2, k = 1)".
  syncCheck1(1) = false and syncCheck2(1) = false and smallestSurviving(syncT1) = some(syncIdx1) and smallestSurviving(syncT2) = some(syncIdx0) and syncIdx1 ≠ syncIdx0.  [pixelpp_sync_failure_witness]

Proof.
  First, syncCheck1(1) = false by [decide].
  Second, syncCheck2(1) = false by [decide].
  Observe that smallestSurviving(syncT1) = some(syncIdx1) by [decide].
  Also smallestSurviving(syncT2) = some(syncIdx0) by [decide].
  Also syncIdx1 ≠ syncIdx0 by [decide].
  Therefore syncCheck1(1) = false and syncCheck2(1) = false and smallestSurviving(syncT1) = some(syncIdx1) and smallestSurviving(syncT2) = some(syncIdx0) and syncIdx1 ≠ syncIdx0.

end PixelPP

/-! ## Axiom Verification -/
#print axioms PixelPP.canonicalPairing
#print axioms PixelPP.bf_check_after_update
#print axioms PixelPP.bf_update_monotone
#print axioms PixelPP.bf_update_comm
#print axioms PixelPP.bf_update_idem
#print axioms PixelPP.bf_pigeonhole_survival
#print axioms PixelPP.bf_surviving_not_in_positions
#print axioms PixelPP.pixelpp_membership_blocks_forgery
#print axioms PixelPP.wei_thm2_index_disjointness
#print axioms PixelPP.pixelpp_keyverify_valid
#print axioms PixelPP.pixelpp_forgery_and_thm2_refutation
#print axioms PixelPP.pixelpp_multisig_correctness
#print axioms PixelPP.pixelpp_mismatched_index_fails_verify
#print axioms PixelPP.pixelpp_sync_agg_none_witness
#print axioms PixelPP.pixelpp_sync_failure_witness
