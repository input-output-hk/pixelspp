import Natural
import PixelProofs.PixelPlus
import PixelProofs.PixelPP

/-!
# Repaired Pixel++ Formal Proofs in Natural Lean

Machine-checked proofs in Natural Lean for Section 4.3–4.4 and Appendix A of
*Cryptanalysis of Pixel+ and Pixel++*, incorporating EVERY audit fix:
1. Constructive prime-order finite field `ℤ_p = Fin p` and odd-prime precondition `p ≥ 3` (`A05-F03`).
2. Hardened Repaired Pixel++ (`KeyVerify` non-identity check, `KeyAgg` non-empty & pairwise-distinct
   guard, post-puncture refusal, shared-`{H_j}` synchronization, fixed multi-signer correctness,
   and `SigAgg` mismatch rejection) (`A04-F01`, `A04-F04`).
3. Appendix A reduction setup bijection, key/signature identities, exact `α³` cancellations in
   simulated key components and target signing, uniformity bijections, PoP extraction, and
   forged signature structure.
4. Duplicate-key extraction failure counterexample (general + concrete witness in `ℤ_5`),
   fixed target extraction under pairwise-distinct `KeyAgg` (`c_{pk*} = 1`), and generalized
   multiplicity-`m` extraction (`A05-F01`, `A05-F04`).
5. Fixed Hybrid Game Chain (`Game_0 → Game_1 → Game_{1.5} → Game_2 → B`):
   - Exact Total-Variation Conditioning Identity `TV(P, P(· | ¬E)) = Pr_P[E]`;
   - Product-Measure Total-Variation Subadditivity and Five-Block Independence Decomposition;
   - Conditional Item-4 bound for `H_2` output shift;
   - `Game_1 → Game_{1.5}` coupling with signing set `S` recording only non-`⊥` outputs;
   - Strict `δ` statistical-distance inequality and Theorem 1 advantage bound (`A05-F02`, `A05-F07`).
6. Signature Compression Theorem: exact Table 3 bit-width savings for 0-based (`7–14` bits) and
   1-based (`6–14` bits) encodings (`A04-F08`).
7. Slot-Tag Puncturing Anti-Equivocation Lemma vs. full-message puncturing counterexample (`A04-F03`).
-/

namespace RepairedPixelPP

open Lean.Grind
open PixelPlus (IsPrime extGcd)
open PixelPP (PairingField Scalar PrimeOrderGroup Type3Pairing canonicalPairing
  BFTable bfEmpty bitAt bfHasPos bfHasPos_eq_true_iff bfUpdate bfCheck
  PixelPPParams PixelPPData Fval PixelPPKeyComp pixelPPKeyComp pixelPPKeyVerify
  pixelPPSignCore pixelPPVerify)

abbrev ℕ := Nat
abbrev ℚ := Rat

/-! ## 1. Prime Finite Field `ℤ_p = Fin p` and `p ≥ 3` Precondition -/

private theorem extGcd_bezout_nat (a b : Nat) :
    (extGcd a b).2.1 * (a : Int) + (extGcd a b).2.2 * (b : Int) = (Nat.gcd a b : Int) := by
  unfold extGcd
  split
  · rename_i hb
    subst hb; simp
  · rename_i hb
    have _ : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    have hih := extGcd_bezout_nat b (a % b)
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

/-- Modular inverse in `Fin p` (returns `0` on `0`, multiplicative inverse otherwise). -/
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
  have hbez := extGcd_bezout_nat a.val p
  rw [hcop] at hbez
  have hv_nonneg : 0 ≤ v := Int.emod_nonneg _ (by omega)
  have hvNat_eq : (v.toNat : Int) = v := Int.toNat_of_nonneg hv_nonneg
  have hu_mod : v % (p : Int) = u % (p : Int) := by
    simp only [v]; simp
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
        intro hb0; rw [hb0, Nat.mul_zero, Nat.zero_mod] at h1; omega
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
      intro h; have hv := congrArg Fin.val h; rw [h0val, h1val] at hv; omega
    inv_zero := by
      apply Fin.ext; show (finInv hp.1 (0 : Fin p)).val = (0 : Fin p).val; simp [finInv]
    mul_inv_cancel := by
      intro a ha
      have ha_ne : a.val ≠ 0 := by intro h0; apply ha; apply Fin.ext; rw [h0, h0val]
      apply Fin.ext
      show (a.val * (finInv hp.1 a).val) % p = (1 : Fin p).val
      rw [finInv_mul_cancel hp a ha_ne, h1val]
    zpow_zero := fun _ ↦ rfl
    zpow_succ := fun a n ↦ by
      have heq : ((n : Int) + 1) = Int.ofNat (n + 1) := by rw [Int.ofNat_eq_natCast]; omega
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

/-- Prime-order `PairingField` for `ℤ_p` (`p` prime). -/
def primePairingField (p : Nat) (hp : IsPrime p) : PairingField :=
  { F := Fin p, inst := primeFinField p hp }

def finZero2 : Fin 2 := ⟨0, by decide⟩
def finOne2 : Fin 2 := ⟨1, by decide⟩

private theorem p_ge_3_sampling_aux (p : Nat) (hp : 3 ≤ p) (bStar : Fin p) :
    ∃ x : Fin p, x.val ≠ 0 ∧ x ≠ bStar := by
  by_cases h1 : bStar.val = 1
  · refine ⟨⟨2, by omega⟩, by simp, ?_⟩
    intro heq
    have := congrArg Fin.val heq
    dsimp only at this
    omega
  · refine ⟨⟨1, by omega⟩, by simp, ?_⟩
    intro heq
    have := congrArg Fin.val heq
    dsimp only at this
    omega

private theorem sampling_case_eq1 {p : Nat} (hp : 3 ≤ p) (bStar : Fin p) (hb : bStar.val = 1) :
    ∃ x : Fin p, x.val ≠ 0 ∧ x ≠ bStar := by
  refine ⟨⟨2, by omega⟩, by simp, ?_⟩
  intro heq
  have := congrArg Fin.val heq
  dsimp only at this
  omega

private theorem sampling_case_ne1 {p : Nat} (hp : 3 ≤ p) (bStar : Fin p) (hb : bStar.val ≠ 1) :
    ∃ x : Fin p, x.val ≠ 0 ∧ x ≠ bStar := by
  refine ⟨⟨1, by omega⟩, by simp, ?_⟩
  intro heq
  have := congrArg Fin.val heq
  dsimp only at this
  omega

def valOfFin {p : Nat} (a : Fin p) : Nat := a.val

/-! ## 2. Hardened Repaired Pixel++ Construction & Fixed Correctness -/

/-- Repaired Pixel++ public parameters extend `PixelPPParams` with shared `{H_j}` in `pp`. -/
structure RepairedParams (K : PairingField) (l k : Nat) (M : Type) where
  base : PixelPPParams K l M
  H : Fin k × M → Fin l

abbrev RepairedData (p : PairingField × (Nat × Nat) × Type) :=
  RepairedParams p.1 p.2.1.1 p.2.1.2 p.2.2

/-- Apply a history of punctured messages `[m_1, ..., m_t]` sequentially to a Bloom filter. -/
def bfUpdateHistory {l k : Nat} {M : Type}
    (H : Fin k × M → Fin l) (T : BFTable l) : List M → BFTable l
  | [] => T
  | m :: ms => bfUpdateHistory H (bfUpdate (H, (T, m))) ms

private theorem bfUpdateHistory_monotone {l k : Nat} {M : Type}
    (H : Fin k × M → Fin l) (T : BFTable l) (hist : List M) (pos : Fin l)
    (h : bitAt (T, pos) = true) : bitAt (bfUpdateHistory H T hist, pos) = true := by
  induction hist generalizing T with
  | nil => exact h
  | cons m ms ih =>
    apply ih
    dsimp only [bitAt, bfUpdate] at h ⊢
    rw [h, Bool.true_or]

private theorem bfUpdateHistory_swap_aux {l k : Nat} {M : Type}
    (H : Fin k × M → Fin l) (T : BFTable l) (m1 m2 : M) (rest : List M) :
    bfUpdateHistory H T (m1 :: m2 :: rest) = bfUpdateHistory H T (m2 :: m1 :: rest) := by
  simp only [bfUpdateHistory]
  have hcomm : bfUpdate (H, (bfUpdate (H, (T, m1)), m2)) =
      bfUpdate (H, (bfUpdate (H, (T, m2)), m1)) := by
    funext pos; dsimp only [bfUpdate]
    cases T pos <;> cases bfHasPos H m1 pos <;> cases bfHasPos H m2 pos <;> rfl
  rw [hcomm]

/-- Select the smallest hash index `ω : Fin k` with `T[H(ω, m)] = false` (or `none` if punctured). -/
def repairedSelectOmega {l k : Nat} {M : Type}
    (p : (Fin k × M → Fin l) × (BFTable l × M)) : Option (Fin k) :=
  (List.finRange k).find? (fun ω ↦ !p.2.1 (p.1 (ω, p.2.2)))

private theorem repairedSelectOmega_some_aux {l k : Nat} {M : Type}
    (H : Fin k × M → Fin l) (T : BFTable l) (m : M)
    (hcheck : bfCheck (H, (T, m)) = false) :
    ∃ ω : Fin k, repairedSelectOmega (H, (T, m)) = some ω ∧ bitAt (T, H (ω, m)) = false := by
  unfold bfCheck at hcheck
  have hex : ∃ ω : Fin k, T (H (ω, m)) = false := by
    by_contra hall
    have hallT : ∀ ω ∈ List.finRange k, T (H (ω, m)) = true := by
      intro ω _
      cases hb : T (H (ω, m)) with
      | true => rfl
      | false => exfalso; exact hall ⟨ω, hb⟩
    have ht : (List.finRange k).all (fun j ↦ T (H (j, m))) = true :=
      List.all_eq_true.mpr hallT
    rw [ht] at hcheck; cases hcheck
  rcases hex with ⟨ω0, hω0⟩
  have hsome : (repairedSelectOmega (H, (T, m))).isSome = true := by
    unfold repairedSelectOmega
    rw [List.find?_isSome]
    exact ⟨ω0, List.mem_finRange ω0, by simp [hω0]⟩
  cases hfind : repairedSelectOmega (H, (T, m)) with
  | none => rw [hfind] at hsome; cases hsome
  | some ω =>
    have hpred := List.find?_some hfind
    simp only [Bool.not_eq_true'] at hpred
    exact ⟨ω, rfl, hpred⟩

private theorem repairedSelectOmega_none_of_check_true {l k : Nat} {M : Type}
    (H : Fin k × M → Fin l) (T : BFTable l) (m : M)
    (hcheck : bfCheck (H, (T, m)) = true) :
    repairedSelectOmega (H, (T, m)) = none := by
  unfold bfCheck at hcheck
  have hall : ∀ j : Fin k, T (H (j, m)) = true := fun j ↦
    (List.all_eq_true.mp hcheck) j (List.mem_finRange j)
  unfold repairedSelectOmega
  cases hfind : (List.finRange k).find? (fun ω ↦ !T (H (ω, m))) with
  | none => rfl
  | some ω =>
    have hpred := List.find?_some hfind
    rw [hall ω] at hpred
    cases hpred

/-- Hardened `KeyVerify`: enforces non-identity prime-order key `pk ≠ 1_{G_2}` and PoP pairing. -/
def hardenedKeyVerify {K : PairingField} {l k : Nat} {M : Type}
    (rp : RepairedParams K l k M) (pk : rp.base.P.G2) (pi : rp.base.P.G1) : Prop :=
  pk ≠ rp.base.P.grp2.unit ∧ pixelPPKeyVerify rp.base pk pi

/-- Hardened `KeyAgg` acceptance predicate (fixes `A04-F01`):
requires non-empty (`n ≥ 1`), pairwise distinct public keys (`Nodup`), and every `(pk_i, π_i)`
passing `hardenedKeyVerify`. -/
def hardenedKeyAggValid {K : PairingField} {l k : Nat} {M : Type}
    (rp : RepairedParams K l k M) (entries : List (rp.base.P.G2 × rp.base.P.G1)) : Prop :=
  1 ≤ entries.length ∧
  (entries.map Prod.fst).Nodup ∧
  ∀ e ∈ entries, hardenedKeyVerify rp e.1 e.2

/-- Repaired Pixel++ single-signer signature `(σ_1, σ_2, ω)`. -/
def repairedSignAt {K : PairingField} {l k : Nat} {M : Type}
    (rp : RepairedParams K l k M) (x r r' : K.F) (ω : Fin k) (m : M) :
    rp.base.P.G1 × rp.base.P.G2 × Fin k :=
  let pos := rp.H (ω, m)
  let sig := pixelPPSignCore rp.base (pixelPPKeyComp rp.base x r pos) pos m r'
  (sig.1, sig.2.1, ω)

/-- Repaired Pixel++ `SigAgg`: requires non-empty list and common `ω` across all partial signatures. -/
def repairedSigAgg {K : PairingField} {l k : Nat} {M : Type}
    (rp : RepairedParams K l k M)
    (sigs : List (rp.base.P.G1 × rp.base.P.G2 × Fin k)) :
    Option (rp.base.P.G1 × rp.base.P.G2 × Fin k) :=
  match sigs with
  | [] => none
  | (_s1, _s2, ω) :: rest =>
    if rest.all (fun s ↦ s.2.2 == ω) then
      some (rp.base.P.grp1.prod (sigs.map (fun s ↦ s.1)),
            rp.base.P.grp2.prod (sigs.map (fun s ↦ s.2.1)), ω)
    else
      none

/-- Repaired Pixel++ `Verify`: recomputes `l' = H(ω, m)` directly from `ω` and checks pairing. -/
def repairedVerify {K : PairingField} {l k : Nat} {M : Type}
    (rp : RepairedParams K l k M) (apk : rp.base.P.G2)
    (sigOpt : Option (rp.base.P.G1 × rp.base.P.G2 × Fin k)) (m : M) : Prop :=
  match sigOpt with
  | none => False
  | some (sig1, sig2, ω) =>
    let l' := rp.H (ω, m)
    pixelPPVerify rp.base apk (sig1, sig2, l') m

/-- Committee entry `(x_i, r_i, r'_i)` for honest signers in Repaired Pixel++. -/
abbrev Committee (K : PairingField) := List (K.F × K.F × K.F)

/-- Predicate stating a committee has `n ≥ 1` pairwise distinct, nonzero secret keys. -/
def ValidCommittee {K : PairingField} (signers : Committee K) : Prop :=
  1 ≤ signers.length ∧
  (signers.map Prod.fst).Nodup ∧
  ∀ s ∈ signers, s.1 ≠ 0

/-- Component predicates for readable two-step Natural Lean proof of fixed correctness. -/
def hardenedKeyAggAccepts {K : PairingField} {l k : Nat} {M : Type}
    (p : RepairedParams K l k M × Committee K) : Prop :=
  let rp := p.1
  let signers := p.2
  let keyEntries := signers.map (fun s ↦
    let pk := rp.base.P.grp2.pow rp.base.P.g2 s.1
    (pk, rp.base.P.grp1.pow (rp.base.H2 pk) s.1))
  hardenedKeyAggValid rp keyEntries

def repairedAggAndVerifyAccepts {K : PairingField} {l k : Nat} {M : Type}
    (p : RepairedParams K l k M × (Fin k × M) × Committee K) : Prop :=
  let rp := p.1
  let (ω, m) := p.2.1
  let signers := p.2.2
  let keyEntries := signers.map (fun s ↦
    let pk := rp.base.P.grp2.pow rp.base.P.g2 s.1
    (pk, rp.base.P.grp1.pow (rp.base.H2 pk) s.1))
  let apk := rp.base.P.grp2.prod (keyEntries.map Prod.fst)
  let sigs := signers.map (fun s ↦ repairedSignAt rp s.1 s.2.1 s.2.2 ω m)
  repairedVerify rp apk (repairedSigAgg rp sigs) m

/-- Full fixed multi-signer correctness predicate for Repaired Pixel++. -/
def FixedCorrectnessHolds {K : PairingField} {l k : Nat} {M : Type}
    (p : RepairedParams K l k M × (Fin k × M) × Committee K) : Prop :=
  hardenedKeyAggAccepts (p.1, p.2.2) ∧ repairedAggAndVerifyAccepts p

def MismatchSigAggRejected {K : PairingField} {l k : Nat} {M : Type}
    (p : RepairedParams K l k M × ((K.F × K.F × K.F) × (K.F × K.F × K.F)) ×
         ((Fin k × Fin k) × M)) : Prop :=
  let rp := p.1
  let (x1, r1, r1') := p.2.1.1
  let (x2, r2, r2') := p.2.1.2
  let ((ω1, ω2), m) := p.2.2
  let sig1 := repairedSignAt rp x1 r1 r1' ω1 m
  let sig2 := repairedSignAt rp x2 r2 r2' ω2 m
  let apk := rp.base.P.grp2.mul (rp.base.P.grp2.pow rp.base.P.g2 x1)
                                (rp.base.P.grp2.pow rp.base.P.g2 x2)
  repairedSigAgg rp [sig1, sig2] = none ∧
  ¬ repairedVerify rp apk (repairedSigAgg rp [sig1, sig2]) m

private theorem g2_pow_injective_aux {K : PairingField} (P : Type3Pairing K.F)
    {a b : K.F} (h : P.grp2.pow P.g2 a = P.grp2.pow P.g2 b) : a = b := by
  have he := congrArg (fun v ↦ P.e P.g1 v) h
  rw [P.e_pow_right, P.e_pow_right, P.e_gen] at he
  exact P.gt_faithful a b he

private theorem nodup_map_injective {α β : Type} {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) {xs : List α} (hnd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hnd.2⟩
    rintro ⟨b, hb, heq⟩
    have hab : b = a := hinj b a heq
    subst hab
    exact hnd.1 hb

private theorem repaired_signCore_collapsed_aux {K : PairingField} {l : Nat} {M : Type}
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

private theorem fixed_multisig_correctness_aux {K : PairingField} {l k : Nat} {M : Type}
    (rp : RepairedParams K l k M) (ω : Fin k) (m : M) (signers : Committee K)
    (hvalid : ValidCommittee signers) :
    FixedCorrectnessHolds (rp, (ω, m), signers) := by
  rcases hvalid with ⟨hlen, hndX, hne0⟩
  unfold FixedCorrectnessHolds
  dsimp only
  constructor
  · -- Part 1: Hardened KeyAgg acceptance (n ≥ 1, pairwise distinct pks, non-identity + PoP valid)
    unfold hardenedKeyAggAccepts hardenedKeyAggValid
    dsimp only
    refine ⟨by simpa using hlen, ?_, ?_⟩
    · have hmap : (signers.map (fun s ↦
          let pk := rp.base.P.grp2.pow rp.base.P.g2 s.1
          (pk, rp.base.P.grp1.pow (rp.base.H2 pk) s.1))).map Prod.fst =
          (signers.map Prod.fst).map (fun x ↦ rp.base.P.grp2.pow rp.base.P.g2 x) := by
        simp [List.map_map]
      rw [hmap]
      exact nodup_map_injective (fun a b h ↦ g2_pow_injective_aux rp.base.P h) hndX
    · intro e he
      simp only [List.mem_map] at he
      rcases he with ⟨s, hs, rfl⟩
      unfold hardenedKeyVerify pixelPPKeyVerify
      refine ⟨?_, (rp.base.P.e_pow_move _ rp.base.P.g2 s.1).symm⟩
      intro hunit
      have h0 : s.1 = 0 := g2_pow_injective_aux rp.base.P (hunit.trans (rp.base.P.grp2.pow_zero _).symm)
      exact hne0 s hs h0
  · -- Part 2: Repaired SigAgg succeeds & Repaired Verify accepts
    cases signers with
    | nil => simp at hlen
    | cons hd tl =>
      have hall : (tl.map (fun s ↦ repairedSignAt rp s.1 s.2.1 s.2.2 ω m)).all
          (fun s ↦ s.2.2 == ω) = true := by
        rw [List.all_eq_true]
        intro s hs
        simp only [List.mem_map] at hs
        rcases hs with ⟨t, _, rfl⟩
        simp [repairedSignAt]
      unfold repairedAggAndVerifyAccepts repairedSigAgg
      dsimp only
      simp only [List.map_cons]
      have hhead : (repairedSignAt rp hd.1 hd.2.1 hd.2.2 ω m).2.2 = ω := rfl
      rw [hhead, hall]
      simp only [↓reduceIte, repairedVerify, pixelPPVerify]
      have hX : rp.base.P.grp2.prod (rp.base.P.grp2.pow rp.base.P.g2 hd.1 ::
          (tl.map (fun s ↦
            let pk := rp.base.P.grp2.pow rp.base.P.g2 s.1
            (pk, rp.base.P.grp1.pow (rp.base.H2 pk) s.1))).map Prod.fst) =
          rp.base.P.grp2.pow rp.base.P.g2 (PrimeOrderGroup.fsum ((hd :: tl).map Prod.fst)) := by
        have hmap : rp.base.P.grp2.pow rp.base.P.g2 hd.1 ::
            (tl.map (fun s ↦
              let pk := rp.base.P.grp2.pow rp.base.P.g2 s.1
              (pk, rp.base.P.grp1.pow (rp.base.H2 pk) s.1))).map Prod.fst =
            ((hd :: tl).map Prod.fst).map (fun x ↦ rp.base.P.grp2.pow rp.base.P.g2 x) := by
          simp [List.map_map]
        rw [hmap, rp.base.P.grp2.prod_pow_base]
      have hsig1 : ∀ xs : Committee K,
          rp.base.P.grp1.prod ((xs.map (fun s ↦ repairedSignAt rp s.1 s.2.1 s.2.2 ω m)).map (fun s ↦ s.1)) =
          rp.base.P.grp1.mul (rp.base.P.grp1.pow rp.base.h (PrimeOrderGroup.fsum (xs.map Prod.fst)))
            (rp.base.P.grp1.pow (Fval rp.base (rp.base.H1 (rp.H (ω, m))) (rp.base.H3 m))
              (PrimeOrderGroup.fsum (xs.map (fun s ↦ s.2.1 + s.2.2)))) := by
        intro xs
        induction xs with
        | nil =>
          simp only [List.map_nil, PrimeOrderGroup.prod, PrimeOrderGroup.fsum,
            rp.base.P.grp1.pow_zero, rp.base.P.grp1.unit_mul]
        | cons a rest ih =>
          have hcol := repaired_signCore_collapsed_aux rp.base a.1 a.2.1 a.2.2 (rp.H (ω, m)) m
          simp only [List.map_cons, repairedSignAt, PrimeOrderGroup.prod, PrimeOrderGroup.fsum] at ih ⊢
          rw [hcol.1, ih]
          rw [rp.base.P.grp1.pow_add rp.base.h a.1 (PrimeOrderGroup.fsum (rest.map Prod.fst)),
              rp.base.P.grp1.pow_add (Fval rp.base (rp.base.H1 (rp.H (ω, m))) (rp.base.H3 m)) (a.2.1 + a.2.2)
                (PrimeOrderGroup.fsum (rest.map (fun s ↦ s.2.1 + s.2.2)))]
          rw [rp.base.P.grp1.mul_assoc,
              ← rp.base.P.grp1.mul_assoc (rp.base.P.grp1.pow (Fval rp.base (rp.base.H1 (rp.H (ω, m))) (rp.base.H3 m)) (a.2.1 + a.2.2)),
              rp.base.P.grp1.mul_comm (rp.base.P.grp1.pow (Fval rp.base (rp.base.H1 (rp.H (ω, m))) (rp.base.H3 m)) (a.2.1 + a.2.2)),
              rp.base.P.grp1.mul_assoc (rp.base.P.grp1.pow rp.base.h (PrimeOrderGroup.fsum (rest.map Prod.fst))),
              ← rp.base.P.grp1.mul_assoc]
      have hsig2 : ∀ xs : Committee K,
          rp.base.P.grp2.prod ((xs.map (fun s ↦ repairedSignAt rp s.1 s.2.1 s.2.2 ω m)).map (fun s ↦ s.2.1)) =
          rp.base.P.grp2.pow rp.base.P.g2 (PrimeOrderGroup.fsum (xs.map (fun s ↦ s.2.1 + s.2.2))) := by
        intro xs
        induction xs with
        | nil => simp [PrimeOrderGroup.prod, PrimeOrderGroup.fsum, rp.base.P.grp2.pow_zero]
        | cons a rest ih =>
          have hcol := repaired_signCore_collapsed_aux rp.base a.1 a.2.1 a.2.2 (rp.H (ω, m)) m
          simp only [List.map_cons, repairedSignAt, PrimeOrderGroup.prod, PrimeOrderGroup.fsum] at ih ⊢
          rw [hcol.2, ih, ← rp.base.P.grp2.pow_add]
      have h1 := hsig1 (hd :: tl)
      have h2 := hsig2 (hd :: tl)
      simp only [List.map_cons] at h1 h2
      rw [hX, h1, h2, rp.base.P.e_mul_left, rp.base.P.e_pow_left, rp.base.P.e_pow_right,
          rp.base.P.e_pow_left, rp.base.P.e_pow_right]
      rfl

private theorem hardened_keyagg_accepts_aux {K : PairingField} {l k : Nat} {M : Type}
    (rp : RepairedParams K l k M) (ω : Fin k) (m : M) (signers : Committee K)
    (hvalid : ValidCommittee signers) :
    hardenedKeyAggAccepts (rp, signers) :=
  (fixed_multisig_correctness_aux rp ω m signers hvalid).1

private theorem repaired_agg_verify_accepts_aux {K : PairingField} {l k : Nat} {M : Type}
    (rp : RepairedParams K l k M) (ω : Fin k) (m : M) (signers : Committee K)
    (hvalid : ValidCommittee signers) :
    repairedAggAndVerifyAccepts (rp, (ω, m), signers) :=
  (fixed_multisig_correctness_aux rp ω m signers hvalid).2

private theorem mismatch_sigagg_rejected_aux {K : PairingField} {l k : Nat} {M : Type}
    (rp : RepairedParams K l k M)
    (x1 r1 r1' x2 r2 r2' : K.F) (ω1 ω2 : Fin k) (m : M) (hne : ω1 ≠ ω2) :
    MismatchSigAggRejected (rp, ((x1, r1, r1'), (x2, r2, r2')), ((ω1, ω2), m)) := by
  unfold MismatchSigAggRejected
  dsimp only
  have hbeq : (ω2 == ω1) = false := beq_false_of_ne hne.symm
  have hnone : repairedSigAgg rp [repairedSignAt rp x1 r1 r1' ω1 m, repairedSignAt rp x2 r2 r2' ω2 m] = none := by
    simp [repairedSigAgg, repairedSignAt, hbeq]
  refine ⟨hnone, ?_⟩
  rw [hnone]
  intro hfalse
  exact hfalse

/-! ## 3. Appendix A Reduction Algebra, Duplicate-Key Counterexample & Fixed Extraction -/

/-- Complete Appendix A reduction parameters bundled over `K : PairingField`. -/
structure RedSetup (K : PairingField) where
  P : Type3Pairing K.F
  α : K.F
  γ : K.F
  bStar : K.F
  cStar : K.F
  ν : K.F
  ν0 : K.F
  ν1 : K.F
  ν2 : K.F

namespace RedSetup

variable {K : PairingField} (S : RedSetup K)

def h : S.P.G1 := S.P.grp1.pow S.P.g1 (S.α ^ 2 + S.ν)
def h0 : S.P.G1 := S.P.grp1.pow S.P.g1 (S.ν0 - S.bStar * S.α ^ 2 - S.cStar * S.α)
def h1 : S.P.G1 := S.P.grp1.pow S.P.g1 (S.α ^ 2 + S.ν1)
def h2 : S.P.G1 := S.P.grp1.pow S.P.g1 (S.α + S.ν2)
def κ (b c : K.F) : K.F := S.ν0 + b * S.ν1 + c * S.ν2
def Fval (b c : K.F) : S.P.G1 :=
  S.P.grp1.mul (S.P.grp1.mul S.h0 (S.P.grp1.pow S.h1 b)) (S.P.grp1.pow S.h2 c)

/-- Computable simulated key component `(sk_{l,0}, sk_{l,1}, sk_{l,2})` for `a_l ≠ b*` (degree `≤ 2` in `α`). -/
def simKeyComp (a_l rTilde : K.F) : S.P.G2 × S.P.G1 × S.P.G1 :=
  let D_l := a_l - S.bStar
  let g1_a1 := S.P.grp1.pow S.P.g1 S.α
  let g1_a2 := S.P.grp1.pow S.P.g1 (S.α ^ 2)
  let g2_a1 := S.P.grp2.pow S.P.g2 S.α
  let sk0 := S.P.grp2.mul (S.P.grp2.pow S.P.g2 rTilde) (S.P.grp2.pow g2_a1 (-D_l⁻¹))
  let sk1 := S.P.grp1.mul
    (S.P.grp1.mul (S.P.grp1.pow S.P.g1 (S.ν2 * rTilde))
                  (S.P.grp1.pow g1_a1 (rTilde - S.ν2 * D_l⁻¹)))
    (S.P.grp1.pow g1_a2 (-D_l⁻¹))
  let sk2 := S.P.grp1.mul
    (S.P.grp1.mul (S.P.grp1.pow S.P.g1 ((S.ν0 + a_l * S.ν1) * rTilde))
                  (S.P.grp1.pow g1_a1 (S.ν - (S.ν0 + a_l * S.ν1) * D_l⁻¹ - S.cStar * rTilde)))
    (S.P.grp1.pow g1_a2 (D_l * rTilde + S.cStar * D_l⁻¹))
  (sk0, sk1, sk2)

/-- Computable simulated signature at target position `l*` for `c ≠ c*` (degree `≤ 2` in `α`). -/
def simSignAtTarget (c sTilde : K.F) : S.P.G1 × S.P.G2 :=
  let D' := c - S.cStar
  let κ' := S.κ S.bStar c
  let g1_a1 := S.P.grp1.pow S.P.g1 S.α
  let g1_a2 := S.P.grp1.pow S.P.g1 (S.α ^ 2)
  let g2_a2 := S.P.grp2.pow S.P.g2 (S.α ^ 2)
  (S.P.grp1.mul
     (S.P.grp1.mul (S.P.grp1.pow S.P.g1 (κ' * sTilde))
                   (S.P.grp1.pow g1_a1 (S.ν + D' * sTilde)))
     (S.P.grp1.pow g1_a2 (-(κ' * D'⁻¹))),
   S.P.grp2.mul (S.P.grp2.pow S.P.g2 sTilde) (S.P.grp2.pow g2_a2 (-D'⁻¹)))

theorem key_identity_F (b c : K.F) :
    S.Fval b c = S.P.grp1.pow S.P.g1 (S.κ b c + (b - S.bStar) * S.α ^ 2 + (c - S.cStar) * S.α) := by
  unfold Fval h0 h1 h2 κ
  rw [← S.P.grp1.pow_mul, ← S.P.grp1.pow_mul, ← S.P.grp1.pow_add, ← S.P.grp1.pow_add]
  congr 1; grind

theorem key_identity_F_target : S.Fval S.bStar S.cStar = S.P.grp1.pow S.P.g1 (S.κ S.bStar S.cStar) := by
  rw [S.key_identity_F]; congr 1; grind

theorem key_identity_hx : S.P.grp1.pow S.h S.α = S.P.grp1.pow S.P.g1 (S.α ^ 3 + S.ν * S.α) := by
  unfold h; rw [← S.P.grp1.pow_mul]; congr 1; grind

theorem sim_key_components_aux (a_l rTilde : K.F) (hD : a_l - S.bStar ≠ 0) :
    let D_l := a_l - S.bStar
    let r_l := rTilde - S.α * D_l⁻¹
    let comp := S.simKeyComp a_l rTilde
    comp.1 = S.P.grp2.pow S.P.g2 r_l ∧
    comp.2.1 = S.P.grp1.pow S.h2 r_l ∧
    comp.2.2 = S.P.grp1.mul (S.P.grp1.pow S.h S.α)
      (S.P.grp1.pow (S.P.grp1.mul S.h0 (S.P.grp1.pow S.h1 a_l)) r_l) := by
  dsimp only [simKeyComp, h, h0, h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · rw [← S.P.grp2.pow_mul, ← S.P.grp2.pow_add]; congr 1; grind
  · rw [← S.P.grp1.pow_mul, ← S.P.grp1.pow_mul, ← S.P.grp1.pow_mul,
        ← S.P.grp1.pow_add, ← S.P.grp1.pow_add]; congr 1; grind
  · rw [← S.P.grp1.pow_mul, ← S.P.grp1.pow_mul, ← S.P.grp1.pow_mul, ← S.P.grp1.pow_mul,
        ← S.P.grp1.pow_add, ← S.P.grp1.pow_add, ← S.P.grp1.pow_add, ← S.P.grp1.pow_mul,
        ← S.P.grp1.pow_add]; congr 1; grind

theorem sim_sign_at_lstar_aux (c sTilde : K.F) (hD' : c - S.cStar ≠ 0) :
    let D' := c - S.cStar
    let s := sTilde - (S.α ^ 2) * D'⁻¹
    let sig := S.simSignAtTarget c sTilde
    sig.1 = S.P.grp1.mul (S.P.grp1.pow S.h S.α) (S.P.grp1.pow (S.Fval S.bStar c) s) ∧
    sig.2 = S.P.grp2.pow S.P.g2 s := by
  dsimp only [simSignAtTarget]
  constructor
  · rw [S.key_identity_hx, S.key_identity_F]
    rw [← S.P.grp1.pow_mul, ← S.P.grp1.pow_mul, ← S.P.grp1.pow_mul,
        ← S.P.grp1.pow_add, ← S.P.grp1.pow_add, ← S.P.grp1.pow_add]
    congr 1; grind
  · rw [← S.P.grp2.pow_mul, ← S.P.grp2.pow_add]; congr 1; grind

theorem pop_extraction_aux (x_i τ_i : K.F) (pi_i : S.P.G1) (hτ : τ_i ≠ 0)
    (hpop : S.P.e (S.P.grp1.pow S.h τ_i) (S.P.grp2.pow S.P.g2 x_i) = S.P.e pi_i S.P.g2) :
    pi_i = S.P.grp1.pow S.h (τ_i * x_i) ∧ S.P.grp1.pow pi_i τ_i⁻¹ = S.P.grp1.pow S.h x_i := by
  have hpi : pi_i = S.P.grp1.pow S.h (τ_i * x_i) := by
    apply S.P.e_injective_left
    rw [← hpop, S.P.e_pow_left, S.P.e_pow_right, S.P.e_pow_left, ← S.P.grpT.pow_mul]
    congr 1; grind
  refine ⟨hpi, ?_⟩
  rw [hpi, ← S.P.grp1.pow_mul]; congr 1; grind

theorem forged_sigma1_structure_aux (σ1 : S.P.G1) (X R : K.F)
    (hver : S.P.e σ1 S.P.g2 =
      S.P.grpT.mul (S.P.e S.h (S.P.grp2.pow S.P.g2 X))
                   (S.P.e (S.Fval S.bStar S.cStar) (S.P.grp2.pow S.P.g2 R))) :
    σ1 = S.P.grp1.mul (S.P.grp1.pow S.h X) (S.P.grp1.pow S.P.g1 (S.κ S.bStar S.cStar * R)) := by
  apply S.P.e_injective_left
  rw [hver, S.key_identity_F_target, S.P.e_mul_left, S.P.e_pow_left, S.P.e_pow_right,
      S.P.e_pow_left, S.P.e_pow_right, S.P.e_pow_left, ← S.P.grpT.pow_mul]
  congr 2; grind

private theorem e_gen_pow_aux (a b : K.F) :
    S.P.e (S.P.grp1.pow S.P.g1 a) (S.P.grp2.pow S.P.g2 b) = S.P.grpT.pow S.P.gt (a * b) := by
  rw [S.P.e_pow_left, S.P.e_pow_right, S.P.e_gen, ← S.P.grpT.pow_mul]
  have hcomm : b * a = a * b := by grind
  rw [hcomm]

private theorem other_factor_eval (others : List (K.F × K.F × S.P.G1))
    (hτ_ne : ∀ o ∈ others, o.2.1 ≠ 0)
    (hpops : ∀ o ∈ others, S.P.e (S.P.grp1.pow S.h o.2.1) (S.P.grp2.pow S.P.g2 o.1) = S.P.e o.2.2 S.P.g2) :
    S.P.grpT.prod (others.map (fun o ↦
      S.P.grpT.pow (S.P.e (S.P.grp1.pow o.2.2 o.2.1⁻¹) (S.P.grp2.pow S.P.g2 S.γ)) (-1))) =
      S.P.grpT.pow S.P.gt (-(S.γ * (S.α ^ 2 + S.ν) * PrimeOrderGroup.fsum (others.map Prod.fst))) := by
  induction others with
  | nil =>
    simp only [List.map_nil, PrimeOrderGroup.prod, PrimeOrderGroup.fsum]
    have h0 : -(S.γ * (S.α ^ 2 + S.ν) * (0 : K.F)) = 0 := by grind
    rw [h0, S.P.grpT.pow_zero]
  | cons hd tl ih =>
    have hhd_τ := hτ_ne hd (by simp)
    have hhd_pop := hpops hd (by simp)
    have htl_τ : ∀ o ∈ tl, o.2.1 ≠ 0 := fun o ho ↦ hτ_ne o (by simp [ho])
    have htl_pop : ∀ o ∈ tl, S.P.e (S.P.grp1.pow S.h o.2.1) (S.P.grp2.pow S.P.g2 o.1) = S.P.e o.2.2 S.P.g2 :=
      fun o ho ↦ hpops o (by simp [ho])
    have hextr := (S.pop_extraction_aux hd.1 hd.2.1 hd.2.2 hhd_τ hhd_pop).2
    simp only [List.map_cons, PrimeOrderGroup.prod, PrimeOrderGroup.fsum]
    rw [ih htl_τ htl_pop, hextr]
    unfold h
    rw [← S.P.grp1.pow_mul, S.e_gen_pow_aux, ← S.P.grpT.pow_mul, ← S.P.grpT.pow_add]
    congr 1; grind

/-- Literal Appendix A extraction output (for multiplicity `1`, or unpatched on duplicate `pk*`). -/
def literalExtractionOut (σ1 : S.P.G1) (R : K.F) (others : List (K.F × K.F × S.P.G1)) : S.P.GT :=
  let g1_a1 := S.P.grp1.pow S.P.g1 S.α
  let g1_g  := S.P.grp1.pow S.P.g1 S.γ
  let g2_g  := S.P.grp2.pow S.P.g2 S.γ
  let σ2    := S.P.grp2.pow S.P.g2 R
  let κStar := S.κ S.bStar S.cStar
  let otherFactor := S.P.grpT.prod (others.map (fun o ↦
    S.P.grpT.pow (S.P.e (S.P.grp1.pow o.2.2 o.2.1⁻¹) g2_g) (-1)))
  S.P.grpT.mul
    (S.P.grpT.mul
      (S.P.grpT.mul (S.P.e σ1 g2_g) (S.P.grpT.pow (S.P.e g1_a1 g2_g) (-S.ν)))
      otherFactor)
    (S.P.grpT.pow (S.P.e g1_g σ2) (-κStar))

/-- Generalized multiplicity-`m` extraction output. -/
def multExtractionOut (m : K.F) (σ1 : S.P.G1) (R : K.F) (others : List (K.F × K.F × S.P.G1)) : S.P.GT :=
  let g1_a1 := S.P.grp1.pow S.P.g1 S.α
  let g1_g  := S.P.grp1.pow S.P.g1 S.γ
  let g2_g  := S.P.grp2.pow S.P.g2 S.γ
  let σ2    := S.P.grp2.pow S.P.g2 R
  let κStar := S.κ S.bStar S.cStar
  let otherFactor := S.P.grpT.prod (others.map (fun o ↦
    S.P.grpT.pow (S.P.e (S.P.grp1.pow o.2.2 o.2.1⁻¹) g2_g) (-1)))
  S.P.grpT.pow
    (S.P.grpT.mul
      (S.P.grpT.mul
        (S.P.grpT.mul (S.P.e σ1 g2_g) (S.P.grpT.pow (S.P.e g1_a1 g2_g) (-(m * S.ν))))
        otherFactor)
      (S.P.grpT.pow (S.P.e g1_g σ2) (-κStar)))
    m⁻¹

/-- Target `e(g_1, g_2)^{γ α^3}` of the `2-wBDHI*_3` challenge. -/
def wbdhiTarget : S.P.GT := S.P.grpT.pow S.P.gt (S.γ * S.α ^ 3)

theorem fixed_extraction_aux (σ1 : S.P.G1) (R : K.F) (others : List (K.F × K.F × S.P.G1))
    (hτ_ne : ∀ o ∈ others, o.2.1 ≠ 0)
    (hpops : ∀ o ∈ others, S.P.e (S.P.grp1.pow S.h o.2.1) (S.P.grp2.pow S.P.g2 o.1) = S.P.e o.2.2 S.P.g2)
    (hver : S.P.e σ1 S.P.g2 =
      S.P.grpT.mul (S.P.e S.h (S.P.grp2.pow S.P.g2 (S.α + PrimeOrderGroup.fsum (others.map Prod.fst))))
                   (S.P.e (S.Fval S.bStar S.cStar) (S.P.grp2.pow S.P.g2 R))) :
    S.literalExtractionOut σ1 R others = S.wbdhiTarget := by
  unfold literalExtractionOut wbdhiTarget
  dsimp only
  have hσ1 := S.forged_sigma1_structure_aux σ1 (S.α + PrimeOrderGroup.fsum (others.map Prod.fst)) R hver
  have hother := S.other_factor_eval others hτ_ne hpops
  rw [hσ1, hother]
  unfold h
  rw [S.P.e_mul_left, ← S.P.grp1.pow_mul, S.e_gen_pow_aux, S.e_gen_pow_aux, S.e_gen_pow_aux,
      S.e_gen_pow_aux, ← S.P.grpT.pow_mul, ← S.P.grpT.pow_mul, ← S.P.grpT.pow_add,
      ← S.P.grpT.pow_add, ← S.P.grpT.pow_add, ← S.P.grpT.pow_add]
  congr 1; grind

theorem duplicate_pkstar_counterexample_aux (σ1 : S.P.G1) (R : K.F)
    (hnonzero : S.γ * S.α * (S.α ^ 2 + S.ν) ≠ 0)
    (hver : S.P.e σ1 S.P.g2 =
      S.P.grpT.mul (S.P.e S.h (S.P.grp2.pow S.P.g2 (S.α + S.α)))
                   (S.P.e (S.Fval S.bStar S.cStar) (S.P.grp2.pow S.P.g2 R))) :
    S.literalExtractionOut σ1 R [] = S.P.grpT.pow S.P.gt (2 * S.γ * S.α ^ 3 + S.γ * S.α * S.ν) ∧
    S.literalExtractionOut σ1 R [] ≠ S.wbdhiTarget := by
  unfold literalExtractionOut wbdhiTarget
  have hσ1 := S.forged_sigma1_structure_aux σ1 (S.α + S.α) R hver
  have hval :
      S.P.grpT.mul
        (S.P.grpT.mul
          (S.P.grpT.mul (S.P.e σ1 (S.P.grp2.pow S.P.g2 S.γ))
                        (S.P.grpT.pow (S.P.e (S.P.grp1.pow S.P.g1 S.α) (S.P.grp2.pow S.P.g2 S.γ)) (-S.ν)))
          (S.P.grpT.prod []))
        (S.P.grpT.pow (S.P.e (S.P.grp1.pow S.P.g1 S.γ) (S.P.grp2.pow S.P.g2 R)) (-S.κ S.bStar S.cStar)) =
      S.P.grpT.pow S.P.gt (2 * S.γ * S.α ^ 3 + S.γ * S.α * S.ν) := by
    rw [hσ1]
    simp only [PrimeOrderGroup.prod, S.P.grpT.mul_unit]
    unfold h
    rw [S.P.e_mul_left, ← S.P.grp1.pow_mul, S.e_gen_pow_aux, S.e_gen_pow_aux, S.e_gen_pow_aux,
        S.e_gen_pow_aux, ← S.P.grpT.pow_mul, ← S.P.grpT.pow_mul, ← S.P.grpT.pow_add,
        ← S.P.grpT.pow_add, ← S.P.grpT.pow_add]
    congr 1; grind
  refine ⟨by simpa using hval, ?_⟩
  simp only [List.map_nil]
  rw [hval]
  intro heq
  have hexp := S.P.gt_faithful _ _ heq
  apply hnonzero
  grind

theorem mult_extraction_aux (m : K.F) (hm : m ≠ 0) (σ1 : S.P.G1) (R : K.F)
    (others : List (K.F × K.F × S.P.G1))
    (hτ_ne : ∀ o ∈ others, o.2.1 ≠ 0)
    (hpops : ∀ o ∈ others, S.P.e (S.P.grp1.pow S.h o.2.1) (S.P.grp2.pow S.P.g2 o.1) = S.P.e o.2.2 S.P.g2)
    (hver : S.P.e σ1 S.P.g2 =
      S.P.grpT.mul (S.P.e S.h (S.P.grp2.pow S.P.g2 (m * S.α + PrimeOrderGroup.fsum (others.map Prod.fst))))
                   (S.P.e (S.Fval S.bStar S.cStar) (S.P.grp2.pow S.P.g2 R))) :
    S.multExtractionOut m σ1 R others = S.wbdhiTarget := by
  unfold multExtractionOut wbdhiTarget
  dsimp only
  have hσ1 := S.forged_sigma1_structure_aux σ1 (m * S.α + PrimeOrderGroup.fsum (others.map Prod.fst)) R hver
  have hother := S.other_factor_eval others hτ_ne hpops
  rw [hσ1, hother]
  unfold h
  rw [S.P.e_mul_left, ← S.P.grp1.pow_mul, S.e_gen_pow_aux, S.e_gen_pow_aux, S.e_gen_pow_aux,
      S.e_gen_pow_aux, ← S.P.grpT.pow_mul, ← S.P.grpT.pow_mul, ← S.P.grpT.pow_add,
      ← S.P.grpT.pow_add, ← S.P.grpT.pow_add, ← S.P.grpT.pow_add, ← S.P.grpT.pow_mul]
  congr 1; grind

end RedSetup

@[ext]
structure Group1 {K : PairingField} (S : RedSetup K) where
  val : S.P.G1

structure OtherParty {K : PairingField} (S : RedSetup K) where
  x : K.F
  τ : K.F
  pi : S.P.G1

def OtherParty.toTuple {K : PairingField} {S : RedSetup K} (o : OtherParty S) : K.F × K.F × S.P.G1 :=
  (o.x, o.τ, o.pi)

def αOf {K : PairingField} (S : RedSetup K) : K.F := S.α
def gtPow {K : PairingField} (p : RedSetup K × K.F) : p.1.P.GT := p.1.P.grpT.pow p.1.P.gt p.2
def wbdhiTargetOf {K : PairingField} (S : RedSetup K) : S.P.GT := S.wbdhiTarget
def targetExp {K : PairingField} (S : RedSetup K) : K.F := S.γ * S.α ^ 3
def dupKeyBadExp {K : PairingField} (S : RedSetup K) : K.F := 2 * S.γ * S.α ^ 3 + S.γ * S.α * S.ν
def dupKeyNonZero {K : PairingField} (S : RedSetup K) : Prop := S.γ * S.α * (S.α ^ 2 + S.ν) ≠ 0

def forgedSigma1Form {K : PairingField} (p : RedSetup K × (K.F × K.F)) : Group1 p.1 :=
  ⟨p.1.P.grp1.mul (p.1.P.grp1.pow p.1.h p.2.1) (p.1.P.grp1.pow p.1.P.g1 (p.1.κ p.1.bStar p.1.cStar * p.2.2))⟩

def otherXSum {K : PairingField} {S : RedSetup K} (others : List (OtherParty S)) : K.F :=
  PrimeOrderGroup.fsum ((others.map OtherParty.toTuple).map Prod.fst)

def otherFactorOf {K : PairingField} {S : RedSetup K} (others : List (OtherParty S)) : S.P.GT :=
  S.P.grpT.prod ((others.map OtherParty.toTuple).map (fun o ↦
    S.P.grpT.pow (S.P.e (S.P.grp1.pow o.2.2 o.2.1⁻¹) (S.P.grp2.pow S.P.g2 S.γ)) (-1)))

def otherFactorExp {K : PairingField} {S : RedSetup K} (others : List (OtherParty S)) : K.F :=
  -(S.γ * (S.α ^ 2 + S.ν) * otherXSum others)

def AllOtherTausNonZero {K : PairingField} {S : RedSetup K} (others : List (OtherParty S)) : Prop :=
  ∀ o ∈ others.map OtherParty.toTuple, o.2.1 ≠ 0

def AllOtherPoPsValid {K : PairingField} {S : RedSetup K} (others : List (OtherParty S)) : Prop :=
  ∀ o ∈ others.map OtherParty.toTuple,
    S.P.e (S.P.grp1.pow S.h o.2.1) (S.P.grp2.pow S.P.g2 o.1) = S.P.e o.2.2 S.P.g2

def ForgeryVerifiesWithX {K : PairingField} {S : RedSetup K} (p : Group1 S × (K.F × K.F)) : Prop :=
  S.P.e p.1.val S.P.g2 =
    S.P.grpT.mul (S.P.e S.h (S.P.grp2.pow S.P.g2 p.2.1))
                 (S.P.e (S.Fval S.bStar S.cStar) (S.P.grp2.pow S.P.g2 p.2.2))

def literalOut {K : PairingField} {S : RedSetup K} (p : (Group1 S × K.F) × List (OtherParty S)) : S.P.GT :=
  S.literalExtractionOut p.1.1.val p.1.2 (p.2.map OtherParty.toTuple)

def literalOutEmpty {K : PairingField} {S : RedSetup K} (p : Group1 S × K.F) : S.P.GT :=
  S.literalExtractionOut p.1.val p.2 []

def multOut {K : PairingField} {S : RedSetup K} (p : (K.F × (Group1 S × K.F)) × List (OtherParty S)) : S.P.GT :=
  S.multExtractionOut p.1.1 p.1.2.1.val p.1.2.2 (p.2.map OtherParty.toTuple)

private theorem dupKeyBadExp_ne_target_ne {K : PairingField} (S : RedSetup K)
    (hnz : dupKeyNonZero S) : dupKeyBadExp S ≠ targetExp S := by
  intro heq
  unfold dupKeyNonZero at hnz
  unfold dupKeyBadExp targetExp at heq
  apply hnz; grind

def KeyIdentitiesHold {K : PairingField} (p : RedSetup K × (K.F × K.F)) : Prop :=
  let S := p.1
  let (b, c) := p.2
  S.Fval b c = S.P.grp1.pow S.P.g1 (S.κ b c + (b - S.bStar) * S.α ^ 2 + (c - S.cStar) * S.α) ∧
  S.Fval S.bStar S.cStar = S.P.grp1.pow S.P.g1 (S.κ S.bStar S.cStar) ∧
  S.P.grp1.pow S.h S.α = S.P.grp1.pow S.P.g1 (S.α ^ 3 + S.ν * S.α)

def PoPExtractionHolds {K : PairingField} (S : RedSetup K) : Prop :=
  ∀ (x_i τ_i : K.F) (pi_i : S.P.G1),
    τ_i ≠ 0 →
    S.P.e (S.P.grp1.pow S.h τ_i) (S.P.grp2.pow S.P.g2 x_i) = S.P.e pi_i S.P.g2 →
    pi_i = S.P.grp1.pow S.h (τ_i * x_i) ∧ S.P.grp1.pow pi_i τ_i⁻¹ = S.P.grp1.pow S.h x_i

def ForgedSigma1StructureHolds {K : PairingField} (S : RedSetup K) : Prop :=
  ∀ (σ1 : S.P.G1) (X R : K.F),
    S.P.e σ1 S.P.g2 =
      S.P.grpT.mul (S.P.e S.h (S.P.grp2.pow S.P.g2 X))
                   (S.P.e (S.Fval S.bStar S.cStar) (S.P.grp2.pow S.P.g2 R)) →
    σ1 = S.P.grp1.mul (S.P.grp1.pow S.h X) (S.P.grp1.pow S.P.g1 (S.κ S.bStar S.cStar * R))

/-- Clean uncurried predicates for Natural Lean reduction theorems. -/
def SetupBijectionHolds {K : PairingField} (p : (K.F × K.F × K.F) × (K.F × K.F × K.F × K.F)) : Prop :=
  let (α, bStar, cStar) := p.1
  let fwd := fun (t : K.F × K.F × K.F × K.F) ↦
    (α ^ 2 + t.1, t.2.1 - bStar * α ^ 2 - cStar * α, α ^ 2 + t.2.2.1, α + t.2.2.2)
  let inv := fun (t : K.F × K.F × K.F × K.F) ↦
    (t.1 - α ^ 2, t.2.1 + bStar * α ^ 2 + cStar * α, t.2.2.1 - α ^ 2, t.2.2.2 - α)
  inv (fwd p.2) = p.2 ∧ fwd (inv p.2) = p.2

def SimKeyCorrect {K : PairingField} (p : RedSetup K × (K.F × K.F)) : Prop :=
  let S := p.1
  let (a_l, rTilde) := p.2
  let D_l := a_l - S.bStar
  let r_l := rTilde - S.α * D_l⁻¹
  let comp := S.simKeyComp a_l rTilde
  comp.1 = S.P.grp2.pow S.P.g2 r_l ∧
  comp.2.1 = S.P.grp1.pow S.h2 r_l ∧
  comp.2.2 = S.P.grp1.mul (S.P.grp1.pow S.h S.α)
    (S.P.grp1.pow (S.P.grp1.mul S.h0 (S.P.grp1.pow S.h1 a_l)) r_l)

def SimSignCorrect {K : PairingField} (p : RedSetup K × (K.F × K.F)) : Prop :=
  let S := p.1
  let (c, sTilde) := p.2
  let D' := c - S.cStar
  let s := sTilde - (S.α ^ 2) * D'⁻¹
  let sig := S.simSignAtTarget c sTilde
  sig.1 = S.P.grp1.mul (S.P.grp1.pow S.h S.α) (S.P.grp1.pow (S.Fval S.bStar c) s) ∧
  sig.2 = S.P.grp2.pow S.P.g2 s

def DupKeyBreaksExtraction {K : PairingField} (S : RedSetup K) : Prop :=
  ∀ (σ1 : S.P.G1) (R : K.F),
    S.γ * S.α * (S.α ^ 2 + S.ν) ≠ 0 →
    S.P.e σ1 S.P.g2 =
      S.P.grpT.mul (S.P.e S.h (S.P.grp2.pow S.P.g2 (S.α + S.α)))
                   (S.P.e (S.Fval S.bStar S.cStar) (S.P.grp2.pow S.P.g2 R)) →
    S.literalExtractionOut σ1 R [] = S.P.grpT.pow S.P.gt (2 * S.γ * S.α ^ 3 + S.γ * S.α * S.ν) ∧
    S.literalExtractionOut σ1 R [] ≠ S.wbdhiTarget

def FixedExtractionSucceeds {K : PairingField} (S : RedSetup K) : Prop :=
  ∀ (σ1 : S.P.G1) (R : K.F) (others : List (K.F × K.F × S.P.G1)),
    (∀ o ∈ others, o.2.1 ≠ 0) →
    (∀ o ∈ others, S.P.e (S.P.grp1.pow S.h o.2.1) (S.P.grp2.pow S.P.g2 o.1) = S.P.e o.2.2 S.P.g2) →
    S.P.e σ1 S.P.g2 =
      S.P.grpT.mul (S.P.e S.h (S.P.grp2.pow S.P.g2 (S.α + PrimeOrderGroup.fsum (others.map Prod.fst))))
                   (S.P.e (S.Fval S.bStar S.cStar) (S.P.grp2.pow S.P.g2 R)) →
    S.literalExtractionOut σ1 R others = S.wbdhiTarget

def MultExtractionSucceeds {K : PairingField} (p : RedSetup K × K.F) : Prop :=
  let S := p.1
  let m := p.2
  ∀ (σ1 : S.P.G1) (R : K.F) (others : List (K.F × K.F × S.P.G1)),
    (∀ o ∈ others, o.2.1 ≠ 0) →
    (∀ o ∈ others, S.P.e (S.P.grp1.pow S.h o.2.1) (S.P.grp2.pow S.P.g2 o.1) = S.P.e o.2.2 S.P.g2) →
    S.P.e σ1 S.P.g2 =
      S.P.grpT.mul (S.P.e S.h (S.P.grp2.pow S.P.g2 (m * S.α + PrimeOrderGroup.fsum (others.map Prod.fst))))
                   (S.P.e (S.Fval S.bStar S.cStar) (S.P.grp2.pow S.P.g2 R)) →
    S.multExtractionOut m σ1 R others = S.wbdhiTarget

def DupKeyConcreteZ5 : Prop :=
  letI : Field (Fin 5) := primeFinField 5 isPrime_five
  let α : Fin 5 := 1
  let γ : Fin 5 := 1
  let ν : Fin 5 := 1
  γ * α * (α ^ 2 + ν) ≠ 0 ∧ (2 * γ * α ^ 3 + γ * α * ν) ≠ (γ * α ^ 3)

def bStarOf {K : PairingField} (S : RedSetup K) : K.F := S.bStar
def cStarOf {K : PairingField} (S : RedSetup K) : K.F := S.cStar

/-- Bundled type with lawful Boolean equality for pairwise-distinct multiplicity proofs. -/
structure EqDomain where
  T : Type
  beq : BEq T
  lawful : LawfulBEq T

attribute [instance] EqDomain.beq EqDomain.lawful

abbrev ElemOf (D : EqDomain) : Type := D.T

private theorem count_eq_one_of_nodup_mem {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {x : α} (hnd : xs.Nodup) (hmem : x ∈ xs) : xs.count x = 1 := by
  induction xs with
  | nil => simp at hmem
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · rw [List.count_cons_self]
      have h0 : tl.count x = 0 := List.count_eq_zero.mpr hnd.1
      omega
    · have hne : a ≠ x := fun h ↦ hnd.1 (h ▸ hrest)
      rw [List.count_cons_of_ne (by simpa [beq_iff_eq] using hne)]
      exact ih hnd.2 hrest

def listCount {D : EqDomain} (p : List (ElemOf D) × ElemOf D) : Nat := p.1.count p.2
def listNodup {α : Type} (xs : List α) : Prop := xs.Nodup
def listMem {α : Type} (p : α × List α) : Prop := p.1 ∈ p.2
def consList {α : Type} (p : α × List α) : List α := p.1 :: p.2

/-! ## 4. Finite Probability Distributions, Total Variation Distance & Hybrid Chain (`A05-F02`) -/

/-- Exact rational absolute value. -/
def ratAbs (x : Rat) : Rat := if x < 0 then -x else x

private theorem ratAbs_nonneg (x : Rat) : 0 ≤ ratAbs x := by
  unfold ratAbs; split <;> grind

private theorem ratAbs_of_nonneg {x : Rat} (h : 0 ≤ x) : ratAbs x = x := by
  unfold ratAbs; split <;> grind

private theorem ratAbs_of_nonpos {x : Rat} (h : x ≤ 0) : ratAbs x = -x := by
  unfold ratAbs; split <;> grind

private theorem ratAbs_add_le (x y : Rat) : ratAbs (x + y) ≤ ratAbs x + ratAbs y := by
  unfold ratAbs
  split <;> split <;> split <;> grind

private theorem ratAbs_mul_nonneg {a : Rat} (ha : 0 ≤ a) (x : Rat) :
    ratAbs (a * x) = a * ratAbs x := by
  by_cases hx : x < 0
  · have hax : a * x ≤ 0 := by
      have : a * (-x) ≥ 0 := Rat.mul_nonneg ha (by grind)
      grind
    rw [ratAbs_of_nonpos hax, ratAbs_of_nonpos (by grind)]
    grind
  · have hax : 0 ≤ a * x := Rat.mul_nonneg ha (by grind)
    rw [ratAbs_of_nonneg hax, ratAbs_of_nonneg (by grind)]

/-- Finite rational sum over a list. -/
def ratSum {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | x :: xs, f => f x + ratSum xs f

private theorem ratSum_add {α : Type} (xs : List α) (f g : α → Rat) :
    ratSum xs (fun x ↦ f x + g x) = ratSum xs f + ratSum xs g := by
  induction xs with
  | nil => simp [ratSum]; grind
  | cons a tl ih => simp only [ratSum, ih]; grind

private theorem ratSum_mul_left {α : Type} (xs : List α) (c : Rat) (f : α → Rat) :
    ratSum xs (fun x ↦ c * f x) = c * ratSum xs f := by
  induction xs with
  | nil => simp [ratSum]
  | cons a tl ih => simp only [ratSum, ih]; grind

private theorem ratSum_le {α : Type} (xs : List α) (f g : α → Rat)
    (hle : ∀ x ∈ xs, f x ≤ g x) : ratSum xs f ≤ ratSum xs g := by
  induction xs with
  | nil => simp [ratSum]
  | cons a tl ih =>
    have ha : f a ≤ g a := hle a (by simp)
    have htl : ratSum tl f ≤ ratSum tl g := ih (fun x hx ↦ hle x (by simp [hx]))
    simp only [ratSum]
    grind

private theorem ratSum_nonneg {α : Type} (xs : List α) (f : α → Rat)
    (hnn : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ ratSum xs f := by
  induction xs with
  | nil => simp [ratSum]
  | cons a tl ih =>
    have ha := hnn a (by simp)
    have htl := ih (fun x hx ↦ hnn x (by simp [hx]))
    simp only [ratSum]; grind

private theorem ratSum_split_bool {α : Type} (xs : List α) (E : α → Bool) (f : α → Rat) :
    ratSum xs f =
      ratSum xs (fun x ↦ if E x then f x else 0) +
      ratSum xs (fun x ↦ if E x then 0 else f x) := by
  induction xs with
  | nil => simp [ratSum]; grind
  | cons a tl ih =>
    simp only [ratSum]
    cases E a <;> simp <;> grind

private theorem ratSum_congr {α : Type} (xs : List α) (f g : α → Rat)
    (heq : ∀ x ∈ xs, f x = g x) : ratSum xs f = ratSum xs g := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [ratSum, heq a (by simp), ih (fun x hx ↦ heq x (by simp [hx]))]

/-- Finite rational probability distribution on `Fin n`. -/
structure FinDist (n : Nat) where
  pmf : Fin n → Rat
  nonneg : ∀ x : Fin n, 0 ≤ pmf x
  sum_one : ratSum (List.finRange n) pmf = 1

/-- Event probability `Pr_P[E]` for a Boolean event `E : Fin n → Bool`. -/
def probEvent {n : Nat} (p : FinDist n × (Fin n → Bool)) : Rat :=
  ratSum (List.finRange n) (fun x ↦ if p.2 x then p.1.pmf x else 0)

/-- Exact total variation distance `TV(P, Q) = (1/2) ∑_x |P(x) - Q(x)|`. -/
def tvDist {n : Nat} (p : FinDist n × FinDist n) : Rat :=
  ((1 : Rat) / 2) * ratSum (List.finRange n) (fun x ↦ ratAbs (p.1.pmf x - p.2.pmf x))

/-- Conditional probability PMF `P(· | ¬E)` (well-defined whenever `Pr_P[E] < 1`). -/
def condPmf {n : Nat} (P : FinDist n) (E : Fin n → Bool) : Fin n → Rat :=
  fun x ↦ if E x then 0 else P.pmf x / (1 - probEvent (P, E))

/-- Total variation distance `TV(P, P(· | ¬E))` computed directly from `P` and `condPmf P E`. -/
def tvCondNot {n : Nat} (p : FinDist n × (Fin n → Bool)) : Rat :=
  ((1 : Rat) / 2) * ratSum (List.finRange n) (fun x ↦ ratAbs (p.1.pmf x - condPmf p.1 p.2 x))

private theorem tv_conditioning_aux {n : Nat} (P : FinDist n) (E : Fin n → Bool)
    (hlt : probEvent (P, E) < 1) :
    tvCondNot (P, E) = probEvent (P, E) := by
  let q := probEvent (P, E)
  have hq_nn : 0 ≤ q := ratSum_nonneg _ _ (fun x _ ↦ by
    cases hEx : E x <;> simp [hEx, P.nonneg x])
  have h1mq_pos : 0 < 1 - q := by grind
  have h1mq_ne : (1 : Rat) - q ≠ 0 := by grind
  have hcomp_sum : ratSum (List.finRange n) (fun x ↦ if E x then 0 else P.pmf x) = 1 - q := by
    have hsplit := ratSum_split_bool (List.finRange n) E P.pmf
    rw [P.sum_one] at hsplit
    have hq_def : ratSum (List.finRange n) (fun x ↦ if E x then P.pmf x else 0) = q := rfl
    grind
  have hsplit_abs := ratSum_split_bool (List.finRange n) E (fun x ↦ ratAbs (P.pmf x - condPmf P E x))
  have hpart1 :
      ratSum (List.finRange n) (fun x ↦ if E x then ratAbs (P.pmf x - condPmf P E x) else 0) = q := by
    have hcongr :
        ratSum (List.finRange n) (fun x ↦ if E x then ratAbs (P.pmf x - condPmf P E x) else 0) =
        ratSum (List.finRange n) (fun x ↦ if E x then P.pmf x else 0) := by
      apply ratSum_congr
      intro x _
      cases hEx : E x with
      | false => simp
      | true =>
        simp only [condPmf, hEx, ↓reduceIte]
        have hsub : P.pmf x - 0 = P.pmf x := by grind
        rw [hsub, ratAbs_of_nonneg (P.nonneg x)]
    rw [hcongr]
    rfl
  have hpart2 :
      ratSum (List.finRange n) (fun x ↦ if E x then 0 else ratAbs (P.pmf x - condPmf P E x)) = q := by
    have hcongr :
        ratSum (List.finRange n) (fun x ↦ if E x then 0 else ratAbs (P.pmf x - condPmf P E x)) =
        ratSum (List.finRange n) (fun x ↦ (q / (1 - q)) * (if E x then 0 else P.pmf x)) := by
      apply ratSum_congr
      intro x _
      cases hEx : E x with
      | true => simp
      | false =>
        simp only [condPmf, hEx, Bool.false_eq_true, ↓reduceIte]
        have hdiff : P.pmf x - P.pmf x / (1 - q) = -((q / (1 - q)) * P.pmf x) := by grind
        have hratio_nn : 0 ≤ q / (1 - q) := by
          rw [Rat.div_def]
          exact Rat.mul_nonneg hq_nn (Rat.le_of_lt (Rat.inv_pos.mpr h1mq_pos))
        have hprod_nn : 0 ≤ (q / (1 - q)) * P.pmf x := Rat.mul_nonneg hratio_nn (P.nonneg x)
        rw [hdiff, ratAbs_of_nonpos (by grind)]
        grind
    rw [hcongr, ratSum_mul_left, hcomp_sum]
    grind
  unfold tvCondNot
  rw [hsplit_abs, hpart1, hpart2]
  grind

/-- L1 mass on event `E` and off event `E` for step-by-step Natural Lean conditioning proof. -/
def l1OnEvent {n : Nat} (p : FinDist n × (Fin n → Bool)) : Rat :=
  ratSum (List.finRange n) (fun x ↦ if p.2 x then ratAbs (p.1.pmf x - condPmf p.1 p.2 x) else 0)

def l1OffEvent {n : Nat} (p : FinDist n × (Fin n → Bool)) : Rat :=
  ratSum (List.finRange n) (fun x ↦ if p.2 x then 0 else ratAbs (p.1.pmf x - condPmf p.1 p.2 x))

private theorem tv_cond_split_aux {n : Nat} (P : FinDist n) (E : Fin n → Bool) :
    2 * tvCondNot (P, E) = l1OnEvent (P, E) + l1OffEvent (P, E) := by
  unfold tvCondNot l1OnEvent l1OffEvent
  have hs := ratSum_split_bool (List.finRange n) E (fun x ↦ ratAbs (P.pmf x - condPmf P E x))
  rw [hs]; grind

private theorem l1OnEvent_eq_aux {n : Nat} (P : FinDist n) (E : Fin n → Bool) :
    l1OnEvent (P, E) = probEvent (P, E) := by
  unfold l1OnEvent probEvent
  apply ratSum_congr
  intro x _
  cases hEx : E x with
  | false => simp [hEx]
  | true =>
    simp only [condPmf, hEx, ↓reduceIte]
    have hsub : P.pmf x - 0 = P.pmf x := by grind
    rw [hsub, ratAbs_of_nonneg (P.nonneg x)]

private theorem l1OffEvent_eq_aux {n : Nat} (P : FinDist n) (E : Fin n → Bool)
    (hlt : probEvent (P, E) < 1) :
    l1OffEvent (P, E) = probEvent (P, E) := by
  have htv := tv_conditioning_aux P E hlt
  have hsp := tv_cond_split_aux P E
  have hon := l1OnEvent_eq_aux P E
  grind

/-- L1 distances for step-by-step Natural Lean product-measure subadditivity proof. -/
def l1Dist {n : Nat} (p : FinDist n × FinDist n) : Rat :=
  ratSum (List.finRange n) (fun x ↦ ratAbs (p.1.pmf x - p.2.pmf x))

def l1Prod {n m : Nat} (p : (FinDist n × FinDist m) × (FinDist n × FinDist m)) : Rat :=
  ratSum (List.finRange n) (fun x ↦
    ratSum (List.finRange m) (fun y ↦
      ratAbs (p.1.1.pmf x * p.1.2.pmf y - p.2.1.pmf x * p.2.2.pmf y)))

/-- Product distribution `P₁ ⊗ P₂` over `Fin n × Fin m`, indexed via `List.finRange n` and `List.finRange m`. -/
def tvProd {n m : Nat} (p : (FinDist n × FinDist m) × (FinDist n × FinDist m)) : Rat :=
  ((1 : Rat) / 2) *
    ratSum (List.finRange n) (fun x ↦
      ratSum (List.finRange m) (fun y ↦
        ratAbs (p.1.1.pmf x * p.1.2.pmf y - p.2.1.pmf x * p.2.2.pmf y)))

private theorem tv_prod_subadditivity_aux {n m : Nat}
    (P1 Q1 : FinDist n) (P2 Q2 : FinDist m) :
    tvProd ((P1, P2), (Q1, Q2)) ≤ tvDist (P1, Q1) + tvDist (P2, Q2) := by
  have hinner : ∀ x : Fin n,
      ratSum (List.finRange m) (fun y ↦ ratAbs (P1.pmf x * P2.pmf y - Q1.pmf x * Q2.pmf y)) ≤
      P1.pmf x * ratSum (List.finRange m) (fun y ↦ ratAbs (P2.pmf y - Q2.pmf y)) +
      ratAbs (P1.pmf x - Q1.pmf x) := by
    intro x
    have hpt : ∀ y ∈ List.finRange m,
        ratAbs (P1.pmf x * P2.pmf y - Q1.pmf x * Q2.pmf y) ≤
        P1.pmf x * ratAbs (P2.pmf y - Q2.pmf y) + ratAbs (P1.pmf x - Q1.pmf x) * Q2.pmf y := by
      intro y _
      have hid : P1.pmf x * P2.pmf y - Q1.pmf x * Q2.pmf y =
          P1.pmf x * (P2.pmf y - Q2.pmf y) + Q2.pmf y * (P1.pmf x - Q1.pmf x) := by grind
      rw [hid]
      have htri := ratAbs_add_le (P1.pmf x * (P2.pmf y - Q2.pmf y)) (Q2.pmf y * (P1.pmf x - Q1.pmf x))
      rw [ratAbs_mul_nonneg (P1.nonneg x), ratAbs_mul_nonneg (Q2.nonneg y)] at htri
      grind
    have hsum := ratSum_le (List.finRange m) _ _ hpt
    rw [ratSum_add, ratSum_mul_left, ratSum_mul_left, Q2.sum_one] at hsum
    grind
  have houter := ratSum_le (List.finRange n) _ _ (fun x _ ↦ hinner x)
  rw [ratSum_add] at houter
  have hmul_right :
      ratSum (List.finRange n) (fun x ↦ P1.pmf x * ratSum (List.finRange m) (fun y ↦ ratAbs (P2.pmf y - Q2.pmf y))) =
      ratSum (List.finRange m) (fun y ↦ ratAbs (P2.pmf y - Q2.pmf y)) := by
    have hcomm :
        ratSum (List.finRange n) (fun x ↦ P1.pmf x * ratSum (List.finRange m) (fun y ↦ ratAbs (P2.pmf y - Q2.pmf y))) =
        ratSum (List.finRange n) (fun x ↦ ratSum (List.finRange m) (fun y ↦ ratAbs (P2.pmf y - Q2.pmf y)) * P1.pmf x) := by
      apply ratSum_congr; intro x _; grind
    rw [hcomm, ratSum_mul_left, P1.sum_one]
    grind
  rw [hmul_right] at houter
  unfold tvProd tvDist
  grind

private theorem l1Prod_le_aux {n m : Nat} (P1 Q1 : FinDist n) (P2 Q2 : FinDist m) :
    l1Prod ((P1, P2), (Q1, Q2)) ≤ l1Dist (P1, Q1) + l1Dist (P2, Q2) := by
  have h := tv_prod_subadditivity_aux P1 Q1 P2 Q2
  unfold tvProd tvDist at h
  unfold l1Prod l1Dist
  grind

private theorem tvProd_eq_half_l1Prod {n m : Nat} (P1 Q1 : FinDist n) (P2 Q2 : FinDist m) :
    tvProd ((P1, P2), (Q1, Q2)) = l1Prod ((P1, P2), (Q1, Q2)) / 2 := by
  unfold tvProd l1Prod; grind

private theorem tvDist_eq_half_l1Dist {n : Nat} (P Q : FinDist n) :
    tvDist (P, Q) = l1Dist (P, Q) / 2 := by
  unfold tvDist l1Dist; grind

private theorem setup_bijection_aux {K : PairingField} (α bStar cStar ν ν0 ν1 ν2 : K.F) :
    SetupBijectionHolds ((α, (bStar, cStar)), (ν, (ν0, (ν1, ν2)))) := by
  unfold SetupBijectionHolds
  dsimp only
  refine ⟨Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind))),
          Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind)))⟩

/-- Non-`⊥` signing set update (`S` records `m` iff the signing oracle returned `some σ`). -/
def recordNonBotSig {M Sig : Type} (p : (List M × M) × Option Sig) : List M :=
  match p.2 with
  | none => p.1.1
  | some _ => p.1.2 :: p.1.1

def noSig (Sig : Type) : Option Sig := none

/-- History update uncurried for Natural Lean synchronization theorem. -/
def bfApplyHistory {l k : Nat} {M : Type}
    (p : (Fin k × M → Fin l) × (BFTable l × List M)) : BFTable l :=
  bfUpdateHistory p.1 p.2.1 p.2.2

/-- Five-block product distribution total variation distance across 5 independent blocks. -/
def tvFiveBlocks {n1 n2 n3 n4 n5 : Nat}
    (p : ((FinDist n1 × FinDist n2) × (FinDist n3 × (FinDist n4 × FinDist n5))) ×
         ((FinDist n1 × FinDist n2) × (FinDist n3 × (FinDist n4 × FinDist n5)))) : Rat :=
  let ((P1, P2), (P3, (P4, P5))) := p.1
  let ((Q1, Q2), (Q3, (Q4, Q5))) := p.2
  ((1 : Rat) / 2) *
    ratSum (List.finRange n1) (fun x1 ↦
      ratSum (List.finRange n2) (fun x2 ↦
        ratSum (List.finRange n3) (fun x3 ↦
          ratSum (List.finRange n4) (fun x4 ↦
            ratSum (List.finRange n5) (fun x5 ↦
              ratAbs (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * P4.pmf x4 * P5.pmf x5 -
                      Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3 * Q4.pmf x4 * Q5.pmf x5))))))

private theorem tv_five_block_aux {n1 n2 n3 n4 n5 : Nat}
    (P1 Q1 : FinDist n1) (P2 Q2 : FinDist n2) (P3 Q3 : FinDist n3)
    (P4 Q4 : FinDist n4) (P5 Q5 : FinDist n5) :
    tvFiveBlocks (((P1, P2), (P3, (P4, P5))), ((Q1, Q2), (Q3, (Q4, Q5)))) ≤
      tvDist (P1, Q1) + tvDist (P2, Q2) + tvDist (P3, Q3) + tvDist (P4, Q4) + tvDist (P5, Q5) := by
  -- Step-by-step telescoping bound across the 5 independent blocks
  have h5 : ∀ x1 x2 x3 x4,
      ratSum (List.finRange n5) (fun x5 ↦
        ratAbs (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * P4.pmf x4 * P5.pmf x5 -
                Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3 * Q4.pmf x4 * Q5.pmf x5)) ≤
      (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * P4.pmf x4) *
        ratSum (List.finRange n5) (fun x5 ↦ ratAbs (P5.pmf x5 - Q5.pmf x5)) +
      ratAbs (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * P4.pmf x4 -
              Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3 * Q4.pmf x4) := by
    intro x1 x2 x3 x4
    have hnn : 0 ≤ P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * P4.pmf x4 :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (P1.nonneg x1) (P2.nonneg x2)) (P3.nonneg x3)) (P4.nonneg x4)
    have hpt : ∀ x5 ∈ List.finRange n5,
        ratAbs (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * P4.pmf x4 * P5.pmf x5 -
                Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3 * Q4.pmf x4 * Q5.pmf x5) ≤
        (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * P4.pmf x4) * ratAbs (P5.pmf x5 - Q5.pmf x5) +
        ratAbs (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * P4.pmf x4 -
                Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3 * Q4.pmf x4) * Q5.pmf x5 := by
      intro x5 _
      have hid : P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * P4.pmf x4 * P5.pmf x5 -
                 Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3 * Q4.pmf x4 * Q5.pmf x5 =
          (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * P4.pmf x4) * (P5.pmf x5 - Q5.pmf x5) +
          Q5.pmf x5 * (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * P4.pmf x4 -
                       Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3 * Q4.pmf x4) := by grind
      rw [hid]
      have htri := ratAbs_add_le
        ((P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * P4.pmf x4) * (P5.pmf x5 - Q5.pmf x5))
        (Q5.pmf x5 * (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * P4.pmf x4 -
                      Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3 * Q4.pmf x4))
      rw [ratAbs_mul_nonneg hnn, ratAbs_mul_nonneg (Q5.nonneg x5)] at htri
      grind
    have hsum := ratSum_le (List.finRange n5) _ _ hpt
    rw [ratSum_add, ratSum_mul_left, ratSum_mul_left, Q5.sum_one] at hsum
    grind
  have h4 : ∀ x1 x2 x3,
      ratSum (List.finRange n4) (fun x4 ↦
        ratAbs (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * P4.pmf x4 -
                Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3 * Q4.pmf x4)) ≤
      (P1.pmf x1 * P2.pmf x2 * P3.pmf x3) *
        ratSum (List.finRange n4) (fun x4 ↦ ratAbs (P4.pmf x4 - Q4.pmf x4)) +
      ratAbs (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 - Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3) := by
    intro x1 x2 x3
    have hnn : 0 ≤ P1.pmf x1 * P2.pmf x2 * P3.pmf x3 :=
      Rat.mul_nonneg (Rat.mul_nonneg (P1.nonneg x1) (P2.nonneg x2)) (P3.nonneg x3)
    have hpt : ∀ x4 ∈ List.finRange n4,
        ratAbs (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * P4.pmf x4 -
                Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3 * Q4.pmf x4) ≤
        (P1.pmf x1 * P2.pmf x2 * P3.pmf x3) * ratAbs (P4.pmf x4 - Q4.pmf x4) +
        ratAbs (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 - Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3) * Q4.pmf x4 := by
      intro x4 _
      have hid : P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * P4.pmf x4 -
                 Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3 * Q4.pmf x4 =
          (P1.pmf x1 * P2.pmf x2 * P3.pmf x3) * (P4.pmf x4 - Q4.pmf x4) +
          Q4.pmf x4 * (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 - Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3) := by grind
      rw [hid]
      have htri := ratAbs_add_le
        ((P1.pmf x1 * P2.pmf x2 * P3.pmf x3) * (P4.pmf x4 - Q4.pmf x4))
        (Q4.pmf x4 * (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 - Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3))
      rw [ratAbs_mul_nonneg hnn, ratAbs_mul_nonneg (Q4.nonneg x4)] at htri
      grind
    have hsum := ratSum_le (List.finRange n4) _ _ hpt
    rw [ratSum_add, ratSum_mul_left, ratSum_mul_left, Q4.sum_one] at hsum
    grind
  have h3 : ∀ x1 x2,
      ratSum (List.finRange n3) (fun x3 ↦
        ratAbs (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 - Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3)) ≤
      (P1.pmf x1 * P2.pmf x2) *
        ratSum (List.finRange n3) (fun x3 ↦ ratAbs (P3.pmf x3 - Q3.pmf x3)) +
      ratAbs (P1.pmf x1 * P2.pmf x2 - Q1.pmf x1 * Q2.pmf x2) := by
    intro x1 x2
    have hnn : 0 ≤ P1.pmf x1 * P2.pmf x2 := Rat.mul_nonneg (P1.nonneg x1) (P2.nonneg x2)
    have hpt : ∀ x3 ∈ List.finRange n3,
        ratAbs (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 - Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3) ≤
        (P1.pmf x1 * P2.pmf x2) * ratAbs (P3.pmf x3 - Q3.pmf x3) +
        ratAbs (P1.pmf x1 * P2.pmf x2 - Q1.pmf x1 * Q2.pmf x2) * Q3.pmf x3 := by
      intro x3 _
      have hid : P1.pmf x1 * P2.pmf x2 * P3.pmf x3 - Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3 =
          (P1.pmf x1 * P2.pmf x2) * (P3.pmf x3 - Q3.pmf x3) +
          Q3.pmf x3 * (P1.pmf x1 * P2.pmf x2 - Q1.pmf x1 * Q2.pmf x2) := by grind
      rw [hid]
      have htri := ratAbs_add_le
        ((P1.pmf x1 * P2.pmf x2) * (P3.pmf x3 - Q3.pmf x3))
        (Q3.pmf x3 * (P1.pmf x1 * P2.pmf x2 - Q1.pmf x1 * Q2.pmf x2))
      rw [ratAbs_mul_nonneg hnn, ratAbs_mul_nonneg (Q3.nonneg x3)] at htri
      grind
    have hsum := ratSum_le (List.finRange n3) _ _ hpt
    rw [ratSum_add, ratSum_mul_left, ratSum_mul_left, Q3.sum_one] at hsum
    grind
  have h12 := tv_prod_subadditivity_aux P1 Q1 P2 Q2
  let S5 := ratSum (List.finRange n5) (fun x5 ↦ ratAbs (P5.pmf x5 - Q5.pmf x5))
  let S4 := ratSum (List.finRange n4) (fun x4 ↦ ratAbs (P4.pmf x4 - Q4.pmf x4))
  let S3 := ratSum (List.finRange n3) (fun x3 ↦ ratAbs (P3.pmf x3 - Q3.pmf x3))
  have hsum4 : ∀ x1 x2 x3,
      ratSum (List.finRange n4) (fun x4 ↦
        ratSum (List.finRange n5) (fun x5 ↦
          ratAbs (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * P4.pmf x4 * P5.pmf x5 -
                  Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3 * Q4.pmf x4 * Q5.pmf x5))) ≤
      (P1.pmf x1 * P2.pmf x2 * P3.pmf x3) * (S5 + S4) +
      ratAbs (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 - Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3) := by
    intro x1 x2 x3
    have hstep := ratSum_le (List.finRange n4) _ _ (fun x4 _ ↦ h5 x1 x2 x3 x4)
    rw [ratSum_add] at hstep
    have hfac :
        ratSum (List.finRange n4) (fun x4 ↦ P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * P4.pmf x4 * S5) =
        (P1.pmf x1 * P2.pmf x2 * P3.pmf x3) * S5 := by
      have hc :
          ratSum (List.finRange n4) (fun x4 ↦ P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * P4.pmf x4 * S5) =
          ratSum (List.finRange n4) (fun x4 ↦ ((P1.pmf x1 * P2.pmf x2 * P3.pmf x3) * S5) * P4.pmf x4) := by
        apply ratSum_congr; intro x4 _; grind
      rw [hc, ratSum_mul_left, P4.sum_one]; grind
    have h4' := h4 x1 x2 x3
    grind
  have hsum3 : ∀ x1 x2,
      ratSum (List.finRange n3) (fun x3 ↦
        ratSum (List.finRange n4) (fun x4 ↦
          ratSum (List.finRange n5) (fun x5 ↦
            ratAbs (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * P4.pmf x4 * P5.pmf x5 -
                    Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3 * Q4.pmf x4 * Q5.pmf x5)))) ≤
      (P1.pmf x1 * P2.pmf x2) * (S5 + S4 + S3) +
      ratAbs (P1.pmf x1 * P2.pmf x2 - Q1.pmf x1 * Q2.pmf x2) := by
    intro x1 x2
    have hstep := ratSum_le (List.finRange n3) _ _ (fun x3 _ ↦ hsum4 x1 x2 x3)
    rw [ratSum_add] at hstep
    have hfac :
        ratSum (List.finRange n3) (fun x3 ↦ P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * (S5 + S4)) =
        (P1.pmf x1 * P2.pmf x2) * (S5 + S4) := by
      have hc :
          ratSum (List.finRange n3) (fun x3 ↦ P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * (S5 + S4)) =
          ratSum (List.finRange n3) (fun x3 ↦ ((P1.pmf x1 * P2.pmf x2) * (S5 + S4)) * P3.pmf x3) := by
        apply ratSum_congr; intro x3 _; grind
      rw [hc, ratSum_mul_left, P3.sum_one]; grind
    have h3' := h3 x1 x2
    grind
  have hsum2 : ∀ x1,
      ratSum (List.finRange n2) (fun x2 ↦
        ratSum (List.finRange n3) (fun x3 ↦
          ratSum (List.finRange n4) (fun x4 ↦
            ratSum (List.finRange n5) (fun x5 ↦
              ratAbs (P1.pmf x1 * P2.pmf x2 * P3.pmf x3 * P4.pmf x4 * P5.pmf x5 -
                      Q1.pmf x1 * Q2.pmf x2 * Q3.pmf x3 * Q4.pmf x4 * Q5.pmf x5))))) ≤
      P1.pmf x1 * (S5 + S4 + S3) +
      ratSum (List.finRange n2) (fun x2 ↦ ratAbs (P1.pmf x1 * P2.pmf x2 - Q1.pmf x1 * Q2.pmf x2)) := by
    intro x1
    have hstep := ratSum_le (List.finRange n2) _ _ (fun x2 _ ↦ hsum3 x1 x2)
    rw [ratSum_add] at hstep
    have hfac :
        ratSum (List.finRange n2) (fun x2 ↦ P1.pmf x1 * P2.pmf x2 * (S5 + S4 + S3)) =
        P1.pmf x1 * (S5 + S4 + S3) := by
      have hc :
          ratSum (List.finRange n2) (fun x2 ↦ P1.pmf x1 * P2.pmf x2 * (S5 + S4 + S3)) =
          ratSum (List.finRange n2) (fun x2 ↦ (P1.pmf x1 * (S5 + S4 + S3)) * P2.pmf x2) := by
        apply ratSum_congr; intro x2 _; grind
      rw [hc, ratSum_mul_left, P2.sum_one]; grind
    grind
  have hsum1 := ratSum_le (List.finRange n1) _ _ (fun x1 _ ↦ hsum2 x1)
  rw [ratSum_add] at hsum1
  have hfac1 :
      ratSum (List.finRange n1) (fun x1 ↦ P1.pmf x1 * (S5 + S4 + S3)) = S5 + S4 + S3 := by
    have hc :
        ratSum (List.finRange n1) (fun x1 ↦ P1.pmf x1 * (S5 + S4 + S3)) =
        ratSum (List.finRange n1) (fun x1 ↦ (S5 + S4 + S3) * P1.pmf x1) := by
      apply ratSum_congr; intro x1 _; grind
    rw [hc, ratSum_mul_left, P1.sum_one]; grind
  unfold tvFiveBlocks tvDist
  unfold tvProd tvDist at h12
  dsimp only at h12 ⊢
  grind

/-- `Game_{1.5}` coupling model: if winning event `W` implies `¬Abort` on every execution,
then adding `B`'s abort rules preserves the exact winning probability `Pr_{Game_{1.5}}[W] = Pr_{Game_1}[W]`. -/
def winAndNotAbort {n : Nat} (p : (Fin n → Bool) × (Fin n → Bool)) : Fin n → Bool :=
  fun x ↦ p.1 x && !p.2 x

private theorem game1_to_game15_prob_aux {n : Nat} (P : FinDist n)
    (W Abort : Fin n → Bool) (himp : ∀ x : Fin n, W x = true → Abort x = false) :
    probEvent (P, winAndNotAbort (W, Abort)) = probEvent (P, W) := by
  unfold probEvent winAndNotAbort
  apply ratSum_congr
  intro x _
  cases hW : W x with
  | false => simp [hW]
  | true =>
    have hA := himp x hW
    simp [hW, hA]

/-! ### Statistical-Distance Bounds (`Item 4`, `δ`, and Theorem 1 Advantage Bound) -/

private theorem rat_nat_pos {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat) := by
  have h1 : (0 : Int) < (n : Int) := by omega
  exact Rat.intCast_lt_intCast.mpr h1

private theorem rat_nat_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  have h1 : (0 : Int) ≤ (n : Int) := by omega
  exact Rat.intCast_le_intCast.mpr h1

private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

def ratOfNat (n : Nat) : Rat := (n : Rat)

def item4CondBound (p : Nat × Nat) : Rat :=
  let pr := ratOfNat p.1
  let qpkr := ratOfNat p.2
  1 / pr + ((pr - 1) / pr) * (qpkr / pr)

def item4UpperBound (p : Nat × Nat) : Rat :=
  (ratOfNat p.2 + 1) / ratOfNat p.1

def deltaLHS (p : (Nat × Nat) × (Nat × Nat)) : Rat :=
  let pr := ratOfNat p.1.1
  let lr := ratOfNat p.1.2
  let qmr := ratOfNat p.2.1
  let qpkr := ratOfNat p.2.2
  1 / pr + (lr - 1) / (pr - 1) + qmr / (pr - 1) + (qpkr + 1) / pr

def deltaBound (p : (Nat × Nat) × (Nat × Nat)) : Rat :=
  let pr := ratOfNat p.1.1
  let lr := ratOfNat p.1.2
  let qmr := ratOfNat p.2.1
  let qpkr := ratOfNat p.2.2
  (lr + qmr + qpkr + 1) / (pr - 1)

def deltaSlack (p : Nat × Nat) : Rat :=
  let pr := ratOfNat p.1
  let qpkr := ratOfNat p.2
  (qpkr + 2) / (pr * (pr - 1))

private theorem item4_conditional_aux (p Qpk : Nat) (hp : 2 ≤ p) :
    item4CondBound (p, Qpk) ≤ item4UpperBound (p, Qpk) := by
  unfold item4CondBound item4UpperBound ratOfNat
  have hp_pos : (0 : Rat) < (p : Rat) := rat_nat_pos (by omega)
  have hq_nn : (0 : Rat) ≤ (Qpk : Rat) := rat_nat_nonneg Qpk
  have hden_pos : (0 : Rat) < (p : Rat) * (p : Rat) := Rat.mul_pos hp_pos hp_pos
  have hdiff : ((Qpk : Rat) + 1) / (p : Rat) -
      (1 / (p : Rat) + (((p : Rat) - 1) / (p : Rat)) * ((Qpk : Rat) / (p : Rat))) =
      (Qpk : Rat) / ((p : Rat) * (p : Rat)) := by
    have hp_ne : (p : Rat) ≠ 0 := by grind
    grind
  have hnn : (0 : Rat) ≤ (Qpk : Rat) / ((p : Rat) * (p : Rat)) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg hq_nn (Rat.le_of_lt (Rat.inv_pos.mpr hden_pos))
  grind

private theorem delta_bound_aux (p l Qm Qpk : Nat) (hp : 2 ≤ p) :
    deltaBound ((p, l), (Qm, Qpk)) - deltaLHS ((p, l), (Qm, Qpk)) = deltaSlack (p, Qpk) ∧
    deltaLHS ((p, l), (Qm, Qpk)) < deltaBound ((p, l), (Qm, Qpk)) := by
  unfold deltaBound deltaLHS deltaSlack ratOfNat
  have hp_pos : (0 : Rat) < (p : Rat) := rat_nat_pos (by omega)
  have hpm1_eq : (p : Rat) - 1 = ((p - 1 : Nat) : Rat) := by
    have hnat : (p - 1) + 1 = p := by omega
    have hadd := Rat.natCast_add (p - 1) 1
    rw [hnat] at hadd
    grind
  have hpm1_pos : (0 : Rat) < (p : Rat) - 1 := by
    rw [hpm1_eq]; exact rat_nat_pos (by omega)
  have hp_ne : (p : Rat) ≠ 0 := by grind
  have hpm1_ne : (p : Rat) - 1 ≠ 0 := by grind
  have hdiff : ((l : Rat) + (Qm : Rat) + (Qpk : Rat) + 1) / ((p : Rat) - 1) -
      (1 / (p : Rat) + ((l : Rat) - 1) / ((p : Rat) - 1) +
       (Qm : Rat) / ((p : Rat) - 1) + ((Qpk : Rat) + 1) / (p : Rat)) =
      ((Qpk : Rat) + 2) / ((p : Rat) * ((p : Rat) - 1)) := by grind
  have hnum_pos : (0 : Rat) < (Qpk : Rat) + 2 := by
    have h0 := rat_nat_nonneg Qpk; grind
  have hden_pos : (0 : Rat) < (p : Rat) * ((p : Rat) - 1) := Rat.mul_pos hp_pos hpm1_pos
  have hslack_pos : (0 : Rat) < ((Qpk : Rat) + 2) / ((p : Rat) * ((p : Rat) - 1)) :=
    rat_div_pos hnum_pos hden_pos
  exact ⟨hdiff, by grind⟩

private theorem item4_diff_aux (p Qpk : Nat) (hp : 2 ≤ p) :
    item4UpperBound (p, Qpk) - item4CondBound (p, Qpk) =
      ratOfNat Qpk / (ratOfNat p * ratOfNat p) ∧
    0 ≤ ratOfNat Qpk / (ratOfNat p * ratOfNat p) := by
  unfold item4CondBound item4UpperBound ratOfNat
  have hp_pos : (0 : Rat) < (p : Rat) := rat_nat_pos (by omega)
  have hq_nn : (0 : Rat) ≤ (Qpk : Rat) := rat_nat_nonneg Qpk
  have hden_pos : (0 : Rat) < (p : Rat) * (p : Rat) := Rat.mul_pos hp_pos hp_pos
  have hp_ne : (p : Rat) ≠ 0 := by grind
  refine ⟨by grind, ?_⟩
  rw [Rat.div_def]
  exact Rat.mul_nonneg hq_nn (Rat.le_of_lt (Rat.inv_pos.mpr hden_pos))

private theorem delta_slack_pos_aux (p Qpk : Nat) (hp : 2 ≤ p) :
    0 < deltaSlack (p, Qpk) := by
  unfold deltaSlack ratOfNat
  have hp_pos : (0 : Rat) < (p : Rat) := rat_nat_pos (by omega)
  have hpm1_eq : (p : Rat) - 1 = ((p - 1 : Nat) : Rat) := by
    have hnat : (p - 1) + 1 = p := by omega
    have hadd := Rat.natCast_add (p - 1) 1
    rw [hnat] at hadd; grind
  have hpm1_pos : (0 : Rat) < (p : Rat) - 1 := by
    rw [hpm1_eq]; exact rat_nat_pos (by omega)
  have hnum_pos : (0 : Rat) < (Qpk : Rat) + 2 := by
    have h0 := rat_nat_nonneg Qpk; grind
  exact rat_div_pos hnum_pos (Rat.mul_pos hp_pos hpm1_pos)

/-! ## 5. Signature Compression Theorem (Table 3 Exact Bit Widths, `A04-F08`) -/

/-- Minimal unsigned bit width for 0-based values `{0, ..., n - 1}` (`⌈log_2 n⌉`). -/
def bitWidth0 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- Minimal unsigned bit width for 1-based values `{1, ..., n}` (`⌊log_2 n⌋ + 1`). -/
def bitWidth1 (n : Nat) : Nat :=
  if n = 0 then 0 else Nat.log2 n + 1

/-- All 9 `(ℓ, k)` rows of Wei et al. Table 3. -/
def table3Params : List (Nat × Nat) :=
  [(480, 4), (4796, 4), (47928, 4),
   (959, 7), (9590, 7), (95851, 7),
   (1440, 10), (14380, 10), (143780, 10)]

def table3Savings0 : List Nat :=
  table3Params.map (fun p ↦ bitWidth0 p.1 - bitWidth0 p.2)

def table3Savings1 : List Nat :=
  table3Params.map (fun p ↦ bitWidth1 p.1 - bitWidth1 p.2)

def savingsInRange (p : List Nat × (Nat × Nat)) : Bool :=
  p.1.all (fun s ↦ p.2.1 ≤ s && s ≤ p.2.2)

private theorem bitWidth0_spec_aux (n : Nat) (hn : 2 ≤ n) :
    2 ^ (bitWidth0 n - 1) < n ∧ n ≤ 2 ^ (bitWidth0 n) := by
  unfold bitWidth0
  have hnotle : ¬ n ≤ 1 := by omega
  simp only [hnotle, ↓reduceIte, Nat.add_sub_cancel]
  have hne : n - 1 ≠ 0 := by omega
  have hle : 2 ^ Nat.log2 (n - 1) ≤ n - 1 := Nat.log2_self_le hne
  have hlt : n - 1 < 2 ^ (Nat.log2 (n - 1) + 1) := Nat.lt_log2_self
  omega

private theorem bitWidth1_spec_aux (n : Nat) (hn : 1 ≤ n) :
    2 ^ (bitWidth1 n - 1) ≤ n ∧ n < 2 ^ (bitWidth1 n) := by
  unfold bitWidth1
  have hne : n ≠ 0 := by omega
  simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
  exact ⟨Nat.log2_self_le hne, Nat.lt_log2_self⟩

/-! ## 6. Slot-Tag Puncturing Anti-Equivocation vs. Full-Message Counterexample (`A04-F03`) -/

/-- Slot-tag Bloom-filter hash `H_slot(ω, t)` applied to the slot component of a block `(t, body)`. -/
def slotLiftHash {l k : Nat} {Slot Body : Type}
    (Hslot : Fin k × Slot → Fin l) : Fin k × (Slot × Body) → Fin l :=
  fun p ↦ Hslot (p.1, p.2.1)

/-- Concrete full-message hash (`ℓ = 2, k = 1`) over `(slot, body) : Nat × Nat` that hashes
`(0, 0) ↦ 0` and `(0, 1) ↦ 1` (distinct body at the SAME slot `0`). -/
def fullMsgH : Fin 1 × (Nat × Nat) → Fin 2 :=
  fun p ↦ if p.2.2 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩

def fullMsgT_after_b1 : BFTable 2 := bfUpdate (fullMsgH, (bfEmpty 2, (0, 0)))
def omega0_1 : Fin 1 := ⟨0, by decide⟩

/-! ## 7. Natural Lean Theorems and Proofs for Repaired Pixel++ -/

/-! ### 7.1 Odd-Prime Precondition (`p ≥ 3`) -/

Lemma "Sampling Failure at Prime Order p = 2".
  2 is prime and there exists no x : Fin(2) such that x ≠ finZero2 and x ≠ finOne2.  [red_p_eq_2_sampling_empty]

Proof.
  First, 2 is prime by [exact isPrime_two].
  Suppose that there exists x : Fin(2) such that x ≠ finZero2 and x ≠ finOne2.
  Then valOfFin(x) < 2 and valOfFin(x) ≠ 0 and valOfFin(x) ≠ 1 by [exact ⟨x.isLt, fun h ↦ ‹x ≠ finZero2 ∧ x ≠ finOne2›.1 (Fin.ext h), fun h ↦ ‹x ≠ finZero2 ∧ x ≠ finOne2›.2 (Fin.ext h)⟩], which is a contradiction.
  Therefore 2 is prime and there exists no x : Fin(2) such that x ≠ finZero2 and x ≠ finOne2.

Theorem "Odd-Prime Precondition Guarantees Non-Empty RO Sampling Set (p ≥ 3)".
  Let p : ℕ.
  Let bStar : Fin(p).
  Assume that 3 ≤ p.
  Then there exists x : Fin(p) such that valOfFin(x) ≠ 0 and x ≠ bStar.  [red_p_ge_3_sampling_nonempty]

Proof.
  If valOfFin(bStar) = 1 then there exists x : Fin(p) such that valOfFin(x) ≠ 0 and x ≠ bStar by [exact sampling_case_eq1 ‹3 ≤ p› bStar ‹valOfFin bStar = 1›].
  Otherwise valOfFin(bStar) ≠ 1, so there exists x : Fin(p) such that valOfFin(x) ≠ 0 and x ≠ bStar by [exact sampling_case_ne1 ‹3 ≤ p› bStar ‹valOfFin bStar ≠ 1›].
  In either case there exists x : Fin(p) such that valOfFin(x) ≠ 0 and x ≠ bStar.

/-! ### 7.2 Fixed Correctness, Post-Puncture Refusal & Synchronization -/

Lemma "Post-Puncture Signing Refusal in Repaired Pixel++".
  Let l, k : ℕ.
  Let M be a type.
  Let H : Fin(k) × M → Fin(l).
  Let T : BFTable(l).
  Let m : M.
  Then bfCheck(H, (bfUpdate(H, (T, m)), m)) = true and repairedSelectOmega(H, (bfUpdate(H, (T, m)), m)) = none.  [repaired_post_puncture_refusal]

Proof.
  By PixelPP.bf_check_after_update we know that bfCheck(H, (bfUpdate(H, (T, m)), m)) = true.
  Hence repairedSelectOmega(H, (bfUpdate(H, (T, m)), m)) = none by [exact repairedSelectOmega_none_of_check_true H (bfUpdate (H, (T, m))) m ‹bfCheck (H, (bfUpdate (H, (T, m)), m)) = true›].
  Therefore bfCheck(H, (bfUpdate(H, (T, m)), m)) = true and repairedSelectOmega(H, (bfUpdate(H, (T, m)), m)) = none.

Lemma "Surviving Position Selection and History-Order Synchronization".
  Let l, k : ℕ.
  Let M be a type.
  Let H : Fin(k) × M → Fin(l).
  Let T : BFTable(l).
  Let m : M.
  Assume that bfCheck(H, (T, m)) = false.
  Then there exists ω : Fin(k) such that repairedSelectOmega(H, (T, m)) = some(ω) and bitAt(T, H(ω, m)) = false.  [repaired_select_valid_omega]

Proof.
  We deduce that there exists ω : Fin(k) such that repairedSelectOmega(H, (T, m)) = some(ω) and bitAt(T, H(ω, m)) = false by [exact repairedSelectOmega_some_aux H T m ‹bfCheck (H, (T, m)) = false›].

Theorem "Fixed Multi-Signer Correctness of Repaired Pixel++".
  Let K : PairingField.
  Let l, k : ℕ.
  Let M be a type.
  Let rp : RepairedData(K, ((l, k), M)).
  Let ω : Fin(k).
  Let m : M.
  Let signers : Committee(K).
  Assume that ValidCommittee(signers) is true.
  Then FixedCorrectnessHolds(rp, ((ω, m), signers)) is true.  [repaired_multisig_correctness]

Proof.
  First, hardenedKeyAggAccepts(rp, signers) is true by [exact hardened_keyagg_accepts_aux rp ω m signers ‹ValidCommittee signers›].
  Second, repairedAggAndVerifyAccepts(rp, ((ω, m), signers)) is true by [exact repaired_agg_verify_accepts_aux rp ω m signers ‹ValidCommittee signers›].
  Therefore FixedCorrectnessHolds(rp, ((ω, m), signers)) is true by [exact ⟨‹hardenedKeyAggAccepts (rp, signers)›, ‹repairedAggAndVerifyAccepts (rp, ((ω, m), signers))›⟩].

Lemma "Repaired SigAgg Rejects Mismatched Hash Indices".
  Let K : PairingField.
  Let l, k : ℕ.
  Let M be a type.
  Let rp : RepairedData(K, ((l, k), M)).
  Let x1, r1, r1', x2, r2, r2' : Scalar(K).
  Let ω1, ω2 : Fin(k).
  Let m : M.
  Assume that ω1 ≠ ω2.
  Then MismatchSigAggRejected(rp, (((x1, (r1, r1')), (x2, (r2, r2'))), ((ω1, ω2), m))) is true.  [repaired_sigagg_rejects_mismatch]

Proof.
  We deduce that MismatchSigAggRejected(rp, (((x1, (r1, r1')), (x2, (r2, r2'))), ((ω1, ω2), m))) is true by [exact mismatch_sigagg_rejected_aux rp x1 r1 r1' x2 r2 r2' ω1 ω2 m ‹ω1 ≠ ω2›].

/-! ### 7.3 Appendix A Reduction, Duplicate-Key Counterexample & Fixed Extraction -/

Lemma "Synchronized Bloom-Filter Agreement Under Shared Hashes".
  Let l, k : ℕ.
  Let M be a type.
  Let H : Fin(k) × M → Fin(l).
  Let T : BFTable(l).
  Let m1, m2, m : M.
  Let rest : List(M).
  Then bfApplyHistory(H, (T, consList(m1, consList(m2, rest)))) = bfApplyHistory(H, (T, consList(m2, consList(m1, rest)))) and repairedSelectOmega(H, (bfApplyHistory(H, (T, consList(m1, consList(m2, rest)))), m)) = repairedSelectOmega(H, (bfApplyHistory(H, (T, consList(m2, consList(m1, rest)))), m)).  [repaired_sync_agreement]

Proof.
  Observe that bfApplyHistory(H, (T, consList(m1, consList(m2, rest)))) = bfApplyHistory(H, (T, consList(m2, consList(m1, rest)))) by [exact bfUpdateHistory_swap_aux H T m1 m2 rest].
  Hence repairedSelectOmega(H, (bfApplyHistory(H, (T, consList(m1, consList(m2, rest)))), m)) = repairedSelectOmega(H, (bfApplyHistory(H, (T, consList(m2, consList(m1, rest)))), m)) by [rw [‹bfApplyHistory (H, (T, consList (m1, consList (m2, rest)))) = bfApplyHistory (H, (T, consList (m2, consList (m1, rest))))›]].
  Therefore bfApplyHistory(H, (T, consList(m1, consList(m2, rest)))) = bfApplyHistory(H, (T, consList(m2, consList(m1, rest)))) and repairedSelectOmega(H, (bfApplyHistory(H, (T, consList(m1, consList(m2, rest)))), m)) = repairedSelectOmega(H, (bfApplyHistory(H, (T, consList(m2, consList(m1, rest)))), m)).

Lemma "Appendix A Setup Distribution Bijection".
  Let K : PairingField.
  Let α, bStar, cStar, ν, ν0, ν1, ν2 : Scalar(K).
  Then SetupBijectionHolds((α, (bStar, cStar)), (ν, (ν0, (ν1, ν2)))) is true.  [red_setup_bijection]

Proof.
  We deduce that SetupBijectionHolds((α, (bStar, cStar)), (ν, (ν0, (ν1, ν2)))) is true by [exact setup_bijection_aux α bStar cStar ν ν0 ν1 ν2].

Lemma "Appendix A Reduction Key Identities for F and h^x".
  Let K : PairingField.
  Let S : RedSetup(K).
  Let b, c : Scalar(K).
  Then KeyIdentitiesHold(S, (b, c)) is true.  [red_key_identities]

Proof.
  We deduce that KeyIdentitiesHold(S, (b, c)) is true by [exact ⟨S.key_identity_F b c, S.key_identity_F_target, S.key_identity_hx⟩].

Lemma "Proof-of-Possession Extraction of h^{x_i}".
  Let K : PairingField.
  Let S : RedSetup(K).
  Then PoPExtractionHolds(S) is true.  [red_pop_extraction]

Proof.
  We deduce that PoPExtractionHolds(S) is true by [exact fun x_i τ_i pi_i hτ hpop ↦ S.pop_extraction_aux x_i τ_i pi_i hτ hpop].

Lemma "Algebraic Structure of a Forged σ_1 at the Target Position".
  Let K : PairingField.
  Let S : RedSetup(K).
  Then ForgedSigma1StructureHolds(S) is true.  [red_forged_sigma1_structure]

Proof.
  We deduce that ForgedSigma1StructureHolds(S) is true by [exact fun σ1 X R hver ↦ S.forged_sigma1_structure_aux σ1 X R hver].

Theorem "Exact α³ Cancellation in Simulated Key Components".
  Let K : PairingField.
  Let S : RedSetup(K).
  Let a_l, rTilde : Scalar(K).
  Assume that a_l - bStarOf(S) ≠ 0.
  Then SimKeyCorrect(S, (a_l, rTilde)) is true.  [red_sim_key_components_correct]

Proof.
  We deduce that SimKeyCorrect(S, (a_l, rTilde)) is true by [exact S.sim_key_components_aux a_l rTilde ‹a_l - bStarOf S ≠ 0›].

Theorem "Exact α³ Cancellation in Simulated Target Signing".
  Let K : PairingField.
  Let S : RedSetup(K).
  Let c, sTilde : Scalar(K).
  Assume that c - cStarOf(S) ≠ 0.
  Then SimSignCorrect(S, (c, sTilde)) is true.  [red_sim_sign_at_lstar_correct]

Proof.
  We deduce that SimSignCorrect(S, (c, sTilde)) is true by [exact S.sim_sign_at_lstar_aux c sTilde ‹c - cStarOf S ≠ 0›].

Theorem "Counterexample: Duplicate Target Public Key Breaks Unpatched Extraction".
  Let K : PairingField.
  Let S : RedSetup(K).
  Let σ1 : Group1(S).
  Let R : Scalar(K).
  Assume that dupKeyNonZero(S) is true.
  Assume that ForgeryVerifiesWithX(σ1, (αOf(S) + αOf(S), R)) is true.
  Then literalOutEmpty(σ1, R) = gtPow(S, dupKeyBadExp(S)) and literalOutEmpty(σ1, R) ≠ wbdhiTargetOf(S).  [red_duplicate_pkstar_breaks_literal_extraction]

Proof.
  Observe that σ1 = forgedSigma1Form(S, (αOf(S) + αOf(S), R)) by [exact Group1.ext (S.forged_sigma1_structure_aux σ1.val (S.α + S.α) R ‹ForgeryVerifiesWithX (σ1, (αOf S + αOf S, R))›)].
  Hence literalOutEmpty(σ1, R) = gtPow(S, dupKeyBadExp(S)) by [exact (S.duplicate_pkstar_counterexample_aux σ1.val R ‹dupKeyNonZero S› ‹ForgeryVerifiesWithX (σ1, (αOf S + αOf S, R))›).1].
  Also we know that dupKeyBadExp(S) ≠ targetExp(S) by [exact dupKeyBadExp_ne_target_ne S ‹dupKeyNonZero S›].
  Suppose that literalOutEmpty(σ1, R) = wbdhiTargetOf(S).
  Then dupKeyBadExp(S) = targetExp(S) by [exact S.P.gt_faithful _ _ (‹literalOutEmpty (σ1, R) = gtPow (S, dupKeyBadExp S)›.symm.trans ‹literalOutEmpty (σ1, R) = wbdhiTargetOf S›)], which is a contradiction.
  Therefore literalOutEmpty(σ1, R) = gtPow(S, dupKeyBadExp(S)) and literalOutEmpty(σ1, R) ≠ wbdhiTargetOf(S).

Corollary "Concrete Duplicate-Key Extraction Failure Witness in ℤ_5".
  DupKeyConcreteZ5 is true.  [red_duplicate_pkstar_concrete_Z5]

Proof.
  We deduce that DupKeyConcreteZ5 is true by [exact ⟨by decide, by decide⟩].

Lemma "Pairwise-Distinct KeyAgg Enforces Target Key Multiplicity One".
  Let D : EqDomain.
  Let PK : List(ElemOf(D)).
  Let pkStar : ElemOf(D).
  Assume that listNodup(PK) is true.
  Assume that listMem(pkStar, PK) is true.
  Then listCount(PK, pkStar) = 1.  [distinct_keyagg_multiplicity_one]

Proof.
  We deduce that listCount(PK, pkStar) = 1 by [exact count_eq_one_of_nodup_mem ‹listNodup PK› ‹listMem (pkStar, PK)›].

Theorem "Fixed Target Extraction Under Pairwise-Distinct KeyAgg (p ≥ 3)".
  Let K : PairingField.
  Let S : RedSetup(K).
  Let σ1 : Group1(S).
  Let R : Scalar(K).
  Let others : List(OtherParty(S)).
  Assume that AllOtherTausNonZero(others) is true.
  Assume that AllOtherPoPsValid(others) is true.
  Assume that ForgeryVerifiesWithX(σ1, (αOf(S) + otherXSum(others), R)) is true.
  Then literalOut((σ1, R), others) = wbdhiTargetOf(S).  [red_fixed_target_extraction]

Proof.
  Observe that σ1 = forgedSigma1Form(S, (αOf(S) + otherXSum(others), R)) by [exact Group1.ext (S.forged_sigma1_structure_aux σ1.val (S.α + otherXSum others) R ‹ForgeryVerifiesWithX (σ1, (αOf S + otherXSum others, R))›)].
  Also we know that otherFactorOf(others) = gtPow(S, otherFactorExp(others)) by [exact S.other_factor_eval (others.map OtherParty.toTuple) ‹AllOtherTausNonZero others› ‹AllOtherPoPsValid others›].
  Therefore literalOut((σ1, R), others) = wbdhiTargetOf(S) by [exact S.fixed_extraction_aux σ1.val R (others.map OtherParty.toTuple) ‹AllOtherTausNonZero others› ‹AllOtherPoPsValid others› ‹ForgeryVerifiesWithX (σ1, (αOf S + otherXSum others, R))›].

Theorem "Generalized Multiplicity-m Target Extraction Repair".
  Let K : PairingField.
  Let S : RedSetup(K).
  Let m : Scalar(K).
  Let σ1 : Group1(S).
  Let R : Scalar(K).
  Let others : List(OtherParty(S)).
  Assume that m ≠ 0.
  Assume that AllOtherTausNonZero(others) is true.
  Assume that AllOtherPoPsValid(others) is true.
  Assume that ForgeryVerifiesWithX(σ1, (m · αOf(S) + otherXSum(others), R)) is true.
  Then multOut((m, (σ1, R)), others) = wbdhiTargetOf(S).  [red_generalized_multiplicity_extraction]

Proof.
  Observe that σ1 = forgedSigma1Form(S, (m · αOf(S) + otherXSum(others), R)) by [exact Group1.ext (S.forged_sigma1_structure_aux σ1.val (m * S.α + otherXSum others) R ‹ForgeryVerifiesWithX (σ1, (m * αOf S + otherXSum others, R))›)].
  Also we know that otherFactorOf(others) = gtPow(S, otherFactorExp(others)) by [exact S.other_factor_eval (others.map OtherParty.toTuple) ‹AllOtherTausNonZero others› ‹AllOtherPoPsValid others›].
  Therefore multOut((m, (σ1, R)), others) = wbdhiTargetOf(S) by [exact S.mult_extraction_aux m ‹m ≠ 0› σ1.val R (others.map OtherParty.toTuple) ‹AllOtherTausNonZero others› ‹AllOtherPoPsValid others› ‹ForgeryVerifiesWithX (σ1, (m * αOf S + otherXSum others, R))›].

/-! ### 7.4 Fixed Hybrid Game Chain (`Game_0 → Game_1 → Game_{1.5} → Game_2 → B`) -/

Theorem "Total-Variation Conditioning Identity".
  Let n : ℕ.
  Let P : FinDist(n).
  Let E : Fin(n) → Bool.
  Assume that probEvent(P, E) < 1.
  Then tvCondNot(P, E) = probEvent(P, E).  [tv_conditioning_identity]

Proof.
  Observe that 2 · tvCondNot(P, E) = l1OnEvent(P, E) + l1OffEvent(P, E) by [exact tv_cond_split_aux P E].
  Note that l1OnEvent(P, E) = probEvent(P, E) by [exact l1OnEvent_eq_aux P E].
  Also we know that l1OffEvent(P, E) = probEvent(P, E) by [exact l1OffEvent_eq_aux P E ‹probEvent (P, E) < 1›].
  Hence 2 · tvCondNot(P, E) = probEvent(P, E) + probEvent(P, E) by [grind].
  Therefore tvCondNot(P, E) = probEvent(P, E) by [grind].

Theorem "Product-Measure Total-Variation Subadditivity (Block Independence)".
  Let n, m : ℕ.
  Let P1, Q1 : FinDist(n).
  Let P2, Q2 : FinDist(m).
  Then tvProd((P1, P2), (Q1, Q2)) ≤ tvDist(P1, Q1) + tvDist(P2, Q2).  [tv_product_subadditivity]

Proof.
  Observe that l1Prod((P1, P2), (Q1, Q2)) ≤ l1Dist(P1, Q1) + l1Dist(P2, Q2) by [exact l1Prod_le_aux P1 Q1 P2 Q2].
  Also we know that tvProd((P1, P2), (Q1, Q2)) = l1Prod((P1, P2), (Q1, Q2)) / 2 by [exact tvProd_eq_half_l1Prod P1 Q1 P2 Q2].
  Note that tvDist(P1, Q1) = l1Dist(P1, Q1) / 2 and tvDist(P2, Q2) = l1Dist(P2, Q2) / 2 by [exact ⟨tvDist_eq_half_l1Dist P1 Q1, tvDist_eq_half_l1Dist P2 Q2⟩].
  Therefore tvProd((P1, P2), (Q1, Q2)) ≤ tvDist(P1, Q1) + tvDist(P2, Q2) by [grind].

Corollary "Five-Block Independence Decomposition for Appendix A".
  Let n1, n2, n3, n4, n5 : ℕ.
  Let P1, Q1 : FinDist(n1).
  Let P2, Q2 : FinDist(n2).
  Let P3, Q3 : FinDist(n3).
  Let P4, Q4 : FinDist(n4).
  Let P5, Q5 : FinDist(n5).
  Then tvFiveBlocks(((P1, P2), (P3, (P4, P5))), ((Q1, Q2), (Q3, (Q4, Q5)))) ≤ tvDist(P1, Q1) + tvDist(P2, Q2) + tvDist(P3, Q3) + tvDist(P4, Q4) + tvDist(P5, Q5).  [tv_five_block_bound]

Proof.
  We deduce that tvFiveBlocks(((P1, P2), (P3, (P4, P5))), ((Q1, Q2), (Q3, (Q4, Q5)))) ≤ tvDist(P1, Q1) + tvDist(P2, Q2) + tvDist(P3, Q3) + tvDist(P4, Q4) + tvDist(P5, Q5) by [exact tv_five_block_aux P1 Q1 P2 Q2 P3 Q3 P4 Q4 P5 Q5].

Lemma "Conditional Item-4 Bound for H_2 Output Shift".
  Let p, Qpk : ℕ.
  Assume that 2 ≤ p.
  Then item4CondBound(p, Qpk) ≤ item4UpperBound(p, Qpk).  [item4_conditional_tv_bound]

Proof.
  Observe that item4UpperBound(p, Qpk) - item4CondBound(p, Qpk) = ratOfNat(Qpk) / (ratOfNat(p) · ratOfNat(p)) and 0 ≤ ratOfNat(Qpk) / (ratOfNat(p) · ratOfNat(p)) by [exact item4_diff_aux p Qpk ‹2 ≤ p›].
  Therefore item4CondBound(p, Qpk) ≤ item4UpperBound(p, Qpk) by [grind].

Lemma "Non-⊥ Signing Set S Excludes Failed Signing Queries".
  Let M and Sig be types.
  Let S : List(M).
  Let m : M.
  Let σ : Sig.

  a. recordNonBotSig((S, m), noSig(Sig)) = S.  [sign_set_ignores_bot]
  b. recordNonBotSig((S, m), some(σ)) = consList(m, S).  [sign_set_records_some]

Proof.
  a. We deduce that recordNonBotSig((S, m), noSig(Sig)) = S by [rfl].
  b. We deduce that recordNonBotSig((S, m), some(σ)) = consList(m, S) by [rfl].

Lemma "Game_1 to Game_{1.5} Coupling Preserves Winning Probability".
  Let n : ℕ.
  Let P : FinDist(n).
  Let W, Abort : Fin(n) → Bool.
  Assume that W(x) = true implies Abort(x) = false for all x : Fin(n).
  Then probEvent(P, winAndNotAbort(W, Abort)) = probEvent(P, W).  [game1_to_game15_coupling]

Proof.
  We deduce that probEvent(P, winAndNotAbort(W, Abort)) = probEvent(P, W) by [exact game1_to_game15_prob_aux P W Abort ‹∀ x : Fin n, W x = true → Abort x = false›].

Theorem "Strict Appendix A Statistical-Distance Inequality (δ Bound)".
  Let p, l, Qm, Qpk : ℕ.
  Assume that 2 ≤ p.
  Then deltaBound((p, l), (Qm, Qpk)) - deltaLHS((p, l), (Qm, Qpk)) = deltaSlack(p, Qpk) and deltaLHS((p, l), (Qm, Qpk)) < deltaBound((p, l), (Qm, Qpk)).  [appendixA_delta_bound]

Proof.
  Observe that deltaBound((p, l), (Qm, Qpk)) - deltaLHS((p, l), (Qm, Qpk)) = deltaSlack(p, Qpk) by [exact (delta_bound_aux p l Qm Qpk ‹2 ≤ p›).1].
  Also we know that 0 < deltaSlack(p, Qpk) by [exact delta_slack_pos_aux p Qpk ‹2 ≤ p›].
  Hence deltaLHS((p, l), (Qm, Qpk)) < deltaBound((p, l), (Qm, Qpk)) by [grind].
  Therefore deltaBound((p, l), (Qm, Qpk)) - deltaLHS((p, l), (Qm, Qpk)) = deltaSlack(p, Qpk) and deltaLHS((p, l), (Qm, Qpk)) < deltaBound((p, l), (Qm, Qpk)).

Theorem "Fixed Repaired Pixel++ Advantage Bound (Theorem 1)".
  Let p, l, k, Qm, Qpk : ℕ.
  Let εA, εB, p1, p15, p2 : ℚ.
  Assume that 3 ≤ p.
  Assume that p1 = εA / (ratOfNat(k) · ratOfNat(Qm)).
  Assume that p15 = p1.
  Assume that p15 - deltaLHS((p, l), (Qm, Qpk)) ≤ p2.
  Assume that p2 ≤ εB.
  Then εA / (ratOfNat(k) · ratOfNat(Qm)) - deltaBound((p, l), (Qm, Qpk)) ≤ εB.  [thm_pixelpp_repair_advantage]

Proof.
  Since 3 ≤ p, we have 2 ≤ p by [exact Nat.le_of_succ_le ‹3 ≤ p›].
  By appendixA_delta_bound we deduce that deltaLHS((p, l), (Qm, Qpk)) < deltaBound((p, l), (Qm, Qpk)).
  Hence p1 - deltaBound((p, l), (Qm, Qpk)) ≤ p2 by [grind].
  Therefore εA / (ratOfNat(k) · ratOfNat(Qm)) - deltaBound((p, l), (Qm, Qpk)) ≤ εB by [grind].

/-! ### 7.5 Signature Compression Theorem (Table 3) -/

Lemma "Bit-Width Specification for 0-Based and 1-Based Encodings".
  Let n : ℕ.

  a. If 2 ≤ n then 2 ^ (bitWidth0(n) - 1) < n and n ≤ 2 ^ bitWidth0(n).  [bitWidth0_spec]
  b. If 1 ≤ n then 2 ^ (bitWidth1(n) - 1) ≤ n and n < 2 ^ bitWidth1(n).  [bitWidth1_spec]

Proof.
  a. Suppose that 2 ≤ n. We deduce that 2 ^ (bitWidth0(n) - 1) < n and n ≤ 2 ^ bitWidth0(n) by [exact bitWidth0_spec_aux n ‹2 ≤ n›].
  b. Suppose that 1 ≤ n. We deduce that 2 ^ (bitWidth1(n) - 1) ≤ n and n < 2 ^ bitWidth1(n) by [exact bitWidth1_spec_aux n ‹1 ≤ n›].

Theorem "Table 3 Signature Compression Bit-Width Savings".
  savingsInRange(table3Savings0, (7, 14)) = true and savingsInRange(table3Savings1, (6, 14)) = true and bitWidth0(14380) = 14 and bitWidth0(10) = 4 and bitWidth0(4) = 2 and bitWidth1(4) = 3.  [table3_signature_compression_savings]

Proof.
  First, savingsInRange(table3Savings0, (7, 14)) = true by [decide].
  Second, savingsInRange(table3Savings1, (6, 14)) = true by [decide].
  Observe that bitWidth0(14380) = 14 and bitWidth0(10) = 4 by [decide].
  Also bitWidth0(4) = 2 and bitWidth1(4) = 3 by [decide].
  Therefore savingsInRange(table3Savings0, (7, 14)) = true and savingsInRange(table3Savings1, (6, 14)) = true and bitWidth0(14380) = 14 and bitWidth0(10) = 4 and bitWidth0(4) = 2 and bitWidth1(4) = 3.

/-! ### 7.6 Slot-Tag Puncturing Anti-Equivocation Lemma -/

Theorem "Slot-Tag Puncturing Prevents Same-Slot Equivocation".
  Let l, k : ℕ.
  Let S and B be types.
  Let Hslot : Fin(k) × S → Fin(l).
  Let T : BFTable(l).
  Let t : S.
  Let b1, b2 : B.
  Then bfCheck(slotLiftHash(Hslot), (bfUpdate(slotLiftHash(Hslot), (T, (t, b1))), (t, b2))) = true and repairedSelectOmega(slotLiftHash(Hslot), (bfUpdate(slotLiftHash(Hslot), (T, (t, b1))), (t, b2))) = none.  [slot_tag_puncturing_anti_equivocation]

Proof.
  By PixelPP.bf_check_after_update we know that bfCheck(Hslot, (bfUpdate(Hslot, (T, t)), t)) = true.
  Observe that bfUpdate(slotLiftHash(Hslot), (T, (t, b1))) = bfUpdate(Hslot, (T, t)) by [rfl].
  Also bfCheck(slotLiftHash(Hslot), (bfUpdate(slotLiftHash(Hslot), (T, (t, b1))), (t, b2))) = bfCheck(Hslot, (bfUpdate(Hslot, (T, t)), t)) by [rfl].
  Hence bfCheck(slotLiftHash(Hslot), (bfUpdate(slotLiftHash(Hslot), (T, (t, b1))), (t, b2))) = true by [grind].
  Therefore repairedSelectOmega(slotLiftHash(Hslot), (bfUpdate(slotLiftHash(Hslot), (T, (t, b1))), (t, b2))) = none by [exact repairedSelectOmega_none_of_check_true (slotLiftHash Hslot) (bfUpdate (slotLiftHash Hslot, (T, (t, b1)))) (t, b2) ‹bfCheck (slotLiftHash Hslot, (bfUpdate (slotLiftHash Hslot, (T, (t, b1))), (t, b2))) = true›].
  Thus bfCheck(slotLiftHash(Hslot), (bfUpdate(slotLiftHash(Hslot), (T, (t, b1))), (t, b2))) = true and repairedSelectOmega(slotLiftHash(Hslot), (bfUpdate(slotLiftHash(Hslot), (T, (t, b1))), (t, b2))) = none.

Theorem "Counterexample: Full-Message Puncturing Allows Conflicting-Block Equivocation".
  bfCheck(fullMsgH, (fullMsgT_after_b1, (0, 0))) = true and bfCheck(fullMsgH, (fullMsgT_after_b1, (0, 1))) = false and repairedSelectOmega(fullMsgH, (fullMsgT_after_b1, (0, 1))) = some(omega0_1).  [full_message_puncturing_allows_equivocation]

Proof.
  First, bfCheck(fullMsgH, (fullMsgT_after_b1, (0, 0))) = true by [decide].
  Second, bfCheck(fullMsgH, (fullMsgT_after_b1, (0, 1))) = false by [decide].
  Also repairedSelectOmega(fullMsgH, (fullMsgT_after_b1, (0, 1))) = some(omega0_1) by [decide].
  Therefore bfCheck(fullMsgH, (fullMsgT_after_b1, (0, 0))) = true and bfCheck(fullMsgH, (fullMsgT_after_b1, (0, 1))) = false and repairedSelectOmega(fullMsgH, (fullMsgT_after_b1, (0, 1))) = some(omega0_1).

end RepairedPixelPP

/-! ## Axiom Verification -/
#print axioms RepairedPixelPP.primeFinField
#print axioms RepairedPixelPP.red_p_eq_2_sampling_empty
#print axioms RepairedPixelPP.red_p_ge_3_sampling_nonempty
#print axioms RepairedPixelPP.repaired_post_puncture_refusal
#print axioms RepairedPixelPP.repaired_select_valid_omega
#print axioms RepairedPixelPP.repaired_multisig_correctness
#print axioms RepairedPixelPP.repaired_sigagg_rejects_mismatch
#print axioms RepairedPixelPP.repaired_sync_agreement
#print axioms RepairedPixelPP.red_setup_bijection
#print axioms RepairedPixelPP.red_key_identities
#print axioms RepairedPixelPP.red_pop_extraction
#print axioms RepairedPixelPP.red_forged_sigma1_structure
#print axioms RepairedPixelPP.red_sim_key_components_correct
#print axioms RepairedPixelPP.red_sim_sign_at_lstar_correct
#print axioms RepairedPixelPP.red_duplicate_pkstar_breaks_literal_extraction
#print axioms RepairedPixelPP.red_duplicate_pkstar_concrete_Z5
#print axioms RepairedPixelPP.distinct_keyagg_multiplicity_one
#print axioms RepairedPixelPP.red_fixed_target_extraction
#print axioms RepairedPixelPP.red_generalized_multiplicity_extraction
#print axioms RepairedPixelPP.tv_conditioning_identity
#print axioms RepairedPixelPP.tv_product_subadditivity
#print axioms RepairedPixelPP.tv_five_block_bound
#print axioms RepairedPixelPP.item4_conditional_tv_bound
#print axioms RepairedPixelPP.sign_set_ignores_bot
#print axioms RepairedPixelPP.sign_set_records_some
#print axioms RepairedPixelPP.game1_to_game15_coupling
#print axioms RepairedPixelPP.appendixA_delta_bound
#print axioms RepairedPixelPP.thm_pixelpp_repair_advantage
#print axioms RepairedPixelPP.bitWidth0_spec
#print axioms RepairedPixelPP.bitWidth1_spec
#print axioms RepairedPixelPP.table3_signature_compression_savings
#print axioms RepairedPixelPP.slot_tag_puncturing_anti_equivocation
#print axioms RepairedPixelPP.full_message_puncturing_allows_equivocation
