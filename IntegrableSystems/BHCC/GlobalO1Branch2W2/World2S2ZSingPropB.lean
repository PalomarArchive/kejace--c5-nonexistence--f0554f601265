/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSingPolePath
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSingCover

/-!
# World II, Subcase S2, `Sing`: Complement Self-Duality, Propositions B1 & B2, and Theorem Q
(`World2S2ZSingPropB`)

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`)
formalization of the five `opus`-verified core algebraic engines from
`docs/conjectures/o1-s2z-sing-complete-proof.md` (round `20261202-O1-s2z-sing-complete-r2`):

1. **Lemma 1.2 (`singData_complementPoly`, Section 1):**
   Self-duality of `SingData Q` under `complementPoly` whenever `R := complementPoly Q` lies in
   branch 1 of `s2_rev_trichotomy` (`clearedAlpha1 R = clearedA1 R = clearedB1 R = 0`).
2. **Proposition B1 (`eq_neg_C_mul_of_three_slots_wronskian_zero`, Section 2):**
   If `A, B : MvPolynomial (Fin 4) K` have nonzero diagonal `A(t, t, t, t) ≠ 0`, satisfy
   `B(t, t, t, t) + φ * A(t, t, t, t) = 0`, and have `pderiv p A * B = A * pderiv p B` on at
   least `3` slots `p ∈ S`, then `B + C φ * A = 0` (proved both for multiaffine `A, B` over ANY
   `[Field K]` and for arbitrary-degree `A, B` over `[CharZero K]`).
3. **Proposition B2 (`eq_neg_C_mul_of_faceCross_eq_zero` & `eq_neg_C_mul_of_irred_dvd_faceCross`, Section 3):**
   For multiaffine `A, B : MvPolynomial (Fin 4) K` with `A(t, t, t, t) ≠ 0` and
   `B(t, t, t, t) + φ * A(t, t, t, t) = 0`, if all 5D face cross-polynomials
   `rename m.succAbove A * rename n.succAbove B - rename n.succAbove A * rename m.succAbove B`
   either vanish identically (`dim = 5`) or are divisible by a single irreducible polynomial
   `H : MvPolynomial (Fin 5) K` dividing no `rename m.succAbove A` (`dim = 4`), then
   `B + C φ * A = 0` unconditionally (zero `hvanQ`/`hvanR`, pure UFD divisibility in `MvPolynomial`).
4. **Multiaffine 3-Face Vanishing Lemma (`eq_zero_of_three_slots_sub_C_dvd_of_diag_zero`, Section 4):**
   Any multiaffine `P : MvPolynomial (Fin 4) K` with `P(t, t, t, t) = 0` divisible by `X p - C τ`
   for `≥ 3` slots vanishes identically.
5. **Theorem Q (`degreeOf_homogPartBT_disc_le_one_of_C10` & `..._of_C01`, Section 4):**
   Universal multiaffine discriminant theorem: if `C11, C10, C01, C00` are multiaffine in `v` with
   `eval 0 C11 ≠ 0`, `D = C11 * C00 - C10 * C01 = O(r)`, and `C10 - C11 * H = O(r)` (or
   `C01 - C11 * H = O(r)`) for some `v`-free `H`, then `(homogPartBT r D).degreeOf v ≤ 1`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### Section 1: Lemma 1.2 (`singData_complementPoly`) -/

private theorem weight_bot4V_pb : Cube.weight (bot4V : Vertex 4) = 0 := by decide

private theorem eq_bot4V_of_weight_zero_pb (v : Vertex 4) (h : Cube.weight v = 0) : v = bot4V := by
  revert v h; decide

private theorem eq_top4V_of_weight_four_pb (v : Vertex 4) (h : Cube.weight v = 4) : v = top4V := by
  revert v h; decide

private theorem wt5_eq_pb (v : Vertex 4) : (weightFin5 v : ℕ) = Cube.weight v := by
  revert v; decide

private theorem degreeOf_eq_zero_iff_pb {σ : Type*} [DecidableEq σ]
    {f : MvPolynomial σ K} {p : σ} :
    f.degreeOf p = 0 ↔ ∀ m ∈ f.support, m p = 0 := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup]
  constructor
  · intro h m hm
    have hle := Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s p) hm
    omega
  · intro h
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ le_of_eq (h m hm))

private theorem pderiv_eq_zero_of_degreeOf_zero_pb {σ : Type*} [DecidableEq σ]
    {f : MvPolynomial σ K} {p : σ} (hf : f.degreeOf p = 0) :
    pderiv p f = 0 := by
  ext m
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
  have h0 : f.coeff (m + Finsupp.single p 1) = 0 := by
    by_contra hnz
    have hle : ((m + Finsupp.single p 1 : σ →₀ ℕ) p) ≤ f.degreeOf p := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s p) (MvPolynomial.mem_support_iff.mpr hnz)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
    omega
  rw [h0, zero_mul, Finsupp.zero_apply]

private theorem coeff_zero_eq_eval_zero_pb {σ : Type*} [DecidableEq σ]
    (U : MvPolynomial σ K) : U.coeff 0 = MvPolynomial.eval 0 U := by
  induction U using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.coeff_C]
  | add p q hp hq => rw [MvPolynomial.coeff_add, map_add, hp, hq]
  | mul_X p j _ =>
    rw [map_mul, eval_X, Pi.zero_apply, mul_zero, MvPolynomial.coeff_mul_X']
    simp

private theorem degreeOf_X_sub_C_pb {σ : Type*} [DecidableEq σ] (p : σ) (c : K) :
    (X p - C c : MvPolynomial σ K).degreeOf p = 1 := by
  have h1 := degreeOf_sub_le p (X p : MvPolynomial σ K) (C c)
  simp only [MvPolynomial.degreeOf_X, ↓reduceIte, MvPolynomial.degreeOf_C] at h1
  have hge : 1 ≤ (X p - C c : MvPolynomial σ K).degreeOf p := by
    rw [MvPolynomial.degreeOf_eq_sup]
    have hmem : Finsupp.single p 1 ∈ (X p - C c : MvPolynomial σ K).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, coeff_X', coeff_C]
      have hne0 : (0 : σ →₀ ℕ) ≠ Finsupp.single p 1 := fun h ↦ by
        have := congrArg (fun f : σ →₀ ℕ ↦ f p) h; simp at this
      simp [hne0]
    exact le_trans (by simp) (Finset.le_sup (f := fun m : σ →₀ ℕ ↦ m p) hmem)
  omega

private theorem degreeOf_rename_succAbove_self_pb (k : Fin 5) (f : MvPolynomial (Fin 4) K) :
    (rename k.succAbove f).degreeOf k = 0 := by
  by_contra hne
  have hmem := MvPolynomial.vars_rename k.succAbove f
    (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne)
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  exact Fin.succAbove_ne k i hi

private theorem fin4_castSucc_ne_succ_pb (p : Fin 4) : p.castSucc ≠ p.succ := by
  fin_cases p <;> decide

private theorem fin4_castSucc_succAbove_self_pb (p : Fin 4) :
    p.castSucc.succAbove p = p.succ := by
  fin_cases p <;> decide

private theorem fin4_succ_succAbove_self_pb (p : Fin 4) :
    p.succ.succAbove p = p.castSucc := by
  fin_cases p <;> decide

private theorem fin4_succ_succAbove_eq_castSucc_pb (p q : Fin 4) (hqp : q ≠ p) :
    p.succ.succAbove q = p.castSucc.succAbove q := by
  fin_cases p <;> fin_cases q <;> first | decide | exact absurd rfl hqp

private theorem topProfile_update_bot4V_pb (x₀ x₀' x₁ x₂ : K) (y : Fin 4 → K) (z : K) :
    update (topProfile x₀ x₁ x₂ y z) bot4V x₀' = topProfile x₀' x₁ x₂ y z := by
  funext v
  by_cases hv : v = bot4V
  · subst hv; simp [topProfile, weight_bot4V_pb]
  · rw [update_of_ne hv]
    have hne0 : Cube.weight v ≠ 0 := fun h0 ↦ hv (eq_bot4V_of_weight_zero_pb v h0)
    simp [topProfile, hne0]

private theorem layeredGradA_bot4V_eq_pb {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (y₀ y₁ y₂ t : K) :
    layeredGradA P y₀ y₁ y₂ t bot4V = MvPolynomial.eval ![y₁, y₂, t] (allDegAlpha P) := by
  unfold layeredGradA
  have hdeg : (pderiv top4V P).degreeOf bot4V ≤ 1 :=
    (pderiv_degreeOf_le_bt top4V bot4V P).trans (hMA bot4V)
  have h1 := eval_update_of_degreeOf_le_one hdeg (topProfile 0 y₁ y₂ (fun _ ↦ t) 0) 1
  have h0 := eval_update_of_degreeOf_le_one hdeg (topProfile 0 y₁ y₂ (fun _ ↦ t) 0) 0
  simp only [topProfile_update_bot4V_pb] at h1 h0
  have hbot : MvPolynomial.eval (topProfile y₀ y₁ y₂ (fun _ ↦ t) 0) (pderiv bot4V (pderiv top4V P)) =
      MvPolynomial.eval (topProfile 0 y₁ y₂ (fun _ ↦ t) 0) (pderiv bot4V (pderiv top4V P)) := by
    have hdeg0 : (pderiv bot4V (pderiv top4V P)).degreeOf bot4V = 0 :=
      degreeOf_pderiv_self_eq_zero_bt hdeg
    exact eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg0 fun w hw ↦ by
      rw [← topProfile_update_bot4V_pb y₀ 0 y₁ y₂ (fun _ ↦ t) 0, update_of_ne hw]
  rw [hbot]
  have hsub : MvPolynomial.eval (topProfile 0 y₁ y₂ (fun _ ↦ t) 0) (pderiv bot4V (pderiv top4V P)) =
      MvPolynomial.eval (topProfile 1 y₁ y₂ (fun _ ↦ t) 0) (pderiv top4V P) -
        MvPolynomial.eval (topProfile 0 y₁ y₂ (fun _ ↦ t) 0) (pderiv top4V P) := by
    linear_combination -h1
  rw [hsub, ← eval_topA, ← eval_topA,
    (eval_diag_topA_topB_eq_allDeg hMA 1 y₁ y₂ t).1,
    (eval_diag_topA_topB_eq_allDeg hMA 0 y₁ y₂ t).1]
  unfold allDegA
  have hcomp (c : K) : (![c, y₁, y₂, t] : Fin 4 → K) ∘ (Fin.succ : Fin 3 → Fin 4) = ![y₁, y₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [map_add, map_mul, eval_rename, eval_X, hcomp, Matrix.cons_val_zero]
  ring

private theorem layeredGradB_bot4V_eq_pb {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (y₀ y₁ y₂ t : K) :
    layeredGradB P y₀ y₁ y₂ t bot4V = MvPolynomial.eval ![y₁, y₂, t] (allDegBeta P) := by
  unfold layeredGradB
  have hdeg : P.degreeOf bot4V ≤ 1 := hMA bot4V
  have h1 := eval_update_of_degreeOf_le_one hdeg (topProfile 0 y₁ y₂ (fun _ ↦ t) 0) 1
  have h0 := eval_update_of_degreeOf_le_one hdeg (topProfile 0 y₁ y₂ (fun _ ↦ t) 0) 0
  simp only [topProfile_update_bot4V_pb] at h1 h0
  have hbot : MvPolynomial.eval (topProfile y₀ y₁ y₂ (fun _ ↦ t) 0) (pderiv bot4V P) =
      MvPolynomial.eval (topProfile 0 y₁ y₂ (fun _ ↦ t) 0) (pderiv bot4V P) := by
    have hdeg0 : (pderiv bot4V P).degreeOf bot4V = 0 := degreeOf_pderiv_self_eq_zero_bt hdeg
    exact eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg0 fun w hw ↦ by
      rw [← topProfile_update_bot4V_pb y₀ 0 y₁ y₂ (fun _ ↦ t) 0, update_of_ne hw]
  rw [hbot]
  have hsub : MvPolynomial.eval (topProfile 0 y₁ y₂ (fun _ ↦ t) 0) (pderiv bot4V P) =
      MvPolynomial.eval (topProfile 1 y₁ y₂ (fun _ ↦ t) 0) P -
        MvPolynomial.eval (topProfile 0 y₁ y₂ (fun _ ↦ t) 0) P := by
    linear_combination -h1
  rw [hsub, ← eval_topB, ← eval_topB,
    (eval_diag_topA_topB_eq_allDeg hMA 1 y₁ y₂ t).2,
    (eval_diag_topA_topB_eq_allDeg hMA 0 y₁ y₂ t).2]
  unfold allDegB
  have hcomp (c : K) : (![c, y₁, y₂, t] : Fin 4 → K) ∘ (Fin.succ : Fin 3 → Fin 4) = ![y₁, y₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [map_add, map_mul, eval_rename, eval_X, hcomp, Matrix.cons_val_zero]
  ring

private theorem poleW0_eq_update_topProfile_pb (P : MvPolynomial (Vertex 4) K)
    {y₀ y₁ y₂ t : K}
    (hy0 : y₀ = -MvPolynomial.eval ![y₁, y₂, t] (allDegGamma P) /
      MvPolynomial.eval ![y₁, y₂, t] (allDegAlpha P)) :
    poleW0 P ![y₀, y₁, y₂, t] =
      update (topProfile y₀ y₁ y₂ (fun _ ↦ t) 0) top4V (x4Val P ![y₀, y₁, y₂, t]) := by
  funext v
  have hmid : midTriple (![y₀, y₁, y₂, t] : Fin 4 → K) = ![y₁, y₂, t] := by
    funext i; fin_cases i <;> rfl
  rw [poleW0, splitProfX_eq_weightFin5]
  by_cases hv : v = top4V
  · subst hv
    have hw : weightFin5 top4V = 4 := by decide
    simp [hw, update_self, x4Val, midTriple_xShift0]
  · rw [update_of_ne hv]
    have hle := Cube.CountingCompletion.weight_le v
    have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_weight_four_pb v h4)
    have h5 := wt5_eq_pb v
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 by omega) with h | h | h | h
    · have hf : weightFin5 v = 0 := Fin.ext (by omega)
      dsimp only
      rw [hf, topProfile, if_pos h, Matrix.cons_val_zero, xShift0, update_self, hmid, zero_sub,
        ← neg_div, hy0]
    · have hf : weightFin5 v = 1 := Fin.ext (by omega)
      simp [hf, h, topProfile, xShift0]
    · have hf : weightFin5 v = 2 := Fin.ext (by omega)
      simp [hf, h, topProfile, xShift0]
    · have hf : weightFin5 v = 3 := Fin.ext (by omega)
      simp [hf, h, topProfile, xShift0]

/-- **Lemma 1.2 (Self-Duality of `SingData` under `complementPoly`):**
If `Q` satisfies `SingData Q` and `R := complementPoly Q` lies in branch 1 of
`s2_rev_trichotomy` (`clearedAlpha1 R = clearedA1 R = clearedB1 R = 0`), then **`SingData R`**
holds unconditionally (with zero `hvanQ`/`hvanR`). -/
theorem singData_complementPoly [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hα1R : clearedAlpha1 (complementPoly Q) = 0)
    (hA1R : clearedA1 (complementPoly Q) = 0)
    (hB1R : clearedB1 (complementPoly Q) = 0) :
    SingData (complementPoly Q) := by
  set R := complementPoly Q
  have hR : IsBHCCPoly R := isBHCCPoly_complementPoly_iff.mpr h.hQ
  have hCR : AllDegCandidate R := (allDegCandidate_of_isBHCCPoly hR).1
  have hMAR : IsMultiAffine R := hCR.multiAffine
  have hαR : allDegAlpha R ≠ 0 := by
    intro h0; apply h.hα
    rw [allDegAlpha_complementPoly] at h0
    exact MvPolynomial.rename_injective Fin.rev Fin.rev_involutive.injective
      (h0.trans (map_zero _).symm)
  have hΔR : allDegDisc R = 0 := by
    unfold allDegDisc
    rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
      allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
    have hd : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
      have := h.hΔ; unfold allDegDisc at this; linear_combination this
    rw [hd, map_zero]
  have hW0RR : wronskian0 (complementPoly R) = 0 := by
    show wronskian0 (complementPoly (complementPoly Q)) = 0
    rw [complementPoly_involutive]; exact h.hW0
  refine {
    hQ := hR
    hα := hαR
    hΔ := hΔR
    hW0 := h.hW0R
    hW0R := hW0RR
    hα1 := hα1R
    hA1 := hA1R
    hB1 := hB1R
    hSing := fun y₀ y₁ y₂ y₃ hgen v₂ _ ↦ ?_
    hS2Z := s2ZClosureBlockedPerturbed_of_S2 hCR hΔR hA1R hB1R
  }
  let qPoly : Polynomial K := aeval ![Polynomial.C y₁, Polynomial.C y₂, Polynomial.X] (allDegAlpha R)
  let pPoly : Polynomial K := aeval ![Polynomial.C y₀, Polynomial.C y₁, Polynomial.C y₂, Polynomial.X]
    (layeredGradAPoly R bot4V * layeredGradBPoly R v₂ -
      layeredGradBPoly R bot4V * layeredGradAPoly R v₂)
  have hq_eval (t : K) : Polynomial.eval t qPoly = MvPolynomial.eval ![y₁, y₂, t] (allDegAlpha R) := by
    dsimp only [qPoly]
    change ((Polynomial.aeval t).comp (aeval ![Polynomial.C y₁, Polynomial.C y₂, Polynomial.X])) (allDegAlpha R) = _
    rw [MvPolynomial.comp_aeval]
    have hcomp : (fun i : Fin 3 ↦ Polynomial.aeval t (![Polynomial.C y₁, Polynomial.C y₂, Polynomial.X] i)) =
        ![y₁, y₂, t] := by funext i; fin_cases i <;> simp
    change MvPolynomial.eval (fun i : Fin 3 ↦ Polynomial.aeval t (![Polynomial.C y₁, Polynomial.C y₂, Polynomial.X] i)) (allDegAlpha R) = _
    rw [hcomp]
  have hp_eval (t : K) : Polynomial.eval t pPoly =
      layeredGradA R y₀ y₁ y₂ t bot4V * layeredGradB R y₀ y₁ y₂ t v₂ -
        layeredGradB R y₀ y₁ y₂ t bot4V * layeredGradA R y₀ y₁ y₂ t v₂ := by
    dsimp only [pPoly]
    change ((Polynomial.aeval t).comp (aeval ![Polynomial.C y₀, Polynomial.C y₁, Polynomial.C y₂, Polynomial.X])) _ = _
    rw [MvPolynomial.comp_aeval]
    have hcomp : (fun i : Fin 4 ↦ Polynomial.aeval t
        (![Polynomial.C y₀, Polynomial.C y₁, Polynomial.C y₂, Polynomial.X] i)) =
        ![y₀, y₁, y₂, t] := by funext i; fin_cases i <;> simp
    change MvPolynomial.eval (fun i : Fin 4 ↦ Polynomial.aeval t (![Polynomial.C y₀, Polynomial.C y₁, Polynomial.C y₂, Polynomial.X] i)) _ = _
    rw [hcomp]
    simp only [map_sub, map_mul, eval_layeredGradAPoly, eval_layeredGradBPoly]
  have hq_ne : qPoly ≠ 0 := by
    obtain ⟨t₀, ht₀, _⟩ := hgen
    intro h0; apply ht₀; rw [← hq_eval t₀, h0, Polynomial.eval_zero]
  have hqp_zero : qPoly * pPoly = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_univ.mono fun t _ ↦ ?_)
    show Polynomial.eval t (qPoly * pPoly) = 0
    rw [Polynomial.eval_mul, hq_eval t, hp_eval t]
    by_cases hαt : MvPolynomial.eval ![y₁, y₂, t] (allDegAlpha R) = 0
    · rw [hαt, zero_mul]
    · suffices hp0 : layeredGradA R y₀ y₁ y₂ t bot4V * layeredGradB R y₀ y₁ y₂ t v₂ -
          layeredGradB R y₀ y₁ y₂ t bot4V * layeredGradA R y₀ y₁ y₂ t v₂ = 0 by
        rw [hp0, mul_zero]
      set y : Fin 4 → K := ![y₀, y₁, y₂, t]
      have hmid_y : midTriple y = ![y₁, y₂, t] := by funext i; fin_cases i <;> rfl
      have hA_zero := (allDegA_allDegB_eq_zero_of_genericPoleTriple hΔR hW0RR hgen t).1
      have hcomp_y : (![y₀, y₁, y₂, t] : Fin 4 → K) ∘ (Fin.succ : Fin 3 → Fin 4) = ![y₁, y₂, t] := by
        funext i; fin_cases i <;> rfl
      have hy0_lin : y₀ * MvPolynomial.eval ![y₁, y₂, t] (allDegAlpha R) +
          MvPolynomial.eval ![y₁, y₂, t] (allDegGamma R) = 0 := by
        unfold allDegA at hA_zero
        simp only [map_add, map_mul, eval_rename, eval_X, hcomp_y, Matrix.cons_val_zero] at hA_zero
        linear_combination hA_zero
      have hy0 : y₀ = -MvPolynomial.eval ![y₁, y₂, t] (allDegGamma R) /
          MvPolynomial.eval ![y₁, y₂, t] (allDegAlpha R) := by
        rw [eq_div_iff hαt]; linear_combination hy0_lin
      have hW0_zero : MvPolynomial.eval (poleW0 R y) (pderiv v₂ R) = 0 := by
        set x : Fin 4 → K := ![0, t, y₂, y₁]
        have hmid_rev : midTriple y ∘ Fin.rev = midTriple x := by funext i; fin_cases i <;> rfl
        have hαx : MvPolynomial.eval (midTriple x) (allDegAlpha Q) ≠ 0 := by
          intro h0; apply hαt
          rw [← hmid_y, allDegAlpha_complementPoly, eval_rename, hmid_rev]; exact h0
        have hy_eq : (![y₀, x 3, x 2, x 1] : Fin 4 → K) = y := by funext i; fin_cases i <;> rfl
        have hdual := poleW0_comp_vertexComplement Q x y₀
        rw [hy_eq] at hdual
        rw [show R = complementPoly Q from rfl, pderiv_complementPoly, eval_complementPoly, ← hdual]
        simp only [vertexComplement_involutive]
        exact eval_poleW0_pderiv_eq_zero_of_sing h.hQ h.hΔ h.hW0 h.hW0R h.hSing hαx
          (vertexComplement v₂)
      have hupd := eval_update_of_degreeOf_le_one
        ((pderiv_degreeOf_le_bt v₂ top4V R).trans (hMAR top4V))
        (topProfile y₀ y₁ y₂ (fun _ ↦ t) 0) (x4Val R y)
      rw [← poleW0_eq_update_topProfile_pb R hy0, hW0_zero] at hupd
      have hupd0 : update (topProfile y₀ y₁ y₂ (fun _ ↦ t) 0) top4V 0 =
          topProfile y₀ y₁ y₂ (fun _ ↦ t) 0 := topProfile_update_top4V y₀ y₁ y₂ (fun _ ↦ t) 0 0
      rw [hupd0, pderiv_comm_bt] at hupd
      have hGA := layeredGradA_bot4V_eq_pb hMAR y₀ y₁ y₂ t
      have hGB := layeredGradB_bot4V_eq_pb hMAR y₀ y₁ y₂ t
      have hx4 : x4Val R y * MvPolynomial.eval ![y₁, y₂, t] (allDegAlpha R) =
          -MvPolynomial.eval ![y₁, y₂, t] (allDegBeta R) := by
        unfold x4Val; rw [hmid_y]; field_simp [hαt]
      rw [hGA, hGB]
      unfold layeredGradA layeredGradB at *
      linear_combination -MvPolynomial.eval ![y₁, y₂, t] (allDegAlpha R) * hupd -
        MvPolynomial.eval (topProfile y₀ y₁ y₂ (fun _ ↦ t) 0) (pderiv v₂ (pderiv top4V R)) * hx4
  have hp0 : pPoly = 0 := (mul_eq_zero.mp hqp_zero).resolve_left hq_ne
  rw [← hp_eval y₃, hp0, Polynomial.eval_zero]

/-! ### Section 2: Proposition B1 (3-Slot Wronskian Collapse → `B + C φ * A = 0`) -/

/-- Diagonal restriction `P(t, t, t, t) ∈ Polynomial K` of `P : MvPolynomial (Fin 4) K`. -/
def diagPoly4 (P : MvPolynomial (Fin 4) K) : Polynomial K :=
  aeval (fun _ : Fin 4 ↦ Polynomial.X) P

theorem eval_diagPoly4 (P : MvPolynomial (Fin 4) K) (t : K) :
    Polynomial.eval t (diagPoly4 P) = MvPolynomial.eval (fun _ ↦ t) P := by
  unfold diagPoly4
  change ((Polynomial.aeval t).comp (aeval fun _ : Fin 4 ↦ (Polynomial.X : Polynomial K))) P = _
  rw [MvPolynomial.comp_aeval]
  have hcomp : (fun _ : Fin 4 ↦ Polynomial.aeval t (Polynomial.X : Polynomial K)) = fun _ ↦ t := by
    funext _; simp
  change MvPolynomial.eval (fun _ : Fin 4 ↦ Polynomial.aeval t (Polynomial.X : Polynomial K)) P = _
  rw [hcomp]

private theorem degreeOf_dvd_le_pb {σ : Type*} [DecidableEq σ] (i : σ)
    {p q : MvPolynomial σ K} (hq : q ≠ 0) (hdvd : p ∣ q) :
    p.degreeOf i ≤ q.degreeOf i := by
  obtain ⟨r, rfl⟩ := hdvd
  rw [MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)]
  omega

private theorem exists_relPrime_factor_pb {σ : Type*} [Finite σ] [DecidableEq σ]
    {A : MvPolynomial σ K} (B : MvPolynomial σ K) (hA : A ≠ 0) :
    ∃ g A' B' : MvPolynomial σ K,
      A = g * A' ∧ B = g * B' ∧ g ≠ 0 ∧ A' ≠ 0 ∧ IsRelPrime A' B' := by
  classical
  let _ : GCDMonoid (MvPolynomial σ K) :=
    UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial σ K)
  set g := gcd A B
  obtain ⟨A', hA'⟩ := gcd_dvd_left A B
  obtain ⟨B', hB'⟩ := gcd_dvd_right A B
  have hg_ne : g ≠ 0 := fun hg0 ↦ hA (by rw [hA']; change g * A' = 0; rw [hg0, zero_mul])
  have hA'_ne : A' ≠ 0 := fun h0 ↦ hA (by rw [hA']; change g * A' = 0; rw [h0, mul_zero])
  have hcop : IsRelPrime A' B' := by
    intro r hrA hrB
    have hrg : g * r ∣ gcd A B :=
      dvd_gcd (hA' ▸ mul_dvd_mul_left g hrA) (hB' ▸ mul_dvd_mul_left g hrB)
    obtain ⟨s, hs⟩ := hrg
    have h1 : g * (r * s) = g * 1 := by rw [← mul_assoc, ← hs, mul_one]
    exact isUnit_iff_exists_inv.mpr ⟨s, mul_left_cancel₀ hg_ne h1⟩
  exact ⟨g, A', B', hA', hB', hg_ne, hA'_ne, hcop⟩

private theorem degreeOf_eq_zero_of_relPrime_wronskian_multiaffine_pb {σ : Type*} [DecidableEq σ]
    {A B : MvPolynomial σ K} (hA : A ≠ 0) (hcop : IsRelPrime A B) {p : σ}
    (hAp : A.degreeOf p ≤ 1) (hBp : B.degreeOf p ≤ 1)
    (hW : pderiv p A * B = A * pderiv p B) :
    A.degreeOf p = 0 ∧ B.degreeOf p = 0 := by
  have hA_dvd_pA : A ∣ pderiv p A :=
    hcop.dvd_of_dvd_mul_right ⟨pderiv p B, hW⟩
  have hpA0 : pderiv p A = 0 := by
    by_contra hpA_ne
    have hle := degreeOf_dvd_le_pb p hpA_ne hA_dvd_pA
    have h0 : (pderiv p A).degreeOf p = 0 := degreeOf_pderiv_self_eq_zero_bt hAp
    have hA0 : A.degreeOf p = 0 := by omega
    exact hpA_ne (pderiv_eq_zero_of_degreeOf_zero_pb hA0)
  have hA0 : A.degreeOf p = 0 := by
    have hdec := eq_killVarBT_add_X_mul_pderiv hAp
    rw [hpA0, mul_zero, add_zero] at hdec
    rw [hdec]; exact degreeOf_killVarBT_self p A
  have hpB0 : pderiv p B = 0 := by
    rw [hpA0, zero_mul] at hW
    exact (mul_eq_zero.mp hW.symm).resolve_left hA
  have hB0 : B.degreeOf p = 0 := by
    have hdec := eq_killVarBT_add_X_mul_pderiv hBp
    rw [hpB0, mul_zero, add_zero] at hdec
    rw [hdec]; exact degreeOf_killVarBT_self p B
  exact ⟨hA0, hB0⟩

private theorem degreeOf_eq_zero_of_pderiv_eq_zero_charZero_pb [CharZero K]
    {σ : Type*} [DecidableEq σ] {f : MvPolynomial σ K} {p : σ} (hf : pderiv p f = 0) :
    f.degreeOf p = 0 := by
  refine degreeOf_eq_zero_iff_pb.mpr fun m hm ↦ ?_
  by_contra hmp
  have hcoeff := congrArg (fun g : MvPolynomial σ K ↦ g.coeff (m - Finsupp.single p 1)) hf
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero, Finsupp.zero_apply] at hcoeff
  have hadd : m - Finsupp.single p 1 + Finsupp.single p 1 = m := by
    ext q
    by_cases hqp : q = p
    · subst hqp; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hqp,
        Nat.sub_zero, add_zero]
  have hval : ((m - Finsupp.single p 1 : σ →₀ ℕ) p) + 1 = m p := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
  have hcast : ((m - Finsupp.single p 1 : σ →₀ ℕ) p : K) + 1 = ((m p : ℕ) : K) := by
    exact_mod_cast hval
  rw [hadd, hcast] at hcoeff
  have hne_nat : ((m p : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hmp
  exact (MvPolynomial.mem_support_iff.mp hm) ((mul_eq_zero.mp hcoeff).resolve_right hne_nat)

private theorem degreeOf_pderiv_lt_of_pos_pb {σ : Type*} [DecidableEq σ]
    {f : MvPolynomial σ K} {p : σ} (hf : 0 < f.degreeOf p) :
    (pderiv p f).degreeOf p < f.degreeOf p := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup]
  refine (Finset.sup_lt_iff hf).mpr fun m hm ↦ ?_
  have hnz : (pderiv p f).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hnz
  have hmf : f.coeff (m + Finsupp.single p 1) ≠ 0 := left_ne_zero_of_mul hnz
  have hle : ((m + Finsupp.single p 1 : σ →₀ ℕ) p) ≤ f.degreeOf p := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s p) (MvPolynomial.mem_support_iff.mpr hmf)
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
  change m p < f.degreeOf p
  omega

private theorem degreeOf_eq_zero_of_relPrime_wronskian_charZero_pb [CharZero K]
    {σ : Type*} [DecidableEq σ] {A B : MvPolynomial σ K} (hA : A ≠ 0) (hcop : IsRelPrime A B)
    {p : σ} (hW : pderiv p A * B = A * pderiv p B) :
    A.degreeOf p = 0 ∧ B.degreeOf p = 0 := by
  have hA_dvd_pA : A ∣ pderiv p A :=
    hcop.dvd_of_dvd_mul_right ⟨pderiv p B, hW⟩
  have hpA0 : pderiv p A = 0 := by
    by_contra hpA_ne
    have hle := degreeOf_dvd_le_pb p hpA_ne hA_dvd_pA
    have hpos : 0 < A.degreeOf p := by
      by_contra h0; push Not at h0
      exact hpA_ne (pderiv_eq_zero_of_degreeOf_zero_pb (Nat.eq_zero_of_le_zero h0))
    have hlt := degreeOf_pderiv_lt_of_pos_pb hpos
    omega
  have hA0 : A.degreeOf p = 0 := degreeOf_eq_zero_of_pderiv_eq_zero_charZero_pb hpA0
  have hpB0 : pderiv p B = 0 := by
    rw [hpA0, zero_mul] at hW
    exact (mul_eq_zero.mp hW.symm).resolve_left hA
  have hB0 : B.degreeOf p = 0 := degreeOf_eq_zero_of_pderiv_eq_zero_charZero_pb hpB0
  exact ⟨hA0, hB0⟩

private theorem eq_zero_of_diagPoly4_eq_zero_of_one_var_pb {P : MvPolynomial (Fin 4) K}
    {q₀ : Fin 4} (hdeg : ∀ p : Fin 4, p ≠ q₀ → P.degreeOf p = 0)
    (hdiag : diagPoly4 P = 0) : P = 0 := by
  have hP : P = Polynomial.aeval (X q₀ : MvPolynomial (Fin 4) K) (diagPoly4 P) := by
    rw [P.as_sum, diagPoly4, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod,
      map_mul, AlgHom.commutes, MvPolynomial.algebraMap_eq, map_prod]
    congr 1
    have hprod_eq (f : Fin 4 → Polynomial K) :
        ∏ p ∈ s.support, (f p) ^ s p = (f q₀) ^ s q₀ := by
      by_cases hq : q₀ ∈ s.support
      · rw [Finset.prod_eq_single q₀]
        · intro p hp hne
          have hle : s p ≤ P.degreeOf p := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun m : Fin 4 →₀ ℕ ↦ m p) hs
          rw [hdeg p hne] at hle
          exact absurd (Nat.eq_zero_of_le_zero hle) (Finsupp.mem_support_iff.mp hp)
        · intro h; exact absurd hq h
      · have hsq : s q₀ = 0 := Finsupp.notMem_support_iff.mp hq
        rw [hsq, pow_zero]
        refine Finset.prod_eq_one fun p hp ↦ ?_
        have hne : p ≠ q₀ := fun h ↦ hq (h ▸ hp)
        have hle : s p ≤ P.degreeOf p := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Finset.le_sup (f := fun m : Fin 4 →₀ ℕ ↦ m p) hs
        rw [hdeg p hne] at hle
        exact absurd (Nat.eq_zero_of_le_zero hle) (Finsupp.mem_support_iff.mp hp)
    have hprod_mv : ∏ p ∈ s.support, (X p : MvPolynomial (Fin 4) K) ^ s p = (X q₀) ^ s q₀ := by
      by_cases hq : q₀ ∈ s.support
      · rw [Finset.prod_eq_single q₀]
        · intro p hp hne
          have hle : s p ≤ P.degreeOf p := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun m : Fin 4 →₀ ℕ ↦ m p) hs
          rw [hdeg p hne] at hle
          exact absurd (Nat.eq_zero_of_le_zero hle) (Finsupp.mem_support_iff.mp hp)
        · intro h; exact absurd hq h
      · have hsq : s q₀ = 0 := Finsupp.notMem_support_iff.mp hq
        rw [hsq, pow_zero]
        refine Finset.prod_eq_one fun p hp ↦ ?_
        have hne : p ≠ q₀ := fun h ↦ hq (h ▸ hp)
        have hle : s p ≤ P.degreeOf p := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Finset.le_sup (f := fun m : Fin 4 →₀ ℕ ↦ m p) hs
        rw [hdeg p hne] at hle
        exact absurd (Nat.eq_zero_of_le_zero hle) (Finsupp.mem_support_iff.mp hp)
    have hprod_poly : ∏ p ∈ s.support, ((aeval fun _ : Fin 4 ↦ (Polynomial.X : Polynomial K))
        ((X p : MvPolynomial (Fin 4) K) ^ s p)) = (Polynomial.X : Polynomial K) ^ s q₀ := by
      simp only [map_pow, aeval_X]
      exact hprod_eq (fun _ ↦ Polynomial.X)
    rw [hprod_mv, ← map_prod, hprod_poly, map_pow, Polynomial.aeval_X]
  rw [hP, hdiag, map_zero]

private theorem exists_remaining_slot_pb {S : Finset (Fin 4)} (hS : 3 ≤ S.card) :
    ∃ q₀ : Fin 4, ∀ p : Fin 4, p ≠ q₀ → p ∈ S := by
  by_cases h0 : (0 : Fin 4) ∉ S
  · refine ⟨0, fun p hp ↦ ?_⟩
    by_contra hpS
    have hsub : S ⊆ (Finset.univ.erase 0).erase p := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hpS (h ▸ hx), Finset.mem_erase.mpr ⟨fun h ↦ h0 (h ▸ hx), Finset.mem_univ x⟩⟩
    have hc := Finset.card_le_card hsub
    have hcard : ((Finset.univ.erase (0 : Fin 4)).erase p).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  · push Not at h0
    by_cases h1 : (1 : Fin 4) ∉ S
    · refine ⟨1, fun p hp ↦ ?_⟩
      by_contra hpS
      have hsub : S ⊆ (Finset.univ.erase 1).erase p := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hpS (h ▸ hx), Finset.mem_erase.mpr ⟨fun h ↦ h1 (h ▸ hx), Finset.mem_univ x⟩⟩
      have hc := Finset.card_le_card hsub
      have hcard : ((Finset.univ.erase (1 : Fin 4)).erase p).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    · push Not at h1
      by_cases h2 : (2 : Fin 4) ∉ S
      · refine ⟨2, fun p hp ↦ ?_⟩
        by_contra hpS
        have hsub : S ⊆ (Finset.univ.erase 2).erase p := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hpS (h ▸ hx), Finset.mem_erase.mpr ⟨fun h ↦ h2 (h ▸ hx), Finset.mem_univ x⟩⟩
        have hc := Finset.card_le_card hsub
        have hcard : ((Finset.univ.erase (2 : Fin 4)).erase p).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      · push Not at h2
        refine ⟨3, fun p hp ↦ ?_⟩
        fin_cases p
        · exact h0
        · exact h1
        · exact h2
        · exact absurd rfl hp

/-- **Proposition B1 (Multiaffine version, arbitrary `[Field K]`):**
If multiaffine `A, B : MvPolynomial (Fin 4) K` satisfy `diagPoly4 A ≠ 0`,
`diagPoly4 B + Polynomial.C φ * diagPoly4 A = 0`, and `pderiv p A * B = A * pderiv p B` on at
least 3 slots `p ∈ S`, then `B + C φ * A = 0`. -/
theorem eq_neg_C_mul_of_three_slots_wronskian_zero_multiaffine
    {A B : MvPolynomial (Fin 4) K} {φ : K}
    (hAMA : ∀ p, A.degreeOf p ≤ 1) (hBMA : ∀ p, B.degreeOf p ≤ 1)
    (hAdiag : diagPoly4 A ≠ 0)
    (hBdiag : diagPoly4 B + Polynomial.C φ * diagPoly4 A = 0)
    {S : Finset (Fin 4)} (hS : 3 ≤ S.card)
    (hW : ∀ p ∈ S, pderiv p A * B = A * pderiv p B) :
    B + C φ * A = 0 := by
  have hAne : A ≠ 0 := fun h0 ↦ hAdiag (by rw [h0, diagPoly4, map_zero])
  obtain ⟨g, A', B', hAg, hBg, hg_ne, hA'_ne, hcop⟩ := exists_relPrime_factor_pb B hAne
  have hg_diag : diagPoly4 g ≠ 0 := fun h0 ↦ hAdiag (by rw [hAg, diagPoly4, map_mul, ← diagPoly4, h0, zero_mul])
  have hA'MA : ∀ p, A'.degreeOf p ≤ 1 := fun p ↦
    (degreeOf_dvd_le_pb p hAne ⟨g, by rw [hAg, mul_comm]⟩).trans (hAMA p)
  have hB'MA : ∀ p, B'.degreeOf p ≤ 1 := fun p ↦ by
    by_cases hB : B = 0
    · have hB'0 : B' = 0 := (mul_eq_zero.mp (hBg.symm.trans hB)).resolve_left hg_ne
      rw [hB'0, degreeOf_zero]; exact Nat.zero_le 1
    · exact (degreeOf_dvd_le_pb p hB ⟨g, by rw [hBg, mul_comm]⟩).trans (hBMA p)
  have hW' (p : Fin 4) (hp : p ∈ S) : pderiv p A' * B' = A' * pderiv p B' := by
    have hw := hW p hp
    rw [hAg, hBg, pderiv_mul, pderiv_mul] at hw
    have hmul : g ^ 2 * (pderiv p A' * B' - A' * pderiv p B') = 0 := by linear_combination hw
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hg_ne))
  obtain ⟨q₀, hq₀⟩ := exists_remaining_slot_pb hS
  have hdeg_sum (p : Fin 4) (hp : p ≠ q₀) : (B' + C φ * A').degreeOf p = 0 := by
    have ⟨hA0, hB0⟩ := degreeOf_eq_zero_of_relPrime_wronskian_multiaffine_pb hA'_ne hcop
      (hA'MA p) (hB'MA p) (hW' p (hq₀ p hp))
    have h1 := degreeOf_add_le p B' (C φ * A')
    have h2 := degreeOf_C_mul_le A' p φ
    omega
  have hdiag_sum : diagPoly4 (B' + C φ * A') = 0 := by
    have h1 : diagPoly4 g * diagPoly4 (B' + C φ * A') = 0 := by
      have : diagPoly4 (g * (B' + C φ * A')) = diagPoly4 B + Polynomial.C φ * diagPoly4 A := by
        have heq : g * (B' + C φ * A') = B + C φ * A := by rw [hAg, hBg]; ring
        rw [heq]; unfold diagPoly4; simp [map_add, map_mul, aeval_C]
      rw [← hBdiag, ← this]; unfold diagPoly4; rw [map_mul]
    exact (mul_eq_zero.mp h1).resolve_left hg_diag
  have hsum0 : B' + C φ * A' = 0 := eq_zero_of_diagPoly4_eq_zero_of_one_var_pb hdeg_sum hdiag_sum
  calc B + C φ * A = g * (B' + C φ * A') := by rw [hAg, hBg]; ring
    _ = 0 := by rw [hsum0, mul_zero]

/-- **Proposition B1 (General-degree version over `[CharZero K]`):**
Matches `opus`-verified `lemma-4` verbatim with no multiaffinity assumption on `A, B`. -/
theorem eq_neg_C_mul_of_three_slots_wronskian_zero [CharZero K]
    {A B : MvPolynomial (Fin 4) K} {φ : K}
    (hAdiag : diagPoly4 A ≠ 0)
    (hBdiag : diagPoly4 B + Polynomial.C φ * diagPoly4 A = 0)
    {S : Finset (Fin 4)} (hS : 3 ≤ S.card)
    (hW : ∀ p ∈ S, pderiv p A * B = A * pderiv p B) :
    B + C φ * A = 0 := by
  have hAne : A ≠ 0 := fun h0 ↦ hAdiag (by rw [h0, diagPoly4, map_zero])
  obtain ⟨g, A', B', hAg, hBg, hg_ne, hA'_ne, hcop⟩ := exists_relPrime_factor_pb B hAne
  have hg_diag : diagPoly4 g ≠ 0 := fun h0 ↦ hAdiag (by rw [hAg, diagPoly4, map_mul, ← diagPoly4, h0, zero_mul])
  have hW' (p : Fin 4) (hp : p ∈ S) : pderiv p A' * B' = A' * pderiv p B' := by
    have hw := hW p hp
    rw [hAg, hBg, pderiv_mul, pderiv_mul] at hw
    have hmul : g ^ 2 * (pderiv p A' * B' - A' * pderiv p B') = 0 := by linear_combination hw
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hg_ne))
  obtain ⟨q₀, hq₀⟩ := exists_remaining_slot_pb hS
  have hdeg_sum (p : Fin 4) (hp : p ≠ q₀) : (B' + C φ * A').degreeOf p = 0 := by
    have ⟨hA0, hB0⟩ := degreeOf_eq_zero_of_relPrime_wronskian_charZero_pb hA'_ne hcop
      (hW' p (hq₀ p hp))
    have h1 := degreeOf_add_le p B' (C φ * A')
    have h2 := degreeOf_C_mul_le A' p φ
    omega
  have hdiag_sum : diagPoly4 (B' + C φ * A') = 0 := by
    have h1 : diagPoly4 g * diagPoly4 (B' + C φ * A') = 0 := by
      have : diagPoly4 (g * (B' + C φ * A')) = diagPoly4 B + Polynomial.C φ * diagPoly4 A := by
        have heq : g * (B' + C φ * A') = B + C φ * A := by rw [hAg, hBg]; ring
        rw [heq]; unfold diagPoly4; simp [map_add, map_mul, aeval_C]
      rw [← hBdiag, ← this]; unfold diagPoly4; rw [map_mul]
    exact (mul_eq_zero.mp h1).resolve_left hg_diag
  have hsum0 : B' + C φ * A' = 0 := eq_zero_of_diagPoly4_eq_zero_of_one_var_pb hdeg_sum hdiag_sum
  calc B + C φ * A = g * (B' + C φ * A') := by rw [hAg, hBg]; ring
    _ = 0 := by rw [hsum0, mul_zero]

/-! ### Section 3: Proposition B2 (5D Face-Agreement on `dim ≥ 4` Hypersurface → `B + C φ * A = 0`) -/

/-- Projection `Fin 5 → Fin 4` left-inverse to `k.succAbove`. -/
private def fin5Drop (k j : Fin 5) : Fin 4 :=
  if h : j.1 < k.1 then ⟨j.1, by omega⟩
  else if h' : j.1 = k.1 then 0
  else ⟨j.1 - 1, by omega⟩

private theorem fin5Drop_succAbove (k : Fin 5) (i : Fin 4) : fin5Drop k (k.succAbove i) = i := by
  revert k i; decide

private theorem succAbove_fin5Drop (k j : Fin 5) (hjk : j ≠ k) : k.succAbove (fin5Drop k j) = j := by
  revert k j hjk; decide

private theorem rename_eq_of_degreeOf_zero_pb {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {f g : σ → τ} {P : MvPolynomial σ K}
    (hfg : ∀ i : σ, P.degreeOf i ≠ 0 → f i = g i) :
    rename f P = rename g P := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, rename_C, rename_C, Finsupp.prod, map_prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [map_pow, map_pow, rename_X, rename_X]
  have hdeg : P.degreeOf i ≠ 0 := by
    intro h0
    have hle : s i ≤ P.degreeOf i := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun m : σ →₀ ℕ ↦ m i) hs
    exact Finsupp.mem_support_iff.mp hi (Nat.eq_zero_of_le_zero (h0 ▸ hle))
  rw [hfg i hdeg]

private theorem isRelPrime_rename_succAbove_pb (k : Fin 5) {A B : MvPolynomial (Fin 4) K}
    (hAne : A ≠ 0) (hcop : IsRelPrime A B) :
    IsRelPrime (rename k.succAbove A) (rename k.succAbove B) := by
  intro r hrA hrB
  have hAk_ne : rename k.succAbove A ≠ 0 := fun h0 ↦
    hAne (MvPolynomial.rename_injective k.succAbove Fin.succAbove_right_injective (h0.trans (map_zero _).symm))
  have hAk_deg : (rename k.succAbove A).degreeOf k = 0 :=
    degreeOf_rename_succAbove_self_pb k A
  have hrk : r.degreeOf k = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_dvd_le_pb k hAk_ne hrA).trans_eq hAk_deg)
  have hdrop_A : rename (fin5Drop k) (rename k.succAbove A) = A := by
    rw [MvPolynomial.rename_rename]
    have hc : fin5Drop k ∘ k.succAbove = id := funext (fin5Drop_succAbove k)
    rw [hc, MvPolynomial.rename_id]; rfl
  have hdrop_B : rename (fin5Drop k) (rename k.succAbove B) = B := by
    rw [MvPolynomial.rename_rename]
    have hc : fin5Drop k ∘ k.succAbove = id := funext (fin5Drop_succAbove k)
    rw [hc, MvPolynomial.rename_id]; rfl
  have hu : IsUnit (rename (fin5Drop k) r) :=
    hcop (hdrop_A ▸ map_dvd (rename (fin5Drop k)) hrA) (hdrop_B ▸ map_dvd (rename (fin5Drop k)) hrB)
  have hback : rename k.succAbove (rename (fin5Drop k) r) = r := by
    rw [MvPolynomial.rename_rename]
    calc rename (k.succAbove ∘ fin5Drop k) r = rename id r :=
          rename_eq_of_degreeOf_zero_pb fun j hj ↦ succAbove_fin5Drop k j (fun hjk ↦ hj (hjk ▸ hrk))
      _ = r := by rw [MvPolynomial.rename_id]; rfl
  rw [← hback]
  exact hu.map (rename k.succAbove)

/-- Evaluate variable `k` at constant `c` inside `MvPolynomial (Fin 5) K`. -/
private def evalVar5 (k : Fin 5) (c : K) : MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 5) K :=
  aeval (fun j : Fin 5 ↦ if j = k then C c else X j)

private theorem exists_sub_evalVar5_eq_mul_pb (k : Fin 5) (c : K) (P : MvPolynomial (Fin 5) K) :
    ∃ q : MvPolynomial (Fin 5) K, P - evalVar5 k c P = (X k - C c) * q := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp [evalVar5]⟩
  | add p r hp hr =>
    obtain ⟨qp, hqp⟩ := hp; obtain ⟨qr, hqr⟩ := hr
    refine ⟨qp + qr, ?_⟩
    rw [map_add]; linear_combination hqp + hqr
  | mul_X p j ih =>
    obtain ⟨qp, hqp⟩ := ih
    by_cases hjk : j = k
    · subst hjk
      refine ⟨qp * X j + evalVar5 j c p, ?_⟩
      have hX : evalVar5 j c (X j) = C c := by simp [evalVar5]
      rw [map_mul, hX]
      linear_combination X j * hqp
    · refine ⟨qp * X j, ?_⟩
      have hX : evalVar5 k c (X j) = X j := by simp [evalVar5, hjk]
      rw [map_mul, hX]
      linear_combination X j * hqp

private theorem X_sub_C_dvd_iff_evalVar5_eq_zero_pb (k : Fin 5) (c : K)
    (P : MvPolynomial (Fin 5) K) :
    (X k - C c) ∣ P ↔ evalVar5 k c P = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [map_mul, map_sub]
    simp [evalVar5]
  · intro h0
    obtain ⟨q, hq⟩ := exists_sub_evalVar5_eq_mul_pb k c P
    rw [h0, sub_zero] at hq
    exact ⟨q, hq⟩

private theorem evalVar5_degreeOf_eq_zero_pb (k m : Fin 5) (c : K) (hmk : m ≠ k)
    {P : MvPolynomial (Fin 5) K} (hP : P.degreeOf m = 0) :
    (evalVar5 k c P).degreeOf m = 0 := by
  classical
  have h1 : (evalVar5 k c P).degreeOf m ≤
      P.support.sup (fun s ↦ (evalVar5 k c (monomial s (P.coeff s))).degreeOf m) := by
    conv_lhs => rw [P.as_sum, map_sum]
    exact MvPolynomial.degreeOf_sum_le m _ _
  have h2 : P.support.sup (fun s ↦ (evalVar5 k c (monomial s (P.coeff s))).degreeOf m) ≤ 0 := by
    refine Finset.sup_le fun s hs ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
    have hC : evalVar5 k c (C (P.coeff s)) = C (P.coeff s) := by simp [evalVar5]
    rw [hC]
    refine (degreeOf_C_mul_le _ m _).trans ?_
    have hgen : ∀ T : Finset (Fin 5), (∀ j ∈ T, j ∈ s.support) →
        (∏ j ∈ T, (evalVar5 k c (X j ^ s j))).degreeOf m = 0 := by
      intro T hT; induction T using Finset.induction_on with
      | empty => simp
      | @insert j T hj ih =>
        rw [Finset.prod_insert hj]
        have hm1 := degreeOf_mul_le m (evalVar5 k c (X j ^ s j)) (∏ j' ∈ T, evalVar5 k c (X j' ^ s j'))
        have hj_ne_m : j ≠ m := fun hjm ↦ by
          subst hjm
          have hle : s j ≤ P.degreeOf j := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ ↦ u j) hs
          rw [hP] at hle
          exact Finsupp.mem_support_iff.mp (hT j (Finset.mem_insert_self j T)) (Nat.eq_zero_of_le_zero hle)
        have hdj : (evalVar5 k c (X j ^ s j)).degreeOf m = 0 := by
          rw [map_pow]; dsimp only [evalVar5]; rw [aeval_X]
          split_ifs
          · rw [← map_pow, MvPolynomial.degreeOf_C]
          · have hp := degreeOf_pow_le m (X j : MvPolynomial (Fin 5) K) (s j)
            rw [MvPolynomial.degreeOf_X_of_ne hj_ne_m.symm, mul_zero] at hp; omega
        have hih := ih (fun j' hj' ↦ hT j' (Finset.mem_insert_of_mem hj'))
        omega
    exact le_of_eq (hgen s.support fun _ h ↦ h)
  omega

/-- Substitute variable `i` by `X j` inside `MvPolynomial (Fin 5) K`. -/
private def substVar5 (i j : Fin 5) : MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 5) K :=
  aeval (fun m : Fin 5 ↦ if m = i then X j else X m)

private theorem exists_sub_substVar5_eq_mul_pb (i j : Fin 5) (P : MvPolynomial (Fin 5) K) :
    ∃ q : MvPolynomial (Fin 5) K, P - substVar5 i j P = (X i - X j) * q := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp [substVar5]⟩
  | add p r hp hr =>
    obtain ⟨qp, hqp⟩ := hp; obtain ⟨qr, hqr⟩ := hr
    refine ⟨qp + qr, ?_⟩
    rw [map_add]; linear_combination hqp + hqr
  | mul_X p m ih =>
    obtain ⟨qp, hqp⟩ := ih
    by_cases hmi : m = i
    · subst hmi
      refine ⟨qp * X m + substVar5 m j p, ?_⟩
      have hX : substVar5 m j (X m : MvPolynomial (Fin 5) K) = X j := by simp [substVar5]
      rw [map_mul, hX]
      linear_combination X m * hqp
    · refine ⟨qp * X m, ?_⟩
      have hX : substVar5 i j (X m : MvPolynomial (Fin 5) K) = X m := by simp [substVar5, hmi]
      rw [map_mul, hX]
      linear_combination X m * hqp

private theorem X_sub_X_dvd_iff_substVar5_eq_zero_pb (i j : Fin 5)
    (P : MvPolynomial (Fin 5) K) :
    (X i - X j) ∣ P ↔ substVar5 i j P = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [map_mul, map_sub]; simp [substVar5]
  · intro h0
    obtain ⟨q, hq⟩ := exists_sub_substVar5_eq_mul_pb i j P
    rw [h0, sub_zero] at hq
    exact ⟨q, hq⟩

private theorem substVar5_degreeOf_eq_zero_pb (i j m : Fin 5) (hmi : m ≠ i) (hmj : m ≠ j)
    {P : MvPolynomial (Fin 5) K} (hP : P.degreeOf m = 0) :
    (substVar5 i j P).degreeOf m = 0 := by
  have hsub_ren : substVar5 i j P = rename (fun r : Fin 5 ↦ if r = i then j else r) P := by
    clear hP
    induction P using MvPolynomial.induction_on with
    | C a => simp [substVar5]
    | add p r hp hr => rw [map_add, map_add, hp, hr]
    | mul_X p r ih =>
      rw [map_mul, map_mul, ih, rename_X]
      congr 1
      by_cases hri : r = i <;> simp [substVar5, hri]
  rw [hsub_ren]
  by_contra hne
  have hm_vars : m ∈ (rename (fun r : Fin 5 ↦ if r = i then j else r) P).vars :=
    MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne
  rcases Finset.mem_image.mp (MvPolynomial.vars_rename _ P hm_vars) with ⟨r, hr, hrm⟩
  by_cases hri : r = i
  · rw [if_pos hri] at hrm; exact hmj hrm.symm
  · rw [if_neg hri] at hrm; subst hrm
    exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hr) hP

private theorem associated_X_sub_C_of_irred_vars_singleton_pb [IsAlgClosed K]
    {H : MvPolynomial (Fin 5) K} (hH : Irreducible H) {k : Fin 5}
    (hvars : ∀ j : Fin 5, j ≠ k → H.degreeOf j = 0) :
    ∃ c : K, Associated (X k - C c) H := by
  let u : Polynomial K := aeval (fun j : Fin 5 ↦ if j = k then Polynomial.X else 0) H
  have hHu : H = Polynomial.aeval (X k : MvPolynomial (Fin 5) K) u := by
    rw [H.as_sum, show u = aeval (fun j : Fin 5 ↦ if j = k then Polynomial.X else 0)
      (∑ s ∈ H.support, monomial s (H.coeff s)) by rw [← H.as_sum], map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod,
      map_mul, AlgHom.commutes, MvPolynomial.algebraMap_eq, map_prod]
    congr 1
    by_cases hk : k ∈ s.support
    · have h1 : ∏ j ∈ s.support, (X j : MvPolynomial (Fin 5) K) ^ s j = (X k) ^ s k := by
        rw [Finset.prod_eq_single k]
        · intro j hj hne
          have hle : s j ≤ H.degreeOf j := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun m : Fin 5 →₀ ℕ ↦ m j) hs
          rw [hvars j hne] at hle
          exact absurd (Nat.eq_zero_of_le_zero hle) (Finsupp.mem_support_iff.mp hj)
        · intro h; exact absurd hk h
      have h2 : ∏ j ∈ s.support, (aeval (fun r : Fin 5 ↦ if r = k then (Polynomial.X : Polynomial K) else 0))
          ((X j : MvPolynomial (Fin 5) K) ^ s j) = (Polynomial.X : Polynomial K) ^ s k := by
        rw [Finset.prod_eq_single_of_mem k hk]
        · simp
        · intro j hj hne
          have hle : s j ≤ H.degreeOf j := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun m : Fin 5 →₀ ℕ ↦ m j) hs
          rw [hvars j hne] at hle
          exact absurd (Nat.eq_zero_of_le_zero hle) (Finsupp.mem_support_iff.mp hj)
      rw [h1, ← map_prod, h2, map_pow, Polynomial.aeval_X]
    · have hsk : s k = 0 := Finsupp.notMem_support_iff.mp hk
      have h1 : ∏ j ∈ s.support, (X j : MvPolynomial (Fin 5) K) ^ s j = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hne : j ≠ k := fun h ↦ hk (h ▸ hj)
          have hle : s j ≤ H.degreeOf j := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun m : Fin 5 →₀ ℕ ↦ m j) hs
          rw [hvars j hne] at hle
          exact absurd (Nat.eq_zero_of_le_zero hle) (Finsupp.mem_support_iff.mp hj)
      have h2 : ∏ j ∈ s.support, (aeval (fun r : Fin 5 ↦ if r = k then (Polynomial.X : Polynomial K) else 0))
          ((X j : MvPolynomial (Fin 5) K) ^ s j) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hne : j ≠ k := fun h ↦ hk (h ▸ hj)
          have hle : s j ≤ H.degreeOf j := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun m : Fin 5 →₀ ℕ ↦ m j) hs
          rw [hvars j hne] at hle
          exact absurd (Nat.eq_zero_of_le_zero hle) (Finsupp.mem_support_iff.mp hj)
      rw [h1, ← map_prod, h2, map_one]
  have hu_deg : u.degree ≠ 0 := by
    intro h0
    have hconst := Polynomial.eq_C_of_degree_le_zero (le_of_eq h0)
    rw [hconst, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] at hHu
    have hcoeff0 : u.coeff 0 ≠ 0 := fun hc ↦ hH.ne_zero (by rw [hHu, hc, map_zero])
    exact hH.not_isUnit (hHu ▸ (IsUnit.mk0 (u.coeff 0) hcoeff0).map C)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root u hu_deg
  have hev0 : evalVar5 k c H = 0 := by
    rw [hHu]
    have hcomp : ∀ p : Polynomial K,
        evalVar5 k c (Polynomial.aeval (X k : MvPolynomial (Fin 5) K) p) = C (Polynomial.eval c p) := by
      intro p; induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.eval_add, map_add]
      | monomial n a =>
        rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow,
          MvPolynomial.algebraMap_eq, map_mul, map_pow]
        have hC : evalVar5 k c (C a) = C a := by simp [evalVar5]
        have hX : evalVar5 k c (X k) = C c := by simp [evalVar5]
        rw [hC, hX]
    rw [hcomp u, Polynomial.IsRoot.def.mp hc, map_zero]
  have hdvd : (X k - C c) ∣ H := (X_sub_C_dvd_iff_evalVar5_eq_zero_pb k c H).mpr hev0
  have hnu : ¬ IsUnit (X k - C c : MvPolynomial (Fin 5) K) := by
    intro hu'
    have h0 : evalVar5 k c (X k - C c) = 0 := by simp [evalVar5]
    exact (hu'.map (evalVar5 k c)).ne_zero h0
  obtain ⟨q, hq⟩ := hdvd
  rcases hH.2 hq with h1 | h2
  · exact absurd h1 hnu
  · exact ⟨c, ⟨h2.unit, by rw [h2.unit_spec, ← hq]⟩⟩

private theorem faceCross_adj_eq_sub_mul_wronskian_pb
    {A B : MvPolynomial (Fin 4) K} (hAMA : ∀ q, A.degreeOf q ≤ 1) (hBMA : ∀ q, B.degreeOf q ≤ 1)
    (p : Fin 4) :
    rename p.castSucc.succAbove A * rename p.succ.succAbove B -
      rename p.succ.succAbove A * rename p.castSucc.succAbove B =
      (X p.succ - X p.castSucc) * rename p.castSucc.succAbove (pderiv p A * B - A * pderiv p B) := by
  have hA := eq_killVarBT_add_X_mul_pderiv (hAMA p)
  have hB := eq_killVarBT_add_X_mul_pderiv (hBMA p)
  set A₀ := killVarBT p A; set A₁ := pderiv p A
  set B₀ := killVarBT p B; set B₁ := pderiv p B
  have hA₀_p : A₀.degreeOf p = 0 := degreeOf_killVarBT_self p A
  have hA₁_p : A₁.degreeOf p = 0 := degreeOf_pderiv_self_eq_zero_bt (hAMA p)
  have hB₀_p : B₀.degreeOf p = 0 := degreeOf_killVarBT_self p B
  have hB₁_p : B₁.degreeOf p = 0 := degreeOf_pderiv_self_eq_zero_bt (hBMA p)
  have hren_eq (f : MvPolynomial (Fin 4) K) (hf : f.degreeOf p = 0) :
      rename p.succ.succAbove f = rename p.castSucc.succAbove f :=
    rename_eq_of_degreeOf_zero_pb fun q hq ↦
      fin4_succ_succAbove_eq_castSucc_pb p q (fun h ↦ hq (h ▸ hf))
  have hcs : p.castSucc.succAbove p = p.succ := fin4_castSucc_succAbove_self_pb p
  have hsc : p.succ.succAbove p = p.castSucc := fin4_succ_succAbove_self_pb p
  have hW : A₁ * B - A * B₁ = A₁ * B₀ - A₀ * B₁ := by
    rw [hA, hB]; dsimp only [A₀, A₁, B₀, B₁]; ring
  change rename p.castSucc.succAbove A * rename p.succ.succAbove B -
    rename p.succ.succAbove A * rename p.castSucc.succAbove B =
    (X p.succ - X p.castSucc) * rename p.castSucc.succAbove (A₁ * B - A * B₁)
  rw [hW]
  conv_lhs => rw [hA, hB]
  change rename p.castSucc.succAbove (A₀ + X p * A₁) * rename p.succ.succAbove (B₀ + X p * B₁) -
    rename p.succ.succAbove (A₀ + X p * A₁) * rename p.castSucc.succAbove (B₀ + X p * B₁) = _
  simp only [map_add, map_mul, map_sub, rename_X, hcs, hsc,
    hren_eq A₀ hA₀_p, hren_eq A₁ hA₁_p, hren_eq B₀ hB₀_p, hren_eq B₁ hB₁_p]
  ring

private theorem degreeOf_wronskian_self_zero_pb {A B : MvPolynomial (Fin 4) K}
    (hAMA : ∀ q, A.degreeOf q ≤ 1) (hBMA : ∀ q, B.degreeOf q ≤ 1) (p : Fin 4) :
    (pderiv p A * B - A * pderiv p B).degreeOf p = 0 := by
  have hA := eq_killVarBT_add_X_mul_pderiv (hAMA p)
  have hB := eq_killVarBT_add_X_mul_pderiv (hBMA p)
  set A₀ := killVarBT p A; set A₁ := pderiv p A
  set B₀ := killVarBT p B; set B₁ := pderiv p B
  have hW : A₁ * B - A * B₁ = A₁ * B₀ - A₀ * B₁ := by
    rw [hA, hB]; dsimp only [A₀, A₁, B₀, B₁]; ring
  change (A₁ * B - A * B₁).degreeOf p = 0
  rw [hW]
  have h1 := degreeOf_sub_le p (A₁ * B₀) (A₀ * B₁)
  have h2 := degreeOf_mul_le p A₁ B₀
  have h3 := degreeOf_mul_le p A₀ B₁
  rw [degreeOf_pderiv_self_eq_zero_bt (hAMA p), degreeOf_killVarBT_self p B] at h2
  rw [degreeOf_killVarBT_self p A, degreeOf_pderiv_self_eq_zero_bt (hBMA p)] at h3
  omega

/-- **Proposition B2 (`dim = 5` universal face agreement):**
If multiaffine `A, B : MvPolynomial (Fin 4) K` satisfy `diagPoly4 A ≠ 0`,
`diagPoly4 B + Polynomial.C φ * diagPoly4 A = 0`, and all adjacent 5D face cross-polynomials
vanish, then `B + C φ * A = 0`. -/
theorem eq_neg_C_mul_of_faceCross_eq_zero
    {A B : MvPolynomial (Fin 4) K} {φ : K}
    (hAMA : ∀ q, A.degreeOf q ≤ 1) (hBMA : ∀ q, B.degreeOf q ≤ 1)
    (hAdiag : diagPoly4 A ≠ 0)
    (hBdiag : diagPoly4 B + Polynomial.C φ * diagPoly4 A = 0)
    (hcross : ∀ m n : Fin 5,
      rename m.succAbove A * rename n.succAbove B = rename n.succAbove A * rename m.succAbove B) :
    B + C φ * A = 0 := by
  refine eq_neg_C_mul_of_three_slots_wronskian_zero_multiaffine hAMA hBMA hAdiag hBdiag
    (S := Finset.univ) (by decide) fun p _ ↦ ?_
  have hc := sub_eq_zero.mpr (hcross p.castSucc p.succ)
  rw [faceCross_adj_eq_sub_mul_wronskian_pb hAMA hBMA p] at hc
  have hsub_ne : (X p.succ - X p.castSucc : MvPolynomial (Fin 5) K) ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun j : Fin 5 ↦ if j = p.succ then (1 : K) else 0)) h0
    have hne : p.castSucc ≠ p.succ := fin4_castSucc_ne_succ_pb p
    simp [hne] at hev
  have hren0 : rename p.castSucc.succAbove (pderiv p A * B - A * pderiv p B) = 0 :=
    (mul_eq_zero.mp hc).resolve_left hsub_ne
  exact sub_eq_zero.mp (MvPolynomial.rename_injective p.castSucc.succAbove
    Fin.succAbove_right_injective (hren0.trans (map_zero _).symm))

/-- **Proposition B2 (`dim = 4` irreducible hypersurface face agreement):**
Matches `opus`-verified `lemma-5` over `[IsAlgClosed K]` with ZERO `hvanQ`/`hvanR` and pure UFD
divisibility: if an irreducible `H : MvPolynomial (Fin 5) K` divides every 5D face cross-polynomial
`rename m.succAbove A * rename n.succAbove B - rename n.succAbove A * rename m.succAbove B` while
dividing no `rename m.succAbove A`, then **`B + C φ * A = 0`**! -/
theorem eq_neg_C_mul_of_irred_dvd_faceCross [IsAlgClosed K]
    {A B : MvPolynomial (Fin 4) K} {φ : K}
    (hAMA : ∀ q, A.degreeOf q ≤ 1) (hBMA : ∀ q, B.degreeOf q ≤ 1)
    (hAdiag : diagPoly4 A ≠ 0)
    (hBdiag : diagPoly4 B + Polynomial.C φ * diagPoly4 A = 0)
    {H : MvPolynomial (Fin 5) K} (hH : Irreducible H)
    (hH_notA : ∀ m : Fin 5, ¬ H ∣ rename m.succAbove A)
    (hH_cross : ∀ m n : Fin 5,
      H ∣ rename m.succAbove A * rename n.succAbove B - rename n.succAbove A * rename m.succAbove B) :
    B + C φ * A = 0 := by
  have hAne : A ≠ 0 := fun h0 ↦ hAdiag (by rw [h0, diagPoly4, map_zero])
  have hH_prime : Prime H := UniqueFactorizationMonoid.irreducible_iff_prime.mp hH
  obtain ⟨g, A', B', hAg, hBg, hg_ne, hA'_ne, hcop⟩ := exists_relPrime_factor_pb B hAne
  have hg_diag : diagPoly4 g ≠ 0 :=
    fun h0 ↦ hAdiag (by rw [hAg, diagPoly4, map_mul, ← diagPoly4, h0, zero_mul])
  have hA'diag : diagPoly4 A' ≠ 0 :=
    fun h0 ↦ hAdiag (by rw [hAg, diagPoly4, map_mul, ← diagPoly4, ← diagPoly4, h0, mul_zero])
  have hB'diag : diagPoly4 B' + Polynomial.C φ * diagPoly4 A' = 0 := by
    have h1 : diagPoly4 g * (diagPoly4 B' + Polynomial.C φ * diagPoly4 A') = 0 := by
      have : diagPoly4 g * (diagPoly4 B' + Polynomial.C φ * diagPoly4 A') =
          diagPoly4 B + Polynomial.C φ * diagPoly4 A := by
        rw [hAg, hBg]; unfold diagPoly4; simp only [map_mul]; ring
      rw [this, hBdiag]
    exact (mul_eq_zero.mp h1).resolve_left hg_diag
  have hA'MA : ∀ p, A'.degreeOf p ≤ 1 := fun p ↦
    (degreeOf_dvd_le_pb p hAne ⟨g, by rw [hAg, mul_comm]⟩).trans (hAMA p)
  have hB'MA : ∀ p, B'.degreeOf p ≤ 1 := fun p ↦ by
    by_cases hB : B = 0
    · have hB'0 : B' = 0 := (mul_eq_zero.mp (hBg.symm.trans hB)).resolve_left hg_ne
      rw [hB'0, degreeOf_zero]; exact Nat.zero_le 1
    · exact (degreeOf_dvd_le_pb p hB ⟨g, by rw [hBg, mul_comm]⟩).trans (hBMA p)
  have hH_notg (m : Fin 5) : ¬ H ∣ rename m.succAbove g := fun hd ↦
    hH_notA m (hd.trans (by rw [hAg, map_mul]; exact dvd_mul_right _ _))
  have hH_notA' (m : Fin 5) : ¬ H ∣ rename m.succAbove A' := fun hd ↦
    hH_notA m (hd.trans (by rw [hAg, map_mul]; exact dvd_mul_left _ _))
  have hH_cross' (m n : Fin 5) :
      H ∣ rename m.succAbove A' * rename n.succAbove B' - rename n.succAbove A' * rename m.succAbove B' := by
    have hc := hH_cross m n
    have hfac : rename m.succAbove A * rename n.succAbove B - rename n.succAbove A * rename m.succAbove B =
        (rename m.succAbove g * rename n.succAbove g) *
          (rename m.succAbove A' * rename n.succAbove B' - rename n.succAbove A' * rename m.succAbove B') := by
      rw [hAg, hBg, map_mul, map_mul, map_mul, map_mul]; ring
    rw [hfac] at hc
    rcases hH_prime.dvd_or_dvd hc with hgg | hok
    · rcases hH_prime.dvd_or_dvd hgg with hm | hn
      · exact absurd hm (hH_notg m)
      · exact absurd hn (hH_notg n)
    · exact hok
  suffices hsum0 : B' + C φ * A' = 0 by
    calc B + C φ * A = g * (B' + C φ * A') := by rw [hAg, hBg]; ring
      _ = 0 := by rw [hsum0, mul_zero]
  -- Case 1: `H` depends on at most 1 variable (`∃ k, ∀ j ≠ k, H.degreeOf j = 0`).
  by_cases h1var : ∃ k : Fin 5, ∀ j : Fin 5, j ≠ k → H.degreeOf j = 0
  · obtain ⟨k, hk⟩ := h1var
    obtain ⟨c, hass⟩ := associated_X_sub_C_of_irred_vars_singleton_pb hH hk
    have hcop_k : IsRelPrime (rename k.succAbove A') (rename k.succAbove B') :=
      isRelPrime_rename_succAbove_pb k hA'_ne hcop
    have hev_k_A : evalVar5 k c (rename k.succAbove A') = rename k.succAbove A' := by
      have : ∀ f : MvPolynomial (Fin 4) K, evalVar5 k c (rename k.succAbove f) = rename k.succAbove f := by
        intro f; induction f using MvPolynomial.induction_on with
        | C a => simp [evalVar5]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p i ih =>
          rw [map_mul, map_mul, ih, rename_X]; congr 1
          simp [evalVar5, Fin.succAbove_ne]
      exact this A'
    have hev_k_B : evalVar5 k c (rename k.succAbove B') = rename k.succAbove B' := by
      have : ∀ f : MvPolynomial (Fin 4) K, evalVar5 k c (rename k.succAbove f) = rename k.succAbove f := by
        intro f; induction f using MvPolynomial.induction_on with
        | C a => simp [evalVar5]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p i ih =>
          rw [map_mul, map_mul, ih, rename_X]; congr 1
          simp [evalVar5, Fin.succAbove_ne]
      exact this B'
    have hdeg_slot (i : Fin 4) : A'.degreeOf i = 0 ∧ B'.degreeOf i = 0 := by
      set m : Fin 5 := k.succAbove i
      have hmk : m ≠ k := Fin.succAbove_ne k i
      have hcross_km := (X_sub_C_dvd_iff_evalVar5_eq_zero_pb k c _).mp (hass.dvd.trans (hH_cross' k m))
      rw [map_sub, map_mul, map_mul, hev_k_A, hev_k_B] at hcross_km
      have hmA_ne : evalVar5 k c (rename m.succAbove A') ≠ 0 := fun h0 ↦
        hH_notA' m (hass.symm.dvd.trans ((X_sub_C_dvd_iff_evalVar5_eq_zero_pb k c _).mpr h0))
      have hmA_deg : (evalVar5 k c (rename m.succAbove A')).degreeOf m = 0 :=
        evalVar5_degreeOf_eq_zero_pb k m c hmk (degreeOf_rename_succAbove_self_pb m A')
      have hA_dvd : rename k.succAbove A' ∣ evalVar5 k c (rename m.succAbove A') :=
        hcop_k.dvd_of_dvd_mul_right ⟨evalVar5 k c (rename m.succAbove B'), by linear_combination -hcross_km⟩
      have hAk_m : (rename k.succAbove A').degreeOf m = 0 :=
        Nat.eq_zero_of_le_zero ((degreeOf_dvd_le_pb m hmA_ne hA_dvd).trans_eq hmA_deg)
      have hAi0 : A'.degreeOf i = 0 := by
        have := MvPolynomial.degreeOf_rename_of_injective Fin.succAbove_right_injective (f := k.succAbove) (p := A') i
        rw [← this]; exact hAk_m
      have hBi0 : B'.degreeOf i = 0 := by
        by_cases hB'm : evalVar5 k c (rename m.succAbove B') = 0
        · have hB0 : rename k.succAbove B' = 0 := by
            rw [hB'm, mul_zero, zero_sub, neg_eq_zero] at hcross_km
            exact (mul_eq_zero.mp hcross_km).resolve_left hmA_ne
          have hB'0 : B' = 0 :=
            MvPolynomial.rename_injective k.succAbove Fin.succAbove_right_injective (hB0.trans (map_zero _).symm)
          rw [hB'0, degreeOf_zero]
        · have hmB_deg : (evalVar5 k c (rename m.succAbove B')).degreeOf m = 0 :=
            evalVar5_degreeOf_eq_zero_pb k m c hmk (degreeOf_rename_succAbove_self_pb m B')
          have hB_dvd : rename k.succAbove B' ∣ evalVar5 k c (rename m.succAbove B') :=
            hcop_k.symm.dvd_of_dvd_mul_right ⟨evalVar5 k c (rename m.succAbove A'), by linear_combination hcross_km⟩
          have hBk_m : (rename k.succAbove B').degreeOf m = 0 :=
            Nat.eq_zero_of_le_zero ((degreeOf_dvd_le_pb m hB'm hB_dvd).trans_eq hmB_deg)
          have := MvPolynomial.degreeOf_rename_of_injective Fin.succAbove_right_injective (f := k.succAbove) (p := B') i
          rw [← this]; exact hBk_m
      exact ⟨hAi0, hBi0⟩
    refine eq_neg_C_mul_of_three_slots_wronskian_zero_multiaffine hA'MA hB'MA hA'diag hB'diag
      (S := Finset.univ) (by decide) fun p _ ↦ ?_
    rw [pderiv_eq_zero_of_degreeOf_zero_pb (hdeg_slot p).1,
      pderiv_eq_zero_of_degreeOf_zero_pb (hdeg_slot p).2, zero_mul, mul_zero]
  · -- Case 2: `H ∣ X p.succ - X p.castSucc` for some `p : Fin 4`.
    by_cases hadj : ∃ p : Fin 4, H ∣ (X p.succ - X p.castSucc : MvPolynomial (Fin 5) K)
    · obtain ⟨p, hp_dvd⟩ := hadj
      have hnu : ¬ IsUnit (X p.succ - X p.castSucc : MvPolynomial (Fin 5) K) := by
        intro hu'
        have h0 : substVar5 p.succ p.castSucc (X p.succ - X p.castSucc : MvPolynomial (Fin 5) K) = 0 := by
          simp [substVar5]
        exact (hu'.map (substVar5 p.succ p.castSucc)).ne_zero h0
      have hass : Associated H (X p.succ - X p.castSucc) := by
        -- `X p.succ - X p.castSucc` is irreducible (degree 1 in `p.succ`, monic)!
        have hlin_irr : Irreducible (X p.succ - X p.castSucc : MvPolynomial (Fin 5) K) := by
          refine ⟨hnu, fun a b hab ↦ ?_⟩
          have hne_p : p.castSucc ≠ p.succ := fin4_castSucc_ne_succ_pb p
          have hne_ab : a * b ≠ 0 := by
            rw [← hab]; intro h0
            have hev := congrArg (MvPolynomial.eval (fun j : Fin 5 ↦ if j = p.succ then (1 : K) else 0)) h0
            simp [hne_p] at hev
          have hdeg_lin : (X p.succ - X p.castSucc : MvPolynomial (Fin 5) K).degreeOf p.succ = 1 := by
            have h1 := degreeOf_sub_le p.succ (X p.succ : MvPolynomial (Fin 5) K) (X p.castSucc)
            simp only [MvPolynomial.degreeOf_X, ↓reduceIte, MvPolynomial.degreeOf_X_of_ne hne_p.symm] at h1
            have hge : 1 ≤ (X p.succ - X p.castSucc : MvPolynomial (Fin 5) K).degreeOf p.succ := by
              rw [MvPolynomial.degreeOf_eq_sup]
              have hmem : Finsupp.single p.succ 1 ∈ (X p.succ - X p.castSucc : MvPolynomial (Fin 5) K).support := by
                rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, coeff_X', coeff_X']
                have hne_s : Finsupp.single p.castSucc 1 ≠ Finsupp.single p.succ 1 := fun hs ↦
                  hne_p ((Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0)) hs)
                simp [hne_s]
              exact le_trans (by simp) (Finset.le_sup (f := fun m : Fin 5 →₀ ℕ ↦ m p.succ) hmem)
            omega
          have hsum_deg : a.degreeOf p.succ + b.degreeOf p.succ = 1 := by
            rw [← MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul hne_ab)
              (right_ne_zero_of_mul hne_ab), ← hab, hdeg_lin]
          rcases (show a.degreeOf p.succ = 0 ∨ b.degreeOf p.succ = 0 by omega) with ha0 | hb0
          · left
            have hpd := congrArg (pderiv p.succ) hab
            rw [map_sub, pderiv_X, Pi.single_eq_same, pderiv_X, Pi.single_eq_of_ne hne_p, sub_zero,
              pderiv_mul, pderiv_eq_zero_of_degreeOf_zero_pb ha0, zero_mul, zero_add] at hpd
            exact isUnit_of_dvd_one ⟨pderiv p.succ b, hpd⟩
          · right
            have hpd := congrArg (pderiv p.succ) hab
            rw [map_sub, pderiv_X, Pi.single_eq_same, pderiv_X, Pi.single_eq_of_ne hne_p, sub_zero,
              pderiv_mul, pderiv_eq_zero_of_degreeOf_zero_pb hb0, mul_zero, add_zero] at hpd
            exact isUnit_of_dvd_one ⟨pderiv p.succ a, by rw [mul_comm]; exact hpd⟩
        obtain ⟨q, hq⟩ := hp_dvd
        rcases hlin_irr.2 hq with hu | hu
        · exact absurd hu hH.not_isUnit
        · exact ⟨hu.unit, by rw [hu.unit_spec, ← hq]⟩
      have hcop_s : IsRelPrime (rename p.succ.succAbove A') (rename p.succ.succAbove B') :=
        isRelPrime_rename_succAbove_pb p.succ hA'_ne hcop
      have hsub_fix (f : MvPolynomial (Fin 4) K) :
          substVar5 p.succ p.castSucc (rename p.succ.succAbove f) = rename p.succ.succAbove f := by
        induction f using MvPolynomial.induction_on with
        | C a => simp [substVar5]
        | add q r hq hr => simp [map_add, hq, hr]
        | mul_X q i ih =>
          rw [map_mul, map_mul, ih, rename_X]; congr 1
          simp [substVar5, Fin.succAbove_ne]
      have hdeg_other (i : Fin 4) (hip : i ≠ p) : A'.degreeOf i = 0 ∧ B'.degreeOf i = 0 := by
        set m : Fin 5 := p.succ.succAbove i
        have hmi : m ≠ p.succ := Fin.succAbove_ne p.succ i
        have hmj : m ≠ p.castSucc := fun heq ↦
          hip (Fin.succAbove_right_injective (heq.trans (fin4_succ_succAbove_self_pb p).symm))
        have hcross_sm := (X_sub_X_dvd_iff_substVar5_eq_zero_pb p.succ p.castSucc _).mp
          (hass.symm.dvd.trans (hH_cross' p.succ m))
        rw [map_sub, map_mul, map_mul, hsub_fix A', hsub_fix B'] at hcross_sm
        have hmA_ne : substVar5 p.succ p.castSucc (rename m.succAbove A') ≠ 0 := fun h0 ↦
          hH_notA' m (hass.dvd.trans ((X_sub_X_dvd_iff_substVar5_eq_zero_pb p.succ p.castSucc _).mpr h0))
        have hmA_deg : (substVar5 p.succ p.castSucc (rename m.succAbove A')).degreeOf m = 0 :=
          substVar5_degreeOf_eq_zero_pb p.succ p.castSucc m hmi hmj (degreeOf_rename_succAbove_self_pb m A')
        have hA_dvd : rename p.succ.succAbove A' ∣ substVar5 p.succ p.castSucc (rename m.succAbove A') :=
          hcop_s.dvd_of_dvd_mul_right ⟨substVar5 p.succ p.castSucc (rename m.succAbove B'),
            by linear_combination -hcross_sm⟩
        have hAs_m : (rename p.succ.succAbove A').degreeOf m = 0 :=
          Nat.eq_zero_of_le_zero ((degreeOf_dvd_le_pb m hmA_ne hA_dvd).trans_eq hmA_deg)
        have hAi0 : A'.degreeOf i = 0 := by
          have := MvPolynomial.degreeOf_rename_of_injective Fin.succAbove_right_injective
            (f := p.succ.succAbove) (p := A') i
          rw [← this]; exact hAs_m
        have hBi0 : B'.degreeOf i = 0 := by
          by_cases hB'm : substVar5 p.succ p.castSucc (rename m.succAbove B') = 0
          · have hB0 : rename p.succ.succAbove B' = 0 := by
              rw [hB'm, mul_zero, zero_sub, neg_eq_zero] at hcross_sm
              exact (mul_eq_zero.mp hcross_sm).resolve_left hmA_ne
            have hB'0 : B' = 0 :=
              MvPolynomial.rename_injective p.succ.succAbove Fin.succAbove_right_injective
                (hB0.trans (map_zero _).symm)
            rw [hB'0, degreeOf_zero]
          · have hmB_deg : (substVar5 p.succ p.castSucc (rename m.succAbove B')).degreeOf m = 0 :=
              substVar5_degreeOf_eq_zero_pb p.succ p.castSucc m hmi hmj (degreeOf_rename_succAbove_self_pb m B')
            have hB_dvd : rename p.succ.succAbove B' ∣ substVar5 p.succ p.castSucc (rename m.succAbove B') :=
              hcop_s.symm.dvd_of_dvd_mul_right ⟨substVar5 p.succ p.castSucc (rename m.succAbove A'),
                by linear_combination hcross_sm⟩
            have hBs_m : (rename p.succ.succAbove B').degreeOf m = 0 :=
              Nat.eq_zero_of_le_zero ((degreeOf_dvd_le_pb m hB'm hB_dvd).trans_eq hmB_deg)
            have := MvPolynomial.degreeOf_rename_of_injective Fin.succAbove_right_injective
              (f := p.succ.succAbove) (p := B') i
            rw [← this]; exact hBs_m
        exact ⟨hAi0, hBi0⟩
      refine eq_neg_C_mul_of_three_slots_wronskian_zero_multiaffine hA'MA hB'MA hA'diag hB'diag
        (S := Finset.univ.erase p) (by rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin])
        fun q hq ↦ ?_
      have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
      rw [pderiv_eq_zero_of_degreeOf_zero_pb (hdeg_other q hqp).1,
        pderiv_eq_zero_of_degreeOf_zero_pb (hdeg_other q hqp).2, zero_mul, mul_zero]
    · -- Case 3: `|H.vars| ≥ 2` and `∀ p, ¬ H ∣ X p.succ - X p.castSucc`!
      push Not at h1var hadj
      -- For every slot `p`, if `Δ_p := pderiv p A' * B' - A' * pderiv p B' ≠ 0`, then `H` is free of BOTH `p.castSucc` and `p.succ`!
      have hfree_of_delta_ne (p : Fin 4) (hΔ : pderiv p A' * B' - A' * pderiv p B' ≠ 0) :
          H.degreeOf p.castSucc = 0 ∧ H.degreeOf p.succ = 0 := by
        have hc := hH_cross' p.castSucc p.succ
        rw [faceCross_adj_eq_sub_mul_wronskian_pb hA'MA hB'MA p] at hc
        have hHdvd : H ∣ rename p.castSucc.succAbove (pderiv p A' * B' - A' * pderiv p B') :=
          (hH_prime.dvd_or_dvd hc).resolve_left (hadj p)
        have hren_ne : rename p.castSucc.succAbove (pderiv p A' * B' - A' * pderiv p B') ≠ 0 :=
          fun h0 ↦ hΔ (MvPolynomial.rename_injective p.castSucc.succAbove Fin.succAbove_right_injective
            (h0.trans (map_zero _).symm))
        have hdeg_cs : (rename p.castSucc.succAbove (pderiv p A' * B' - A' * pderiv p B')).degreeOf p.castSucc = 0 :=
          degreeOf_rename_succAbove_self_pb p.castSucc _
        have hdeg_sc : (rename p.castSucc.succAbove (pderiv p A' * B' - A' * pderiv p B')).degreeOf p.succ = 0 := by
          rw [← fin4_castSucc_succAbove_self_pb p, MvPolynomial.degreeOf_rename_of_injective Fin.succAbove_right_injective]
          exact degreeOf_wronskian_self_zero_pb hA'MA hB'MA p
        exact ⟨Nat.eq_zero_of_le_zero ((degreeOf_dvd_le_pb p.castSucc hren_ne hHdvd).trans_eq hdeg_cs),
               Nat.eq_zero_of_le_zero ((degreeOf_dvd_le_pb p.succ hren_ne hHdvd).trans_eq hdeg_sc)⟩
      -- Count how many slots have `Δ_p ≠ 0` by checking all 4 slots `{0, 1, 2, 3}`!
      by_cases h0 : pderiv (0 : Fin 4) A' * B' - A' * pderiv (0 : Fin 4) B' = 0
      · by_cases h1 : pderiv (1 : Fin 4) A' * B' - A' * pderiv (1 : Fin 4) B' = 0
        · by_cases h2 : pderiv (2 : Fin 4) A' * B' - A' * pderiv (2 : Fin 4) B' = 0
          · refine eq_neg_C_mul_of_three_slots_wronskian_zero_multiaffine hA'MA hB'MA hA'diag hB'diag
              (S := {0, 1, 2}) (by decide) fun p hp ↦ ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl
            · exact sub_eq_zero.mp h0
            · exact sub_eq_zero.mp h1
            · exact sub_eq_zero.mp h2
          · by_cases h3 : pderiv (3 : Fin 4) A' * B' - A' * pderiv (3 : Fin 4) B' = 0
            · refine eq_neg_C_mul_of_three_slots_wronskian_zero_multiaffine hA'MA hB'MA hA'diag hB'diag
                (S := {0, 1, 3}) (by decide) fun p hp ↦ ?_
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | rfl
              · exact sub_eq_zero.mp h0
              · exact sub_eq_zero.mp h1
              · exact sub_eq_zero.mp h3
            · -- `Δ_0 = Δ_1 = 0`, `Δ_2 ≠ 0`, `Δ_3 ≠ 0` ⇒ `H` is free of `{2, 3, 4}`, while `F_{3, 4}` is free of `{0, 1}`!
              exfalso
              have hf2 := hfree_of_delta_ne 2 h2
              have hf3 := hfree_of_delta_ne 3 h3
              have hd0 := degreeOf_eq_zero_of_relPrime_wronskian_multiaffine_pb hA'_ne hcop (hA'MA 0) (hB'MA 0) (sub_eq_zero.mp h0)
              have hd1 := degreeOf_eq_zero_of_relPrime_wronskian_multiaffine_pb hA'_ne hcop (hA'MA 1) (hB'MA 1) (sub_eq_zero.mp h1)
              have hF34_deg0 (j : Fin 5) (hj : j = 0 ∨ j = 1) :
                  (rename (3 : Fin 5).succAbove A' * rename (4 : Fin 5).succAbove B' -
                    rename (4 : Fin 5).succAbove A' * rename (3 : Fin 5).succAbove B').degreeOf j = 0 := by
                have hren0 (m : Fin 5) (hm : m = 3 ∨ m = 4) (f : MvPolynomial (Fin 4) K)
                    (hf0 : f.degreeOf 0 = 0) (hf1 : f.degreeOf 1 = 0) :
                    (rename m.succAbove f).degreeOf j = 0 := by
                  rcases hm with rfl | rfl <;> rcases hj with rfl | rfl
                  · rw [show (0 : Fin 5) = (3 : Fin 5).succAbove 0 by decide,
                      MvPolynomial.degreeOf_rename_of_injective Fin.succAbove_right_injective]; exact hf0
                  · rw [show (1 : Fin 5) = (3 : Fin 5).succAbove 1 by decide,
                      MvPolynomial.degreeOf_rename_of_injective Fin.succAbove_right_injective]; exact hf1
                  · rw [show (0 : Fin 5) = (4 : Fin 5).succAbove 0 by decide,
                      MvPolynomial.degreeOf_rename_of_injective Fin.succAbove_right_injective]; exact hf0
                  · rw [show (1 : Fin 5) = (4 : Fin 5).succAbove 1 by decide,
                      MvPolynomial.degreeOf_rename_of_injective Fin.succAbove_right_injective]; exact hf1
                have hs := degreeOf_sub_le j
                  (rename (3 : Fin 5).succAbove A' * rename (4 : Fin 5).succAbove B')
                  (rename (4 : Fin 5).succAbove A' * rename (3 : Fin 5).succAbove B')
                have hm1 := degreeOf_mul_le j (rename (3 : Fin 5).succAbove A') (rename (4 : Fin 5).succAbove B')
                have hm2 := degreeOf_mul_le j (rename (4 : Fin 5).succAbove A') (rename (3 : Fin 5).succAbove B')
                rw [hren0 3 (Or.inl rfl) A' hd0.1 hd1.1, hren0 4 (Or.inr rfl) B' hd0.2 hd1.2] at hm1
                rw [hren0 4 (Or.inr rfl) A' hd0.1 hd1.1, hren0 3 (Or.inl rfl) B' hd0.2 hd1.2] at hm2
                omega
              have hF34_ne : rename (3 : Fin 5).succAbove A' * rename (4 : Fin 5).succAbove B' -
                  rename (4 : Fin 5).succAbove A' * rename (3 : Fin 5).succAbove B' ≠ 0 := by
                rw [show (3 : Fin 5) = (3 : Fin 4).castSucc by decide,
                  show (4 : Fin 5) = (3 : Fin 4).succ by decide,
                  faceCross_adj_eq_sub_mul_wronskian_pb hA'MA hB'MA 3]
                refine mul_ne_zero (fun hsub ↦ ?_) (fun hren ↦ h3 (MvPolynomial.rename_injective _
                  Fin.succAbove_right_injective (hren.trans (map_zero _).symm)))
                have hev := congrArg (MvPolynomial.eval (fun j : Fin 5 ↦ if j = 4 then (1 : K) else 0)) hsub
                simp [show (3 : Fin 4).succ = 4 by decide, show (3 : Fin 4).castSucc = 3 by decide] at hev
              have hH0 : H.degreeOf 0 = 0 :=
                Nat.eq_zero_of_le_zero ((degreeOf_dvd_le_pb 0 hF34_ne (hH_cross' 3 4)).trans_eq (hF34_deg0 0 (Or.inl rfl)))
              obtain ⟨j, hj, hj_ne⟩ := h1var 1
              fin_cases j
              · exact hj_ne hH0
              · exact absurd rfl hj
              · exact hj_ne hf2.1
              · exact hj_ne hf2.2
              · exact hj_ne hf3.2
        · by_cases h2 : pderiv (2 : Fin 4) A' * B' - A' * pderiv (2 : Fin 4) B' = 0
          · by_cases h3 : pderiv (3 : Fin 4) A' * B' - A' * pderiv (3 : Fin 4) B' = 0
            · refine eq_neg_C_mul_of_three_slots_wronskian_zero_multiaffine hA'MA hB'MA hA'diag hB'diag
                (S := {0, 2, 3}) (by decide) fun p hp ↦ ?_
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | rfl
              · exact sub_eq_zero.mp h0
              · exact sub_eq_zero.mp h2
              · exact sub_eq_zero.mp h3
            · -- `Δ_1 ≠ 0, Δ_3 ≠ 0` ⇒ `H` is free of `{1, 2, 3, 4}`, contradicting `h1var 0`!
              exfalso
              have hf1 := hfree_of_delta_ne 1 h1
              have hf3 := hfree_of_delta_ne 3 h3
              obtain ⟨j, hj, hj_ne⟩ := h1var 0
              fin_cases j
              · exact absurd rfl hj
              · exact hj_ne hf1.1
              · exact hj_ne hf1.2
              · exact hj_ne hf3.1
              · exact hj_ne hf3.2
          · -- `Δ_0 = 0, Δ_1 ≠ 0, Δ_2 ≠ 0`: if `Δ_3 ≠ 0`, `H` free of `{1,2,3,4}`; else `Δ_0 = Δ_3 = 0` (`W = {0, 4}`)!
            by_cases h3 : pderiv (3 : Fin 4) A' * B' - A' * pderiv (3 : Fin 4) B' = 0
            · -- `Δ_0 = Δ_3 = 0, Δ_1 ≠ 0, Δ_2 ≠ 0` ⇒ `H` free of `{1, 2, 3}`, `F_{0, 4}` free of `{0, 4}` ⇒ `F_{0, 4} = 0`!
              have hf1 := hfree_of_delta_ne 1 h1
              have hf2 := hfree_of_delta_ne 2 h2
              have hd0 := degreeOf_eq_zero_of_relPrime_wronskian_multiaffine_pb hA'_ne hcop (hA'MA 0) (hB'MA 0) (sub_eq_zero.mp h0)
              have hd3 := degreeOf_eq_zero_of_relPrime_wronskian_multiaffine_pb hA'_ne hcop (hA'MA 3) (hB'MA 3) (sub_eq_zero.mp h3)
              have hF04_deg (j : Fin 5) (hj : j = 0 ∨ j = 4) :
                  (rename (0 : Fin 5).succAbove A' * rename (4 : Fin 5).succAbove B' -
                    rename (4 : Fin 5).succAbove A' * rename (0 : Fin 5).succAbove B').degreeOf j = 0 := by
                have hren0 (m : Fin 5) (hm : m = 0 ∨ m = 4) (f : MvPolynomial (Fin 4) K)
                    (hf0 : f.degreeOf 0 = 0) (hf3 : f.degreeOf 3 = 0) :
                    (rename m.succAbove f).degreeOf j = 0 := by
                  rcases hm with rfl | rfl <;> rcases hj with rfl | rfl
                  · exact degreeOf_rename_succAbove_self_pb 0 f
                  · rw [show (4 : Fin 5) = (0 : Fin 5).succAbove 3 by decide,
                      MvPolynomial.degreeOf_rename_of_injective Fin.succAbove_right_injective]; exact hf3
                  · rw [show (0 : Fin 5) = (4 : Fin 5).succAbove 0 by decide,
                      MvPolynomial.degreeOf_rename_of_injective Fin.succAbove_right_injective]; exact hf0
                  · exact degreeOf_rename_succAbove_self_pb 4 f
                have hs := degreeOf_sub_le j
                  (rename (0 : Fin 5).succAbove A' * rename (4 : Fin 5).succAbove B')
                  (rename (4 : Fin 5).succAbove A' * rename (0 : Fin 5).succAbove B')
                have hm1 := degreeOf_mul_le j (rename (0 : Fin 5).succAbove A') (rename (4 : Fin 5).succAbove B')
                have hm2 := degreeOf_mul_le j (rename (4 : Fin 5).succAbove A') (rename (0 : Fin 5).succAbove B')
                rw [hren0 0 (Or.inl rfl) A' hd0.1 hd3.1, hren0 4 (Or.inr rfl) B' hd0.2 hd3.2] at hm1
                rw [hren0 4 (Or.inr rfl) A' hd0.1 hd3.1, hren0 0 (Or.inl rfl) B' hd0.2 hd3.2] at hm2
                omega
              have hF04_zero : rename (0 : Fin 5).succAbove A' * rename (4 : Fin 5).succAbove B' -
                  rename (4 : Fin 5).succAbove A' * rename (0 : Fin 5).succAbove B' = 0 := by
                by_contra hne
                have hH0 : H.degreeOf 0 = 0 :=
                  Nat.eq_zero_of_le_zero ((degreeOf_dvd_le_pb 0 hne (hH_cross' 0 4)).trans_eq (hF04_deg 0 (Or.inl rfl)))
                obtain ⟨j, hj, hj_ne⟩ := h1var 4
                fin_cases j
                · exact hj_ne hH0
                · exact hj_ne hf1.1
                · exact hj_ne hf1.2
                · exact hj_ne hf2.2
                · exact absurd rfl hj
              -- `F_{0, 4} = 0` ⇒ `rename 0.succAbove A' ∣ rename 4.succAbove A'` ⇒ `A'.degreeOf 2 = 0` (`3` not in `rename 4.succAbove A'` since `hd3.1 : A'.degreeOf 3 = 0`)!
              have hcop0 := isRelPrime_rename_succAbove_pb 0 hA'_ne hcop
              have hA4_ne : rename (4 : Fin 5).succAbove A' ≠ 0 := fun h0 ↦
                hA'_ne (MvPolynomial.rename_injective _ Fin.succAbove_right_injective (h0.trans (map_zero _).symm))
              have hA4_deg3 : (rename (4 : Fin 5).succAbove A').degreeOf 3 = 0 := by
                rw [show (3 : Fin 5) = (4 : Fin 5).succAbove 3 by decide,
                  MvPolynomial.degreeOf_rename_of_injective Fin.succAbove_right_injective]; exact hd3.1
              have hA0_dvd : rename (0 : Fin 5).succAbove A' ∣ rename (4 : Fin 5).succAbove A' :=
                hcop0.dvd_of_dvd_mul_right ⟨rename (4 : Fin 5).succAbove B', by linear_combination -hF04_zero⟩
              have hA'2 : A'.degreeOf 2 = 0 := by
                have h3 : (rename (0 : Fin 5).succAbove A').degreeOf 3 = 0 :=
                  Nat.eq_zero_of_le_zero ((degreeOf_dvd_le_pb 3 hA4_ne hA0_dvd).trans_eq hA4_deg3)
                rw [show (3 : Fin 5) = (0 : Fin 5).succAbove 2 by decide,
                  MvPolynomial.degreeOf_rename_of_injective Fin.succAbove_right_injective] at h3
                exact h3
              have hB'2 : B'.degreeOf 2 = 0 := by
                by_cases hB'0 : B' = 0
                · rw [hB'0, degreeOf_zero]
                · have hB4_ne : rename (4 : Fin 5).succAbove B' ≠ 0 := fun h0 ↦
                    hB'0 (MvPolynomial.rename_injective _ Fin.succAbove_right_injective (h0.trans (map_zero _).symm))
                  have hB4_deg3 : (rename (4 : Fin 5).succAbove B').degreeOf 3 = 0 := by
                    rw [show (3 : Fin 5) = (4 : Fin 5).succAbove 3 by decide,
                      MvPolynomial.degreeOf_rename_of_injective Fin.succAbove_right_injective]; exact hd3.2
                  have hB0_dvd : rename (0 : Fin 5).succAbove B' ∣ rename (4 : Fin 5).succAbove B' :=
                    hcop0.symm.dvd_of_dvd_mul_right ⟨rename (4 : Fin 5).succAbove A', by linear_combination hF04_zero⟩
                  have h3 : (rename (0 : Fin 5).succAbove B').degreeOf 3 = 0 :=
                    Nat.eq_zero_of_le_zero ((degreeOf_dvd_le_pb 3 hB4_ne hB0_dvd).trans_eq hB4_deg3)
                  rw [show (3 : Fin 5) = (0 : Fin 5).succAbove 2 by decide,
                    MvPolynomial.degreeOf_rename_of_injective Fin.succAbove_right_injective] at h3
                  exact h3
              exfalso; apply h2
              rw [pderiv_eq_zero_of_degreeOf_zero_pb hA'2, pderiv_eq_zero_of_degreeOf_zero_pb hB'2]
              ring
            · exfalso
              have hf1 := hfree_of_delta_ne 1 h1
              have hf3 := hfree_of_delta_ne 3 h3
              obtain ⟨j, hj, hj_ne⟩ := h1var 0
              fin_cases j
              · exact absurd rfl hj
              · exact hj_ne hf1.1
              · exact hj_ne hf1.2
              · exact hj_ne hf3.1
              · exact hj_ne hf3.2
      · -- `Δ_0 ≠ 0`: check `(Δ_1, Δ_2, Δ_3)`!
        by_cases h1 : pderiv (1 : Fin 4) A' * B' - A' * pderiv (1 : Fin 4) B' = 0
        · by_cases h2 : pderiv (2 : Fin 4) A' * B' - A' * pderiv (2 : Fin 4) B' = 0
          · by_cases h3 : pderiv (3 : Fin 4) A' * B' - A' * pderiv (3 : Fin 4) B' = 0
            · refine eq_neg_C_mul_of_three_slots_wronskian_zero_multiaffine hA'MA hB'MA hA'diag hB'diag
                (S := {1, 2, 3}) (by decide) fun p hp ↦ ?_
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | rfl
              · exact sub_eq_zero.mp h1
              · exact sub_eq_zero.mp h2
              · exact sub_eq_zero.mp h3
            · exfalso
              have hf0 := hfree_of_delta_ne 0 h0
              have hf3 := hfree_of_delta_ne 3 h3
              obtain ⟨j, hj, hj_ne⟩ := h1var 2
              fin_cases j
              · exact hj_ne hf0.1
              · exact hj_ne hf0.2
              · exact absurd rfl hj
              · exact hj_ne hf3.1
              · exact hj_ne hf3.2
          · exfalso
            have hf0 := hfree_of_delta_ne 0 h0
            have hf2 := hfree_of_delta_ne 2 h2
            obtain ⟨j, hj, hj_ne⟩ := h1var 4
            fin_cases j
            · exact hj_ne hf0.1
            · exact hj_ne hf0.2
            · exact hj_ne hf2.1
            · exact hj_ne hf2.2
            · exact absurd rfl hj
        · -- `Δ_0 ≠ 0, Δ_1 ≠ 0`!
          exfalso
          have hf0 := hfree_of_delta_ne 0 h0
          have hf1 := hfree_of_delta_ne 1 h1
          by_cases h2 : pderiv (2 : Fin 4) A' * B' - A' * pderiv (2 : Fin 4) B' = 0
          · by_cases h3 : pderiv (3 : Fin 4) A' * B' - A' * pderiv (3 : Fin 4) B' = 0
            · -- `Δ_2 = Δ_3 = 0`, `Δ_0 ≠ 0`, `Δ_1 ≠ 0` ⇒ `H` free of `{0, 1, 2}`, `F_{0, 1}` free of `{3, 4}`!
              have hd2 := degreeOf_eq_zero_of_relPrime_wronskian_multiaffine_pb hA'_ne hcop (hA'MA 2) (hB'MA 2) (sub_eq_zero.mp h2)
              have hd3 := degreeOf_eq_zero_of_relPrime_wronskian_multiaffine_pb hA'_ne hcop (hA'MA 3) (hB'MA 3) (sub_eq_zero.mp h3)
              have hF01_deg (j : Fin 5) (hj : j = 3 ∨ j = 4) :
                  (rename (0 : Fin 5).succAbove A' * rename (1 : Fin 5).succAbove B' -
                    rename (1 : Fin 5).succAbove A' * rename (0 : Fin 5).succAbove B').degreeOf j = 0 := by
                have hren0 (m : Fin 5) (hm : m = 0 ∨ m = 1) (f : MvPolynomial (Fin 4) K)
                    (hf2 : f.degreeOf 2 = 0) (hf3 : f.degreeOf 3 = 0) :
                    (rename m.succAbove f).degreeOf j = 0 := by
                  rcases hm with rfl | rfl <;> rcases hj with rfl | rfl
                  · rw [show (3 : Fin 5) = (0 : Fin 5).succAbove 2 by decide,
                      MvPolynomial.degreeOf_rename_of_injective Fin.succAbove_right_injective]; exact hf2
                  · rw [show (4 : Fin 5) = (0 : Fin 5).succAbove 3 by decide,
                      MvPolynomial.degreeOf_rename_of_injective Fin.succAbove_right_injective]; exact hf3
                  · rw [show (3 : Fin 5) = (1 : Fin 5).succAbove 2 by decide,
                      MvPolynomial.degreeOf_rename_of_injective Fin.succAbove_right_injective]; exact hf2
                  · rw [show (4 : Fin 5) = (1 : Fin 5).succAbove 3 by decide,
                      MvPolynomial.degreeOf_rename_of_injective Fin.succAbove_right_injective]; exact hf3
                have hs := degreeOf_sub_le j
                  (rename (0 : Fin 5).succAbove A' * rename (1 : Fin 5).succAbove B')
                  (rename (1 : Fin 5).succAbove A' * rename (0 : Fin 5).succAbove B')
                have hm1 := degreeOf_mul_le j (rename (0 : Fin 5).succAbove A') (rename (1 : Fin 5).succAbove B')
                have hm2 := degreeOf_mul_le j (rename (1 : Fin 5).succAbove A') (rename (0 : Fin 5).succAbove B')
                rw [hren0 0 (Or.inl rfl) A' hd2.1 hd3.1, hren0 1 (Or.inr rfl) B' hd2.2 hd3.2] at hm1
                rw [hren0 1 (Or.inr rfl) A' hd2.1 hd3.1, hren0 0 (Or.inl rfl) B' hd2.2 hd3.2] at hm2
                omega
              have hF01_ne : rename (0 : Fin 5).succAbove A' * rename (1 : Fin 5).succAbove B' -
                  rename (1 : Fin 5).succAbove A' * rename (0 : Fin 5).succAbove B' ≠ 0 := by
                rw [show (0 : Fin 5) = (0 : Fin 4).castSucc by decide,
                  show (1 : Fin 5) = (0 : Fin 4).succ by decide,
                  faceCross_adj_eq_sub_mul_wronskian_pb hA'MA hB'MA 0]
                refine mul_ne_zero (fun hsub ↦ ?_) (fun hren ↦ h0 (MvPolynomial.rename_injective _
                  Fin.succAbove_right_injective (hren.trans (map_zero _).symm)))
                have hev := congrArg (MvPolynomial.eval (fun j : Fin 5 ↦ if j = 1 then (1 : K) else 0)) hsub
                simp [show (0 : Fin 4).succ = 1 by decide, show (0 : Fin 4).castSucc = 0 by decide] at hev
              have hH3 : H.degreeOf 3 = 0 :=
                Nat.eq_zero_of_le_zero ((degreeOf_dvd_le_pb 3 hF01_ne (hH_cross' 0 1)).trans_eq (hF01_deg 3 (Or.inl rfl)))
              obtain ⟨j, hj, hj_ne⟩ := h1var 4
              fin_cases j
              · exact hj_ne hf0.1
              · exact hj_ne hf0.2
              · exact hj_ne hf1.2
              · exact hj_ne hH3
              · exact absurd rfl hj
            · have hf3 := hfree_of_delta_ne 3 h3
              obtain ⟨j, hj, hj_ne⟩ := h1var 2
              fin_cases j
              · exact hj_ne hf0.1
              · exact hj_ne hf0.2
              · exact absurd rfl hj
              · exact hj_ne hf3.1
              · exact hj_ne hf3.2
          · have hf2 := hfree_of_delta_ne 2 h2
            obtain ⟨j, hj, hj_ne⟩ := h1var 4
            fin_cases j
            · exact hj_ne hf0.1
            · exact hj_ne hf0.2
            · exact hj_ne hf2.1
            · exact hj_ne hf2.2
            · exact absurd rfl hj

/-! ### Section 4: Multiaffine 3-Face Vanishing Lemma & Theorem Q (`[v^2] D_r = 0`) -/

/-- **Multiaffine 3-Face Vanishing Lemma (arbitrary `[Field K]`):**
If a multiaffine polynomial `P : MvPolynomial (Fin 4) K` vanishes on the diagonal (`diagPoly4 P = 0`)
and is divisible by `X p - C τ` for at least 3 slots `p ∈ S`, then `P = 0`. -/
theorem eq_zero_of_three_slots_sub_C_dvd_of_diag_zero
    {P : MvPolynomial (Fin 4) K} (hPMA : ∀ p, P.degreeOf p ≤ 1)
    (hdiag : diagPoly4 P = 0) {τ : K}
    {S : Finset (Fin 4)} (hS : 3 ≤ S.card)
    (hdvd : ∀ p ∈ S, (X p - C τ) ∣ P) :
    P = 0 := by
  by_contra hPne
  obtain ⟨q₀, hq₀⟩ := exists_remaining_slot_pb hS
  let S₃ : Finset (Fin 4) := Finset.univ.erase q₀
  have hS₃_sub : ∀ p ∈ S₃, (X p - C τ) ∣ P := fun p hp ↦ hdvd p (hq₀ p (Finset.mem_erase.mp hp).1)
  -- Since the 3 linear factors `X p - C τ` (`p ∈ S₃`) are pairwise non-associated primes, their product divides `P`!
  have hprod_dvd : (∏ p ∈ S₃, (X p - C τ : MvPolynomial (Fin 4) K)) ∣ P := by
    have hgen : ∀ T : Finset (Fin 4), (∀ p ∈ T, (X p - C τ) ∣ P) →
        (∏ p ∈ T, (X p - C τ : MvPolynomial (Fin 4) K)) ∣ P := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.prod_insert ha]
        obtain ⟨Q, hQ⟩ := ih (fun p hp ↦ hT p (Finset.mem_insert_of_mem hp))
        have ha_prime : Prime (X a - C τ : MvPolynomial (Fin 4) K) := by
          have ha_irr : Irreducible (X a - C τ : MvPolynomial (Fin 4) K) := by
            refine ⟨fun hu ↦ ?_, fun u v huv ↦ ?_⟩
            · have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 4 ↦ τ)) (rfl : (X a - C τ : MvPolynomial (Fin 4) K) = X a - C τ)
              have : MvPolynomial.eval (fun _ : Fin 4 ↦ τ) (X a - C τ) = 0 := by simp
              exact (hu.map (MvPolynomial.eval (fun _ : Fin 4 ↦ τ))).ne_zero this
            · have hne_uv : u * v ≠ 0 := by
                rw [← huv]; intro h0
                have := congrArg (MvPolynomial.eval (fun _ : Fin 4 ↦ τ + 1)) h0; simp at this
              have hdeg1 : (X a - C τ : MvPolynomial (Fin 4) K).degreeOf a = 1 :=
                degreeOf_X_sub_C_pb a τ
              have hsum : u.degreeOf a + v.degreeOf a = 1 := by
                rw [← MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul hne_uv)
                  (right_ne_zero_of_mul hne_uv), ← huv, hdeg1]
              rcases (show u.degreeOf a = 0 ∨ v.degreeOf a = 0 by omega) with hu0 | hv0
              · left
                have hpd := congrArg (pderiv a) huv
                rw [map_sub, pderiv_X, Pi.single_eq_same, pderiv_C, sub_zero, pderiv_mul,
                  pderiv_eq_zero_of_degreeOf_zero_pb hu0, zero_mul, zero_add] at hpd
                exact isUnit_of_dvd_one ⟨pderiv a v, hpd⟩
              · right
                have hpd := congrArg (pderiv a) huv
                rw [map_sub, pderiv_X, Pi.single_eq_same, pderiv_C, sub_zero, pderiv_mul,
                  pderiv_eq_zero_of_degreeOf_zero_pb hv0, mul_zero, add_zero] at hpd
                exact isUnit_of_dvd_one ⟨pderiv a u, by rw [mul_comm]; exact hpd⟩
          exact UniqueFactorizationMonoid.irreducible_iff_prime.mp ha_irr
        have hnot_prod : ¬ (X a - C τ) ∣ ∏ p ∈ T, (X p - C τ : MvPolynomial (Fin 4) K) := by
          intro hdp
          have hdeg_T : (∏ p ∈ T, (X p - C τ : MvPolynomial (Fin 4) K)).degreeOf a = 0 := by
            clear hT ih Q hQ hdp
            induction T using Finset.induction_on with
            | empty => simp
            | @insert b T' hb ihT =>
              rw [Finset.prod_insert hb]
              have hm := degreeOf_mul_le a (X b - C τ : MvPolynomial (Fin 4) K)
                (∏ p ∈ T', (X p - C τ : MvPolynomial (Fin 4) K))
              have hba : b ≠ a := fun h ↦ ha (h ▸ Finset.mem_insert_self b T')
              have hs := degreeOf_sub_le a (X b : MvPolynomial (Fin 4) K) (C τ)
              rw [MvPolynomial.degreeOf_X_of_ne hba.symm, MvPolynomial.degreeOf_C] at hs
              have hih := ihT (fun h ↦ ha (Finset.mem_insert_of_mem h))
              omega
          have hT_ne : (∏ p ∈ T, (X p - C τ : MvPolynomial (Fin 4) K)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun p _ h0 ↦ by
              have := congrArg (MvPolynomial.eval (fun _ : Fin 4 ↦ τ + 1)) h0; simp at this
          have hle := degreeOf_dvd_le_pb a hT_ne hdp
          have hdeg1 := degreeOf_X_sub_C_pb a τ
          omega
        have haQ : (X a - C τ) ∣ Q :=
          (ha_prime.dvd_or_dvd (hQ ▸ hT a (Finset.mem_insert_self a T))).resolve_left hnot_prod
        obtain ⟨Q', rfl⟩ := haQ
        exact ⟨Q', by rw [hQ]; ring⟩
    exact hgen S₃ hS₃_sub
  obtain ⟨Q, hQ⟩ := hprod_dvd
  have hQne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hPne)
  -- Every `p ∈ S₃` has `Q.degreeOf p = 0` (since `(X p - C τ)` already uses degree 1 of `p`, and `P` is multiaffine!).
  have hQdeg (p : Fin 4) (hp : p ≠ q₀) : Q.degreeOf p = 0 := by
    have hpS₃ : p ∈ S₃ := Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩
    have hsplit : (∏ j ∈ S₃, (X j - C τ : MvPolynomial (Fin 4) K)) =
        (X p - C τ) * ∏ j ∈ S₃.erase p, (X j - C τ) := (Finset.mul_prod_erase S₃ _ hpS₃).symm
    rw [hsplit, mul_assoc] at hQ
    let R := (∏ j ∈ S₃.erase p, (X j - C τ : MvPolynomial (Fin 4) K)) * Q
    have hRne : R ≠ 0 := right_ne_zero_of_mul (hQ ▸ hPne)
    have hlin_ne : (X p - C τ : MvPolynomial (Fin 4) K) ≠ 0 := fun h0 ↦ by
      have := congrArg (MvPolynomial.eval (fun _ : Fin 4 ↦ τ + 1)) h0; simp at this
    have hdeg_lin : (X p - C τ : MvPolynomial (Fin 4) K).degreeOf p = 1 :=
      degreeOf_X_sub_C_pb p τ
    have hP_sum : P.degreeOf p = 1 + R.degreeOf p := by
      rw [hQ, MvPolynomial.degreeOf_mul_eq hlin_ne hRne, hdeg_lin]
    have hR0 : R.degreeOf p = 0 := by have := hPMA p; omega
    exact Nat.eq_zero_of_le_zero ((degreeOf_dvd_le_pb p hRne (dvd_mul_left Q _)).trans_eq hR0)
  -- `diagPoly4 P = (X - C τ)^3 * diagPoly4 Q = 0` ⇒ `diagPoly4 Q = 0` ⇒ `Q = 0`, contradiction!
  have hdiagQ : diagPoly4 Q = 0 := by
    have h1 : (∏ _ ∈ S₃, (Polynomial.X - Polynomial.C τ : Polynomial K)) * diagPoly4 Q = 0 := by
      have hev := congrArg diagPoly4 hQ
      rw [hdiag, diagPoly4, map_mul, map_prod] at hev
      simp only [map_sub, aeval_X, aeval_C] at hev
      exact hev.symm
    have hprod_ne : (∏ _ ∈ S₃, (Polynomial.X - Polynomial.C τ : Polynomial K)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero τ
    exact (mul_eq_zero.mp h1).resolve_left hprod_ne
  exact hQne (eq_zero_of_diagPoly4_eq_zero_of_one_var_pb hQdeg hdiagQ)

/-! #### Theorem Q: Universal `[v^2] D_r = 0` Multiaffine Discriminant Theorem -/

private theorem coeff_eq_zero_of_homogPartBT_lt_pb {σ : Type*} [DecidableEq σ]
    {F : MvPolynomial σ K} {r : ℕ} (hF : ∀ k < r, homogPartBT k F = 0)
    {m : σ →₀ ℕ} (hm : m.sum (fun _ e ↦ e) < r) : F.coeff m = 0 := by
  have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff m) (hF (m.sum fun _ e ↦ e) hm)
  rw [coeff_homogPartBT, if_pos rfl, MvPolynomial.coeff_zero] at hc
  exact hc

private theorem homogPartBT_lt_of_coeff_eq_zero_pb {σ : Type*} [DecidableEq σ]
    {F : MvPolynomial σ K} {r : ℕ}
    (hF : ∀ m : σ →₀ ℕ, m.sum (fun _ e ↦ e) < r → F.coeff m = 0) :
    ∀ k < r, homogPartBT k F = 0 := by
  intro k hk; ext m
  rw [coeff_homogPartBT, MvPolynomial.coeff_zero]
  split_ifs with hm
  · exact hF m (hm ▸ hk)
  · rfl

private theorem homogPartBT_add_lt_pb {σ : Type*} [DecidableEq σ]
    {F G : MvPolynomial σ K} {r : ℕ}
    (hF : ∀ k < r, homogPartBT k F = 0) (hG : ∀ k < r, homogPartBT k G = 0) :
    ∀ k < r, homogPartBT k (F + G) = 0 :=
  homogPartBT_lt_of_coeff_eq_zero_pb fun m hm ↦ by
    rw [MvPolynomial.coeff_add, coeff_eq_zero_of_homogPartBT_lt_pb hF hm,
      coeff_eq_zero_of_homogPartBT_lt_pb hG hm, add_zero]

private theorem homogPartBT_sub_lt_pb {σ : Type*} [DecidableEq σ]
    {F G : MvPolynomial σ K} {r : ℕ}
    (hF : ∀ k < r, homogPartBT k F = 0) (hG : ∀ k < r, homogPartBT k G = 0) :
    ∀ k < r, homogPartBT k (F - G) = 0 :=
  homogPartBT_lt_of_coeff_eq_zero_pb fun m hm ↦ by
    rw [MvPolynomial.coeff_sub, coeff_eq_zero_of_homogPartBT_lt_pb hF hm,
      coeff_eq_zero_of_homogPartBT_lt_pb hG hm, sub_zero]

private theorem homogPartBT_mul_left_lt_pb {σ : Type*} [DecidableEq σ]
    (A : MvPolynomial σ K) {F : MvPolynomial σ K} {r : ℕ}
    (hF : ∀ k < r, homogPartBT k F = 0) :
    ∀ k < r, homogPartBT k (A * F) = 0 := by
  classical
  refine homogPartBT_lt_of_coeff_eq_zero_pb fun m hm ↦ ?_
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  have hsum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
  have hle : ab.2.sum (fun _ e ↦ e) ≤ m.sum (fun _ e ↦ e) := by
    rw [← hsum, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; omega
  rw [coeff_eq_zero_of_homogPartBT_lt_pb hF (lt_of_le_of_lt hle hm), mul_zero]

private theorem homogPartBT_mul_cancel_unit_pb {σ : Type*} [DecidableEq σ]
    {U F : MvPolynomial σ K} {r : ℕ}
    (hU : MvPolynomial.eval 0 U ≠ 0) (hUF : ∀ k < r, homogPartBT k (U * F) = 0) :
    ∀ k < r, homogPartBT k F = 0 := by
  classical
  have hU0 : U.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero_pb]
  have hstrong : ∀ k, k < r → homogPartBT k F = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkr
      ext m
      rw [coeff_homogPartBT, MvPolynomial.coeff_zero]
      split_ifs with hm
      · have hmul := coeff_eq_zero_of_homogPartBT_lt_pb hUF (hm ▸ hkr)
        rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (0, m)] at hmul
        · exact (mul_eq_zero.mp hmul).resolve_left hU0
        · intro ab hab hne
          have hsum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
          have hab1_ne : ab.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by simpa [h0] using hsum))
          have hpos1 : 0 < ab.1.sum (fun _ e ↦ e) := by
            by_contra h0; push Not at h0
            have hz : ab.1.sum (fun _ e ↦ e) = 0 := Nat.eq_zero_of_le_zero h0
            apply hab1_ne; ext j
            by_contra hne0
            have hle : ab.1 j ≤ ab.1.sum (fun _ e ↦ e) :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne0)
            have hlt : ab.1 j = 0 := by omega
            exact hne0 hlt
          have hlt2 : ab.2.sum (fun _ e ↦ e) < k := by
            have htot : ab.1.sum (fun _ e ↦ e) + ab.2.sum (fun _ e ↦ e) = k := by
              rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hsum, hm]
            omega
          have hc2 := congrArg (fun p : MvPolynomial σ K ↦ p.coeff ab.2)
            (ih (ab.2.sum fun _ e ↦ e) hlt2 (by omega))
          rw [coeff_homogPartBT, if_pos rfl, MvPolynomial.coeff_zero, Finsupp.zero_apply] at hc2
          rw [hc2, mul_zero]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add m)) h
      · rfl
  exact hstrong

private theorem coeff_quad_in_v_pb {σ : Type*} [DecidableEq σ] (v : σ)
    {P₀ P₁ P₂ : MvPolynomial σ K}
    (h0 : P₀.degreeOf v = 0) (h1 : P₁.degreeOf v = 0) (h2 : P₂.degreeOf v = 0)
    (m : σ →₀ ℕ) :
    (P₀ + X v * P₁ + (X v) ^ 2 * P₂).coeff m =
      if m v = 0 then P₀.coeff m
      else if m v = 1 then P₁.coeff (m - Finsupp.single v 1)
      else if m v = 2 then P₂.coeff (m - Finsupp.single v 2)
      else 0 := by
  have hc_deg0 (F : MvPolynomial σ K) (hF : F.degreeOf v = 0) (s : σ →₀ ℕ) (hs : s v ≠ 0) :
      F.coeff s = 0 := by
    by_contra hnz
    have hle : s v ≤ F.degreeOf v := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun u : σ →₀ ℕ ↦ u v) (MvPolynomial.mem_support_iff.mpr hnz)
    omega
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_X_mul',
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
  by_cases hm0 : m v = 0
  · have hns1 : v ∉ m.support := Finsupp.notMem_support_iff.mpr hm0
    have hns2 : ¬ Finsupp.single v 2 ≤ m := fun hle ↦ by have := hle v; simp [hm0] at this
    simp [hm0, hns1, hns2]
  · by_cases hm1 : m v = 1
    · have hs1 : v ∈ m.support := Finsupp.mem_support_iff.mpr hm0
      have hns2 : ¬ Finsupp.single v 2 ≤ m := fun hle ↦ by have := hle v; simp [hm1] at this
      simp [hm0, hm1, hs1, hns2, hc_deg0 P₀ h0 m hm0]
    · by_cases hm2 : m v = 2
      · have hs1 : v ∈ m.support := Finsupp.mem_support_iff.mpr hm0
        have hs2 : Finsupp.single v 2 ≤ m := fun j ↦ by
          by_cases hj : j = v
          · subst hj; simp [hm2]
          · rw [Finsupp.single_eq_of_ne hj]; exact Nat.zero_le _
        have hsub1_ne : ((m - Finsupp.single v 1 : σ →₀ ℕ) v) ≠ 0 := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        simp [hm0, hm1, hm2, hs1, hs2, hc_deg0 P₀ h0 m hm0, hc_deg0 P₁ h1 _ hsub1_ne]
      · have hsub1_ne : ((m - Finsupp.single v 1 : σ →₀ ℕ) v) ≠ 0 := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        have hsub2_ne : ((m - Finsupp.single v 2 : σ →₀ ℕ) v) ≠ 0 := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        simp only [hm0, hm1, hm2, ↓reduceIte, hc_deg0 P₀ h0 m hm0, zero_add]
        split_ifs <;> simp [hc_deg0 P₁ h1 _ hsub1_ne, hc_deg0 P₂ h2 _ hsub2_ne]

/-- **Theorem Q (`C10` form, arbitrary `[Field K]`):**
If `C11, C10, C01, C00 : MvPolynomial σ K` are multiaffine in `v` with `eval 0 C11 ≠ 0`,
`D := C11 * C00 - C10 * C01` vanishes to order `< r`, and `C10 - C11 * H` vanishes to order `< r`
for some `v`-free polynomial `H`, then `(homogPartBT r D).degreeOf v ≤ 1` (i.e. `[v^2] D_r = 0`). -/
theorem degreeOf_homogPartBT_disc_le_one_of_C10 {σ : Type*} [DecidableEq σ] (v : σ) {r : ℕ}
    {C11 C10 C01 C00 H : MvPolynomial σ K}
    (h11 : C11.degreeOf v ≤ 1) (h10 : C10.degreeOf v ≤ 1)
    (h01 : C01.degreeOf v ≤ 1) (h00 : C00.degreeOf v ≤ 1)
    (hH : H.degreeOf v = 0)
    (hα : MvPolynomial.eval 0 C11 ≠ 0)
    (hD : ∀ k < r, homogPartBT k (C11 * C00 - C10 * C01) = 0)
    (hC10 : ∀ k < r, homogPartBT k (C10 - C11 * H) = 0) :
    (homogPartBT r (C11 * C00 - C10 * C01)).degreeOf v ≤ 1 := by
  set U := killVarBT v C11; set V := pderiv v C11
  set P := killVarBT v C10; set Q₁ := pderiv v C10
  set X₀ := killVarBT v C01; set Y₀ := pderiv v C01
  set A₀ := killVarBT v C00; set B₀ := pderiv v C00
  have hU : U.degreeOf v = 0 := degreeOf_killVarBT_self v C11
  have hV : V.degreeOf v = 0 := degreeOf_pderiv_self_eq_zero_bt h11
  have hP : P.degreeOf v = 0 := degreeOf_killVarBT_self v C10
  have hQ1 : Q₁.degreeOf v = 0 := degreeOf_pderiv_self_eq_zero_bt h10
  have hX0 : X₀.degreeOf v = 0 := degreeOf_killVarBT_self v C01
  have hY0 : Y₀.degreeOf v = 0 := degreeOf_pderiv_self_eq_zero_bt h01
  have hA0 : A₀.degreeOf v = 0 := degreeOf_killVarBT_self v C00
  have hB0 : B₀.degreeOf v = 0 := degreeOf_pderiv_self_eq_zero_bt h00
  have hU_ev0 : MvPolynomial.eval 0 U ≠ 0 := by
    rwa [show U = killVarBT v C11 from rfl, eval_killVarBT, show update (0 : σ → K) v 0 = 0 by
      funext j; by_cases hj : j = v <;> simp [hj]]
  have hmul0 (f g : MvPolynomial σ K) (hf : f.degreeOf v = 0) (hg : g.degreeOf v = 0) :
      (f * g).degreeOf v = 0 := by have := degreeOf_mul_le v f g; omega
  have hsub0 (f g : MvPolynomial σ K) (hf : f.degreeOf v = 0) (hg : g.degreeOf v = 0) :
      (f - g).degreeOf v = 0 := by have := degreeOf_sub_le v f g; omega
  have hadd0 (f g : MvPolynomial σ K) (hf : f.degreeOf v = 0) (hg : g.degreeOf v = 0) :
      (f + g).degreeOf v = 0 := by have := degreeOf_add_le v f g; omega
  -- Step 1: Decompose `C10 - C11 * H = (P - U * H) + X v * (Q₁ - V * H)`.
  have hC10_dec : C10 - C11 * H = (P - U * H) + X v * (Q₁ - V * H) + (X v) ^ 2 * 0 := by
    conv_lhs => rw [eq_killVarBT_add_X_mul_pderiv h10, eq_killVarBT_add_X_mul_pderiv h11]
    ring
  have hPUH : ∀ k < r, homogPartBT k (P - U * H) = 0 :=
    homogPartBT_lt_of_coeff_eq_zero_pb fun m hm ↦ by
      by_cases hmv : m v = 0
      · have hc := coeff_eq_zero_of_homogPartBT_lt_pb hC10 hm
        rw [hC10_dec, coeff_quad_in_v_pb v (hsub0 P (U * H) hP (hmul0 U H hU hH))
          (hsub0 Q₁ (V * H) hQ1 (hmul0 V H hV hH)) (degreeOf_zero v) m, if_pos hmv] at hc
        exact hc
      · by_contra hnz
        have hle : m v ≤ (P - U * H).degreeOf v := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s v) (MvPolynomial.mem_support_iff.mpr hnz)
        have := hsub0 P (U * H) hP (hmul0 U H hU hH); omega
  have hQVH : ∀ k < r - 1, homogPartBT k (Q₁ - V * H) = 0 :=
    homogPartBT_lt_of_coeff_eq_zero_pb fun m hm ↦ by
      by_cases hmv : m v = 0
      · have hm' : (m + Finsupp.single v 1).sum (fun _ e ↦ e) < r := by
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]; omega
        have hc := coeff_eq_zero_of_homogPartBT_lt_pb hC10 hm'
        have hmv1 : ((m + Finsupp.single v 1 : σ →₀ ℕ) v) = 1 := by
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, hmv, zero_add]
        have hsub1 : m + Finsupp.single v 1 - Finsupp.single v 1 = m := by
          ext j; by_cases hj : j = v
          · subst hj; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]; omega
          · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hj,
              add_zero, Nat.sub_zero]
        rw [hC10_dec, coeff_quad_in_v_pb v (hsub0 P (U * H) hP (hmul0 U H hU hH))
          (hsub0 Q₁ (V * H) hQ1 (hmul0 V H hV hH)) (degreeOf_zero v),
          if_neg (by omega), if_pos hmv1, hsub1] at hc
        exact hc
      · by_contra hnz
        have hle : m v ≤ (Q₁ - V * H).degreeOf v := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s v) (MvPolynomial.mem_support_iff.mpr hnz)
        have := hsub0 Q₁ (V * H) hQ1 (hmul0 V H hV hH); omega
  -- Step 2: Decompose `D = D₀ + X v * D₁ + (X v)^2 * D₂`.
  set D₀ := U * A₀ - P * X₀
  set D₁ := U * B₀ + V * A₀ - P * Y₀ - Q₁ * X₀
  set D₂ := V * B₀ - Q₁ * Y₀
  have hD0_v : D₀.degreeOf v = 0 := hsub0 _ _ (hmul0 _ _ hU hA0) (hmul0 _ _ hP hX0)
  have hD1_v : D₁.degreeOf v = 0 :=
    hsub0 _ _ (hsub0 _ _ (hadd0 _ _ (hmul0 _ _ hU hB0) (hmul0 _ _ hV hA0)) (hmul0 _ _ hP hY0)) (hmul0 _ _ hQ1 hX0)
  have hD2_v : D₂.degreeOf v = 0 := hsub0 _ _ (hmul0 _ _ hV hB0) (hmul0 _ _ hQ1 hY0)
  have hD_dec : C11 * C00 - C10 * C01 = D₀ + X v * D₁ + (X v) ^ 2 * D₂ := by
    conv_lhs =>
      rw [eq_killVarBT_add_X_mul_pderiv h11, eq_killVarBT_add_X_mul_pderiv h00,
        eq_killVarBT_add_X_mul_pderiv h10, eq_killVarBT_add_X_mul_pderiv h01]
    dsimp only [D₀, D₁, D₂]; ring
  have hD0_ord : ∀ k < r, homogPartBT k D₀ = 0 :=
    homogPartBT_lt_of_coeff_eq_zero_pb fun m hm ↦ by
      by_cases hmv : m v = 0
      · have hc := coeff_eq_zero_of_homogPartBT_lt_pb hD hm
        rw [hD_dec, coeff_quad_in_v_pb v hD0_v hD1_v hD2_v m, if_pos hmv] at hc; exact hc
      · by_contra hnz
        have hle : m v ≤ D₀.degreeOf v := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s v) (MvPolynomial.mem_support_iff.mpr hnz)
        omega
  have hD1_ord : ∀ k < r - 1, homogPartBT k D₁ = 0 :=
    homogPartBT_lt_of_coeff_eq_zero_pb fun m hm ↦ by
      by_cases hmv : m v = 0
      · have hm' : (m + Finsupp.single v 1).sum (fun _ e ↦ e) < r := by
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]; omega
        have hc := coeff_eq_zero_of_homogPartBT_lt_pb hD hm'
        have hmv1 : ((m + Finsupp.single v 1 : σ →₀ ℕ) v) = 1 := by
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, hmv, zero_add]
        have hsub1 : m + Finsupp.single v 1 - Finsupp.single v 1 = m := by
          ext j; by_cases hj : j = v
          · subst hj; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]; omega
          · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hj,
              add_zero, Nat.sub_zero]
        rw [hD_dec, coeff_quad_in_v_pb v hD0_v hD1_v hD2_v, if_neg (by omega), if_pos hmv1, hsub1] at hc
        exact hc
      · by_contra hnz
        have hle : m v ≤ D₁.degreeOf v := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s v) (MvPolynomial.mem_support_iff.mpr hnz)
        omega
  -- Step 3: `A₀ - H * X₀ = O(r)` and `B₀ - H * Y₀ = O(r - 1)`.
  have hAHX : ∀ k < r, homogPartBT k (A₀ - H * X₀) = 0 := by
    refine homogPartBT_mul_cancel_unit_pb hU_ev0 ?_
    have heq : U * (A₀ - H * X₀) = D₀ + X₀ * (P - U * H) := by dsimp only [D₀]; ring
    rw [heq]
    exact homogPartBT_add_lt_pb hD0_ord (homogPartBT_mul_left_lt_pb X₀ hPUH)
  have hBHY : ∀ k < r - 1, homogPartBT k (B₀ - H * Y₀) = 0 := by
    refine homogPartBT_mul_cancel_unit_pb hU_ev0 ?_
    have heq : U * (B₀ - H * Y₀) =
        D₁ - V * (A₀ - H * X₀) + Y₀ * (P - U * H) + X₀ * (Q₁ - V * H) := by
      dsimp only [D₁]; ring
    rw [heq]
    exact homogPartBT_add_lt_pb
      (homogPartBT_add_lt_pb
        (homogPartBT_sub_lt_pb hD1_ord (homogPartBT_mul_left_lt_pb V (fun k hk ↦ hAHX k (by omega))))
        (homogPartBT_mul_left_lt_pb Y₀ (fun k hk ↦ hPUH k (by omega))))
      (homogPartBT_mul_left_lt_pb X₀ hQVH)
  -- Step 4: `D₂ = V * (B₀ - H * Y₀) - Y₀ * (Q₁ - V * H) = O(r - 1)` ⇒ `(homogPartBT r D).degreeOf v ≤ 1`!
  have hD2_ord : ∀ k < r - 1, homogPartBT k D₂ = 0 := by
    have heq : D₂ = V * (B₀ - H * Y₀) - Y₀ * (Q₁ - V * H) := by dsimp only [D₂]; ring
    rw [heq]
    exact homogPartBT_sub_lt_pb (homogPartBT_mul_left_lt_pb V hBHY) (homogPartBT_mul_left_lt_pb Y₀ hQVH)
  classical
  rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  intro m hm
  have hnz := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_homogPartBT] at hnz
  split_ifs at hnz with hsum
  · rw [hD_dec, coeff_quad_in_v_pb v hD0_v hD1_v hD2_v m] at hnz
    by_contra hgt; push Not at hgt
    have hm0 : m v ≠ 0 := by omega
    have hm1 : m v ≠ 1 := by omega
    simp only [hm0, hm1, ↓reduceIte] at hnz
    split_ifs at hnz with hm2
    · have hsub_lt : (m - Finsupp.single v 2).sum (fun _ e ↦ e) < r - 1 := by
        have hadd : m - Finsupp.single v 2 + Finsupp.single v 2 = m := by
          ext j; by_cases hj : j = v
          · subst hj; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj,
              Nat.sub_zero, add_zero]
        have htot : (m - Finsupp.single v 2).sum (fun _ e ↦ e) + 2 = r := by
          have := congrArg (fun f : σ →₀ ℕ ↦ f.sum fun _ e ↦ e) hadd
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl, hsum] at this
          exact this
        omega
      exact hnz (coeff_eq_zero_of_homogPartBT_lt_pb hD2_ord hsub_lt)
    · exact hnz rfl
  · exact absurd rfl hnz

/-- **Theorem Q (`C01` form, arbitrary `[Field K]`):** symmetric corollary swapping `C10 ↔ C01`. -/
theorem degreeOf_homogPartBT_disc_le_one_of_C01 {σ : Type*} [DecidableEq σ] (v : σ) {r : ℕ}
    {C11 C10 C01 C00 H : MvPolynomial σ K}
    (h11 : C11.degreeOf v ≤ 1) (h10 : C10.degreeOf v ≤ 1)
    (h01 : C01.degreeOf v ≤ 1) (h00 : C00.degreeOf v ≤ 1)
    (hH : H.degreeOf v = 0)
    (hα : MvPolynomial.eval 0 C11 ≠ 0)
    (hD : ∀ k < r, homogPartBT k (C11 * C00 - C10 * C01) = 0)
    (hC01 : ∀ k < r, homogPartBT k (C01 - C11 * H) = 0) :
    (homogPartBT r (C11 * C00 - C10 * C01)).degreeOf v ≤ 1 := by
  have heq : C11 * C00 - C10 * C01 = C11 * C00 - C01 * C10 := by ring
  rw [heq] at hD ⊢
  exact degreeOf_homogPartBT_disc_le_one_of_C10 v h11 h01 h10 h00 hH hα hD hC01

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
