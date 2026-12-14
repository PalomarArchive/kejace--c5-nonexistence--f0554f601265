module

public import IntegrableSystems.BHCC.GlobalO1LevelProp.FourFaceK2Blowup

/-!
# Case II of `k_up = 2`: `k₁ = 0 ∧ 1 ≤ k₂` (`FourFaceK2ZeroPos.lean`)

Zero `sorry`, zero `native_decide`, zero custom axioms!

Proves `fourFace_k2_zero_pos`: on Stage 2 (`isStage2 = true`), if `W₁` has trailing order `k₁ = 0`
(`coeff 0 ≠ 0`) while `W₂` has trailing order `k₂ ≥ 1` (`coeff j = 0` for `j < k₂`, `coeff k₂ ≠ 0`),
then `False`!

Mechanism: keep `u_0 = d_0, u_1 = d_1` as FREE constants (`m = 0` on `lower_0, lower_1, lower_2`),
and perturb `u_2 = rootSR 2 + d_2 ε^{k₂}, u_3 = rootSR 3 + d_3 ε^{k₂}` on `lower_3, lower_4`.
Compare `upper_2` (`(z_0(d_0), z_1(d_1), z_3(d_2), z_4(d_3))`) against `upper_3`
(`(z_0(d_0), z_1(d_1), z_2(d_0), z_4(d_3))`, completely independent of `d_2`!) at `d_2 = 1` vs `d_2 = 2`:
this forces `W₂(upper_2) = 0` on the unpinned 4-cube, contradicting `not_omegaZeroOnPin_empty`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelProp

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1LevelProp.PinComb

section FourFaceK2ZeroPos

variable {K : Type*} [Field K]

private lemma weight_insertNth_true_3 (v : Vertex 4) :
    Cube.weight (Fin.insertNth (3 : Fin 5) true v) = Cube.weight v + 1 := by
  revert v; decide

private lemma weight_insertNth_true_2 (v : Vertex 4) :
    Cube.weight (Fin.insertNth (2 : Fin 5) true v) = Cube.weight v + 1 := by
  revert v; decide

private lemma degreeOf_pderiv_le {σ : Type*} [DecidableEq σ] (Q : MvPolynomial σ K) (v w : σ) :
    (pderiv v Q).degreeOf w ≤ Q.degreeOf w := by
  rw [degreeOf_eq_sup]; refine Finset.sup_le fun d hd ↦ ?_
  have hm : d + Finsupp.single v 1 ∈ Q.support := by
    rw [mem_support_iff] at hd ⊢; rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
  have hle := monomial_le_degreeOf w hm; simp only [Finsupp.add_apply] at hle; omega

private lemma pderiv_eq_zero_of_deg0 {σ : Type*} [DecidableEq σ] {Q : MvPolynomial σ K}
    {i : σ} (h0 : Q.degreeOf i = 0) : pderiv i Q = 0 := by
  ext d; rw [coeff_pderiv, MvPolynomial.coeff_zero]
  by_cases hmem : d + Finsupp.single i 1 ∈ Q.support
  · exfalso; have hle := (monomial_le_degreeOf i hmem).trans h0.le
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  · simp [MvPolynomial.notMem_support_iff.mp hmem]

private lemma eval_aeval_poly_zp {σ : Type*} (f : σ → Polynomial K) (Q : MvPolynomial σ K) (x : K) :
    (aeval f Q).eval x = eval (fun i ↦ (f i).eval x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma mv_X_sub_C_ne_zero {n : ℕ} (i : Fin n) (c : K) :
    (X i - C c : MvPolynomial (Fin n) K) ≠ 0 := fun h0 ↦ by
  have := congrArg (eval (fun _ ↦ c + 1)) h0; simp at this

private lemma evalMv_num_eval0_den1 {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : σ → SmoothRat K) (Q : MvPolynomial σ K) (hd : (SmoothRat.evalMv f Q).den = 1) :
    (SmoothRat.evalMv f Q).num.eval 0 = eval (fun i ↦ (f i).val0) Q := by
  have h := SmoothRat.evalMv_val0 f Q
  unfold SmoothRat.val0 at h; rw [hd, Polynomial.eval_one, div_one] at h; exact h

private lemma eval_pderiv_topA_zp {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₀ x₁ x₂ : K) (y : Fin 4 → K) (m : Fin 4) :
    eval y (pderiv m (topA P x₀ x₁ x₂)) =
      eval (topProfile x₀ x₁ x₂ y 0) (pderiv (lagW3 m) (pderiv top4V P)) := by
  have hMA1 := isMultiAffine_topA hMA x₀ x₁ x₂ m
  have hMA2 := isMultiAffine_pderiv_top4V hMA (lagW3 m)
  have h1 := eval_update_of_degreeOf_le_one hMA1 y 1
  have h2 := eval_update_of_degreeOf_le_one hMA2 (topProfile x₀ x₁ x₂ y 0) 1
  have htp (c : K) : topProfile x₀ x₁ x₂ (Function.update y m c) 0 =
      Function.update (topProfile x₀ x₁ x₂ y 0) (lagW3 m) c := by
    funext v; by_cases hv : v = lagW3 m
    · subst hv; simp [topProfile, weight_lagW3_eq m, lagW3Idx_lagW3]
    · rw [Function.update_of_ne hv]; unfold topProfile; split_ifs with h0' h1' h2' h3'
      · rfl
      · rfl
      · rfl
      · have hne : lagW3Idx v ≠ m := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3', hm])
        simp [hne]
      · rfl
  simp only [eval_topA, htp] at h1; linear_combination h2 - h1

/-- Clean cleared `upper_3` substitution on `Fin 24` over `D = DβK2 P true * Dextra` (avoiding division in `MvPolynomial`!):
places `u0_num` at `u_0`, `tNumK2 1 * Dextra` at `u_1`, `tNumK2 3 * Dextra` at `u_3`, and `(y0, y1, y2, y3)` at weight-3 slots! -/
noncomputable def up3SubClearedK2 (P : MvPolynomial (Vertex 4) K)
    (Dextra u0_num y0 y1 y2 y3 : MvPolynomial (Fin 24) K) : Vertex 4 → MvPolynomial (Fin 24) K := fun v ↦
  let D := DβK2 P true * Dextra
  if hv : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4 then
    let w5 : Cube.InitialVertex 4 := ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩
    if Cube.weight w5.1 = 0 then X 0 * D
    else if Cube.weight w5.1 = 1 then X 1 * D
    else if Cube.weight w5.1 = 2 then
      if w5.1 2 then X ⟨8 + (e2Idx5 w5).1, by omega⟩ * D else X 2 * D
    else -- weight 3
      if w5.1 2 then X ⟨18 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 w5.1)).1, by omega⟩ * D
      else
        match u2Idx5 w5 with
        | 0 => u0_num
        | 1 => tNumK2 P true 1 * Dextra
        | _ => tNumK2 P true 3 * Dextra
  else if Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 4 then
    match lagW3Idx v with
    | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3
  else 0

private lemma u2Idx5_insertNth_true_3_ne_2 (v : Vertex 4)
    (hv : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4)
    (hwt : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 3)
    (hb2 : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = false) :
    u2Idx5 ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩ ≠ 2 := by
  revert v hv hwt hb2; decide

private lemma gdK2_ge18_zp (q : Fin 5 → K) (j : Fin 6) :
    gdK2 true q ⟨18 + j.1, by omega⟩ = q 3 := by
  unfold gdK2
  simp [show ¬ (18 + j.1 = 0) by omega, show ¬ (18 + j.1 = 1) by omega,
    show ¬ (18 + j.1 = 2) by omega, show ¬ (18 + j.1 < 8) by omega,
    show ¬ (18 + j.1 < 12) by omega, show ¬ (18 + j.1 < 18) by omega]

private lemma wSliceIdx_eq_1_iff_zp (r m : Fin 4) (hm : m ≠ activeSlotK2 r) :
    lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 (Fin.insertNth ((2 : Fin 5).succAbove r) false (lagW3 m))) = 1 ↔
      (r = 0 ∧ m = 2) ∨ (r = 2 ∧ m = 0) := by
  revert r m hm; decide

private lemma gd2_wSlice_val_zp (q : Fin 5 → K) (c_s : K) (r m : Fin 4) (hm : m ≠ activeSlotK2 r) :
    wSliceK2 (gWK2 (Function.update (gdK2 true q) 19 c_s)) r 0 m =
      if (r = 0 ∧ m = 2) ∨ (r = 2 ∧ m = 0) then c_s else q 3 := by
  unfold wSliceK2 gWK2; rw [if_neg hm]
  set idx := lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 (Fin.insertNth ((2 : Fin 5).succAbove r) false (lagW3 m)))
  have hiff := wSliceIdx_eq_1_iff_zp r m hm
  by_cases h1 : idx = 1
  · have hpos : (r = 0 ∧ m = 2) ∨ (r = 2 ∧ m = 0) := hiff.mp h1
    rw [if_pos hpos]
    have heq : (⟨18 + idx.1, by omega⟩ : Fin 24) = 19 := Fin.ext (by simp [h1])
    rw [heq, Function.update_self]
  · have hneg : ¬ ((r = 0 ∧ m = 2) ∨ (r = 2 ∧ m = 0)) := fun hc ↦ h1 (hiff.mpr hc)
    rw [if_neg hneg]
    have hne : (⟨18 + idx.1, by omega⟩ : Fin 24) ≠ 19 := fun hc ↦ h1 (Fin.ext (by have := congrArg Fin.val hc; dsimp at this; omega))
    rw [Function.update_of_ne hne]; exact gdK2_ge18_zp q idx

private lemma insertNth3_w2_idx_ne_1_zp (v : Vertex 4) (h2 : Cube.weight v = 2)
    (hb : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = true) :
    lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 (Fin.insertNth (3 : Fin 5) true v)) ≠ 1 := by
  revert v h2 hb; decide

private lemma eval_up3SubClearedK2 (P : MvPolynomial (Vertex 4) K)
    (Dextra u0_num y0 y1 y2 y3 : MvPolynomial (Fin 24) K) (g : Fin 24 → K)
    (hβ : ∀ r, eval g (βPolyK2 P true r) ≠ 0) (hDex : eval g Dextra ≠ 0) (v : Vertex 4) :
    eval g (up3SubClearedK2 P Dextra u0_num y0 y1 y2 y3 v) / eval g (DβK2 P true * Dextra) =
      if hv : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4 then
        let w5 : Cube.InitialVertex 4 := ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩
        if Cube.weight w5.1 = 0 then g 0
        else if Cube.weight w5.1 = 1 then g 1
        else if Cube.weight w5.1 = 2 then
          if w5.1 2 then g ⟨8 + (e2Idx5 w5).1, by omega⟩ else g 2
        else
          if w5.1 2 then g ⟨18 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 w5.1)).1, by omega⟩
          else
            match u2Idx5 w5 with
            | 0 => eval g u0_num / eval g (DβK2 P true * Dextra)
            | 1 => -eval g (αPolyK2 P true 1) / eval g (βPolyK2 P true 1)
            | _ => -eval g (αPolyK2 P true 3) / eval g (βPolyK2 P true 3)
      else if Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 4 then
        match lagW3Idx v with
        | 0 => eval g y0 / eval g (DβK2 P true * Dextra)
        | 1 => eval g y1 / eval g (DβK2 P true * Dextra)
        | 2 => eval g y2 / eval g (DβK2 P true * Dextra)
        | 3 => eval g y3 / eval g (DβK2 P true * Dextra)
      else 0 := by
  have hDβ : eval g (DβK2 P true) ≠ 0 := by
    dsimp only [DβK2]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hβ r
  have hD : eval g (DβK2 P true * Dextra) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hDβ hDex
  have ht_div (r : Fin 4) : eval g (tNumK2 P true r * Dextra) / eval g (DβK2 P true * Dextra) =
      -eval g (αPolyK2 P true r) / eval g (βPolyK2 P true r) := by
    dsimp only [tNumK2, DβK2]; simp only [map_mul, map_neg, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval g (βPolyK2 P true s)) (Finset.mem_univ r)]
    have hpr : (∏ s ∈ Finset.univ.erase r, eval g (βPolyK2 P true s)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ s
    field_simp [hβ r, hpr, hDex]
  unfold up3SubClearedK2
  by_cases hv : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4
  · rw [dif_pos hv, dif_pos hv]
    by_cases h0 : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 0
    · simp only [h0, ↓reduceIte, map_mul, eval_X]; field_simp [hDβ, hDex]
    · by_cases h1 : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 1
      · simp only [h0, h1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, map_mul, eval_X]; field_simp [hDβ, hDex]
      · by_cases h2 : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 2
        · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = true
          · simp only [h0, h1, h2, hb, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, map_mul, eval_X]; field_simp [hDβ, hDex]
          · simp only [h0, h1, h2, hb, Bool.false_eq_true, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, map_mul, eval_X]; field_simp [hDβ, hDex]
        · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = true
          · simp only [h0, h1, h2, hb, ↓reduceIte, map_mul, eval_X]; field_simp [hDβ, hDex]
          · simp only [h0, h1, h2, hb, Bool.false_eq_true, ↓reduceIte]
            generalize hidx : u2Idx5 ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩ = m
            fin_cases m
            · rfl
            · exact ht_div 1
            · exact ht_div 3
            · exact ht_div 3
  · rw [dif_neg hv, dif_neg hv]
    by_cases h4 : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 4
    · rw [if_pos h4, if_pos h4]
      cases lagW3Idx v using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases with
        | zero => rfl
        | succ i => cases i using Fin.cases with
          | zero => rfl
          | succ i => cases i using Fin.cases with
            | zero => rfl
            | succ i => exact i.elim0
    · rw [if_neg h4, if_neg h4]; simp

/-- Helper: `Wkill2Poly` = `solveWronskian P (lagW3 2)` on unpinned `upper_2` (`Fin 28`) is nonzero! -/
private lemma k2_Wkill2_ne [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    aeval (up2Sub28K2 (K := K) true) (solveWronskian P (lagW3 2)) ≠ 0 := by
  intro h0
  have hMA := h.multiAffine
  apply not_omegaZeroOnPin_empty h.irreducible h.fullSupport hMA 2; intro _ _ f
  let G : Fin 28 → K := fun i ↦
    if i.1 = 1 then f (fun _ ↦ false)
    else if h0 : 8 ≤ i.1 ∧ i.1 < 12 then f (lagW1 ⟨i.1 - 8, by omega⟩)
    else if h1 : 18 ≤ i.1 ∧ i.1 < 24 then f (lagW2 ⟨i.1 - 18, by omega⟩)
    else if h2 : 24 ≤ i.1 then f (lagW3 ⟨i.1 - 24, by omega⟩)
    else 0
  have hev := congrArg (eval G) h0; rw [map_zero, eval_aeval_eq] at hev
  have harg : (fun v ↦ eval G (up2Sub28K2 true v)) = Function.update f top4V 0 := by
    funext v; unfold up2Sub28K2
    by_cases h0' : Cube.weight v = 0
    · have hne : v ≠ top4V := fun hc ↦ by rw [hc, weight_top4V_eq] at h0'; omega
      rw [if_pos h0', Function.update_of_ne hne, eq_bot4V_of_weight_zero v h0']; simp [G]
    · by_cases h1' : Cube.weight v = 1
      · have hne : v ≠ top4V := fun hc ↦ by rw [hc, weight_top4V_eq] at h1'; omega
        rw [Function.update_of_ne hne]
        have hv1 : lagW1 (lagW1Idx v) = v := by revert v h1'; decide
        simp [h0', h1', G, show ¬ (8 + (lagW1Idx v).1 = 1) by omega,
          show 8 ≤ 8 + (lagW1Idx v).1 ∧ 8 + (lagW1Idx v).1 < 12 by omega,
          show (⟨8 + (lagW1Idx v).1 - 8, by omega⟩ : Fin 4) = lagW1Idx v from Fin.ext (by dsimp; omega), hv1]
      · by_cases h2' : Cube.weight v = 2
        · have hne : v ≠ top4V := fun hc ↦ by rw [hc, weight_top4V_eq] at h2'; omega
          rw [Function.update_of_ne hne]
          simp [h0', h1', h2', G, show ¬ (18 + (lagW2Idx v).1 = 1) by omega,
            show ¬ (18 + (lagW2Idx v).1 < 12) by omega, show 18 ≤ 18 + (lagW2Idx v).1 ∧ 18 + (lagW2Idx v).1 < 24 by omega,
            show (⟨18 + (lagW2Idx v).1 - 18, by omega⟩ : Fin 6) = lagW2Idx v from Fin.ext (by dsimp; omega), lagW2_lagW2Idx h2']
        · by_cases h3' : Cube.weight v = 3
          · have hne : v ≠ top4V := fun hc ↦ by rw [hc, weight_top4V_eq] at h3'; omega
            rw [Function.update_of_ne hne]
            simp [h0', h1', h2', h3', G, show ¬ (24 + (lagW3Idx v).1 = 1) by omega,
              show ¬ (24 + (lagW3Idx v).1 < 12) by omega, show ¬ (24 + (lagW3Idx v).1 < 24) by omega,
              show 24 ≤ 24 + (lagW3Idx v).1 by omega,
              show (⟨24 + (lagW3Idx v).1 - 24, by omega⟩ : Fin 4) = lagW3Idx v from Fin.ext (by dsimp; omega), lagW3_lagW3Idx h3']
          · have hle := Cube.CountingCompletion.weight_le v
            have h4' : Cube.weight v = 4 := by omega
            have hT : v = top4V := (weight_eq_four_iff v).mp h4'
            subst hT; simp [h0', h1', h2', h3']
  have hdeg0 : (solveWronskian P (lagW3 2)).degreeOf top4V = 0 := by
    have hA0 : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_zero (hMA top4V)
    have hB0 : (topFreeB P).degreeOf top4V = 0 := by
      unfold topFreeB; let sub0 : Vertex 4 → MvPolynomial (Vertex 4) K := Function.update X top4V (C 0)
      have hstep : ∀ S : MvPolynomial (Vertex 4) K, (aeval sub0 S).degreeOf top4V = 0 := by
        intro S; induction S using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => rw [map_add]; have := degreeOf_add_le top4V (aeval sub0 p) (aeval sub0 q); omega
        | mul_X p v hp =>
          rw [map_mul, aeval_X]; by_cases hv : v = top4V
          · subst hv; simp [sub0]
          · rw [show sub0 v = X v by simp [sub0, hv]]; have := degreeOf_mul_le top4V (aeval sub0 p) (X v)
            rw [degreeOf_X, if_neg (Ne.symm hv)] at this; omega
      exact hstep P
    have hle_pd (Q : MvPolynomial (Vertex 4) K) (hQ : Q.degreeOf top4V = 0) : (pderiv (lagW3 2) Q).degreeOf top4V = 0 := by
      rw [degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; refine Finset.sup_le fun d hd ↦ ?_
      have hm : d + Finsupp.single (lagW3 2) 1 ∈ Q.support := by
        rw [mem_support_iff] at hd ⊢; rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
      have hle := (monomial_le_degreeOf top4V hm).trans hQ.le; simp only [Finsupp.add_apply] at hle; omega
    unfold solveWronskian
    exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le _ _ _).trans (max_le
      ((degreeOf_mul_le _ _ _).trans (by rw [hB0, hle_pd _ hA0]))
      ((degreeOf_mul_le _ _ _).trans (by rw [hle_pd _ hB0, hA0]))))
  rw [harg, eval_update_of_degreeOf_zero' hdeg0] at hev; rw [pinProfile_empty]; exact hev

set_option maxHeartbeats 2400000 in
/-- **CASE II OF `k_up = 2` (`k₁ = 0 ∧ 1 ≤ k₂` on Stage 2) -> `False`!** -/
theorem fourFace_k2_zero_pos [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hfact12 : ∀ x₀ x₁ x₂ : K,
      ∃ HA HB : MvPolynomial (Fin 4) K,
        HA.degreeOf 1 = 0 ∧ HA.degreeOf 2 = 0 ∧
        HB.degreeOf 1 = 0 ∧ HB.degreeOf 2 = 0 ∧
        topA P x₀ x₁ x₂ = (X 1 - X 2) * HA ∧
        topB P x₀ x₁ x₂ = (X 1 - X 2) * HB)
    (hdiag1 : ∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 1 ≠ 0)
    (hW1_0 : (evalLinPoly (aLK2 (K := K) true 1) (bLK2 (K := K) true 1) (solveWronskian P (lagW3 1))).coeff 0 ≠ 0)
    (k₂ : ℕ) (hk₂_pos : 1 ≤ k₂)
    (hW2_lt : ∀ j < k₂, (evalLinPoly (aLK2 (K := K) true 2) (bLK2 (K := K) true 2) (solveWronskian P (lagW3 2))).coeff j = 0)
    (hW2_k : (evalLinPoly (aLK2 (K := K) true 2) (bLK2 (K := K) true 2) (solveWronskian P (lagW3 2))).coeff k₂ ≠ 0) :
    False := by
  classical
  have hMA := h.multiAffine
  set A := pderiv top4V P
  set W₁ := solveWronskian P (lagW3 1)
  set W₂ := solveWronskian P (lagW3 2)
  set C0 : MvPolynomial (Fin 16) K := (evalLinPoly (aLK2 true 1) (bLK2 true 1) W₁).coeff 0
  set Ck2 : MvPolynomial (Fin 16) K := (evalLinPoly (aLK2 true 2) (bLK2 true 2) W₂).coeff k₂
  obtain ⟨q, hqA, hqB⟩ := k2_exists_diag_q hMA hdiag1
  obtain ⟨HA_q, _, hHA1, hHA2, _, _, htopA_q, _⟩ := hfact12 (q 1) (q 2) (q 3)
  have hd1_q : pderiv (1 : Fin 4) (topA P (q 1) (q 2) (q 3)) = HA_q := by
    rw [htopA_q, Derivation.leibniz, pderiv_eq_zero_of_deg0 hHA1, smul_zero, zero_add]; simp [pderiv_X]
  have hHA_q4_ne : eval (fun _ : Fin 4 ↦ q 4) HA_q ≠ 0 := by unfold diagTaylor1Vec at hqB; rwa [hd1_q] at hqB
  -- Build the `ResU3` witness polynomial on `Fin 24` guaranteeing `A(upper_3) ≢ 0` as a rational function of `(d_0, d_1, z_4)`!
  -- Specifically:
  -- * If `∂_0 HA_q(q 4, q 4) ≠ 0`: double residue at `(d_0 = -α_0/β_0, d_1 = -α_1/β_1)` with `z_2 = z2_star(t_0, t_3), z_4 = q 4`!
  -- * If `∂_0 HA_q(q 4, q 4) = 0`: single residue at `d_1 = -α_1/β_1` evaluated at `d_0 = q 3, z_4 = q 4`!
  let β0Low0_q3 : MvPolynomial (Fin 24) K := αPolyK2 P true 0 + C (q 3) * βPolyK2 P true 0
  let B0Base0 : MvPolynomial (Fin 24) K := rename (embLowK2 0) (aeval (aLK2 true 1) P)
  let dB0Base0 : MvPolynomial (Fin 24) K := rename (embLowK2 0) (aeval (aLK2 true 1) (pderiv (lagW3 1) P))
  let z0AtQ3Num : MvPolynomial (Fin 24) K := -(B0Base0 + C (q 3) * dB0Base0)
  let low2AtQ3Sub : Vertex 4 → MvPolynomial (Fin 24) K := fun v ↦
    if Cube.weight v = 0 then X 0 * DβK2 P true
    else if Cube.weight v = 1 then X 1 * DβK2 P true
    else if Cube.weight v = 2 then X 2 * DβK2 P true
    else if Cube.weight v = 3 then
      match lagW3Idx v with
      | 0 => C (q 3) * DβK2 P true
      | 1 => 0
      | 2 => 0
      | 3 => tNumK2 P true 3
    else 0
  let β1Low2Q3 : MvPolynomial (Fin 24) K := clearEvalMv low2AtQ3Sub (DβK2 P true) (pderiv (lagW3 1) A)
  let dB1Low2Q3 : MvPolynomial (Fin 24) K := clearEvalMv low2AtQ3Sub (DβK2 P true) (pderiv (lagW3 1) P)
  -- Case 1 poly (`∂_0 HA_q ≠ 0`): `Dextra1 = Dβ^{deg dB1} * β1Low2PolyK2`, `z_2 = -dB1Low2 * Dβ^{deg β1} / (Dβ^{deg dB1} * β1Low2)`!
  let Dextra1 : MvPolynomial (Fin 24) K := (DβK2 P true) ^ ((pderiv (lagW3 1) P).totalDegree) * β1Low2PolyK2 P true
  let z2Num1 : MvPolynomial (Fin 24) K := -(dB1Low2PolyK2 P true) * (DβK2 P true) ^ ((pderiv (lagW3 1) A).totalDegree + 1)
  let Res1Poly : MvPolynomial (Fin 24) K :=
    clearEvalMv (up3SubClearedK2 P Dextra1 (tNumK2 P true 0 * Dextra1) 0 0 z2Num1 (C (q 4) * (DβK2 P true * Dextra1)))
      (DβK2 P true * Dextra1) (pderiv (lagW3 0) (pderiv (lagW3 1) A))
  -- Case 2 poly (`∂_0 HA_q = 0`): `Dextra2 = β0Low0_q3 * Dβ^{deg dB1} * β1Low2Q3`!
  let Dextra2 : MvPolynomial (Fin 24) K := β0Low0_q3 * (DβK2 P true) ^ ((pderiv (lagW3 1) P).totalDegree) * β1Low2Q3
  let z0Num2 : MvPolynomial (Fin 24) K := z0AtQ3Num * (DβK2 P true) ^ ((pderiv (lagW3 1) P).totalDegree + 1) * β1Low2Q3
  let z2Num2 : MvPolynomial (Fin 24) K := -(dB1Low2Q3) * β0Low0_q3 * (DβK2 P true) ^ ((pderiv (lagW3 1) A).totalDegree + 1)
  let Res2Poly : MvPolynomial (Fin 24) K :=
    clearEvalMv (up3SubClearedK2 P Dextra2 (C (q 3) * (DβK2 P true * Dextra2)) z0Num2 0 z2Num2 (C (q 4) * (DβK2 P true * Dextra2)))
      (DβK2 P true * Dextra2) (pderiv (lagW3 1) A)
  let isCase1 : Bool := decide (eval (fun _ : Fin 4 ↦ q 4) (pderiv 0 HA_q) ≠ 0)
  let ResU3Poly : MvPolynomial (Fin 24) K := if isCase1 then Res1Poly else Res2Poly * β0Low0_q3 * β1Low2Q3
  have hResU3_ne : ResU3Poly ≠ 0 := by
    dsimp only [ResU3Poly, isCase1]
    split_ifs with hp0_dec
    · have hp0 : eval (fun _ : Fin 4 ↦ q 4) (pderiv 0 HA_q) ≠ 0 := of_decide_eq_true hp0_dec
      have hβ_gd (r : Fin 4) : eval (gdK2 true q) (βPolyK2 P true r) ≠ 0 := by
        rw [k2_βPoly_gd hMA true hfact12 q r]; by_cases hr : r.1 < 2 <;> simp [hr, hqA]
      have hDβ_gd : eval (gdK2 true q) (DβK2 P true) ≠ 0 := by
        dsimp only [DβK2]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hβ_gd r
      have hβ1l2_gd := k2_β1Low2_gd_ne hMA true hfact12 q hqA
      have hDex1_gd : eval (gdK2 true q) Dextra1 ≠ 0 := by
        dsimp only [Dextra1]; rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ hDβ_gd) hβ1l2_gd
      have hD1_gd : eval (gdK2 true q) (DβK2 P true * Dextra1) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hDβ_gd hDex1_gd
      intro h0; have hev := congrArg (eval (gdK2 true q)) h0
      rw [map_zero] at hev; dsimp only [Res1Poly] at hev; rw [clearEvalMv_eval _ _ _ _ hD1_gd] at hev
      have ht_gd (r : Fin 4) : -eval (gdK2 true q) (αPolyK2 P true r) / eval (gdK2 true q) (βPolyK2 P true r) = q 3 := by
        rw [k2_ht_e2x2 hMA true hfact12 (gdK2 true q) (gdK2_e2_eq true q) r]
        have hw : wSliceK2 (gWK2 (gdK2 true q)) r 0 (if r.1 < 2 then 2 else 1) = q 3 := by
          unfold wSliceK2 gWK2
          have hne : (if r.1 < 2 then (2 : Fin 4) else 1) ≠ activeSlotK2 r := by unfold activeSlotK2; split_ifs with h1 <;> decide
          rw [if_neg hne]; exact gdK2_ge18_zp q _
        rw [hw]; have hbr := hβ_gd r; field_simp [hbr]
      have harg : (fun v ↦ eval (gdK2 true q) (up3SubClearedK2 P Dextra1 (tNumK2 P true 0 * Dextra1) 0 0 z2Num1 (C (q 4) * (DβK2 P true * Dextra1)) v) /
            eval (gdK2 true q) (DβK2 P true * Dextra1)) =
          topProfile (q 1) (q 2) (q 3) ![0, 0, eval (gdK2 true q) z2Num1 / eval (gdK2 true q) (DβK2 P true * Dextra1), q 4] 0 := by
        funext v; rw [eval_up3SubClearedK2 P Dextra1 _ _ _ _ _ (gdK2 true q) hβ_gd hDex1_gd v]
        have hwt_t := weight_insertNth_true_3 v; unfold topProfile
        by_cases h0' : Cube.weight v = 0
        · have hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4 := by omega
          rw [dif_pos hlt]; simp [hwt_t, h0', gdK2]
        · by_cases h1' : Cube.weight v = 1
          · have hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4 := by omega
            rw [dif_pos hlt]; simp only [hwt_t, h0', h1', show (1 + 1 : ℕ) ≠ 0 by omega, show (1 + 1 : ℕ) ≠ 1 by omega, ↓reduceIte]
            by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = true
            · simp only [hb, ↓reduceIte]
              have he2 := gdK2_e2_eq true q (e2Idx5 ⟨Fin.insertNth (3 : Fin 5) true v, hlt⟩)
              dsimp only [gE2K2] at he2; exact he2
            · simp [hb, gdK2]
          · by_cases h2' : Cube.weight v = 2
            · have hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4 := by omega
              rw [dif_pos hlt]; simp only [hwt_t, h0', h1', h2', show (2 + 1 : ℕ) ≠ 0 by omega, show (2 + 1 : ℕ) ≠ 1 by omega, show (2 + 1 : ℕ) ≠ 2 by omega, ↓reduceIte]
              by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = true
              · simp only [hb, ↓reduceIte]; exact gdK2_ge18_zp q _
              · simp only [hb, Bool.false_eq_true, ↓reduceIte]
                have ht0 : eval (gdK2 true q) (tNumK2 P true 0 * Dextra1) / eval (gdK2 true q) (DβK2 P true * Dextra1) = q 3 := by
                  rw [← ht_gd 0]; dsimp only [tNumK2, DβK2]; simp only [map_mul, map_neg, map_prod]
                  rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval (gdK2 true q) (βPolyK2 P true s)) (Finset.mem_univ (0 : Fin 4))]
                  have hpr : (∏ s ∈ Finset.univ.erase (0 : Fin 4), eval (gdK2 true q) (βPolyK2 P true s)) ≠ 0 :=
                    Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ_gd s
                  field_simp [hβ_gd 0, hpr, hDex1_gd]
                generalize hidx : u2Idx5 ⟨Fin.insertNth (3 : Fin 5) true v, hlt⟩ = m
                fin_cases m
                · exact ht0
                · exact ht_gd 1
                · exact ht_gd 3
                · exact ht_gd 3
            · by_cases h3' : Cube.weight v = 3
              · have hlt : ¬ Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4 := by omega
                have h4 : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 4 := by omega
                rw [dif_neg hlt, if_pos h4]; simp only [h0', h1', h2', h3', ↓reduceIte]
                have hy3 : eval (gdK2 true q) (C (q 4) * (DβK2 P true * Dextra1)) / eval (gdK2 true q) (DβK2 P true * Dextra1) = q 4 := by
                  rw [map_mul, eval_C]; field_simp [hD1_gd]
                generalize hidx : lagW3Idx v = m; fin_cases m
                · simp
                · simp
                · rfl
                · exact hy3
              · have hle := Cube.CountingCompletion.weight_le v
                have h4v : Cube.weight v = 4 := by omega
                have hlt : ¬ Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4 := by omega
                have hne4 : Cube.weight (Fin.insertNth (3 : Fin 5) true v) ≠ 4 := by omega
                rw [dif_neg hlt, if_neg hne4]; simp [h0', h1', h2', h3']
      rw [harg] at hev
      -- Evaluate `∂_0 ∂_1 topA` at `(0, 0, z2, q 4)` = `∂_0 HA_q (q 4, q 4) ≠ 0`!
      have hpd01 : eval (topProfile (q 1) (q 2) (q 3) ![0, 0, eval (gdK2 true q) z2Num1 / eval (gdK2 true q) (DβK2 P true * Dextra1), q 4] 0)
          (pderiv (lagW3 0) (pderiv (lagW3 1) A)) = eval (fun _ : Fin 4 ↦ q 4) (pderiv 0 HA_q) := by
        have hMA2 : (pderiv (lagW3 1) A).degreeOf (lagW3 0) ≤ 1 :=
          (degreeOf_pderiv_le _ _ _).trans (isMultiAffine_pderiv_top4V hMA (lagW3 0))
        have hMA2' : (pderiv 1 (topA P (q 1) (q 2) (q 3))).degreeOf 0 ≤ 1 := by
          rw [hd1_q]; exact (degreeOf_pderiv_le _ 1 0).trans (isMultiAffine_topA hMA (q 1) (q 2) (q 3) 0) |> fun _ ↦ by
            have := degreeOf_pderiv_le (topA P (q 1) (q 2) (q 3)) 1 0; rw [hd1_q] at this; exact this.trans (isMultiAffine_topA hMA (q 1) (q 2) (q 3) 0)
        set yv := ![0, 0, eval (gdK2 true q) z2Num1 / eval (gdK2 true q) (DβK2 P true * Dextra1), q 4]
        have h1 := eval_update_of_degreeOf_le_one hMA2' yv 1
        have g1 := eval_update_of_degreeOf_le_one hMA2 (topProfile (q 1) (q 2) (q 3) yv 0) 1
        have htp (c : K) : topProfile (q 1) (q 2) (q 3) (Function.update yv 0 c) 0 =
            Function.update (topProfile (q 1) (q 2) (q 3) yv 0) (lagW3 0) c := by
          funext v; by_cases hv : v = lagW3 0
          · subst hv; simp [topProfile, weight_lagW3_eq 0, lagW3Idx_lagW3]
          · rw [Function.update_of_ne hv]; unfold topProfile; split_ifs with h0' h1' h2' h3'
            · rfl
            · rfl
            · rfl
            · have hne : lagW3Idx v ≠ 0 := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3', hm])
              simp [hne]
            · rfl
        rw [eval_pderiv_topA_zp hMA, eval_pderiv_topA_zp hMA, htp 1, htp 0] at h1
        have heq : eval (topProfile (q 1) (q 2) (q 3) yv 0) (pderiv (lagW3 0) (pderiv (lagW3 1) A)) = eval yv (pderiv 0 HA_q) := by
          rw [← hd1_q]; linear_combination h1 - g1
        rw [heq]
        have hMA_HA0 : HA_q.degreeOf 0 ≤ 1 := by
          have := degreeOf_pderiv_le (topA P (q 1) (q 2) (q 3)) 1 0; rw [hd1_q] at this; exact this.trans (isMultiAffine_topA hMA (q 1) (q 2) (q 3) 0)
        have h00 : (pderiv 0 HA_q).degreeOf 0 = 0 := degreeOf_pderiv_self_zero hMA_HA0
        have h01 : (pderiv 0 HA_q).degreeOf 1 = 0 := Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le HA_q 0 1).trans (le_of_eq hHA1))
        have h02 : (pderiv 0 HA_q).degreeOf 2 = 0 := Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le HA_q 0 2).trans (le_of_eq hHA2))
        have e0 := eval_update_of_degreeOf_zero' h00 (fun _ : Fin 4 ↦ q 4) 0
        have e1 := eval_update_of_degreeOf_zero' h01 (Function.update (fun _ : Fin 4 ↦ q 4) 0 0) 0
        have e2 := eval_update_of_degreeOf_zero' h02 (Function.update (Function.update (fun _ : Fin 4 ↦ q 4) 0 0) 1 0) (yv 2)
        rw [← e0, ← e1, ← e2]; congr 2; funext m; fin_cases m <;> simp [yv]
      rw [hpd01] at hev
      exact hp0 ((mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hD1_gd))
    · have hp0 : eval (fun _ : Fin 4 ↦ q 4) (pderiv 0 HA_q) = 0 := by
        simpa [decide_eq_true_eq] using hp0_dec
      -- Evaluate `Res2Poly * β0Low0_q3 * β1Low2Q3` at `gd' := Function.update (gdK2 true q) 19 (q 3 + 1)`!
      let gd' : Fin 24 → K := Function.update (gdK2 true q) 19 (q 3 + 1)
      have hgd'_e2 (j : Fin 4) : gE2K2 true gd' j = gd' 2 := by
        unfold gE2K2 gd'; rw [Function.update_of_ne (by intro h'; have := congrArg Fin.val h'; dsimp at this; omega)]
        rw [Function.update_of_ne (by decide : (2 : Fin 24) ≠ 19)]
        exact gdK2_e2_eq true q j
      have hgd'_012 : gd' 0 = q 0 ∧ gd' 1 = q 1 ∧ gd' 2 = q 2 := ⟨rfl, rfl, rfl⟩
      -- Notice `w_{124}` (`g 19`) appears ONLY in slot 2 of `lower_0` (`r = 0`) and slot 0 of `lower_3` (`r = 2`)!
      -- Wait: in `βPolyK2` for `r = 2`, slot 0 IS in `HA(X 0, X 3)`! To guarantee `HA(q 3 + 1, q 3) ≠ 0`,
      -- pick `c_shift : K` with `c_shift ≠ q 3` AND `HA_0(c_shift, q 3) ≠ 0` (`q 0, q 1, q 2` factor `HA_0`)!
      obtain ⟨HA_0, _, hHA01, hHA02, _, _, htopA_0, _⟩ := hfact12 (q 0) (q 1) (q 2)
      have hd1_0 : pderiv (1 : Fin 4) (topA P (q 0) (q 1) (q 2)) = HA_0 := by
        rw [htopA_0, Derivation.leibniz, pderiv_eq_zero_of_deg0 hHA01, smul_zero, zero_add]; simp [pderiv_X]
      have hd2_0 : pderiv (2 : Fin 4) (topA P (q 0) (q 1) (q 2)) = -HA_0 := by
        rw [htopA_0, Derivation.leibniz, pderiv_eq_zero_of_deg0 hHA02, smul_zero, zero_add]; simp [pderiv_X]
      have hHA0_q3 : eval (fun _ : Fin 4 ↦ q 3) HA_0 ≠ 0 := by unfold diagTaylor1Vec at hqA; rwa [hd1_0] at hqA
      -- Pick `c_s ≠ q 3` such that `eval (Function.update (fun _ ↦ q 3) 0 c_s) HA_0 ≠ 0`!
      -- Since `HA_0` is affine-linear in `0` and nonzero at `q 3`, at most ONE value of `c_s` kills it,
      -- so among `q 3 + 1` and `q 3 + 2` at least ONE works!
      have hc_ex : ∃ c_s : K, c_s ≠ q 3 ∧ eval (Function.update (fun _ : Fin 4 ↦ q 3) 0 c_s) HA_0 ≠ 0 := by
        by_cases h1 : eval (Function.update (fun _ : Fin 4 ↦ q 3) 0 (q 3 + 1)) HA_0 ≠ 0
        · exact ⟨q 3 + 1, fun he ↦ one_ne_zero (by linear_combination he), h1⟩
        · push Not at h1
          refine ⟨q 3 + 2, fun he ↦ (two_ne_zero (α := K)) (by linear_combination he), fun h2 ↦ hHA0_q3 ?_⟩
          have hMA0 : HA_0.degreeOf 0 ≤ 1 := by
            have := degreeOf_pderiv_le (topA P (q 0) (q 1) (q 2)) 1 0; rw [hd1_0] at this; exact this.trans (isMultiAffine_topA hMA (q 0) (q 1) (q 2) 0)
          have e0 := eval_update_of_degreeOf_le_one hMA0 (fun _ : Fin 4 ↦ q 3) (q 3)
          have e1 := eval_update_of_degreeOf_le_one hMA0 (fun _ : Fin 4 ↦ q 3) (q 3 + 1)
          have e2 := eval_update_of_degreeOf_le_one hMA0 (fun _ : Fin 4 ↦ q 3) (q 3 + 2)
          rw [Function.update_eq_self] at e0; rw [h1] at e1; rw [h2] at e2
          linear_combination e0 - 2 * e1 + e2
      obtain ⟨c_s, hcs_ne, hHA0_cs⟩ := hc_ex
      let gd2 : Fin 24 → K := Function.update (gdK2 true q) 19 c_s
      have hgd2_e2 (j : Fin 4) : gE2K2 true gd2 j = gd2 2 := by
        unfold gE2K2 gd2; rw [Function.update_of_ne (by intro h'; have := congrArg Fin.val h'; dsimp at this; omega)]
        rw [Function.update_of_ne (by decide : (2 : Fin 24) ≠ 19)]
        exact gdK2_e2_eq true q j
      have hβ_gd2 (r : Fin 4) : eval gd2 (βPolyK2 P true r) ≠ 0 := by
        rw [k2_βPoly_ev]
        have hfun2 : baseLowerSRK2 true gd2 r = fun v ↦
            SmoothRat.lin (eval (gd2 ∘ embLowK2 r) (aLK2 true (activeSlotK2 r) v))
              (eval (gd2 ∘ embLowK2 r) (bLK2 true (activeSlotK2 r) v)) :=
          funext (k2_base_eq_lin true gd2 r)
        have hdenB : (SmoothRat.evalMv (baseLowerSRK2 true gd2 r) (pderiv (lagW3 (activeSlotK2 r)) A)).den = 1 := by
          rw [hfun2]; simp [SmoothRat.evalMv, SmoothRat.lin]
        rw [evalMv_num_eval0_den1 _ _ hdenB, baseLowerSRK2_val0_e2x2 true gd2 hgd2_e2 r,
            show gd2 0 = q 0 from rfl, show gd2 1 = q 1 from rfl, show gd2 2 = q 2 from rfl, ← eval_pderiv_topA_zp hMA]
        fin_cases r
        · change eval (wSliceK2 (gWK2 gd2) 0 0) (pderiv (activeSlotK2 0) (topA P (q 0) (q 1) (q 2))) ≠ 0
          rw [show activeSlotK2 0 = 1 by decide, hd1_0]
          have hw0 : eval (wSliceK2 (gWK2 gd2) 0 0) HA_0 = eval (fun _ : Fin 4 ↦ q 3) HA_0 := by
            have e1 := eval_update_of_degreeOf_zero' hHA01 (fun _ : Fin 4 ↦ q 3) 0
            have e2 := eval_update_of_degreeOf_zero' hHA02 (Function.update (fun _ : Fin 4 ↦ q 3) 1 0) c_s
            rw [← e1, ← e2]; congr 2; funext m; fin_cases m
            · simpa using gd2_wSlice_val_zp q c_s 0 0 (by decide)
            · simp [wSliceK2, activeSlotK2]
            · simpa using gd2_wSlice_val_zp q c_s 0 2 (by decide)
            · simpa using gd2_wSlice_val_zp q c_s 0 3 (by decide)
          rw [hw0]; exact hHA0_q3
        · change eval (wSliceK2 (gWK2 gd2) 1 0) (pderiv (activeSlotK2 1) (topA P (q 0) (q 1) (q 2))) ≠ 0
          rw [show activeSlotK2 1 = 1 by decide, hd1_0]
          have hw1 : eval (wSliceK2 (gWK2 gd2) 1 0) HA_0 = eval (fun _ : Fin 4 ↦ q 3) HA_0 := by
            have e1 := eval_update_of_degreeOf_zero' hHA01 (fun _ : Fin 4 ↦ q 3) 0
            rw [← e1]; congr 2; funext m; fin_cases m
            · simpa using gd2_wSlice_val_zp q c_s 1 0 (by decide)
            · simp [wSliceK2, activeSlotK2]
            · simpa using gd2_wSlice_val_zp q c_s 1 2 (by decide)
            · simpa using gd2_wSlice_val_zp q c_s 1 3 (by decide)
          rw [hw1]; exact hHA0_q3
        · change eval (wSliceK2 (gWK2 gd2) 2 0) (pderiv (activeSlotK2 2) (topA P (q 0) (q 1) (q 2))) ≠ 0
          rw [show activeSlotK2 2 = 2 by decide, hd2_0, map_neg, neg_ne_zero]
          have hw2 : eval (wSliceK2 (gWK2 gd2) 2 0) HA_0 = eval (Function.update (fun _ : Fin 4 ↦ q 3) 0 c_s) HA_0 := by
            have e2 := eval_update_of_degreeOf_zero' hHA02 (Function.update (fun _ : Fin 4 ↦ q 3) 0 c_s) 0
            rw [← e2]; congr 2; funext m; fin_cases m
            · simpa using gd2_wSlice_val_zp q c_s 2 0 (by decide)
            · simpa using gd2_wSlice_val_zp q c_s 2 1 (by decide)
            · simp [wSliceK2, activeSlotK2]
            · simpa using gd2_wSlice_val_zp q c_s 2 3 (by decide)
          rw [hw2]; exact hHA0_cs
        · change eval (wSliceK2 (gWK2 gd2) 3 0) (pderiv (activeSlotK2 3) (topA P (q 0) (q 1) (q 2))) ≠ 0
          rw [show activeSlotK2 3 = 2 by decide, hd2_0, map_neg, neg_ne_zero]
          have hw3 : eval (wSliceK2 (gWK2 gd2) 3 0) HA_0 = eval (fun _ : Fin 4 ↦ q 3) HA_0 := by
            have e2 := eval_update_of_degreeOf_zero' hHA02 (fun _ : Fin 4 ↦ q 3) 0
            rw [← e2]; congr 2; funext m; fin_cases m
            · simpa using gd2_wSlice_val_zp q c_s 3 0 (by decide)
            · simpa using gd2_wSlice_val_zp q c_s 3 1 (by decide)
            · simp [wSliceK2, activeSlotK2]
            · simpa using gd2_wSlice_val_zp q c_s 3 3 (by decide)
          rw [hw3]; exact hHA0_q3
      have hDβ_gd2 : eval gd2 (DβK2 P true) ≠ 0 := by
        dsimp only [DβK2]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hβ_gd2 r
      have ht_gd2 (r : Fin 4) : -eval gd2 (αPolyK2 P true r) / eval gd2 (βPolyK2 P true r) =
          if r = 0 then c_s else q 3 := by
        rw [k2_ht_e2x2 hMA true hfact12 gd2 hgd2_e2 r]
        have hw : wSliceK2 (gWK2 gd2) r 0 (if r.1 < 2 then 2 else 1) = if r = 0 then c_s else q 3 := by
          have hne : (if r.1 < 2 then (2 : Fin 4) else 1) ≠ activeSlotK2 r := by unfold activeSlotK2; split_ifs with h1 <;> decide
          rw [gd2_wSlice_val_zp q c_s r _ hne]; fin_cases r <;> simp
        rw [hw]; have hbr := hβ_gd2 r; field_simp [hbr]
      have hβ0q3_gd2 : eval gd2 β0Low0_q3 ≠ 0 := by
        dsimp only [β0Low0_q3]; rw [map_add, map_mul, eval_C]
        rw [k2_ht_e2x2 hMA true hfact12 gd2 hgd2_e2 0]
        have hw : wSliceK2 (gWK2 gd2) 0 0 2 = c_s := by simpa using gd2_wSlice_val_zp q c_s 0 2 (by decide)
        simp only [show (0 : Fin 4).1 < 2 by decide, ↓reduceIte, hw]
        have hfac : (-c_s * eval gd2 (βPolyK2 P true 0) + q 3 * eval gd2 (βPolyK2 P true 0)) =
            (q 3 - c_s) * eval gd2 (βPolyK2 P true 0) := by ring
        rw [hfac]; exact mul_ne_zero (sub_ne_zero.mpr hcs_ne.symm) (hβ_gd2 0)
      have hβ1q3_gd2 : eval gd2 β1Low2Q3 ≠ 0 := by
        dsimp only [β1Low2Q3]; rw [clearEvalMv_eval _ _ _ _ hDβ_gd2]
        refine mul_ne_zero (pow_ne_zero _ hDβ_gd2) ?_
        have harg : (fun v ↦ eval gd2 (low2AtQ3Sub v) / eval gd2 (DβK2 P true)) =
            topProfile (q 0) (q 1) (q 2) ![q 3, 0, 0, q 3] 0 := by
          funext v; dsimp only [low2AtQ3Sub]; unfold topProfile
          split_ifs with h0' h1' h2' h3'
          · simp only [map_mul, eval_X, show gd2 0 = q 0 from rfl]; exact mul_div_cancel_right₀ _ hDβ_gd2
          · simp only [map_mul, eval_X, show gd2 1 = q 1 from rfl]; exact mul_div_cancel_right₀ _ hDβ_gd2
          · simp only [map_mul, eval_X, show gd2 2 = q 2 from rfl]; exact mul_div_cancel_right₀ _ hDβ_gd2
          · generalize hidx : lagW3Idx v = m; fin_cases m
            · simp only [map_mul, eval_C]; exact mul_div_cancel_right₀ _ hDβ_gd2
            · simp
            · simp
            · rw [show eval gd2 (tNumK2 P true 3) / eval gd2 (DβK2 P true) = q 3 by
                have h3 := ht_gd2 3; simp only [show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte] at h3
                rw [← h3]; dsimp only [tNumK2, DβK2]; simp only [map_mul, map_neg, map_prod]
                rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval gd2 (βPolyK2 P true s)) (Finset.mem_univ (3 : Fin 4))]
                have hpr : (∏ s ∈ Finset.univ.erase (3 : Fin 4), eval gd2 (βPolyK2 P true s)) ≠ 0 :=
                  Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ_gd2 s
                field_simp [hβ_gd2 3, hpr]]; rfl
          · simp
        rw [harg, ← eval_pderiv_topA_zp hMA, hd1_0]
        have e1 := eval_update_of_degreeOf_zero' hHA01 (fun _ : Fin 4 ↦ q 3) 0
        have e2 := eval_update_of_degreeOf_zero' hHA02 (Function.update (fun _ : Fin 4 ↦ q 3) 1 0) 0
        rw [← e1, ← e2] at hHA0_q3
        convert hHA0_q3 using 1; congr 2; funext m; fin_cases m <;> simp
      have hDex2_gd2 : eval gd2 Dextra2 ≠ 0 := by
        dsimp only [Dextra2]; rw [map_mul, map_mul, map_pow]
        exact mul_ne_zero (mul_ne_zero hβ0q3_gd2 (pow_ne_zero _ hDβ_gd2)) hβ1q3_gd2
      have hD2_gd2 : eval gd2 (DβK2 P true * Dextra2) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hDβ_gd2 hDex2_gd2
      have hRes2_gd2 : eval gd2 Res2Poly ≠ 0 := by
        dsimp only [Res2Poly]; rw [clearEvalMv_eval _ _ _ _ hD2_gd2]
        refine mul_ne_zero (pow_ne_zero _ hD2_gd2) ?_
        have harg : (fun v ↦ eval gd2 (up3SubClearedK2 P Dextra2 (C (q 3) * (DβK2 P true * Dextra2)) z0Num2 0 z2Num2 (C (q 4) * (DβK2 P true * Dextra2)) v) /
              eval gd2 (DβK2 P true * Dextra2)) =
            topProfile (q 1) (q 2) (q 3) ![eval gd2 z0Num2 / eval gd2 (DβK2 P true * Dextra2), 0, eval gd2 z2Num2 / eval gd2 (DβK2 P true * Dextra2), q 4] 0 := by
          funext v; rw [eval_up3SubClearedK2 P Dextra2 _ _ _ _ _ gd2 hβ_gd2 hDex2_gd2 v]
          have hwt_t := weight_insertNth_true_3 v; unfold topProfile
          by_cases h0' : Cube.weight v = 0
          · have hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4 := by omega
            rw [dif_pos hlt]; simp [hwt_t, h0', gd2, gdK2]
          · by_cases h1' : Cube.weight v = 1
            · have hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4 := by omega
              rw [dif_pos hlt]; simp only [hwt_t, h0', h1', show (1 + 1 : ℕ) ≠ 0 by omega, show (1 + 1 : ℕ) ≠ 1 by omega, ↓reduceIte]
              by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = true
              · simp only [hb, ↓reduceIte]; have he2 := hgd2_e2 (e2Idx5 ⟨Fin.insertNth (3 : Fin 5) true v, hlt⟩)
                dsimp only [gE2K2] at he2; simp only [↓reduceIte] at he2; rw [he2]; rfl
              · simp [hb, gd2, gdK2]
            · by_cases h2' : Cube.weight v = 2
              · have hlt : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4 := by omega
                rw [dif_pos hlt]; simp only [hwt_t, h0', h1', h2', show (2 + 1 : ℕ) ≠ 0 by omega, show (2 + 1 : ℕ) ≠ 1 by omega, show (2 + 1 : ℕ) ≠ 2 by omega, ↓reduceIte]
                by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = true
                · simp only [hb, ↓reduceIte]
                  have hne1 := insertNth3_w2_idx_ne_1_zp v h2' hb
                  have hne19 : (⟨18 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 (Fin.insertNth (3 : Fin 5) true v))).1, by omega⟩ : Fin 24) ≠ 19 :=
                    fun hc ↦ hne1 (Fin.ext (by have := congrArg Fin.val hc; dsimp at this; omega))
                  dsimp only [gd2]; rw [Function.update_of_ne hne19]; exact gdK2_ge18_zp q _
                · simp only [hb, Bool.false_eq_true, ↓reduceIte]
                  generalize hidx : u2Idx5 ⟨Fin.insertNth (3 : Fin 5) true v, hlt⟩ = m; fin_cases m
                  · dsimp only; rw [map_mul, eval_C]; exact mul_div_cancel_right₀ _ hD2_gd2
                  · simpa using ht_gd2 1
                  · simpa using ht_gd2 3
                  · simpa using ht_gd2 3
              · by_cases h3' : Cube.weight v = 3
                · have hlt : ¬ Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4 := by omega
                  have h4 : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 4 := by omega
                  rw [dif_neg hlt, if_pos h4]; simp only [h0', h1', h2', h3', ↓reduceIte]
                  have hy3 : eval gd2 (C (q 4) * (DβK2 P true * Dextra2)) / eval gd2 (DβK2 P true * Dextra2) = q 4 := by
                    rw [map_mul, eval_C]; exact mul_div_cancel_right₀ _ hD2_gd2
                  generalize hidx : lagW3Idx v = m; fin_cases m
                  · rfl
                  · simp
                  · rfl
                  · exact hy3
                · have hle := Cube.CountingCompletion.weight_le v
                  have h4v : Cube.weight v = 4 := by omega
                  have hlt : ¬ Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4 := by omega
                  have hne4 : Cube.weight (Fin.insertNth (3 : Fin 5) true v) ≠ 4 := by omega
                  rw [dif_neg hlt, if_neg hne4]; simp [h0', h1', h2', h3']
        rw [harg, ← eval_pderiv_topA_zp hMA, hd1_q]
        have e1 := eval_update_of_degreeOf_zero' hHA1 (Function.update (fun _ : Fin 4 ↦ q 4) 0 (eval gd2 z0Num2 / eval gd2 (DβK2 P true * Dextra2))) 0
        have e2 := eval_update_of_degreeOf_zero' hHA2 (Function.update (Function.update (fun _ : Fin 4 ↦ q 4) 0 (eval gd2 z0Num2 / eval gd2 (DβK2 P true * Dextra2))) 1 0) (eval gd2 z2Num2 / eval gd2 (DβK2 P true * Dextra2))
        have hsame : eval ![eval gd2 z0Num2 / eval gd2 (DβK2 P true * Dextra2), 0, eval gd2 z2Num2 / eval gd2 (DβK2 P true * Dextra2), q 4] HA_q =
            eval (Function.update (fun _ : Fin 4 ↦ q 4) 0 (eval gd2 z0Num2 / eval gd2 (DβK2 P true * Dextra2))) HA_q := by
          rw [← e1, ← e2]; congr 2; funext m; fin_cases m <;> simp
        rw [hsame]
        have hMA_HA0 : HA_q.degreeOf 0 ≤ 1 := by
          have := degreeOf_pderiv_le (topA P (q 1) (q 2) (q 3)) 1 0; rw [hd1_q] at this; exact this.trans (isMultiAffine_topA hMA (q 1) (q 2) (q 3) 0)
        have hlin1 := eval_update_of_degreeOf_le_one hMA_HA0 (fun _ : Fin 4 ↦ q 4) (q 4)
        have hlin2 := eval_update_of_degreeOf_le_one hMA_HA0 (fun _ : Fin 4 ↦ q 4) (eval gd2 z0Num2 / eval gd2 (DβK2 P true * Dextra2))
        rw [Function.update_eq_self] at hlin1
        have heq_q4 : eval (Function.update (fun _ : Fin 4 ↦ q 4) 0 (eval gd2 z0Num2 / eval gd2 (DβK2 P true * Dextra2))) HA_q =
            eval (fun _ : Fin 4 ↦ q 4) HA_q := by
          linear_combination hlin2 - hlin1 + (eval gd2 z0Num2 / eval gd2 (DβK2 P true * Dextra2) - q 4) * hp0
        rw [heq_q4]; exact hHA_q4_ne
      intro h0; have hev := congrArg (eval gd2) h0; rw [map_zero, map_mul, map_mul] at hev
      exact mul_ne_zero (mul_ne_zero hRes2_gd2 hβ0q3_gd2) hβ1q3_gd2 hev
  -- Pick ONE generic `G : Fin 28 → K` avoiding all nonzero polynomials on `Fin 24` AND `Wkill2` on `Fin 28`!
  let emb24 : Fin 24 → Fin 28 := fun i ↦ ⟨i.1, by omega⟩
  have hemb24 : Function.Injective emb24 := fun a b h' ↦ Fin.ext (by simpa [emb24] using congrArg Fin.val h')
  let C0Poly (r : Fin 4) : MvPolynomial (Fin 24) K := rename (embLowK2 r) C0
  let Ck2Poly (r : Fin 4) : MvPolynomial (Fin 24) K := rename (embLowK2 r) Ck2
  have hC0_ne (r : Fin 4) : C0Poly r ≠ 0 := fun h0 ↦
    hW1_0 (MvPolynomial.rename_injective (embLowK2 r) (embLowK2_injective r) (by simpa [C0Poly] using h0))
  have hCk2_ne (r : Fin 4) : Ck2Poly r ≠ 0 := fun h0 ↦
    hW2_k (MvPolynomial.rename_injective (embLowK2 r) (embLowK2_injective r) (by simpa [Ck2Poly] using h0))
  let big24 : MvPolynomial (Fin 24) K :=
    DβK2 P true * C0Poly 0 * C0Poly 1 * Ck2Poly 2 * Ck2Poly 3 * β1Low2PolyK2 P true * ResU3Poly
  have hbig24_ne : big24 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (hC0_ne 0)) (hC0_ne 1)) (hCk2_ne 2)) (hCk2_ne 3))
      (k2_β1Low2_ne hMA true hfact12 q hqA)) hResU3_ne
    exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ k2_βPoly_ne hMA true hfact12 q hqA r
  let Wkill2Poly : MvPolynomial (Fin 28) K := aeval (up2Sub28K2 (K := K) true) W₂
  obtain ⟨G, hG⟩ := CubeType.exists_eval_ne_zero_iff.mpr
    (mul_ne_zero (fun h0 ↦ hbig24_ne (MvPolynomial.rename_injective emb24 hemb24 (by simpa using h0))) (k2_Wkill2_ne h))
  rw [map_mul, eval_rename] at hG
  set g : Fin 24 → K := G ∘ emb24
  have hbig_g : eval g big24 ≠ 0 := left_ne_zero_of_mul hG
  have hWk2_G : eval G Wkill2Poly ≠ 0 := right_ne_zero_of_mul hG
  simp only [big24, map_mul] at hbig_g
  have hDβ_g : eval g (DβK2 P true) ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbig_g)))))
  have hβ_g (r : Fin 4) : eval g (βPolyK2 P true r) ≠ 0 := by
    dsimp only [DβK2] at hDβ_g; rw [map_prod] at hDβ_g; exact Finset.prod_ne_zero_iff.mp hDβ_g r (Finset.mem_univ r)
  have hC0_0_g : eval g (C0Poly 0) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbig_g)))))
  have hC0_1_g : eval g (C0Poly 1) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbig_g))))
  have hCk2_2_g : eval g (Ck2Poly 2) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbig_g)))
  have hCk2_3_g : eval g (Ck2Poly 3) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbig_g))
  have hβ1l2_g : eval g (β1Low2PolyK2 P true) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hbig_g)
  have hResU3_g : eval g ResU3Poly ≠ 0 := right_ne_zero_of_mul hbig_g
  -- Build the `SmoothRat` base profiles & Möbius functions for `lower_0, 1, 3, 4`!
  let base (r : Fin 4) := baseLowerSRK2 true g r
  have hβ_num0 (r : Fin 4) : (SmoothRat.evalMv (base r) (pderiv (lagW3 (activeSlotK2 r)) A)).num.eval 0 ≠ 0 := by
    rw [← k2_βPoly_ev P true g r]; exact hβ_g r
  have hW2_lt_r (r : Fin 4) (hr : 2 ≤ r.1) (j : ℕ) (hj : j < k₂) :
      (SmoothRat.evalMv (base r) W₂).num.coeff j = 0 := by
    have hact : activeSlotK2 r = 2 := by simp [activeSlotK2, show ¬ r.1 < 2 by omega]
    have hfun : base r = fun v ↦ SmoothRat.lin (eval (g ∘ embLowK2 r) (aLK2 true 2 v)) (eval (g ∘ embLowK2 r) (bLK2 true 2 v)) :=
      funext fun v ↦ by dsimp only [base]; rw [k2_base_eq_lin, hact]
    rw [hfun, ← map_eval_evalLinPoly (aLK2 true 2) (bLK2 true 2) W₂ (g ∘ embLowK2 r), Polynomial.coeff_map, hW2_lt j hj, map_zero]
  have hW2_k_r (r : Fin 4) (hr : 2 ≤ r.1) (hCk : eval g (Ck2Poly r) ≠ 0) :
      (SmoothRat.evalMv (base r) W₂).num.coeff k₂ ≠ 0 := by
    have hact : activeSlotK2 r = 2 := by simp [activeSlotK2, show ¬ r.1 < 2 by omega]
    have hfun : base r = fun v ↦ SmoothRat.lin (eval (g ∘ embLowK2 r) (aLK2 true 2 v)) (eval (g ∘ embLowK2 r) (bLK2 true 2 v)) :=
      funext fun v ↦ by dsimp only [base]; rw [k2_base_eq_lin, hact]
    rw [hfun, ← map_eval_evalLinPoly (aLK2 true 2) (bLK2 true 2) W₂ (g ∘ embLowK2 r), Polynomial.coeff_map]
    dsimp only [Ck2Poly] at hCk; rwa [eval_rename] at hCk
  let αSR (r : Fin 4) := SmoothRat.evalMv (Function.update (base r) (lagW3 (activeSlotK2 r)) (SmoothRat.const 0)) A
  let βSR (r : Fin 4) := SmoothRat.evalMv (base r) (pderiv (lagW3 (activeSlotK2 r)) A)
  let dBSR (r : Fin 4) := SmoothRat.evalMv (base r) (pderiv (lagW3 (activeSlotK2 r)) P)
  let rootSR (r : Fin 4) : SmoothRat K := SmoothRat.div (SmoothRat.neg (αSR r)) (βSR r) (hβ_num0 r)
  -- For `r ∈ {0, 1}` (`m = 0`), `z_r(d_r) = -(B_r + dB_r * d_r) / (α_r + β_r * d_r)` is a non-constant Möbius function of `d_r`!
  let α_v (r : Fin 4) : K := eval g (αPolyK2 P true r)
  let β_v (r : Fin 4) : K := eval g (βPolyK2 P true r)
  let B_v (r : Fin 4) : K := eval (g ∘ embLowK2 r) (aeval (aLK2 true 1) P)
  let dB_v (r : Fin 4) : K := eval (g ∘ embLowK2 r) (aeval (aLK2 true 1) (pderiv (lagW3 1) P))
  have hW1_0_val (r : Fin 4) (hr : r.1 < 2) :
      B_v r * β_v r - dB_v r * α_v r = eval g (C0Poly r) := by
    have hact : activeSlotK2 r = 1 := by simp [activeSlotK2, hr]
    dsimp only [C0Poly, C0]; rw [eval_rename]
    have hmap := congrArg (fun f : Polynomial K ↦ f.coeff 0) (map_eval_evalLinPoly (aLK2 true 1) (bLK2 true 1) W₁ (g ∘ embLowK2 r))
    rw [Polynomial.coeff_map] at hmap; rw [hmap, Polynomial.coeff_zero_eq_eval_zero]
    have hfun : base r = fun v ↦ SmoothRat.lin (eval (g ∘ embLowK2 r) (aLK2 true 1 v)) (eval (g ∘ embLowK2 r) (bLK2 true 1 v)) :=
      funext fun v ↦ by dsimp only [base]; rw [k2_base_eq_lin, hact]
    have hden1 : (SmoothRat.evalMv (base r) W₁).den = 1 := by rw [hfun]; simp [SmoothRat.evalMv, SmoothRat.lin]
    rw [← hfun, evalMv_num_eval0_den1 _ _ hden1]
    have harg : (fun v ↦ (base r v).val0) = fun v ↦ eval (g ∘ embLowK2 r) (aLK2 true 1 v) := by
      funext v; rw [hfun, SmoothRat.val0_lin]
    rw [harg]; dsimp only [W₁, solveWronskian]; simp only [map_sub, map_mul]
    have htop0 : eval (g ∘ embLowK2 r) (aLK2 true 1 top4V) = 0 := by simp [aLK2, weight_top4V_eq]
    have hB_ev : eval (fun v ↦ eval (g ∘ embLowK2 r) (aLK2 true 1 v)) (topFreeB P) = B_v r := by
      rw [eval_topFreeB, Function.update_eq_self_iff.mpr htop0]; dsimp only [B_v]; rw [eval_aeval_eq]
    have hdB_ev : eval (fun v ↦ eval (g ∘ embLowK2 r) (aLK2 true 1 v)) (pderiv (lagW3 1) (topFreeB P)) = dB_v r := by
      have h1 := eval_update_of_degreeOf_le_one (isMultiAffine_topFreeB hMA (lagW3 1)) (fun v ↦ eval (g ∘ embLowK2 r) (aLK2 true 1 v)) 1
      have h2 := eval_update_of_degreeOf_le_one (hMA (lagW3 1)) (fun v ↦ eval (g ∘ embLowK2 r) (aLK2 true 1 v)) 1
      have h0' : Function.update (fun v ↦ eval (g ∘ embLowK2 r) (aLK2 true 1 v)) (lagW3 1) 0 =
          fun v ↦ eval (g ∘ embLowK2 r) (aLK2 true 1 v) := by
        rw [Function.update_eq_self_iff]; simp [aLK2, weight_lagW3_eq 1, lagW3Idx_lagW3]
      rw [h0'] at h1 h2
      have htop_upd : Function.update (Function.update (fun v ↦ eval (g ∘ embLowK2 r) (aLK2 true 1 v)) (lagW3 1) 1) top4V 0 =
          Function.update (fun v ↦ eval (g ∘ embLowK2 r) (aLK2 true 1 v)) (lagW3 1) 1 := by
        rw [Function.update_eq_self_iff, Function.update_of_ne (lagW3_ne_top4V 1).symm]; exact htop0
      have htop_0 : Function.update (fun v ↦ eval (g ∘ embLowK2 r) (aLK2 true 1 v)) top4V 0 =
          fun v ↦ eval (g ∘ embLowK2 r) (aLK2 true 1 v) := Function.update_eq_self_iff.mpr htop0
      rw [eval_topFreeB, eval_topFreeB, htop_upd, htop_0] at h1
      dsimp only [dB_v]; rw [eval_aeval_eq]; linear_combination h2 - h1
    rw [hB_ev, hdB_ev]; dsimp only [α_v, β_v, αPolyK2, βPolyK2]; rw [eval_rename, eval_rename, hact, eval_aeval_eq, eval_aeval_eq]
  -- For `r ∈ {2, 3}` (`k₂ ≥ 1`), Möbius params `cMob r, bMob r`:
  let cMob (r : Fin 4) : K := -((SmoothRat.evalMv (base r) W₂).num.coeff k₂ / (SmoothRat.evalMv (base r) W₂).den.eval 0) / ((βSR r).val0 ^ 2)
  let bMob (r : Fin 4) : K := -(dBSR r).val0 / (βSR r).val0
  have hcMob_ne (r : Fin 4) (hr : 2 ≤ r.1) (hCk : eval g (Ck2Poly r) ≠ 0) : cMob r ≠ 0 := by
    dsimp only [cMob]
    have hβv : (βSR r).val0 ≠ 0 := div_ne_zero (hβ_num0 r) (βSR r).hden0
    exact div_ne_zero (neg_ne_zero.mpr (div_ne_zero (hW2_k_r r hr hCk) (SmoothRat.evalMv (base r) W₂).hden0)) (pow_ne_zero 2 hβv)
  -- `W2_4 : MvPolynomial (Fin 4) K` = `W₂` on `upper_2` as a poly in `(z_0, z_1, z_3, z_4)`, nonzero by `hWk2_G`!
  let up2OfZ (z : Fin 4 → K) : Vertex 4 → K := fun v ↦
    if Cube.weight v = 0 then g 1
    else if Cube.weight v = 1 then g ⟨8 + (lagW1Idx v).1, by omega⟩
    else if Cube.weight v = 2 then g ⟨18 + (lagW2Idx v).1, by omega⟩
    else if Cube.weight v = 3 then z (lagW3Idx v)
    else 0
  let W2_4 : MvPolynomial (Fin 4) K :=
    aeval (fun v : Vertex 4 ↦
      if Cube.weight v = 0 then C (g 1)
      else if Cube.weight v = 1 then C (g ⟨8 + (lagW1Idx v).1, by omega⟩)
      else if Cube.weight v = 2 then C (g ⟨18 + (lagW2Idx v).1, by omega⟩)
      else if Cube.weight v = 3 then X (lagW3Idx v)
      else 0) W₂
  have hW2_4_ev (z : Fin 4 → K) : eval z W2_4 = eval (up2OfZ z) W₂ := by
    dsimp only [W2_4]; rw [eval_aeval_eq]; congr 2; funext v; unfold up2OfZ; split_ifs <;> simp
  have hW2_4_ne : W2_4 ≠ 0 := by
    intro h0; have hev := congrArg (eval (fun r : Fin 4 ↦ G ⟨24 + r.1, by omega⟩)) h0
    rw [map_zero, hW2_4_ev] at hev; apply hWk2_G; dsimp only [Wkill2Poly]; rw [eval_aeval_eq]
    have harg : (fun v ↦ eval G (up2Sub28K2 true v)) = up2OfZ (fun r ↦ G ⟨24 + r.1, by omega⟩) := by
      funext v; unfold up2Sub28K2 up2OfZ
      by_cases h0 : Cube.weight v = 0
      · simp [h0, g, emb24]
      · by_cases h1 : Cube.weight v = 1
        · simp [h0, h1, g, emb24]
        · by_cases h2 : Cube.weight v = 2
          · simp [h0, h1, h2, g, emb24]
          · by_cases h3 : Cube.weight v = 3
            · simp [h0, h1, h2, h3]
            · simp [h0, h1, h2, h3]
    rw [harg]; exact hev
  -- Build cleared polynomials in `(d_0, d_1, z_4)` (`Fin 3`) for:
  -- (a) `W2_4(z_0(d_0), z_1(d_1), 0, z_4)` -> nonzero!
  -- (b) `A(lower_2)|_{ε=0} = topA(g 0, g 1, g 2)(d_0, d_1, t_2, t_3)` -> nonzero!
  -- (c) `A(upper_3)(d_0, d_1, z_0(d_0), z_1(d_1), z_2(d_0), z_4)` -> nonzero (by `hResU3_g`)!
  set t2_v : K := -α_v 2 / β_v 2
  set t3_v : K := -α_v 3 / β_v 3
  let lin0 : MvPolynomial (Fin 3) K := C (α_v 0) + C (β_v 0) * X 0
  let lin1 : MvPolynomial (Fin 3) K := C (α_v 1) + C (β_v 1) * X 1
  let numZ0 : MvPolynomial (Fin 3) K := -(C (B_v 0) + C (dB_v 0) * X 0)
  let numZ1 : MvPolynomial (Fin 3) K := -(C (B_v 1) + C (dB_v 1) * X 1)
  have hlin0_ne : lin0 ≠ 0 := fun h0 ↦ hβ_g 0 (by
    have h1 := congrArg (eval ![0, 0, 0]) h0; have h2 := congrArg (eval ![1, 0, 0]) h0
    simp [lin0] at h1 h2; linear_combination h2 - h1)
  have hlin1_ne : lin1 ≠ 0 := fun h0 ↦ hβ_g 1 (by
    have h1 := congrArg (eval ![0, 0, 0]) h0; have h2 := congrArg (eval ![0, 1, 0]) h0
    simp [lin1] at h1 h2; linear_combination h2 - h1)
  -- `HA_g, HB_g` for `lower_2` at `(g 0, g 1, g 2)`:
  obtain ⟨HA_g, HB_g, hHAg1, hHAg2, hHBg1, hHBg2, htopA_g, htopB_g⟩ := hfact12 (g 0) (g 1) (g 2)
  let HA_low2 : MvPolynomial (Fin 3) K := aeval (![X 0, (0 : MvPolynomial (Fin 3) K), 0, C t3_v] : Fin 4 → MvPolynomial (Fin 3) K) HA_g
  let HB_low2 : MvPolynomial (Fin 3) K := aeval (![X 0, (0 : MvPolynomial (Fin 3) K), 0, C t3_v] : Fin 4 → MvPolynomial (Fin 3) K) HB_g
  have hHA_low2_ne : HA_low2 ≠ 0 := by
    intro h0; have hev := congrArg (eval ![-α_v 0 / β_v 0, 0, 0]) h0
    rw [map_zero] at hev; dsimp only [HA_low2] at hev; rw [eval_aeval_eq] at hev
    apply hβ1l2_g; rw [k2_β1Low2_ev P true g hβ_g, ← eval_pderiv_topA_zp hMA]
    have hd1g : pderiv (1 : Fin 4) (topA P (g 0) (g 1) (g 2)) = HA_g := by
      rw [htopA_g, Derivation.leibniz, pderiv_eq_zero_of_deg0 hHAg1, smul_zero, zero_add]; simp [pderiv_X]
    rw [hd1g]
    have hsame : eval (fun r ↦ -eval g (αPolyK2 P true r) / eval g (βPolyK2 P true r)) HA_g =
        eval (fun i ↦ eval ![-α_v 0 / β_v 0, 0, 0] (![X 0, 0, 0, C t3_v] i)) HA_g := by
      have e1 := eval_update_of_degreeOf_zero' hHAg1 (fun r ↦ -eval g (αPolyK2 P true r) / eval g (βPolyK2 P true r)) 0
      have e2 := eval_update_of_degreeOf_zero' hHAg2 (Function.update (fun r ↦ -eval g (αPolyK2 P true r) / eval g (βPolyK2 P true r)) 1 0) 0
      rw [← e1, ← e2]; congr 2; funext m; fin_cases m <;> simp [α_v, β_v, t3_v]
    rw [hsame, hev, mul_zero]
  let D3 : MvPolynomial (Fin 3) K := lin0 * lin1 * HA_low2
  have hD3_ne : D3 ≠ 0 := mul_ne_zero (mul_ne_zero hlin0_ne hlin1_ne) hHA_low2_ne
  -- (a) `W2_3 := clearEvalMv ... D3 W2_4 ≠ 0`!
  let subZ_W2 (r : Fin 4) : MvPolynomial (Fin 3) K :=
    match r with
    | 0 => numZ0 * lin1 * HA_low2
    | 1 => numZ1 * lin0 * HA_low2
    | 2 => 0
    | 3 => X 2 * D3
  let W2_3 : MvPolynomial (Fin 3) K := clearEvalMv subZ_W2 D3 W2_4
  have hW2_3_ne : W2_3 ≠ 0 := by
    -- Pick `z_t : Fin 4 → K` with `eval z_t W2_4 ≠ 0`, `z_t 0 ≠ -dB_v 0 / β_v 0`, `z_t 1 ≠ -dB_v 1 / β_v 1`!
    -- Invert Möbius maps `z_0 = -(B_v 0 + dB_v 0 d_0)/(α_v 0 + β_v 0 d_0)` and `z_1 = ...` AND avoid `HA_low2(d_0) = 0`!
    let b0_v := -dB_v 0 / β_v 0
    let b1_v := -dB_v 1 / β_v 1
    -- Express `HA_low2(d_0)` as a poly in `z_0`? Even simpler: `HA_low2` has degree ≤ 1 in `X 0`, so at most ONE `d_0` kills it,
    -- which corresponds to at most ONE `z_0`! Pick `z_t` avoiding `W2_4 = 0`, `z_0 = b0_v`, `z_1 = b1_v`, and the ≤ 1 bad `z_0`!
    have hex_z : ∃ z_t : Fin 4 → K, eval z_t W2_4 ≠ 0 ∧ z_t 0 ≠ b0_v ∧ z_t 1 ≠ b1_v ∧
        eval ![-(B_v 0 + α_v 0 * z_t 0) / (dB_v 0 + β_v 0 * z_t 0), 0, 0] HA_low2 ≠ 0 := by
      let Q_z : MvPolynomial (Fin 4) K :=
        W2_4 * (X 0 - C b0_v) * (X 1 - C b1_v) *
          clearEvalMv (![-(C (B_v 0) + C (α_v 0) * X 0), 0, 0] : Fin 3 → MvPolynomial (Fin 4) K)
            (C (dB_v 0) + C (β_v 0) * X 0) HA_low2
      have hQ_HA_ne : clearEvalMv (![-(C (B_v 0) + C (α_v 0) * X 0), 0, 0] : Fin 3 → MvPolynomial (Fin 4) K)
          (C (dB_v 0) + C (β_v 0) * X 0) HA_low2 ≠ 0 := by
        obtain ⟨p, hp⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hHA_low2_ne hlin0_ne)
        rw [map_mul] at hp
        have hHA_p := left_ne_zero_of_mul hp; have hl0_p := right_ne_zero_of_mul hp
        set d0 := p 0; set z0 := -(B_v 0 + dB_v 0 * d0) / (α_v 0 + β_v 0 * d0)
        have hl0_d0 : α_v 0 + β_v 0 * d0 ≠ 0 := by simpa [lin0, d0] using hl0_p
        have hden_z0 : dB_v 0 + β_v 0 * z0 ≠ 0 := by
          intro h0'; dsimp only [z0] at h0'; field_simp [hl0_d0] at h0'
          have h1 := hW1_0_val 0 (by decide)
          apply hC0_0_g; rw [← h1]; linear_combination -h0'
        have hd0_inv : -(B_v 0 + α_v 0 * z0) / (dB_v 0 + β_v 0 * z0) = d0 := by
          have hden_eq : dB_v 0 + β_v 0 * z0 = (dB_v 0 * α_v 0 - β_v 0 * B_v 0) / (α_v 0 + β_v 0 * d0) :=
            (eq_div_iff hl0_d0).mpr (by dsimp only [z0]; rw [add_mul, mul_assoc, div_mul_cancel₀ _ hl0_d0]; ring)
          have hnum_eq : -(B_v 0 + α_v 0 * z0) = d0 * (dB_v 0 * α_v 0 - β_v 0 * B_v 0) / (α_v 0 + β_v 0 * d0) :=
            (eq_div_iff hl0_d0).mpr (by dsimp only [z0]; rw [neg_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hl0_d0]; ring)
          have hdet_ne : dB_v 0 * α_v 0 - β_v 0 * B_v 0 ≠ 0 := fun h' ↦ hC0_0_g (by rw [← hW1_0_val 0 (by decide)]; linear_combination -h')
          rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hl0_d0, mul_div_cancel_right₀ _ hdet_ne]
        intro h0; have hev := congrArg (eval ![z0, 0, 0, 0]) h0
        rw [map_zero, clearEvalMv_eval _ _ _ _ (by simpa using hden_z0)] at hev
        have harg : (fun i : Fin 3 ↦ eval ![z0, 0, 0, 0] ((![-(C (B_v 0) + C (α_v 0) * X 0), 0, 0] : Fin 3 → MvPolynomial (Fin 4) K) i) /
            eval ![z0, 0, 0, 0] (C (dB_v 0) + C (β_v 0) * X 0)) = ![d0, 0, 0] := by
          funext i; fin_cases i
          · simpa using hd0_inv
          · simp
          · simp
        rw [harg] at hev
        have hHA_same : eval ![d0, 0, 0] HA_low2 = eval p HA_low2 := by
          dsimp only [HA_low2]; rw [eval_aeval_eq, eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp [d0]
        rw [hHA_same] at hev; exact hHA_p ((mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ (by simpa using hden_z0)))
      obtain ⟨z_t, hz⟩ := CubeType.exists_eval_ne_zero_iff.mpr
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hW2_4_ne (mv_X_sub_C_ne_zero 0 b0_v)) (mv_X_sub_C_ne_zero 1 b1_v)) hQ_HA_ne)
      simp only [map_mul, map_sub, eval_X, eval_C] at hz
      have hW := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
      have h0ne := sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz)))
      have h1ne := sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hz))
      have hcl := right_ne_zero_of_mul hz
      have hden_z0 : dB_v 0 + β_v 0 * z_t 0 ≠ 0 := by
        intro h0'; apply h0ne; dsimp only [b0_v]; have hb : β_v 0 ≠ 0 := hβ_g 0; rw [eq_div_iff hb]; linear_combination h0'
      rw [clearEvalMv_eval _ _ _ _ (by simpa using hden_z0)] at hcl
      have harg : (fun i : Fin 3 ↦ eval z_t ((![-(C (B_v 0) + C (α_v 0) * X 0), 0, 0] : Fin 3 → MvPolynomial (Fin 4) K) i) /
          eval z_t (C (dB_v 0) + C (β_v 0) * X 0)) = ![-(B_v 0 + α_v 0 * z_t 0) / (dB_v 0 + β_v 0 * z_t 0), 0, 0] := by
        funext i; fin_cases i <;> simp
      rw [harg] at hcl
      exact ⟨z_t, hW, h0ne, h1ne, right_ne_zero_of_mul hcl⟩
    obtain ⟨z_t, hWz, hz0, hz1, hHA_z⟩ := hex_z
    set d0 := -(B_v 0 + α_v 0 * z_t 0) / (dB_v 0 + β_v 0 * z_t 0)
    set d1 := -(B_v 1 + α_v 1 * z_t 1) / (dB_v 1 + β_v 1 * z_t 1)
    have hden0 : dB_v 0 + β_v 0 * z_t 0 ≠ 0 := fun h0' ↦ hz0 (by dsimp only [b0_v]; have hb : β_v 0 ≠ 0 := hβ_g 0; rw [eq_div_iff hb]; linear_combination h0')
    have hden1 : dB_v 1 + β_v 1 * z_t 1 ≠ 0 := fun h0' ↦ hz1 (by dsimp only [b1_v]; have hb : β_v 1 ≠ 0 := hβ_g 1; rw [eq_div_iff hb]; linear_combination h0')
    have hl0_d : α_v 0 + β_v 0 * d0 ≠ 0 := by
      intro h0'; dsimp only [d0] at h0'; field_simp [hden0] at h0'
      have h1 := hW1_0_val 0 (by decide); apply hC0_0_g; rw [← h1]; linear_combination -h0'
    have hl1_d : α_v 1 + β_v 1 * d1 ≠ 0 := by
      intro h0'; dsimp only [d1] at h0'; field_simp [hden1] at h0'
      have h1 := hW1_0_val 1 (by decide); apply hC0_1_g; rw [← h1]; linear_combination -h0'
    have hHA_d : eval ![d0, d1, z_t 3] HA_low2 ≠ 0 := by
      convert hHA_z using 1; dsimp only [HA_low2]; rw [eval_aeval_eq, eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp [d0]
    have hD3_d : eval ![d0, d1, z_t 3] D3 ≠ 0 := by
      dsimp only [D3, lin0, lin1]; simp only [map_mul, map_add, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      exact mul_ne_zero (mul_ne_zero hl0_d hl1_d) hHA_d
    intro h0; have hev := congrArg (eval ![d0, d1, z_t 3]) h0
    rw [map_zero] at hev; dsimp only [W2_3] at hev; rw [clearEvalMv_eval _ _ _ _ hD3_d, hW2_4_ev] at hev
    have harg : up2OfZ (fun r ↦ eval ![d0, d1, z_t 3] (subZ_W2 r) / eval ![d0, d1, z_t 3] D3) =
        Function.update (up2OfZ z_t) (lagW3 2) 0 := by
      funext v; by_cases hv : v = lagW3 2
      · subst hv; rw [Function.update_self]; unfold up2OfZ
        simp [weight_lagW3_eq 2, lagW3Idx_lagW3, subZ_W2]
      · rw [Function.update_of_ne hv]; unfold up2OfZ; split_ifs with h0' h1' h2' h3'
        · rfl
        · rfl
        · rfl
        · have hne2 : lagW3Idx v ≠ 2 := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3', hm])
          have hD3_eq : eval ![d0, d1, z_t 3] D3 = (α_v 0 + β_v 0 * d0) * (α_v 1 + β_v 1 * d1) * eval ![d0, d1, z_t 3] HA_low2 := by
            dsimp only [D3, lin0, lin1]; simp
          have hz0_inv : -(B_v 0 + dB_v 0 * d0) / (α_v 0 + β_v 0 * d0) = z_t 0 := by
            have hden_eq : α_v 0 + β_v 0 * d0 = (α_v 0 * dB_v 0 - β_v 0 * B_v 0) / (dB_v 0 + β_v 0 * z_t 0) :=
              (eq_div_iff hden0).mpr (by dsimp only [d0]; rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden0]; ring)
            have hnum_eq : -(B_v 0 + dB_v 0 * d0) = z_t 0 * (α_v 0 * dB_v 0 - β_v 0 * B_v 0) / (dB_v 0 + β_v 0 * z_t 0) :=
              (eq_div_iff hden0).mpr (by dsimp only [d0]; rw [neg_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hden0]; ring)
            have hdet_ne : α_v 0 * dB_v 0 - β_v 0 * B_v 0 ≠ 0 := fun h' ↦ hC0_0_g (by rw [← hW1_0_val 0 (by decide)]; linear_combination -h')
            rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hden0, mul_div_cancel_right₀ _ hdet_ne]
          have hz1_inv : -(B_v 1 + dB_v 1 * d1) / (α_v 1 + β_v 1 * d1) = z_t 1 := by
            have hden_eq : α_v 1 + β_v 1 * d1 = (α_v 1 * dB_v 1 - β_v 1 * B_v 1) / (dB_v 1 + β_v 1 * z_t 1) :=
              (eq_div_iff hden1).mpr (by dsimp only [d1]; rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden1]; ring)
            have hnum_eq : -(B_v 1 + dB_v 1 * d1) = z_t 1 * (α_v 1 * dB_v 1 - β_v 1 * B_v 1) / (dB_v 1 + β_v 1 * z_t 1) :=
              (eq_div_iff hden1).mpr (by dsimp only [d1]; rw [neg_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hden1]; ring)
            have hdet_ne : α_v 1 * dB_v 1 - β_v 1 * B_v 1 ≠ 0 := fun h' ↦ hC0_1_g (by rw [← hW1_0_val 1 (by decide)]; linear_combination -h')
            rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hden1, mul_div_cancel_right₀ _ hdet_ne]
          generalize hidx : lagW3Idx v = m; fin_cases m
          · dsimp only [subZ_W2, numZ0, lin1]; simp only [map_mul, map_neg, map_add, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
            rw [hD3_eq]; rw [show -(B_v 0 + dB_v 0 * d0) * (α_v 1 + β_v 1 * d1) * eval ![d0, d1, z_t 3] HA_low2 / ((α_v 0 + β_v 0 * d0) * (α_v 1 + β_v 1 * d1) * eval ![d0, d1, z_t 3] HA_low2) = -(B_v 0 + dB_v 0 * d0) / (α_v 0 + β_v 0 * d0) by field_simp [hl0_d, hl1_d, hHA_d]]; exact hz0_inv
          · dsimp only [subZ_W2, numZ1, lin0]; simp only [map_mul, map_neg, map_add, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
            rw [hD3_eq]; rw [show -(B_v 1 + dB_v 1 * d1) * (α_v 0 + β_v 0 * d0) * eval ![d0, d1, z_t 3] HA_low2 / ((α_v 0 + β_v 0 * d0) * (α_v 1 + β_v 1 * d1) * eval ![d0, d1, z_t 3] HA_low2) = -(B_v 1 + dB_v 1 * d1) / (α_v 1 + β_v 1 * d1) by field_simp [hl0_d, hl1_d, hHA_d]]; exact hz1_inv
          · exact absurd hidx hne2
          · dsimp only [subZ_W2]; simp only [map_mul, eval_X, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            exact mul_div_cancel_right₀ _ hD3_d
        · rfl
    rw [harg, eval_update_solveWronskian_self hMA (lagW3 2), ← hW2_4_ev] at hev
    exact hWz ((mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hD3_d))
  -- (c) `Aup3_3 : MvPolynomial (Fin 3) K` = cleared `A(upper_3)` in `(d_0, d_1, z_4)` -> NONZERO by `hResU3_g`!
  let up3Sub3 : Vertex 4 → MvPolynomial (Fin 3) K := fun v ↦
    if hv : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4 then
      let w5 : Cube.InitialVertex 4 := ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩
      if Cube.weight w5.1 = 0 then C (g 0) * D3
      else if Cube.weight w5.1 = 1 then C (g 1) * D3
      else if Cube.weight w5.1 = 2 then
        if w5.1 2 then C (g ⟨8 + (e2Idx5 w5).1, by omega⟩) * D3 else C (g 2) * D3
      else
        if w5.1 2 then C (g ⟨18 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 w5.1)).1, by omega⟩) * D3
        else
          match u2Idx5 w5 with
          | 0 => X 0 * D3
          | 1 => X 1 * D3
          | _ => C t3_v * D3
    else if Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 4 then
      match lagW3Idx v with
      | 0 => numZ0 * lin1 * HA_low2
      | 1 => numZ1 * lin0 * HA_low2
      | 2 => -HB_low2 * lin0 * lin1
      | 3 => X 2 * D3
    else 0
  let Aup3_3 : MvPolynomial (Fin 3) K := clearEvalMv up3Sub3 D3 A
  have hAup3_3_ne : Aup3_3 ≠ 0 := by
    -- Express `Aup3_3` as `lin0 * lin1 * HA_low2`-cleared evaluation of `A`, and extract the residue at `d_1 = -α_v 1 / β_v 1`!
    -- Even cleaner: write `A(upper_3)` directly via `eval_update_of_degreeOf_le_one` at `lagW3 1` (linear in `z_1`)!
    -- For ANY `(d0, d1)` with `lin0 ≠ 0, HA_low2(d0) ≠ 0`, as `d1 → -α_v 1 / β_v 1`:
    -- `Aup3_3(d0, -α_v 1 / β_v 1, q 4)` is `(D3)^{deg-1} * (-B_v 1 - dB_v 1 (-α_v 1 / β_v 1)) * (lin0 * HA_low2) * (∂_{lagW3 1} A)(...)`!
    -- Let's evaluate `Aup3_3` at `d1 = -α_v 1 / β_v 1` directly using the cleared polynomial identity!
    have hcoeff_res (d0 : K) (hl0 : α_v 0 + β_v 0 * d0 ≠ 0) (hHAd0 : eval ![d0, -α_v 1 / β_v 1, q 4] HA_low2 ≠ 0) :
        let p_res : Fin 3 → K := ![d0, -α_v 1 / β_v 1, q 4]
        let f_res : Vertex 4 → K := fun v ↦
          if hv : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4 then
            let w5 : Cube.InitialVertex 4 := ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩
            if Cube.weight w5.1 = 0 then g 0
            else if Cube.weight w5.1 = 1 then g 1
            else if Cube.weight w5.1 = 2 then
              if w5.1 2 then g ⟨8 + (e2Idx5 w5).1, by omega⟩ else g 2
            else
              if w5.1 2 then g ⟨18 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 w5.1)).1, by omega⟩
              else
                match u2Idx5 w5 with
                | 0 => d0
                | 1 => -α_v 1 / β_v 1
                | _ => t3_v
          else if Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 4 then
            match lagW3Idx v with
            | 0 => -(B_v 0 + dB_v 0 * d0) / (α_v 0 + β_v 0 * d0)
            | 1 => 0
            | 2 => -eval ![d0, 0, 0] HB_low2 / eval ![d0, 0, 0] HA_low2
            | 3 => q 4
          else 0
        eval f_res (pderiv (lagW3 1) A) ≠ 0 → Aup3_3 ≠ 0 := by
      intro p_res f_res hpd_ne hA0
      -- For ALL `d1` with `α_v 1 + β_v 1 * d1 ≠ 0`, `A(upper_3)(d0, d1, q 4) = 0`!
      -- Multiplying by `α_v 1 + β_v 1 * d1` gives a univariate polynomial in `d1` vanishing cofinitely, hence at `d1 = -α_v 1 / β_v 1`!
      let q1_sub (v : Vertex 4) : Polynomial K :=
        if hv : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4 then
          let w5 : Cube.InitialVertex 4 := ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩
          if Cube.weight w5.1 = 3 ∧ w5.1 2 = false ∧ u2Idx5 w5 = 1 then Polynomial.X
          else Polynomial.C (f_res v)
        else Polynomial.C (f_res v)
      let pLin1 : Polynomial K := Polynomial.C (α_v 1) + Polynomial.C (β_v 1) * Polynomial.X
      let pNum1 : Polynomial K := -(Polynomial.C (B_v 1) + Polynomial.C (dB_v 1) * Polynomial.X)
      let p_total : Polynomial K :=
        pLin1 * aeval q1_sub A + pNum1 * aeval q1_sub (pderiv (lagW3 1) A)
      have hp_zero : ∀ d1 : K, α_v 1 + β_v 1 * d1 ≠ 0 → p_total.eval d1 = 0 := by
        intro d1 hl1
        have hD3_p : eval ![d0, d1, q 4] D3 ≠ 0 := by
          dsimp only [D3, lin0, lin1]; simp only [map_mul, map_add, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hHs : eval ![d0, d1, q 4] HA_low2 = eval ![d0, -α_v 1 / β_v 1, q 4] HA_low2 := by
            dsimp only [HA_low2]; rw [eval_aeval_eq, eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp
          rw [hHs]; exact mul_ne_zero (mul_ne_zero hl0 hl1) hHAd0
        have hev := congrArg (eval ![d0, d1, q 4]) hA0
        rw [map_zero] at hev; dsimp only [Aup3_3] at hev; rw [clearEvalMv_eval _ _ _ _ hD3_p] at hev
        have hA_d1 := (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hD3_p)
        -- Expand `A` linearly in `lagW3 1`:
        have harg : (fun v ↦ eval ![d0, d1, q 4] (up3Sub3 v) / eval ![d0, d1, q 4] D3) =
            Function.update (fun v ↦ (q1_sub v).eval d1) (lagW3 1) (-(B_v 1 + dB_v 1 * d1) / (α_v 1 + β_v 1 * d1)) := by
          funext v; by_cases hv1 : v = lagW3 1
          · subst hv1; rw [Function.update_self]; dsimp only [up3Sub3]
            have hwt4 : Cube.weight (Fin.insertNth (3 : Fin 5) true (lagW3 1)) = 4 := by rw [weight_insertNth_true_3, weight_lagW3_eq]
            rw [dif_neg (by omega), if_pos hwt4, lagW3Idx_lagW3]
            dsimp only [D3, lin0, lin1, numZ1]; simp only [map_mul, map_neg, map_add, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
            have hHs : eval ![d0, d1, q 4] HA_low2 ≠ 0 := by
              convert hHAd0 using 1; dsimp only [HA_low2]; rw [eval_aeval_eq, eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp
            field_simp [hl0, hl1, hHs]
          · rw [Function.update_of_ne hv1]; dsimp only [up3Sub3, q1_sub, f_res]
            by_cases hv : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4
            · rw [dif_pos hv, dif_pos hv]
              by_cases h0' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 0
              · simp [h0', hD3_p]
              · by_cases h1' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 1
                · simp [h0', h1', hD3_p]
                · by_cases h2' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 2
                  · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = true <;> simp [h0', h1', h2', hb, hD3_p]
                  · have h3' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 3 := by omega
                    by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = true
                    · simp only [hv, h0', h1', h2', hb, ↓reduceDIte, ↓reduceIte, map_mul, eval_C, Polynomial.eval_C, Bool.true_eq_false, false_and, and_false]; exact mul_div_cancel_right₀ _ hD3_p
                    · simp only [hv, h0', h1', h2', hb, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
                      simp only [h3', true_and]
                      generalize hidx : u2Idx5 ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩ = m; fin_cases m
                      · change eval ![d0, d1, q 4] (X 0 * D3) / eval ![d0, d1, q 4] D3 = Polynomial.eval d1 (if (0 : Fin 4) = 1 then Polynomial.X else Polynomial.C d0)
                        simp [hD3_p]
                      · change eval ![d0, d1, q 4] (X 1 * D3) / eval ![d0, d1, q 4] D3 = Polynomial.eval d1 (if (1 : Fin 4) = 1 then Polynomial.X else Polynomial.C (-α_v 1 / β_v 1))
                        simp [hD3_p]
                      · change eval ![d0, d1, q 4] (C t3_v * D3) / eval ![d0, d1, q 4] D3 = Polynomial.eval d1 (if (2 : Fin 4) = 1 then Polynomial.X else Polynomial.C t3_v)
                        simp [hD3_p]
                      · change eval ![d0, d1, q 4] (C t3_v * D3) / eval ![d0, d1, q 4] D3 = Polynomial.eval d1 (if (3 : Fin 4) = 1 then Polynomial.X else Polynomial.C t3_v)
                        simp [hD3_p]
            · simp only [hv, ↓reduceDIte, Polynomial.eval_C]
              by_cases h4 : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 4
              · simp only [h4, ↓reduceIte]
                have h3v : Cube.weight v = 3 := by have := weight_insertNth_true_3 v; omega
                have hne1 : lagW3Idx v ≠ 1 := fun hm ↦ hv1 (by rw [← lagW3_lagW3Idx h3v, hm])
                have hHs : eval ![d0, d1, q 4] HA_low2 = eval ![d0, 0, 0] HA_low2 := by
                  dsimp only [HA_low2]; rw [eval_aeval_eq, eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp
                have hHBs : eval ![d0, d1, q 4] HB_low2 = eval ![d0, 0, 0] HB_low2 := by
                  dsimp only [HB_low2]; rw [eval_aeval_eq, eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp
                have hHA0_ne : eval ![d0, 0, 0] HA_low2 ≠ 0 := by
                  convert hHAd0 using 1; dsimp only [HA_low2]; rw [eval_aeval_eq, eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp
                have hD3_eq : eval ![d0, d1, q 4] D3 = (α_v 0 + β_v 0 * d0) * (α_v 1 + β_v 1 * d1) * eval ![d0, 0, 0] HA_low2 := by
                  dsimp only [D3, lin0, lin1]; simp only [map_mul, map_add, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hHs]
                generalize hidx : lagW3Idx v = m; fin_cases m
                · change eval ![d0, d1, q 4] (numZ0 * lin1 * HA_low2) / eval ![d0, d1, q 4] D3 = -(B_v 0 + dB_v 0 * d0) / (α_v 0 + β_v 0 * d0)
                  dsimp only [numZ0, lin1]; simp only [map_mul, map_neg, map_add, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
                  rw [hD3_eq, hHs]; field_simp [hl0, hl1, hHA0_ne]
                · exact absurd hidx hne1
                · change eval ![d0, d1, q 4] (-HB_low2 * lin0 * lin1) / eval ![d0, d1, q 4] D3 = -eval ![d0, 0, 0] HB_low2 / eval ![d0, 0, 0] HA_low2
                  dsimp only [lin0, lin1]; simp only [map_mul, map_neg, map_add, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
                  rw [hD3_eq, hHBs]; field_simp [hl0, hl1, hHA0_ne]
                · change eval ![d0, d1, q 4] (X 2 * D3) / eval ![d0, d1, q 4] D3 = q 4
                  simp only [map_mul, eval_X, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; exact mul_div_cancel_right₀ _ hD3_p
              · simp only [h4, ↓reduceIte, map_zero, zero_div]
        rw [harg] at hA_d1
        have hlin := eval_update_of_degreeOf_le_one (isMultiAffine_pderiv_top4V hMA (lagW3 1))
          (fun v ↦ (q1_sub v).eval d1) (-(B_v 1 + dB_v 1 * d1) / (α_v 1 + β_v 1 * d1))
        have hq0 : Function.update (fun v ↦ (q1_sub v).eval d1) (lagW3 1) 0 = fun v ↦ (q1_sub v).eval d1 := by
          rw [Function.update_eq_self_iff]; dsimp only [q1_sub, f_res]
          have hwt4 : Cube.weight (Fin.insertNth (3 : Fin 5) true (lagW3 1)) = 4 := by rw [weight_insertNth_true_3, weight_lagW3_eq]
          simp [show ¬ Cube.weight (Fin.insertNth (3 : Fin 5) true (lagW3 1)) < 4 by omega, hwt4, lagW3Idx_lagW3]
        rw [hq0, hA_d1] at hlin
        have hev_p (Q : MvPolynomial (Vertex 4) K) : Polynomial.eval d1 (aeval q1_sub Q) = eval (fun v ↦ (q1_sub v).eval d1) Q :=
          eval_aeval_poly_zp q1_sub Q d1
        dsimp only [p_total, pLin1, pNum1]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, hev_p]
        have hmul := congrArg (fun x ↦ (α_v 1 + β_v 1 * d1) * x) hlin.symm
        simp only [mul_zero] at hmul; field_simp [hl1] at hmul; linear_combination hmul
      have hp_eq0 : p_total = 0 := by
        by_contra hne
        let bad : Finset K := p_total.roots.toFinset ∪ {-α_v 1 / β_v 1}
        obtain ⟨d1, hd1⟩ := (Set.infinite_univ.sdiff bad.finite_toSet).nonempty
        simp only [Set.mem_diff, Set.mem_univ, true_and, Finset.mem_coe, bad, Finset.mem_union,
          Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, Finset.mem_singleton, not_or] at hd1
        have hl1 : α_v 1 + β_v 1 * d1 ≠ 0 := fun h0' ↦ hd1.2 (by have hb : β_v 1 ≠ 0 := hβ_g 1; rw [eq_div_iff hb]; linear_combination h0')
        exact hd1.1 (hp_zero d1 hl1)
      have hev_pole := congrArg (Polynomial.eval (-α_v 1 / β_v 1)) hp_eq0
      rw [Polynomial.eval_zero] at hev_pole
      dsimp only [p_total, pLin1, pNum1] at hev_pole
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X] at hev_pole
      have hl1_0 : α_v 1 + β_v 1 * (-α_v 1 / β_v 1) = 0 := by have hb : β_v 1 ≠ 0 := hβ_g 1; field_simp [hb]; ring
      rw [hl1_0, zero_mul, zero_add] at hev_pole
      have hnum_ne : -(B_v 1 + dB_v 1 * (-α_v 1 / β_v 1)) ≠ 0 := by
        intro h0'; have hb : β_v 1 ≠ 0 := hβ_g 1; field_simp [hb] at h0'
        have h1 := hW1_0_val 1 (by decide); apply hC0_1_g; rw [← h1]; linear_combination -h0'
      have hev_f : Polynomial.eval (-α_v 1 / β_v 1) (aeval q1_sub (pderiv (lagW3 1) A)) = eval f_res (pderiv (lagW3 1) A) := by
        rw [eval_aeval_poly_zp]; congr 2; funext v; dsimp only [q1_sub, f_res]
        by_cases hv : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4
        · rw [dif_pos hv, dif_pos hv]
          by_cases hc : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 3 ∧ Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = false ∧
              u2Idx5 ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩ = 1
          · rw [if_pos hc]; simp [hc.1, hc.2.1, hc.2.2]
          · rw [if_neg hc]; simp
        · rw [dif_neg hv, dif_neg hv]; simp
      rw [hev_f] at hev_pole
      exact hpd_ne ((mul_eq_zero.mp hev_pole).resolve_left hnum_ne)
    -- Now dispatch `isCase1` (`Res1Poly ≠ 0` vs `Res2Poly ≠ 0`)!
    dsimp only [ResU3Poly, isCase1] at hResU3_g
    split_ifs at hResU3_g with hC1
    · -- Case 1: `Res1Poly(g) ≠ 0` -> if `eval f_res (pderiv (lagW3 1) A) = 0` for all `d0`,
      -- taking residue at `d0 = -α_v 0 / β_v 0` gives `eval g Res1Poly = 0`, contradiction!
      by_contra hA0
      have hres_all (d0 : K) (hl0 : α_v 0 + β_v 0 * d0 ≠ 0) (hHAd0 : eval ![d0, -α_v 1 / β_v 1, q 4] HA_low2 ≠ 0) :
          eval (fun v ↦
            if hv : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4 then
              let w5 : Cube.InitialVertex 4 := ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩
              if Cube.weight w5.1 = 0 then g 0 else if Cube.weight w5.1 = 1 then g 1
              else if Cube.weight w5.1 = 2 then if w5.1 2 then g ⟨8 + (e2Idx5 w5).1, by omega⟩ else g 2
              else if w5.1 2 then g ⟨18 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 w5.1)).1, by omega⟩
              else match u2Idx5 w5 with | 0 => d0 | 1 => -α_v 1 / β_v 1 | _ => t3_v
            else if Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 4 then
              match lagW3Idx v with
              | 0 => -(B_v 0 + dB_v 0 * d0) / (α_v 0 + β_v 0 * d0)
              | 1 => 0
              | 2 => -eval ![d0, 0, 0] HB_low2 / eval ![d0, 0, 0] HA_low2
              | 3 => q 4
            else 0) (pderiv (lagW3 1) A) = 0 :=
        by_contra fun hne ↦ hcoeff_res d0 hl0 hHAd0 hne hA0
      -- Multiply by `(α_v 0 + β_v 0 * d0) * HA_low2(d0)` -> univariate poly in `d0` vanishing cofinitely,
      -- evaluate at `d0 = -α_v 0 / β_v 0` -> forces `eval g Res1Poly = 0`!
      let HA_u : Polynomial K := aeval (![Polynomial.X, (0 : Polynomial K), 0, Polynomial.C t3_v] : Fin 4 → Polynomial K) HA_g
      let HB_u : Polynomial K := aeval (![Polynomial.X, (0 : Polynomial K), 0, Polynomial.C t3_v] : Fin 4 → Polynomial K) HB_g
      let pLin0 : Polynomial K := Polynomial.C (α_v 0) + Polynomial.C (β_v 0) * Polynomial.X
      let pNum0 : Polynomial K := -(Polynomial.C (B_v 0) + Polynomial.C (dB_v 0) * Polynomial.X)
      -- Clear `lagW3 2` denominator `HA_u` and `lagW3 0` denominator `pLin0`:
      -- `q0_sub v` has `X` at `u_0`, `0` at `lagW3 0`, `-HB_u / HA_u` at `lagW3 2`!
      -- Even simpler: since `pderiv (lagW3 1) A` is multiaffine in `lagW3 0` and `lagW3 2`,
      -- write `eval (f_res d0) (pderiv (lagW3 1) A)` cleared by `pLin0 * HA_u` explicitly!
      let f_base0 (d0 : K) : Vertex 4 → K := fun v ↦
        if hv : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4 then
          let w5 : Cube.InitialVertex 4 := ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩
          if Cube.weight w5.1 = 0 then g 0 else if Cube.weight w5.1 = 1 then g 1
          else if Cube.weight w5.1 = 2 then if w5.1 2 then g ⟨8 + (e2Idx5 w5).1, by omega⟩ else g 2
          else if w5.1 2 then g ⟨18 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 w5.1)).1, by omega⟩
          else match u2Idx5 w5 with | 0 => d0 | 1 => -α_v 1 / β_v 1 | _ => t3_v
        else if Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 4 then
          match lagW3Idx v with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => q 4
        else 0
      let q0_sub (v : Vertex 4) : Polynomial K :=
        if hv : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4 then
          let w5 : Cube.InitialVertex 4 := ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩
          if Cube.weight w5.1 = 3 ∧ w5.1 2 = false ∧ u2Idx5 w5 = 0 then Polynomial.X
          else Polynomial.C (f_base0 0 v)
        else Polynomial.C (f_base0 0 v)
      let A1 := pderiv (lagW3 1) A
      let p_total0 : Polynomial K :=
        pLin0 * (HA_u * aeval q0_sub A1 - HB_u * aeval q0_sub (pderiv (lagW3 2) A1)) +
        pNum0 * (HA_u * aeval q0_sub (pderiv (lagW3 0) A1) - HB_u * aeval q0_sub (pderiv (lagW3 0) (pderiv (lagW3 2) A1)))
      have hp0_zero : ∀ d0 : K, α_v 0 + β_v 0 * d0 ≠ 0 → HA_u.eval d0 ≠ 0 → p_total0.eval d0 = 0 := by
        intro d0 hl0 hHAu
        have hHA_ev : HA_u.eval d0 = eval ![d0, 0, 0] HA_low2 := by
          dsimp only [HA_u, HA_low2]; rw [eval_aeval_poly_zp, eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp
        have hHB_ev : HB_u.eval d0 = eval ![d0, 0, 0] HB_low2 := by
          dsimp only [HB_u, HB_low2]; rw [eval_aeval_poly_zp, eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp
        have hHAd0 : eval ![d0, -α_v 1 / β_v 1, q 4] HA_low2 ≠ 0 := by
          rw [hHA_ev] at hHAu
          convert hHAu using 1; dsimp only [HA_low2]; rw [eval_aeval_eq, eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp
        have h0 := hres_all d0 hl0 hHAd0
        have hev_q (Q : MvPolynomial (Vertex 4) K) : Polynomial.eval d0 (aeval q0_sub Q) = eval (f_base0 d0) Q := by
          rw [eval_aeval_poly_zp]; congr 2; funext v; dsimp only [q0_sub, f_base0]
          by_cases hv : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4
          · rw [dif_pos hv, dif_pos hv]
            by_cases hc : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 3 ∧ Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = false ∧
                u2Idx5 ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩ = 0
            · rw [if_pos hc]; simp [hc.1, hc.2.1, hc.2.2]
            · rw [if_neg hc]; simp only [Polynomial.eval_C]
              by_cases h0' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 0
              · simp [h0']
              · by_cases h1' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 1
                · simp [h0', h1']
                · by_cases h2' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 2
                  · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = true <;> simp [h0', h1', h2', hb]
                  · have h3' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 3 := by omega
                    by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = true
                    · simp [hv, h0', h1', h2', hb]
                    · simp only [hv, h0', h1', h2', hb, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
                      have hne0 : u2Idx5 ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩ ≠ 0 := fun h0'' ↦ hc ⟨h3', by cases h : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 <;> simp_all, h0''⟩
                      generalize hidx : u2Idx5 ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩ = m; fin_cases m
                      · exact absurd hidx hne0
                      · rfl
                      · rfl
                      · rfl
          · simp only [hv, ↓reduceDIte, Polynomial.eval_C]
        -- Expand `eval (f_res d0) A1` bilinearly in `(lagW3 0, lagW3 2)` around `f_base0 d0`!
        set z0v := -(B_v 0 + dB_v 0 * d0) / (α_v 0 + β_v 0 * d0)
        set z2v := -eval ![d0, 0, 0] HB_low2 / eval ![d0, 0, 0] HA_low2
        have hupd : (fun v ↦
            if hv : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4 then
              let w5 : Cube.InitialVertex 4 := ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩
              if Cube.weight w5.1 = 0 then g 0 else if Cube.weight w5.1 = 1 then g 1
              else if Cube.weight w5.1 = 2 then if w5.1 2 then g ⟨8 + (e2Idx5 w5).1, by omega⟩ else g 2
              else if w5.1 2 then g ⟨18 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 w5.1)).1, by omega⟩
              else match u2Idx5 w5 with | 0 => d0 | 1 => -α_v 1 / β_v 1 | _ => t3_v
            else if Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 4 then
              match lagW3Idx v with | 0 => z0v | 1 => 0 | 2 => z2v | 3 => q 4
            else 0) = Function.update (Function.update (f_base0 d0) (lagW3 2) z2v) (lagW3 0) z0v := by
          funext v; by_cases hv0 : v = lagW3 0
          · subst hv0; rw [Function.update_self]
            have hwt4 : Cube.weight (Fin.insertNth (3 : Fin 5) true (lagW3 0)) = 4 := by rw [weight_insertNth_true_3, weight_lagW3_eq]
            simp [show ¬ Cube.weight (Fin.insertNth (3 : Fin 5) true (lagW3 0)) < 4 by omega, hwt4, lagW3Idx_lagW3]
          · rw [Function.update_of_ne hv0]
            by_cases hv2 : v = lagW3 2
            · subst hv2; rw [Function.update_self]
              have hwt4 : Cube.weight (Fin.insertNth (3 : Fin 5) true (lagW3 2)) = 4 := by rw [weight_insertNth_true_3, weight_lagW3_eq]
              simp [show ¬ Cube.weight (Fin.insertNth (3 : Fin 5) true (lagW3 2)) < 4 by omega, hwt4, lagW3Idx_lagW3]
            · rw [Function.update_of_ne hv2]; dsimp only [f_base0]
              by_cases hv : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4
              · rw [dif_pos hv, dif_pos hv]
              · rw [dif_neg hv, dif_neg hv]
                by_cases h4 : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 4
                · rw [if_pos h4, if_pos h4]
                  have h3v : Cube.weight v = 3 := by have := weight_insertNth_true_3 v; omega
                  have hn0 : lagW3Idx v ≠ 0 := fun hm ↦ hv0 (by rw [← lagW3_lagW3Idx h3v, hm])
                  have hn2 : lagW3Idx v ≠ 2 := fun hm ↦ hv2 (by rw [← lagW3_lagW3Idx h3v, hm])
                  generalize hidx : lagW3Idx v = m; fin_cases m
                  · exact absurd hidx hn0
                  · rfl
                  · exact absurd hidx hn2
                  · rfl
                · rw [if_neg h4, if_neg h4]
        rw [hupd] at h0
        have hMA_A1 (w : Vertex 4) : A1.degreeOf w ≤ 1 := (degreeOf_pderiv_le _ _ _).trans (isMultiAffine_pderiv_top4V hMA w)
        have hMA_A1_2 (w : Vertex 4) : (pderiv (lagW3 2) A1).degreeOf w ≤ 1 := (degreeOf_pderiv_le _ _ _).trans (hMA_A1 w)
        have hf0_0 : f_base0 d0 (lagW3 0) = 0 := by
          dsimp only [f_base0]; have hwt4 : Cube.weight (Fin.insertNth (3 : Fin 5) true (lagW3 0)) = 4 := by rw [weight_insertNth_true_3, weight_lagW3_eq]
          simp [show ¬ Cube.weight (Fin.insertNth (3 : Fin 5) true (lagW3 0)) < 4 by omega, hwt4, lagW3Idx_lagW3]
        have hf0_2 : f_base0 d0 (lagW3 2) = 0 := by
          dsimp only [f_base0]; have hwt4 : Cube.weight (Fin.insertNth (3 : Fin 5) true (lagW3 2)) = 4 := by rw [weight_insertNth_true_3, weight_lagW3_eq]
          simp [show ¬ Cube.weight (Fin.insertNth (3 : Fin 5) true (lagW3 2)) < 4 by omega, hwt4, lagW3Idx_lagW3]
        have hstep1 := eval_update_of_degreeOf_le_one (hMA_A1 (lagW3 0)) (Function.update (f_base0 d0) (lagW3 2) z2v) z0v
        have hupd0_self : Function.update (Function.update (f_base0 d0) (lagW3 2) z2v) (lagW3 0) 0 =
            Function.update (f_base0 d0) (lagW3 2) z2v := by
          rw [Function.update_eq_self_iff, Function.update_of_ne (by decide : lagW3 (0 : Fin 4) ≠ lagW3 2)]; exact hf0_0
        rw [hupd0_self, h0] at hstep1
        have hstep2a := eval_update_of_degreeOf_le_one (hMA_A1 (lagW3 2)) (f_base0 d0) z2v
        have hstep2b := eval_update_of_degreeOf_le_one ((degreeOf_pderiv_le A1 (lagW3 0) (lagW3 2)).trans (hMA_A1 (lagW3 2))) (f_base0 d0) z2v
        have hf0_2_upd : Function.update (f_base0 d0) (lagW3 2) 0 = f_base0 d0 :=
          Function.update_eq_self_iff.mpr hf0_2.symm
        rw [hf0_2_upd] at hstep2a hstep2b
        have hcomm : pderiv (lagW3 2) (pderiv (lagW3 0) A1) = pderiv (lagW3 0) (pderiv (lagW3 2) A1) :=
          pderiv_comm' _ _ _
        rw [hcomm] at hstep2b
        dsimp only [p_total0, pLin0, pNum0]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, hev_q, hHA_ev, hHB_ev]
        have hHA_nz : eval ![d0, 0, 0] HA_low2 ≠ 0 := by rwa [← hHA_ev]
        have hmul := congrArg (fun x ↦ (α_v 0 + β_v 0 * d0) * eval ![d0, 0, 0] HA_low2 * x) hstep1.symm
        rw [hstep2a, hstep2b] at hmul; simp only [mul_zero] at hmul
        dsimp only [z0v, z2v] at hmul; field_simp [hl0, hHA_nz] at hmul; linear_combination hmul
      have hp0_eq0 : p_total0 = 0 := by
        by_contra hne
        have hHAu_ne : HA_u ≠ 0 := by
          intro h0'; apply hHA_low2_ne; apply mv_eq_zero_of_eval_eq_zero; intro p
          have hev := congrArg (Polynomial.eval (p 0)) h0'; rw [Polynomial.eval_zero] at hev
          dsimp only [HA_low2]; rw [eval_aeval_eq]; dsimp only [HA_u] at hev; rw [eval_aeval_poly_zp] at hev
          rw [← hev]; congr 2; funext m; fin_cases m <;> simp
        let bad : Finset K := p_total0.roots.toFinset ∪ HA_u.roots.toFinset ∪ {-α_v 0 / β_v 0}
        obtain ⟨d0, hd0⟩ := (Set.infinite_univ.sdiff bad.finite_toSet).nonempty
        simp only [Set.mem_diff, Set.mem_univ, true_and, Finset.mem_coe, bad, Finset.mem_union,
          Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.mem_roots hHAu_ne,
          Polynomial.IsRoot.def, Finset.mem_singleton, not_or] at hd0
        have hl0 : α_v 0 + β_v 0 * d0 ≠ 0 := fun h0' ↦ hd0.2 (by have hb : β_v 0 ≠ 0 := hβ_g 0; rw [eq_div_iff hb]; linear_combination h0')
        exact hd0.1.1 (hp0_zero d0 hl0 hd0.1.2)
      -- Evaluate `p_total0 = 0` at `d0 = -α_v 0 / β_v 0`!
      have hev_p0 := congrArg (Polynomial.eval (-α_v 0 / β_v 0)) hp0_eq0
      rw [Polynomial.eval_zero] at hev_p0; dsimp only [p_total0, pLin0, pNum0] at hev_p0
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X] at hev_p0
      have hl0_0 : α_v 0 + β_v 0 * (-α_v 0 / β_v 0) = 0 := by have hb : β_v 0 ≠ 0 := hβ_g 0; field_simp [hb]; ring
      rw [hl0_0, zero_mul, zero_add] at hev_p0
      have hnum0_ne : -(B_v 0 + dB_v 0 * (-α_v 0 / β_v 0)) ≠ 0 := by
        intro h0'; have hb : β_v 0 ≠ 0 := hβ_g 0; field_simp [hb] at h0'; have h1 := hW1_0_val 0 (by decide)
        apply hC0_0_g; rw [← h1]; linear_combination -h0'
      have hbr0 := (mul_eq_zero.mp hev_p0).resolve_left hnum0_ne
      -- Show `hbr0` implies `eval g Res1Poly = 0`, contradicting `hResU3_g`!
      have hDex1_g : eval g Dextra1 ≠ 0 := by
        dsimp only [Dextra1]; rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ hDβ_g) hβ1l2_g
      have hD1_g : eval g (DβK2 P true * Dextra1) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hDβ_g hDex1_g
      apply hResU3_g; dsimp only [Res1Poly]; rw [clearEvalMv_eval _ _ _ _ hD1_g]
      have hHAu_t0 : HA_u.eval (-α_v 0 / β_v 0) = eval g (β1Low2PolyK2 P true) / (eval g (DβK2 P true)) ^ (pderiv (lagW3 1) A).totalDegree := by
        rw [k2_β1Low2_ev P true g hβ_g, mul_div_cancel_left₀ _ (pow_ne_zero _ hDβ_g), ← eval_pderiv_topA_zp hMA]
        have hd1g : pderiv (1 : Fin 4) (topA P (g 0) (g 1) (g 2)) = HA_g := by
          rw [htopA_g, Derivation.leibniz, pderiv_eq_zero_of_deg0 hHAg1, smul_zero, zero_add]; simp [pderiv_X]
        rw [hd1g]; dsimp only [HA_u]; rw [eval_aeval_poly_zp]
        have e1 := eval_update_of_degreeOf_zero' hHAg1 (fun r ↦ -eval g (αPolyK2 P true r) / eval g (βPolyK2 P true r)) 0
        have e2 := eval_update_of_degreeOf_zero' hHAg2 (Function.update (fun r ↦ -eval g (αPolyK2 P true r) / eval g (βPolyK2 P true r)) 1 0) 0
        rw [← e1, ← e2]; congr 2; funext m; fin_cases m <;> simp [α_v, β_v, t3_v]
      have hHBu_t0 : HB_u.eval (-α_v 0 / β_v 0) = eval g (dB1Low2PolyK2 P true) / (eval g (DβK2 P true)) ^ (pderiv (lagW3 1) P).totalDegree := by
        dsimp only [dB1Low2PolyK2]; rw [clearEvalMv_eval _ _ _ _ hDβ_g, mul_div_cancel_left₀ _ (pow_ne_zero _ hDβ_g)]
        have harg' : (fun v ↦ eval g (if Cube.weight v = 0 then X 0 * DβK2 P true else if Cube.weight v = 1 then X 1 * DβK2 P true
            else if Cube.weight v = 2 then X 2 * DβK2 P true else if Cube.weight v = 3 then tNumK2 P true (lagW3Idx v) else 0) / eval g (DβK2 P true)) =
            topProfile (g 0) (g 1) (g 2) (fun r ↦ -eval g (αPolyK2 P true r) / eval g (βPolyK2 P true r)) 0 := by
          funext v; unfold topProfile; split_ifs with h0' h1' h2' h3'
          · simp only [map_mul, eval_X]; exact mul_div_cancel_right₀ _ hDβ_g
          · simp only [map_mul, eval_X]; exact mul_div_cancel_right₀ _ hDβ_g
          · simp only [map_mul, eval_X]; exact mul_div_cancel_right₀ _ hDβ_g
          · set r := lagW3Idx v; dsimp only [tNumK2, DβK2]; simp only [map_mul, map_neg, map_prod]
            rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval g (βPolyK2 P true s)) (Finset.mem_univ r)]
            have hpr : (∏ s ∈ Finset.univ.erase r, eval g (βPolyK2 P true s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ_g s
            field_simp [hβ_g r, hpr]
          · simp
        rw [harg']
        have hpdB : eval (topProfile (g 0) (g 1) (g 2) (fun r ↦ -eval g (αPolyK2 P true r) / eval g (βPolyK2 P true r)) 0) (pderiv (lagW3 1) P) =
            eval (fun r ↦ -eval g (αPolyK2 P true r) / eval g (βPolyK2 P true r)) (pderiv 1 (topB P (g 0) (g 1) (g 2))) := by
          have h1 := eval_update_of_degreeOf_le_one (isMultiAffine_topB hMA (g 0) (g 1) (g 2) 1) (fun r ↦ -eval g (αPolyK2 P true r) / eval g (βPolyK2 P true r)) 1
          have h2 := eval_update_of_degreeOf_le_one (hMA (lagW3 1)) (topProfile (g 0) (g 1) (g 2) (fun r ↦ -eval g (αPolyK2 P true r) / eval g (βPolyK2 P true r)) 0) 1
          have htp (c : K) : topProfile (g 0) (g 1) (g 2) (Function.update (fun r ↦ -eval g (αPolyK2 P true r) / eval g (βPolyK2 P true r)) 1 c) 0 =
              Function.update (topProfile (g 0) (g 1) (g 2) (fun r ↦ -eval g (αPolyK2 P true r) / eval g (βPolyK2 P true r)) 0) (lagW3 1) c := by
            funext v; by_cases hv : v = lagW3 1
            · subst hv; simp [topProfile, weight_lagW3_eq 1, lagW3Idx_lagW3]
            · rw [Function.update_of_ne hv]; unfold topProfile; split_ifs with h0' h1' h2' h3'
              · rfl
              · rfl
              · rfl
              · have hne : lagW3Idx v ≠ 1 := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3', hm])
                simp [hne]
              · rfl
          simp only [eval_topB, htp] at h1; linear_combination h1 - h2
        rw [hpdB]
        have hd1B : pderiv (1 : Fin 4) (topB P (g 0) (g 1) (g 2)) = HB_g := by
          rw [htopB_g, Derivation.leibniz, pderiv_eq_zero_of_deg0 hHBg1, smul_zero, zero_add]; simp [pderiv_X]
        rw [hd1B]; dsimp only [HB_u]; rw [eval_aeval_poly_zp]
        have e1 := eval_update_of_degreeOf_zero' hHBg1 (fun r ↦ -eval g (αPolyK2 P true r) / eval g (βPolyK2 P true r)) 0
        have e2 := eval_update_of_degreeOf_zero' hHBg2 (Function.update (fun r ↦ -eval g (αPolyK2 P true r) / eval g (βPolyK2 P true r)) 1 0) 0
        rw [← e1, ← e2]; congr 2; funext m; fin_cases m <;> simp [α_v, β_v, t3_v]
      have hz2_match : eval g z2Num1 / eval g (DβK2 P true * Dextra1) = -HB_u.eval (-α_v 0 / β_v 0) / HA_u.eval (-α_v 0 / β_v 0) := by
        rw [hHAu_t0, hHBu_t0]; dsimp only [z2Num1, Dextra1]
        simp only [map_mul, map_neg, map_pow, pow_succ]
        field_simp [hDβ_g, hβ1l2_g]
      have hev_q_t0 (Q : MvPolynomial (Vertex 4) K) : Polynomial.eval (-α_v 0 / β_v 0) (aeval q0_sub Q) = eval (f_base0 (-α_v 0 / β_v 0)) Q := by
        rw [eval_aeval_poly_zp]; congr 2; funext v; dsimp only [q0_sub, f_base0]
        by_cases hv : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4
        · rw [dif_pos hv, dif_pos hv]
          by_cases hc : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 3 ∧ Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = false ∧
              u2Idx5 ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩ = 0
          · rw [if_pos hc]; simp [hc.1, hc.2.1, hc.2.2]
          · rw [if_neg hc]; simp only [Polynomial.eval_C]
            by_cases h0' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 0
            · simp [h0']
            · by_cases h1' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 1
              · simp [h0', h1']
              · by_cases h2' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 2
                · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = true <;> simp [h0', h1', h2', hb]
                · have h3' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 3 := by omega
                  by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = true
                  · simp [hv, h0', h1', h2', hb]
                  · simp only [hv, h0', h1', h2', hb, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
                    have hne0 : u2Idx5 ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩ ≠ 0 := fun h0'' ↦ hc ⟨h3', by cases h : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 <;> simp_all, h0''⟩
                    generalize hidx : u2Idx5 ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩ = m; fin_cases m
                    · exact absurd hidx hne0
                    · rfl
                    · rfl
                    · rfl
        · simp only [hv, ↓reduceDIte, Polynomial.eval_C]
      have harg_res1 : (fun v ↦ eval g (up3SubClearedK2 P Dextra1 (tNumK2 P true 0 * Dextra1) 0 0 z2Num1 (C (q 4) * (DβK2 P true * Dextra1)) v) /
            eval g (DβK2 P true * Dextra1)) =
          Function.update (f_base0 (-α_v 0 / β_v 0)) (lagW3 2) (-HB_u.eval (-α_v 0 / β_v 0) / HA_u.eval (-α_v 0 / β_v 0)) := by
        funext v; rw [eval_up3SubClearedK2 P Dextra1 _ _ _ _ _ g hβ_g hDex1_g v]
        by_cases hv2 : v = lagW3 2
        · subst hv2; rw [Function.update_self]
          have hwt4 : Cube.weight (Fin.insertNth (3 : Fin 5) true (lagW3 2)) = 4 := by rw [weight_insertNth_true_3, weight_lagW3_eq]
          rw [dif_neg (by omega), if_pos hwt4, lagW3Idx_lagW3]; exact hz2_match
        · rw [Function.update_of_ne hv2]; dsimp only [f_base0]
          by_cases hv : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4
          · rw [dif_pos hv, dif_pos hv]
            by_cases h0' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 0
            · simp [h0']
            · by_cases h1' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 1
              · simp [h0', h1']
              · by_cases h2' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 2
                · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = true <;> simp [h0', h1', h2', hb]
                · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = true
                  · simp [h0', h1', h2', hb]
                  · simp only [h0', h1', h2', hb, Bool.false_eq_true, ↓reduceIte]
                    generalize hidx : u2Idx5 ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩ = m; fin_cases m
                    · change eval g (tNumK2 P true 0 * Dextra1) / eval g (DβK2 P true * Dextra1) = -α_v 0 / β_v 0
                      rw [map_mul (eval g) (tNumK2 P true 0) Dextra1, map_mul (eval g) (DβK2 P true) Dextra1, mul_div_mul_right _ _ hDex1_g]
                      dsimp only [tNumK2, DβK2, α_v, β_v]; simp only [map_mul, map_neg, map_prod]
                      rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval g (βPolyK2 P true s)) (Finset.mem_univ (0 : Fin 4))]
                      have hpr : (∏ s ∈ Finset.univ.erase (0 : Fin 4), eval g (βPolyK2 P true s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ_g s
                      field_simp [hβ_g 0, hpr]
                    · rfl
                    · rfl
                    · rfl
          · rw [dif_neg hv, dif_neg hv]
            by_cases h4 : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 4
            · rw [if_pos h4, if_pos h4]
              have h3v : Cube.weight v = 3 := by have := weight_insertNth_true_3 v; omega
              have hn2 : lagW3Idx v ≠ 2 := fun hm ↦ hv2 (by rw [← lagW3_lagW3Idx h3v, hm])
              generalize hidx : lagW3Idx v = m; fin_cases m
              · simp
              · simp
              · exact absurd hidx hn2
              · change eval g (C (q 4) * (DβK2 P true * Dextra1)) / eval g (DβK2 P true * Dextra1) = q 4
                simp only [map_mul, eval_C]; field_simp [hDβ_g, hDex1_g]
            · rw [if_neg h4, if_neg h4]
      rw [harg_res1]
      have hMA_012 : (pderiv (lagW3 0) A1).degreeOf (lagW3 2) ≤ 1 :=
        (degreeOf_pderiv_le _ _ _).trans ((degreeOf_pderiv_le _ _ _).trans (isMultiAffine_pderiv_top4V hMA (lagW3 2)))
      have hlin2 := eval_update_of_degreeOf_le_one hMA_012 (f_base0 (-α_v 0 / β_v 0)) (-HB_u.eval (-α_v 0 / β_v 0) / HA_u.eval (-α_v 0 / β_v 0))
      have hf2_0 : f_base0 (-α_v 0 / β_v 0) (lagW3 2) = 0 := by
        dsimp only [f_base0]; have hwt4 : Cube.weight (Fin.insertNth (3 : Fin 5) true (lagW3 2)) = 4 := by rw [weight_insertNth_true_3, weight_lagW3_eq]
        simp [show ¬ Cube.weight (Fin.insertNth (3 : Fin 5) true (lagW3 2)) < 4 by omega, hwt4, lagW3Idx_lagW3]
      rw [← hf2_0, Function.update_eq_self] at hlin2
      have hcomm2 : pderiv (lagW3 2) (pderiv (lagW3 0) A1) = pderiv (lagW3 0) (pderiv (lagW3 2) A1) := pderiv_comm' _ _ _
      rw [hcomm2] at hlin2
      rw [hev_q_t0, hev_q_t0] at hbr0
      have hHAu_ne0 : HA_u.eval (-α_v 0 / β_v 0) ≠ 0 := by rw [hHAu_t0]; exact div_ne_zero hβ1l2_g (pow_ne_zero _ hDβ_g)
      have hval0 : eval (Function.update (f_base0 (-α_v 0 / β_v 0)) (lagW3 2) (-HB_u.eval (-α_v 0 / β_v 0) / HA_u.eval (-α_v 0 / β_v 0))) (pderiv (lagW3 0) A1) = 0 := by
        apply mul_left_cancel₀ hHAu_ne0; rw [mul_zero, hlin2, mul_add, ← mul_assoc, mul_div_cancel₀ _ hHAu_ne0]; linear_combination hbr0
      rw [hval0, mul_zero]
    · -- Case 2: `Res2Poly(g) * β0Low0_q3(g) * β1Low2Q3(g) ≠ 0` -> apply `hcoeff_res (q 3)` directly!
      simp only [map_mul] at hResU3_g
      have hR2_g := left_ne_zero_of_mul (left_ne_zero_of_mul hResU3_g)
      have hβ0q3_g := right_ne_zero_of_mul (left_ne_zero_of_mul hResU3_g)
      have hβ1q3_g := right_ne_zero_of_mul hResU3_g
      have hl0_q3 : α_v 0 + β_v 0 * q 3 ≠ 0 := by
        dsimp only [β0Low0_q3] at hβ0q3_g; simpa [α_v, β_v, mul_comm] using hβ0q3_g
      have hHA_q3 : eval ![q 3, -α_v 1 / β_v 1, q 4] HA_low2 ≠ 0 := by
        dsimp only [β1Low2Q3] at hβ1q3_g; rw [clearEvalMv_eval _ _ _ _ hDβ_g] at hβ1q3_g
        have harg : (fun v ↦ eval g (low2AtQ3Sub v) / eval g (DβK2 P true)) = topProfile (g 0) (g 1) (g 2) ![q 3, 0, 0, t3_v] 0 := by
          funext v; dsimp only [low2AtQ3Sub]; unfold topProfile; split_ifs with h0' h1' h2' h3'
          · simp only [map_mul, eval_X]; exact mul_div_cancel_right₀ _ hDβ_g
          · simp only [map_mul, eval_X]; exact mul_div_cancel_right₀ _ hDβ_g
          · simp only [map_mul, eval_X]; exact mul_div_cancel_right₀ _ hDβ_g
          · generalize hidx : lagW3Idx v = m; fin_cases m
            · change eval g (C (q 3) * DβK2 P true) / eval g (DβK2 P true) = q 3
              simp only [map_mul, eval_C]; exact mul_div_cancel_right₀ _ hDβ_g
            · simp
            · simp
            · change eval g (tNumK2 P true 3) / eval g (DβK2 P true) = t3_v
              dsimp only [tNumK2, DβK2, t3_v, α_v, β_v]; simp only [map_mul, map_neg, map_prod]
              rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval g (βPolyK2 P true s)) (Finset.mem_univ (3 : Fin 4))]
              have hpr : (∏ s ∈ Finset.univ.erase (3 : Fin 4), eval g (βPolyK2 P true s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ_g s
              field_simp [hβ_g 3, hpr]
          · simp
        rw [harg, ← eval_pderiv_topA_zp hMA] at hβ1q3_g
        have hd1g : pderiv (1 : Fin 4) (topA P (g 0) (g 1) (g 2)) = HA_g := by
          rw [htopA_g, Derivation.leibniz, pderiv_eq_zero_of_deg0 hHAg1, smul_zero, zero_add]; simp [pderiv_X]
        rw [hd1g] at hβ1q3_g
        have hnz := right_ne_zero_of_mul hβ1q3_g
        dsimp only [HA_low2]; rw [eval_aeval_eq]
        convert hnz using 1; congr 2; funext m; fin_cases m <;> simp
      refine hcoeff_res (q 3) hl0_q3 hHA_q3 ?_
      have hDex2_g : eval g Dextra2 ≠ 0 := by
        dsimp only [Dextra2]; rw [map_mul, map_mul, map_pow]
        exact mul_ne_zero (mul_ne_zero hβ0q3_g (pow_ne_zero _ hDβ_g)) hβ1q3_g
      have hD2_g : eval g (DβK2 P true * Dextra2) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hDβ_g hDex2_g
      dsimp only [Res2Poly] at hR2_g; rw [clearEvalMv_eval _ _ _ _ hD2_g] at hR2_g
      have hR2_nz := right_ne_zero_of_mul hR2_g
      convert hR2_nz using 1; congr 2; funext v; rw [eval_up3SubClearedK2 P Dextra2 _ _ _ _ _ g hβ_g hDex2_g v]
      by_cases hv : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4
      · rw [dif_pos hv, dif_pos hv]
        by_cases h0' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 0
        · simp [h0']
        · by_cases h1' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 1
          · simp [h0', h1']
          · by_cases h2' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 2
            · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = true <;> simp [h0', h1', h2', hb]
            · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = true
              · simp [h0', h1', h2', hb]
              · simp only [h0', h1', h2', hb, Bool.false_eq_true, ↓reduceIte]
                generalize hidx : u2Idx5 ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩ = m; fin_cases m
                · change q 3 = eval g (C (q 3) * (DβK2 P true * Dextra2)) / eval g (DβK2 P true * Dextra2)
                  rw [map_mul, eval_C, mul_div_cancel_right₀ _ hD2_g]
                · rfl
                · rfl
                · rfl
      · rw [dif_neg hv, dif_neg hv]
        by_cases h4 : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 4
        · rw [if_pos h4, if_pos h4]
          generalize hidx : lagW3Idx v = m; fin_cases m
          · change -(B_v 0 + dB_v 0 * q 3) / (α_v 0 + β_v 0 * q 3) = eval g z0Num2 / eval g (DβK2 P true * Dextra2)
            dsimp only [z0Num2, z0AtQ3Num, Dextra2, β0Low0_q3, B0Base0, dB0Base0, B_v, dB_v, α_v, β_v]
            simp only [map_mul, map_neg, map_add, map_pow, eval_C, eval_rename, pow_succ]
            field_simp [hDβ_g, hβ0q3_g, hβ1q3_g]
          · simp
          · -- `z2Num2 / (Dβ * Dextra2) = -HB_low2(q 3) / HA_low2(q 3)`!
            have harg_q3 : (fun v ↦ eval g (low2AtQ3Sub v) / eval g (DβK2 P true)) = topProfile (g 0) (g 1) (g 2) ![q 3, 0, 0, t3_v] 0 := by
              funext u; dsimp only [low2AtQ3Sub]; unfold topProfile; split_ifs with h0' h1' h2' h3'
              · simp only [map_mul, eval_X]; exact mul_div_cancel_right₀ _ hDβ_g
              · simp only [map_mul, eval_X]; exact mul_div_cancel_right₀ _ hDβ_g
              · simp only [map_mul, eval_X]; exact mul_div_cancel_right₀ _ hDβ_g
              · generalize hidx' : lagW3Idx u = m'; fin_cases m'
                · change eval g (C (q 3) * DβK2 P true) / eval g (DβK2 P true) = q 3
                  simp only [map_mul, eval_C]; exact mul_div_cancel_right₀ _ hDβ_g
                · simp
                · simp
                · change eval g (tNumK2 P true 3) / eval g (DβK2 P true) = t3_v
                  dsimp only [tNumK2, DβK2, t3_v, α_v, β_v]; simp only [map_mul, map_neg, map_prod]
                  rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval g (βPolyK2 P true s)) (Finset.mem_univ (3 : Fin 4))]
                  have hpr : (∏ s ∈ Finset.univ.erase (3 : Fin 4), eval g (βPolyK2 P true s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ_g s
                  field_simp [hβ_g 3, hpr]
              · simp
            have hβ1_eq : eval g β1Low2Q3 = (eval g (DβK2 P true)) ^ (pderiv (lagW3 1) A).totalDegree * eval ![q 3, 0, 0] HA_low2 := by
              dsimp only [β1Low2Q3]; rw [clearEvalMv_eval _ _ _ _ hDβ_g, harg_q3, ← eval_pderiv_topA_zp hMA]
              have hd1g : pderiv (1 : Fin 4) (topA P (g 0) (g 1) (g 2)) = HA_g := by
                rw [htopA_g, Derivation.leibniz, pderiv_eq_zero_of_deg0 hHAg1, smul_zero, zero_add]; simp [pderiv_X]
              rw [hd1g]; congr 1; dsimp only [HA_low2]; rw [eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp
            have hdB1_eq : eval g dB1Low2Q3 = (eval g (DβK2 P true)) ^ (pderiv (lagW3 1) P).totalDegree * eval ![q 3, 0, 0] HB_low2 := by
              dsimp only [dB1Low2Q3]; rw [clearEvalMv_eval _ _ _ _ hDβ_g, harg_q3]
              congr 1
              have hpdB : eval (topProfile (g 0) (g 1) (g 2) ![q 3, 0, 0, t3_v] 0) (pderiv (lagW3 1) P) =
                  eval (![q 3, 0, 0, t3_v] : Fin 4 → K) (pderiv 1 (topB P (g 0) (g 1) (g 2))) := by
                have h1 := eval_update_of_degreeOf_le_one (isMultiAffine_topB hMA (g 0) (g 1) (g 2) 1) (![q 3, 0, 0, t3_v] : Fin 4 → K) 1
                have h2 := eval_update_of_degreeOf_le_one (hMA (lagW3 1)) (topProfile (g 0) (g 1) (g 2) ![q 3, 0, 0, t3_v] 0) 1
                have htp (c : K) : topProfile (g 0) (g 1) (g 2) (Function.update (![q 3, 0, 0, t3_v] : Fin 4 → K) 1 c) 0 =
                    Function.update (topProfile (g 0) (g 1) (g 2) ![q 3, 0, 0, t3_v] 0) (lagW3 1) c := by
                  funext u; by_cases hu : u = lagW3 1
                  · subst hu; simp [topProfile, weight_lagW3_eq 1, lagW3Idx_lagW3]
                  · rw [Function.update_of_ne hu]; unfold topProfile; split_ifs with h0' h1' h2' h3'
                    · rfl
                    · rfl
                    · rfl
                    · have hne : lagW3Idx u ≠ 1 := fun hm ↦ hu (by rw [← lagW3_lagW3Idx h3', hm])
                      simp [hne]
                    · rfl
                simp only [eval_topB, htp] at h1; linear_combination h1 - h2
              rw [hpdB]
              have hd1B : pderiv (1 : Fin 4) (topB P (g 0) (g 1) (g 2)) = HB_g := by
                rw [htopB_g, Derivation.leibniz, pderiv_eq_zero_of_deg0 hHBg1, smul_zero, zero_add]; simp [pderiv_X]
              rw [hd1B]; dsimp only [HB_low2]; rw [eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp
            change -eval ![q 3, 0, 0] HB_low2 / eval ![q 3, 0, 0] HA_low2 = eval g z2Num2 / eval g (DβK2 P true * Dextra2)
            dsimp only [z2Num2, Dextra2]; simp only [map_mul, map_neg, map_pow, pow_succ]
            rw [hβ1_eq, hdB1_eq]
            have hHA_nz : eval ![q 3, 0, 0] HA_low2 ≠ 0 := by
              convert hHA_q3 using 1; dsimp only [HA_low2]; rw [eval_aeval_eq, eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp
            field_simp [hDβ_g, hβ0q3_g, hHA_nz]
          · change q 4 = eval g (C (q 4) * (DβK2 P true * Dextra2)) / eval g (DβK2 P true * Dextra2)
            rw [map_mul, eval_C, mul_div_cancel_right₀ _ hD2_g]
        · rw [if_neg h4, if_neg h4]
  -- Pick ONE triple `p3 = ![d0, d1, z4]` avoiding `W2_3 = 0, Aup3_3 = 0, D3 = 0, d1 = t2_v, z4 = bMob 3`!
  let big3 : MvPolynomial (Fin 3) K := W2_3 * Aup3_3 * D3 * (X 1 - C t2_v) * (X 2 - C (bMob 3))
  have hbig3_ne : big3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hW2_3_ne hAup3_3_ne) hD3_ne) (mv_X_sub_C_ne_zero 1 t2_v)) (mv_X_sub_C_ne_zero 2 (bMob 3))
  obtain ⟨p3, hp3⟩ := CubeType.exists_eval_ne_zero_iff.mpr hbig3_ne
  simp only [big3, map_mul, map_sub, eval_X, eval_C] at hp3
  have hW2_p := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hp3)))
  have hAup3_p := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hp3)))
  have hD3_p := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hp3))
  have hd1_t2 := sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hp3))
  have hz4_b3 := sub_ne_zero.mp (right_ne_zero_of_mul hp3)
  set d0 := p3 0; set d1 := p3 1; set z4 := p3 2
  set d3 := cMob 3 / (z4 - bMob 3)
  have hd3_ne : d3 ≠ 0 := div_ne_zero (hcMob_ne 3 (by decide) hCk2_3_g) (sub_ne_zero.mpr hz4_b3)
  have hz4_eq : cMob 3 / d3 + bMob 3 = z4 := by dsimp only [d3]; have hc := hcMob_ne 3 (by decide) hCk2_3_g; field_simp [hc, sub_ne_zero.mpr hz4_b3]; ring
  have hD3_unpack : α_v 0 + β_v 0 * d0 ≠ 0 ∧ α_v 1 + β_v 1 * d1 ≠ 0 ∧ eval p3 HA_low2 ≠ 0 := by
    dsimp only [D3, lin0, lin1] at hD3_p; simp only [map_mul, map_add, eval_C, eval_X] at hD3_p
    exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hD3_p), right_ne_zero_of_mul (left_ne_zero_of_mul hD3_p), right_ne_zero_of_mul hD3_p⟩
  -- Build the `d2`-parameterized 5-cube curve `aCurve d2`!
  let aCurve (d2 : K) : Cube.InitialVertex 4 → SmoothRat K := fun w5 ↦
    if Cube.weight w5.1 = 0 then SmoothRat.const (g 0)
    else if Cube.weight w5.1 = 1 then SmoothRat.lin (g 1) (g ⟨3 + (w1Idx5 w5).1, by omega⟩)
    else if Cube.weight w5.1 = 2 then
      if w5.1 2 then SmoothRat.const (g ⟨8 + (e2Idx5 w5).1, by omega⟩)
      else SmoothRat.lin (g 2) (g ⟨12 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 w5.1)).1, by omega⟩)
    else -- weight 3
      if w5.1 2 then SmoothRat.const (g ⟨18 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 w5.1)).1, by omega⟩)
      else match u2Idx5 w5 with
        | 0 => SmoothRat.const d0
        | 1 => SmoothRat.const d1
        | 2 => SmoothRat.add (rootSR 2) (SmoothRat.powX k₂ d2)
        | 3 => SmoothRat.add (rootSR 3) (SmoothRat.powX k₂ d3)
  -- Run `SmoothRat.smoothRat_upper_cross_eq` at `d2 = 1` and `d2 = 2`!
  set z0_v := -(B_v 0 + dB_v 0 * d0) / (α_v 0 + β_v 0 * d0)
  set z1_v := -(B_v 1 + dB_v 1 * d1) / (α_v 1 + β_v 1 * d1)
  set z2_v := -eval p3 HB_low2 / eval p3 HA_low2
  have hlow_face_match (d2 : K) (r : Fin 4) :
      SmoothRat.lowerFaceSR (aCurve d2) ((2 : Fin 5).succAbove r) =
        Function.update (base r) (lagW3 (activeSlotK2 r))
          (match r with
           | 0 => SmoothRat.const d0
           | 1 => SmoothRat.const d1
           | 2 => SmoothRat.add (rootSR 2) (SmoothRat.powX k₂ d2)
           | 3 => SmoothRat.add (rootSR 3) (SmoothRat.powX k₂ d3)) := by
    funext v; unfold SmoothRat.lowerFaceSR
    by_cases hv : Cube.weight (Fin.insertNth ((2 : Fin 5).succAbove r) false v) < 4
    · rw [dif_pos hv]
      by_cases hva : v = lagW3 (activeSlotK2 r)
      · subst hva; rw [Function.update_self]; dsimp only [aCurve]
        have hwt : Cube.weight (Fin.insertNth ((2 : Fin 5).succAbove r) false (lagW3 (activeSlotK2 r))) = 3 := by
          rw [weight_insertNth_false_eq, weight_lagW3_eq]
        have hb2 : Fin.insertNth (α := fun _ ↦ Bool) ((2 : Fin 5).succAbove r) false (lagW3 (activeSlotK2 r)) 2 = false := by
          clear * -; revert r; decide
        have hidx : u2Idx5 ⟨Fin.insertNth ((2 : Fin 5).succAbove r) false (lagW3 (activeSlotK2 r)), hv⟩ = r := by
          clear * -; revert r hv; decide
        simp [hwt, hb2, hidx]
      · rw [Function.update_of_ne hva]; dsimp only [aCurve, base, baseLowerSRK2]; rw [dif_pos hv]
        have hwt := weight_insertNth_false_eq ((2 : Fin 5).succAbove r) v
        by_cases h0' : Cube.weight v = 0
        · simp [hwt, h0', gX₀K2]
        · by_cases h1' : Cube.weight v = 1
          · simp [hwt, h0', h1', gX₁K2, gDvK2]
          · by_cases h2' : Cube.weight v = 2
            · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) ((2 : Fin 5).succAbove r) false v 2 = true
              · simp [hwt, h0', h1', h2', hb, gE2K2, gDe2K2, SmoothRat.const, SmoothRat.lin]
              · simp [hwt, h0', h1', h2', hb, gX₂K2, gDeK2]
            · have h3' : Cube.weight v = 3 := by omega
              have hne : lagW3Idx v ≠ activeSlotK2 r := fun hm ↦ hva (by rw [← lagW3_lagW3Idx h3', hm])
              have hb2 : Fin.insertNth (α := fun _ ↦ Bool) ((2 : Fin 5).succAbove r) false v 2 = true := by
                clear * - h3' hne; revert r v h3' hne; decide
              simp [hwt, h0', h1', h2', h3', hne, hb2, gWK2]
    · rw [dif_neg hv]
      have hne : v ≠ lagW3 (activeSlotK2 r) := fun hc ↦ hv (by rw [hc, weight_insertNth_false_eq, weight_lagW3_eq]; omega)
      rw [Function.update_of_ne hne]; dsimp only [base, baseLowerSRK2]; rw [dif_neg hv]
  have hrun (d2 : K) (hd2 : d2 ≠ 0) :
      let u := cMob 2 / d2 + bMob 2
      let z_vec := ![z0_v, z1_v, u, z4]
      eval (up2OfZ z_vec) P * eval (fun v ↦ eval p3 (up3Sub3 v) / eval p3 D3) A =
        eval (fun v ↦ eval p3 (up3Sub3 v) / eval p3 D3) P * eval (up2OfZ z_vec) A := by
    intro u z_vec
    -- Build `zSR : Fin 5 → SmoothRat K` (order 0 on faces 0, 1, 2; order `k₂` on faces 3, 4)!
    have hA_low01 (r : Fin 4) (hr : r.1 < 2) (hl : α_v r + β_v r * (if r = 0 then d0 else d1) ≠ 0) :
        let A_f := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d2) ((2 : Fin 5).succAbove r)) A
        let B_f := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d2) ((2 : Fin 5).succAbove r)) P
        ∃ (hAm : A_f.num.coeff 0 ≠ 0),
          (SmoothRat.solveOrderK 0 A_f B_f (fun j hj ↦ (Nat.not_lt_zero j hj).elim) (fun j hj ↦ (Nat.not_lt_zero j hj).elim) hAm).val0 =
            if r = 0 then z0_v else z1_v := by
      intro A_f B_f
      have hact : activeSlotK2 r = 1 := by simp [activeSlotK2, hr]
      have hval0_f : (fun v ↦ (SmoothRat.lowerFaceSR (aCurve d2) ((2 : Fin 5).succAbove r) v).val0) =
          Function.update (fun v ↦ eval (g ∘ embLowK2 r) (aLK2 true 1 v)) (lagW3 1) (if r = 0 then d0 else d1) := by
        funext v; rw [hlow_face_match d2 r]
        by_cases hv : v = lagW3 1
        · subst hv; rw [Function.update_self, ← hact, Function.update_self]
          fin_cases r
          · simp [SmoothRat.val0_const]
          · simp [SmoothRat.val0_const]
          · simp at hr
          · simp at hr
        · rw [Function.update_of_ne hv, hact, Function.update_of_ne hv]; dsimp only [base]; rw [k2_base_eq_lin, hact, SmoothRat.val0_lin]
      have hA_val0 : A_f.val0 = α_v r + β_v r * (if r = 0 then d0 else d1) := by
        dsimp only [A_f]; rw [SmoothRat.evalMv_val0, hval0_f]
        have hlin := eval_update_of_degreeOf_le_one (isMultiAffine_pderiv_top4V hMA (lagW3 1))
          (fun v ↦ eval (g ∘ embLowK2 r) (aLK2 true 1 v)) (if r = 0 then d0 else d1)
        have h0' : Function.update (fun v ↦ eval (g ∘ embLowK2 r) (aLK2 true 1 v)) (lagW3 1) 0 =
            fun v ↦ eval (g ∘ embLowK2 r) (aLK2 true 1 v) := by
          rw [Function.update_eq_self_iff]; simp [aLK2, weight_lagW3_eq 1, lagW3Idx_lagW3]
        rw [h0'] at hlin; rw [hlin]
        dsimp only [α_v, β_v, αPolyK2, βPolyK2]; rw [eval_rename, eval_rename, hact, eval_aeval_eq, eval_aeval_eq]; ring
      have hB_val0 : B_f.val0 = B_v r + dB_v r * (if r = 0 then d0 else d1) := by
        dsimp only [B_f]; rw [SmoothRat.evalMv_val0, hval0_f]
        have hlin := eval_update_of_degreeOf_le_one (hMA (lagW3 1))
          (fun v ↦ eval (g ∘ embLowK2 r) (aLK2 true 1 v)) (if r = 0 then d0 else d1)
        have h0' : Function.update (fun v ↦ eval (g ∘ embLowK2 r) (aLK2 true 1 v)) (lagW3 1) 0 =
            fun v ↦ eval (g ∘ embLowK2 r) (aLK2 true 1 v) := by
          rw [Function.update_eq_self_iff]; simp [aLK2, weight_lagW3_eq 1, lagW3Idx_lagW3]
        rw [h0'] at hlin; rw [hlin]; dsimp only [B_v, dB_v]; rw [eval_aeval_eq, eval_aeval_eq]; ring
      have hAm : A_f.num.coeff 0 ≠ 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]; intro h0'; apply hl; rw [← hA_val0]; unfold SmoothRat.val0; rw [h0', zero_div]
      refine ⟨hAm, ?_⟩
      rw [SmoothRat.solveOrderK_val0, Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero]
      change -B_f.val0 / A_f.val0 = _; rw [hA_val0, hB_val0]; split_ifs with hr0
      · subst hr0; rfl
      · have hr1 : r = 1 := by fin_cases r <;> first | exact absurd rfl hr0 | rfl | omega
        subst hr1; rfl
    have hA_low2 :
        let A_2 := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d2) 2) A
        let B_2 := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d2) 2) P
        ∃ (hAm : A_2.num.coeff 0 ≠ 0),
          (SmoothRat.solveOrderK 0 A_2 B_2 (fun j hj ↦ (Nat.not_lt_zero j hj).elim) (fun j hj ↦ (Nat.not_lt_zero j hj).elim) hAm).val0 = z2_v := by
      intro A_2 B_2
      have hval0_2 : (fun v ↦ (SmoothRat.lowerFaceSR (aCurve d2) 2 v).val0) =
          topProfile (g 0) (g 1) (g 2) ![d0, d1, t2_v, t3_v] 0 := by
        funext v; unfold SmoothRat.lowerFaceSR topProfile
        by_cases hv : Cube.weight (Fin.insertNth (2 : Fin 5) false v) < 4
        · rw [dif_pos hv]; have hwt := weight_insertNth_false_eq 2 v
          have hb2 : Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) false v 2 = false := Fin.insertNth_apply_same (α := fun _ ↦ Bool) 2 false v
          dsimp only [aCurve]; rw [hwt]
          by_cases h0' : Cube.weight v = 0
          · simp [h0', SmoothRat.val0_const]
          · by_cases h1' : Cube.weight v = 1
            · simp [h0', h1', SmoothRat.val0_lin]
            · by_cases h2' : Cube.weight v = 2
              · simp [h0', h1', h2', hb2, SmoothRat.val0_lin]
              · have hle := Cube.CountingCompletion.weight_le v; have h3' : Cube.weight v = 3 := by omega
                have hidx : u2Idx5 ⟨Fin.insertNth (2 : Fin 5) false v, hv⟩ = lagW3Idx v := by
                  unfold u2Idx5; rw [Fin.removeNth_insertNth]
                simp only [h0', h1', h2', h3', show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, hb2, Bool.false_eq_true, hidx]
                have hroot_val (r : Fin 4) : (rootSR r).val0 = -α_v r / β_v r := by
                  dsimp only [rootSR, SmoothRat.div, SmoothRat.neg, SmoothRat.val0, α_v, β_v]; simp only [Polynomial.eval_mul, Polynomial.eval_neg]
                  have hlin_b : base r = fun u ↦ SmoothRat.lin (eval (g ∘ embLowK2 r) (aLK2 true (activeSlotK2 r) u)) (eval (g ∘ embLowK2 r) (bLK2 true (activeSlotK2 r) u)) :=
                    funext (k2_base_eq_lin true g r)
                  have hβden1 : (βSR r).den = 1 := by dsimp only [βSR]; rw [hlin_b]; simp [SmoothRat.evalMv, SmoothRat.lin]
                  have hαden1 : (αSR r).den = 1 := by
                    dsimp only [αSR]; rw [hlin_b]
                    have hupd : Function.update (fun u ↦ SmoothRat.lin (eval (g ∘ embLowK2 r) (aLK2 true (activeSlotK2 r) u)) (eval (g ∘ embLowK2 r) (bLK2 true (activeSlotK2 r) u))) (lagW3 (activeSlotK2 r)) (SmoothRat.const 0) =
                        fun u ↦ SmoothRat.lin (eval (g ∘ embLowK2 r) (aLK2 true (activeSlotK2 r) u)) (eval (g ∘ embLowK2 r) (bLK2 true (activeSlotK2 r) u)) := by
                      funext u; by_cases hu : u = lagW3 (activeSlotK2 r)
                      · subst hu; simp [aLK2, bLK2, weight_lagW3_eq, lagW3Idx_lagW3, SmoothRat.const, SmoothRat.lin]
                      · rw [Function.update_of_ne hu]
                    rw [hupd]; simp [SmoothRat.evalMv, SmoothRat.lin]
                  rw [k2_αPoly_ev, k2_βPoly_ev]; dsimp only [αSR, βSR, A] at *
                  have hβn := hβ_num0 r; rw [hβden1, hαden1, Polynomial.eval_one, mul_one, one_mul]
                generalize hm : lagW3Idx v = m; fin_cases m
                · simp [SmoothRat.val0_const]
                · simp [SmoothRat.val0_const]
                · have hadd0 : (SmoothRat.add (rootSR 2) (SmoothRat.powX k₂ d2)).val0 = (rootSR 2).val0 := by
                    unfold SmoothRat.add SmoothRat.powX SmoothRat.val0; simp [zero_pow (by omega : k₂ ≠ 0)]
                  rw [hadd0, hroot_val 2]; rfl
                · have hadd0 : (SmoothRat.add (rootSR 3) (SmoothRat.powX k₂ d3)).val0 = (rootSR 3).val0 := by
                    unfold SmoothRat.add SmoothRat.powX SmoothRat.val0; simp [zero_pow (by omega : k₂ ≠ 0)]
                  rw [hadd0, hroot_val 3]; rfl
        · rw [dif_neg hv, SmoothRat.val0_const]
          have h4v : Cube.weight v = 4 := by have := weight_insertNth_false_eq 2 v; have := Cube.CountingCompletion.weight_le v; omega
          simp [h4v]
      have hA_val0 : A_2.val0 = (d1 - t2_v) * eval p3 HA_low2 := by
        dsimp only [A_2]; rw [SmoothRat.evalMv_val0, hval0_2, ← eval_topA, htopA_g]
        simp only [map_mul, map_sub, eval_X, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        congr 1; dsimp only [HA_low2]; rw [eval_aeval_eq]
        have harg : (fun v : Fin 4 ↦ eval p3 (![X 0, 0, 0, C t3_v] v)) = ![d0, 0, 0, t3_v] := by
          funext m; fin_cases m <;> simp [d0]
        rw [harg]
        have e1 := eval_update_of_degreeOf_zero' hHAg1 (![d0, 0, 0, t3_v] : Fin 4 → K) d1
        have e2 := eval_update_of_degreeOf_zero' hHAg2 (Function.update (![d0, 0, 0, t3_v] : Fin 4 → K) 1 d1) t2_v
        rw [← e1, ← e2]; congr 2; funext m; fin_cases m <;> simp
      have hB_val0 : B_2.val0 = (d1 - t2_v) * eval p3 HB_low2 := by
        dsimp only [B_2]; rw [SmoothRat.evalMv_val0, hval0_2, ← eval_topB, htopB_g]
        simp only [map_mul, map_sub, eval_X, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        congr 1; dsimp only [HB_low2]; rw [eval_aeval_eq]
        have harg : (fun v : Fin 4 ↦ eval p3 (![X 0, 0, 0, C t3_v] v)) = ![d0, 0, 0, t3_v] := by
          funext m; fin_cases m <;> simp [d0]
        rw [harg]
        have e1 := eval_update_of_degreeOf_zero' hHBg1 (![d0, 0, 0, t3_v] : Fin 4 → K) d1
        have e2 := eval_update_of_degreeOf_zero' hHBg2 (Function.update (![d0, 0, 0, t3_v] : Fin 4 → K) 1 d1) t2_v
        rw [← e1, ← e2]; congr 2; funext m; fin_cases m <;> simp
      have hAm : A_2.num.coeff 0 ≠ 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]; intro h0'
        have hnz : (d1 - t2_v) * eval p3 HA_low2 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hd1_t2) hD3_unpack.2.2
        apply hnz; rw [← hA_val0]; unfold SmoothRat.val0; rw [h0', zero_div]
      refine ⟨hAm, ?_⟩
      rw [SmoothRat.solveOrderK_val0, Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero]
      change -B_2.val0 / A_2.val0 = z2_v; rw [hA_val0, hB_val0]; dsimp only [z2_v]
      field_simp [sub_ne_zero.mpr hd1_t2, hD3_unpack.2.2]
    have hA_low34 (r : Fin 4) (hr : 2 ≤ r.1) (dr : K) (hdr : dr ≠ 0) (hCk : eval g (Ck2Poly r) ≠ 0)
        (hmatch : SmoothRat.lowerFaceSR (aCurve d2) ((2 : Fin 5).succAbove r) =
          Function.update (base r) (lagW3 2) (SmoothRat.add (rootSR r) (SmoothRat.powX k₂ dr))) :
        let A_r := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d2) ((2 : Fin 5).succAbove r)) A
        let B_r := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d2) ((2 : Fin 5).succAbove r)) P
        ∃ (hAlt : ∀ j < k₂, A_r.num.coeff j = 0) (hBlt : ∀ j < k₂, B_r.num.coeff j = 0) (hAk : A_r.num.coeff k₂ ≠ 0),
          (SmoothRat.solveOrderK k₂ A_r B_r hAlt hBlt hAk).val0 = cMob r / dr + bMob r := by
      intro A_r B_r
      have hact : activeSlotK2 r = 2 := by simp [activeSlotK2, show ¬ r.1 < 2 by omega]
      have hβn : (SmoothRat.evalMv (base r) (pderiv (lagW3 2) A)).num.eval 0 ≠ 0 := by rw [← hact]; exact hβ_num0 r
      have hp := solveRootSR_props hMA 2 (base r) (baseLowerSRK2_top4V true g r) k₂ dr hdr hβn (hW2_lt_r r hr)
      dsimp only at hp
      have hroot_eq : SmoothRat.div (SmoothRat.neg (SmoothRat.evalMv (Function.update (base r) (lagW3 2) (SmoothRat.const 0)) A))
          (SmoothRat.evalMv (base r) (pderiv (lagW3 2) A)) hβn = rootSR r := by
        dsimp only [rootSR, αSR, βSR]; simp only [hact]
      rw [hroot_eq, ← hmatch] at hp
      obtain ⟨hAlt, hAk_div, hAk, hBlt, hBk_div⟩ := hp
      refine ⟨hAlt, hBlt, hAk, ?_⟩
      rw [SmoothRat.solveOrderK_val0, hAk_div, hBk_div]
      dsimp only [cMob, bMob, βSR, dBSR, A, W₂]; simp only [hact]
      have hβv : (SmoothRat.evalMv (base r) (pderiv (lagW3 2) (pderiv top4V P))).val0 ≠ 0 := div_ne_zero hβn (SmoothRat.evalMv (base r) _).hden0
      field_simp [hdr, hβv]; ring
    obtain ⟨hAm0, hz0_val⟩ := hA_low01 0 (by decide) hD3_unpack.1
    obtain ⟨hAm1, hz1_val⟩ := hA_low01 1 (by decide) hD3_unpack.2.1
    obtain ⟨hAm2, hz2_val⟩ := hA_low2
    obtain ⟨hAlt3, hBlt3, hAk3, hz3_val⟩ := hA_low34 2 (by decide) d2 hd2 hCk2_2_g (by simpa [activeSlotK2] using hlow_face_match d2 2)
    obtain ⟨hAlt4, hBlt4, hAk4, hz4_val⟩ := hA_low34 3 (by decide) d3 hd3_ne hCk2_3_g (by simpa [activeSlotK2] using hlow_face_match d2 3)
    let zSR (f : Fin 5) : SmoothRat K :=
      match f with
      | 0 => SmoothRat.solveOrderK 0 _ (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d2) 0) P) (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim) (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim) hAm0
      | 1 => SmoothRat.solveOrderK 0 _ (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d2) 1) P) (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim) (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim) hAm1
      | 2 => SmoothRat.solveOrderK 0 _ (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d2) 2) P) (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim) (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim) hAm2
      | 3 => SmoothRat.solveOrderK k₂ _ _ hAlt3 hBlt3 hAk3
      | 4 => SmoothRat.solveOrderK k₂ _ _ hAlt4 hBlt4 hAk4
    have hcross := SmoothRat.smoothRat_upper_cross_eq h (aCurve d2) zSR
      (fun f ↦ by
        fin_cases f <;> intro h0
        · exact hAm0 (by change (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d2) ((2 : Fin 5).succAbove 0)) A).num = 0 at h0; rw [h0, Polynomial.coeff_zero])
        · exact hAm1 (by change (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d2) ((2 : Fin 5).succAbove 1)) A).num = 0 at h0; rw [h0, Polynomial.coeff_zero])
        · exact hAm2 (by change (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d2) 2) A).num = 0 at h0; rw [h0, Polynomial.coeff_zero])
        · exact hAk3 (by change (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d2) ((2 : Fin 5).succAbove 2)) A).num = 0 at h0; rw [h0, Polynomial.coeff_zero])
        · exact hAk4 (by change (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d2) ((2 : Fin 5).succAbove 3)) A).num = 0 at h0; rw [h0, Polynomial.coeff_zero]))
      (fun f ε hε0 ha_d hz_d hA_ne ↦ by
        have hlow_d : ∀ v, (SmoothRat.lowerFaceSR (aCurve d2) f v).den.eval ε ≠ 0 := fun v ↦ by
          unfold SmoothRat.lowerFaceSR; split_ifs; exact ha_d _; simp [SmoothRat.const]
        have hden_ev (Q : MvPolynomial (Vertex 4) K) :
            (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d2) f) Q).den.eval ε ≠ 0 := by
          dsimp only [SmoothRat.evalMv]; rw [Polynomial.eval_pow, Polynomial.eval_prod]
          exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hlow_d v)
        have hA_ev := SmoothRat.evalMv_evalAt (SmoothRat.lowerFaceSR (aCurve d2) f) A ε hlow_d
        have hB_ev := SmoothRat.evalMv_evalAt (SmoothRat.lowerFaceSR (aCurve d2) f) P ε hlow_d
        rw [SmoothRat.lowerFaceSR_evalAt] at hA_ev hB_ev
        have hnum_ne : (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d2) f) A).num.eval ε ≠ 0 := fun h0 ↦
          hA_ne (by rw [← hA_ev]; unfold SmoothRat.evalAt; rw [h0, zero_div])
        fin_cases f
        · exact (SmoothRat.solveOrderK_evalAt 0 _ _ _ _ hAm0 ε hε0 (hden_ev A) (hden_ev P) hnum_ne).trans (congrArg₂ (fun x y ↦ -x / y) hB_ev hA_ev)
        · exact (SmoothRat.solveOrderK_evalAt 0 _ _ _ _ hAm1 ε hε0 (hden_ev A) (hden_ev P) hnum_ne).trans (congrArg₂ (fun x y ↦ -x / y) hB_ev hA_ev)
        · exact (SmoothRat.solveOrderK_evalAt 0 _ _ _ _ hAm2 ε hε0 (hden_ev A) (hden_ev P) hnum_ne).trans (congrArg₂ (fun x y ↦ -x / y) hB_ev hA_ev)
        · exact (SmoothRat.solveOrderK_evalAt k₂ _ _ hAlt3 hBlt3 hAk3 ε hε0 (hden_ev A) (hden_ev P) hnum_ne).trans (congrArg₂ (fun x y ↦ -x / y) hB_ev hA_ev)
        · exact (SmoothRat.solveOrderK_evalAt k₂ _ _ hAlt4 hBlt4 hAk4 ε hε0 (hden_ev A) (hden_ev P) hnum_ne).trans (congrArg₂ (fun x y ↦ -x / y) hB_ev hA_ev))
      2 3
    have hup2_eq : (fun v ↦ (SmoothRat.upperFaceSR (aCurve d2) zSR 2 v).val0) = up2OfZ z_vec := by
      funext v; unfold SmoothRat.upperFaceSR up2OfZ
      have hwt_t := weight_insertNth_true_2 v
      by_cases h0' : Cube.weight v = 0
      · have hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v) < 4 := by omega
        simp [hlt, hwt_t, h0', aCurve, SmoothRat.val0_lin]
      · by_cases h1' : Cube.weight v = 1
        · have hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v) < 4 := by omega
          have hb2 : Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) true v 2 = true := Fin.insertNth_apply_same (α := fun _ ↦ Bool) 2 true v
          have he2 : e2Idx5 ⟨Fin.insertNth (2 : Fin 5) true v, hlt⟩ = lagW1Idx v := by unfold e2Idx5; rw [Fin.removeNth_insertNth]
          simp [hlt, hwt_t, h0', h1', aCurve, hb2, he2, SmoothRat.val0_const]
        · by_cases h2' : Cube.weight v = 2
          · have hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v) < 4 := by omega
            have hb2 : Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) true v 2 = true := Fin.insertNth_apply_same (α := fun _ ↦ Bool) 2 true v
            have hrem : Fin.removeNth (α := fun _ ↦ Bool) 2 (Fin.insertNth (2 : Fin 5) true v) = v := Fin.removeNth_insertNth (α := fun _ ↦ Bool) 2 true v
            simp [hlt, hwt_t, h0', h1', h2', aCurve, hb2, hrem, SmoothRat.val0_const]
          · by_cases h3' : Cube.weight v = 3
            · have hlt : ¬ Cube.weight (Fin.insertNth (2 : Fin 5) true v) < 4 := by omega
              have h4 : Cube.weight (Fin.insertNth (2 : Fin 5) true v) = 4 := by omega
              have hmiss : missCoord (Fin.insertNth (2 : Fin 5) true v) = (2 : Fin 5).succAbove (lagW3Idx v) := by
                have haux : ∀ m : Fin 4, missCoord (Fin.insertNth (2 : Fin 5) true (lagW3 m)) = (2 : Fin 5).succAbove m := by decide
                have hveq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx h3').symm
                conv_lhs => rw [hveq]
                exact haux (lagW3Idx v)
              simp only [hlt, ↓reduceDIte, h4, h0', h1', h2', h3', ↓reduceIte, hmiss]
              generalize hm : lagW3Idx v = m; fin_cases m
              · simpa [zSR, z_vec] using hz0_val
              · simpa [zSR, z_vec] using hz1_val
              · simpa [zSR, z_vec, u] using hz3_val
              · simpa [zSR, z_vec, hz4_eq] using hz4_val
            · have hle := Cube.CountingCompletion.weight_le v; have h4v : Cube.weight v = 4 := by omega
              simp [show ¬ Cube.weight (Fin.insertNth (2 : Fin 5) true v) < 4 by omega,
                show Cube.weight (Fin.insertNth (2 : Fin 5) true v) ≠ 4 by omega, h0', h1', h2', h3', SmoothRat.val0_const]
    have hup3_eq : (fun v ↦ (SmoothRat.upperFaceSR (aCurve d2) zSR 3 v).val0) =
        (fun v ↦ eval p3 (up3Sub3 v) / eval p3 D3) := by
      funext v; unfold SmoothRat.upperFaceSR up3Sub3
      have hwt_t := weight_insertNth_true_3 v
      by_cases hv : Cube.weight (Fin.insertNth (3 : Fin 5) true v) < 4
      · rw [dif_pos hv, dif_pos hv]; dsimp only [aCurve]
        by_cases h0' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 0
        · simp [h0', SmoothRat.val0_const, hD3_p]
        · by_cases h1' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 1
          · simp [h0', h1', SmoothRat.val0_lin, hD3_p]
          · by_cases h2' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 2
            · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = true
              · simp [h0', h1', h2', hb, SmoothRat.val0_const, hD3_p]
              · simp [h0', h1', h2', hb, SmoothRat.val0_lin, hD3_p]
            · have h3' : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 3 := by omega
              by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 = true
              · simp [h0', h1', h2', hb, SmoothRat.val0_const, hD3_p]
              · have hne2 := u2Idx5_insertNth_true_3_ne_2 v hv h3' (by cases h : Fin.insertNth (α := fun _ ↦ Bool) (3 : Fin 5) true v 2 <;> simp_all)
                simp only [h0', h1', h2', hb, Bool.false_eq_true, ↓reduceIte]
                generalize hidx : u2Idx5 ⟨Fin.insertNth (3 : Fin 5) true v, hv⟩ = m; fin_cases m
                · simp [SmoothRat.val0_const, d0, hD3_p]
                · simp [SmoothRat.val0_const, d1, hD3_p]
                · exact absurd hidx hne2
                · change (SmoothRat.add (rootSR 3) (SmoothRat.powX k₂ d3)).val0 = eval p3 (C t3_v * D3) / eval p3 D3
                  have hadd0 : (SmoothRat.add (rootSR 3) (SmoothRat.powX k₂ d3)).val0 = (rootSR 3).val0 := by
                    unfold SmoothRat.add SmoothRat.powX SmoothRat.val0; simp [zero_pow (by omega : k₂ ≠ 0), (rootSR 3).hden0]
                  have hroot3 : (rootSR 3).val0 = t3_v := by
                    dsimp only [rootSR, SmoothRat.div, SmoothRat.neg, SmoothRat.val0, t3_v, α_v, β_v]; simp only [Polynomial.eval_mul, Polynomial.eval_neg]
                    have hlin_b : base 3 = fun u ↦ SmoothRat.lin (eval (g ∘ embLowK2 3) (aLK2 true 2 u)) (eval (g ∘ embLowK2 3) (bLK2 true 2 u)) :=
                      funext (k2_base_eq_lin true g 3)
                    have hβden1 : (βSR 3).den = 1 := by dsimp only [βSR]; rw [hlin_b]; simp [SmoothRat.evalMv, SmoothRat.lin]
                    have hαden1 : (αSR 3).den = 1 := by
                      dsimp only [αSR, activeSlotK2]; rw [hlin_b]
                      have hupd : Function.update (fun u ↦ SmoothRat.lin (eval (g ∘ embLowK2 3) (aLK2 true 2 u)) (eval (g ∘ embLowK2 3) (bLK2 true 2 u))) (lagW3 2) (SmoothRat.const 0) =
                          fun u ↦ SmoothRat.lin (eval (g ∘ embLowK2 3) (aLK2 true 2 u)) (eval (g ∘ embLowK2 3) (bLK2 true 2 u)) := by
                        funext u; by_cases hu : u = lagW3 2
                        · subst hu; simp [aLK2, bLK2, weight_lagW3_eq, lagW3Idx_lagW3, SmoothRat.const, SmoothRat.lin]
                        · rw [Function.update_of_ne hu]
                      change (SmoothRat.evalMv (Function.update (fun u ↦ SmoothRat.lin (eval (g ∘ embLowK2 3) (aLK2 true 2 u)) (eval (g ∘ embLowK2 3) (bLK2 true 2 u))) (lagW3 2) (SmoothRat.const 0)) A).den = 1
                      rw [hupd]; simp [SmoothRat.evalMv, SmoothRat.lin]
                    rw [k2_αPoly_ev, k2_βPoly_ev]; dsimp only [αSR, βSR, A] at *
                    rw [hβden1, hαden1, Polynomial.eval_one, mul_one, one_mul]
                  rw [hadd0, hroot3, map_mul, eval_C]; field_simp [hD3_p]
      · rw [dif_neg hv, dif_neg hv]
        by_cases h4 : Cube.weight (Fin.insertNth (3 : Fin 5) true v) = 4
        · rw [if_pos h4, if_pos h4]
          have h3v : Cube.weight v = 3 := by omega
          have hmiss : missCoord (Fin.insertNth (3 : Fin 5) true v) = (3 : Fin 5).succAbove (lagW3Idx v) := by
            have haux : ∀ m : Fin 4, missCoord (Fin.insertNth (3 : Fin 5) true (lagW3 m)) = (3 : Fin 5).succAbove m := by decide
            have hveq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx h3v).symm
            conv_lhs => rw [hveq]
            exact haux (lagW3Idx v)
          rw [hmiss]
          have hD3_eq : eval p3 D3 = (α_v 0 + β_v 0 * d0) * (α_v 1 + β_v 1 * d1) * eval p3 HA_low2 := by
            dsimp only [D3, lin0, lin1, d0, d1]; simp
          have hd0_p3 : p3 0 = d0 := rfl
          have hd1_p3 : p3 1 = d1 := rfl
          generalize hm : lagW3Idx v = m; fin_cases m
          · change (zSR 0).val0 = eval p3 (numZ0 * lin1 * HA_low2) / eval p3 D3
            rw [show (zSR 0).val0 = z0_v by simpa [zSR] using hz0_val]
            dsimp only [numZ0, lin1, z0_v]; simp only [map_mul, map_neg, map_add, eval_C, eval_X, hd0_p3, hd1_p3]
            rw [hD3_eq]; field_simp [hD3_unpack.1, hD3_unpack.2.1, hD3_unpack.2.2]
          · change (zSR 1).val0 = eval p3 (numZ1 * lin0 * HA_low2) / eval p3 D3
            rw [show (zSR 1).val0 = z1_v by simpa [zSR] using hz1_val]
            dsimp only [numZ1, lin0, z1_v]; simp only [map_mul, map_neg, map_add, eval_C, eval_X, hd0_p3, hd1_p3]
            rw [hD3_eq]; field_simp [hD3_unpack.1, hD3_unpack.2.1, hD3_unpack.2.2]
          · change (zSR 2).val0 = eval p3 (-HB_low2 * lin0 * lin1) / eval p3 D3
            rw [show (zSR 2).val0 = z2_v by simpa [zSR] using hz2_val]
            dsimp only [lin0, lin1, z2_v]; simp only [map_mul, map_neg, map_add, eval_C, eval_X, hd0_p3, hd1_p3]
            rw [hD3_eq]; field_simp [hD3_unpack.1, hD3_unpack.2.1, hD3_unpack.2.2]
          · change (zSR 4).val0 = eval p3 (X 2 * D3) / eval p3 D3
            rw [show (zSR 4).val0 = z4 by simpa [zSR, hz4_eq] using hz4_val]
            simp only [map_mul, eval_X]; dsimp only [z4]; field_simp [hD3_p]
        · rw [if_neg h4, if_neg h4, SmoothRat.val0_const, map_zero, zero_div]
    rw [hup2_eq, hup3_eq] at hcross; exact hcross
  -- Eliminate `upper_3` between `d2 = 1` and `d2 = 2`!
  have h1 := hrun 1 one_ne_zero
  have h2 := hrun 2 (by norm_num)
  have hu_ne : cMob 2 / 1 + bMob 2 ≠ cMob 2 / 2 + bMob 2 := by
    intro heq; apply hcMob_ne 2 (by decide) hCk2_2_g
    have h2ne : (2 : K) ≠ 0 := by norm_num
    have hsub : cMob 2 / 1 - cMob 2 / 2 = 0 := by linear_combination heq
    field_simp [h2ne] at hsub; linear_combination hsub
  have hAup3_ne' : eval (fun v ↦ eval p3 (up3Sub3 v) / eval p3 D3) A ≠ 0 := by
    dsimp only [Aup3_3] at hAup3_p; rw [clearEvalMv_eval _ _ _ _ hD3_p] at hAup3_p
    exact right_ne_zero_of_mul hAup3_p
  set base_up2 := up2OfZ ![z0_v, z1_v, 0, z4]
  have hup2_upd (u : K) : up2OfZ ![z0_v, z1_v, u, z4] = Function.update base_up2 (lagW3 2) u := by
    funext v; by_cases hv : v = lagW3 2
    · subst hv; rw [Function.update_self]; simp [up2OfZ, weight_lagW3_eq 2, lagW3Idx_lagW3]
    · rw [Function.update_of_ne hv]; dsimp only [base_up2, up2OfZ]
      split_ifs with h0' h1' h2' h3'
      · rfl
      · rfl
      · rfl
      · have hne2 : lagW3Idx v ≠ 2 := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3', hm])
        generalize hm : lagW3Idx v = m; fin_cases m
        · rfl
        · rfl
        · exact absurd hm hne2
        · rfl
      · rfl
  dsimp only at h1 h2
  rw [hup2_upd] at h1 h2
  have hcross12 : eval (Function.update base_up2 (lagW3 2) (cMob 2 / 1 + bMob 2)) P *
      eval (Function.update base_up2 (lagW3 2) (cMob 2 / 2 + bMob 2)) A =
    eval (Function.update base_up2 (lagW3 2) (cMob 2 / 2 + bMob 2)) P *
      eval (Function.update base_up2 (lagW3 2) (cMob 2 / 1 + bMob 2)) A := by
    apply mul_left_cancel₀ hAup3_ne'
    linear_combination eval (Function.update base_up2 (lagW3 2) (cMob 2 / 2 + bMob 2)) A * h1 -
      eval (Function.update base_up2 (lagW3 2) (cMob 2 / 1 + bMob 2)) A * h2
  have htop0 : base_up2 top4V = 0 := by simp [base_up2, up2OfZ, weight_top4V_eq]
  have hWk0 := eval_solveWronskian_eq_zero_of_two_points hMA 2 htop0 hu_ne hcross12
  -- Show `eval base_up2 W₂ = 0` contradicts `hW2_p`!
  dsimp only [W2_3] at hW2_p; rw [clearEvalMv_eval _ _ _ _ hD3_p, hW2_4_ev] at hW2_p
  have harg_w2 : up2OfZ (fun r ↦ eval p3 (subZ_W2 r) / eval p3 D3) = base_up2 := by
    funext v; dsimp only [base_up2, up2OfZ]; split_ifs with h0' h1' h2' h3'
    · rfl
    · rfl
    · rfl
    · have hD3_eq : eval p3 D3 = (α_v 0 + β_v 0 * d0) * (α_v 1 + β_v 1 * d1) * eval p3 HA_low2 := by
        dsimp only [D3, lin0, lin1, d0, d1]; simp
      have hd0_p3 : p3 0 = d0 := rfl
      have hd1_p3 : p3 1 = d1 := rfl
      generalize hm : lagW3Idx v = m; fin_cases m
      · change eval p3 (numZ0 * lin1 * HA_low2) / eval p3 D3 = z0_v
        dsimp only [numZ0, lin1, z0_v]; simp only [map_mul, map_neg, map_add, eval_C, eval_X, hd0_p3, hd1_p3]
        rw [hD3_eq]; field_simp [hD3_unpack.1, hD3_unpack.2.1, hD3_unpack.2.2]
      · change eval p3 (numZ1 * lin0 * HA_low2) / eval p3 D3 = z1_v
        dsimp only [numZ1, lin0, z1_v]; simp only [map_mul, map_neg, map_add, eval_C, eval_X, hd0_p3, hd1_p3]
        rw [hD3_eq]; field_simp [hD3_unpack.1, hD3_unpack.2.1, hD3_unpack.2.2]
      · change eval p3 (0 : MvPolynomial (Fin 3) K) / eval p3 D3 = 0
        rw [map_zero, zero_div]
      · change eval p3 (X 2 * D3) / eval p3 D3 = z4
        rw [map_mul, eval_X, mul_div_cancel_right₀ _ hD3_p]
    · rfl
  rw [harg_w2, hWk0, mul_zero] at hW2_p; exact hW2_p rfl

end FourFaceK2ZeroPos

end IntegrableSystems.BHCC.GlobalO1LevelProp
