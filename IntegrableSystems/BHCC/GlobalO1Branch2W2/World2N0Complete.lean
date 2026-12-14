module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N0Finish
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N0StarCHigher

/-!
# World II `|N| = 0` Complete Unconditional Closure (`not_worldII_N0_of_isBHCCPoly`)

This module proves **`Btop3_eq_zero`** (`B_top(x₀, x₁, w₂, x₃) = 0`) for every `|N| = 0` normal-form
`Q`, combining:
1. `¬ H3` branch: pure-`dy` perturbation `edge23Curve 1 1 (Sum.elim e_dy 0)` + `G_all_faces_eq_zero`,
2. `H3` branch: lexicographic `edge23Curve 1 100 (Sum.elim e_dy e_dz)` + `G_all_faces_class_of_upperDy_zero`
   + the 10-line `k₀ ≤ 5 < 6` coefficient contradiction on `R_p * A² = U_p * lam²`.

Then `Btop3_eq_zero` ⇒ `layer2_peel_H1_of_Btop3_zero` (`H1`) ⇒ `layer1_peel_H2` (`H2`) ⇒
`layer1_peel_H3` (`H3`) ⇒ `false_of_H1_H2_H3` ⇒ **`False`**, closing `|N| = 0` unconditionally
in ALL degrees `d ≤ 16`!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV pairV)
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2

section World2N0CompleteSec

variable {K : Type*} [Field K]

/-- 6-variable lower-face pure-`dy` shifted polynomial `B_top(x 0, x 1, x 2 + dy, x 3)` in `Pair4`. -/
def shiftBw2 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : MvPolynomial Pair4 K :=
  eval₂ C (fun v ↦
    if weight v = 0 then C (x 0)
    else if weight v = 1 then C (x 1)
    else if weight v = 2 then C (x 2) + X (vertexToPair4 v)
    else if weight v = 3 then C (x 3)
    else 0) (killVarBT top4V Q)

/-- 8-variable upper-face pure-`(s, Z)` shifted polynomial `B_top(x 1, x 2 + s, x 3, Z)` in `Fin 4 ⊕ Fin 4`. -/
def shiftF8 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : MvPolynomial (Fin 4 ⊕ Fin 4) K :=
  eval₂ C (fun v ↦
    if weight v = 0 then C (x 1)
    else if weight v = 1 then C (x 2) + X (Sum.inl (singCoord4 v))
    else if weight v = 2 then C (x 3)
    else if weight v = 3 then X (Sum.inr (missCoord4 v))
    else 0) (killVarBT top4V Q)

private lemma eval_shiftBw2 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (f : Pair4 → K) :
    MvPolynomial.eval f (shiftBw2 Q x) =
      MvPolynomial.eval (prof01w2w3 (x 0) (x 1) (fun p ↦ x 2 + f p) (fun _ ↦ x 3)) (killVarBT top4V Q) := by
  unfold shiftBw2; rw [eval_eval₂]
  have hid : (MvPolynomial.eval f).comp C = RingHom.id K := by ext c; simp
  rw [hid]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
  refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
  unfold prof01w2w3; split_ifs <;> simp

private lemma eval_shiftF8 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (f : Fin 4 ⊕ Fin 4 → K) :
    MvPolynomial.eval f (shiftF8 Q x) =
      MvPolynomial.eval (prof0w1w2w3 (x 1) (fun q ↦ x 2 + f (Sum.inl q)) (fun _ ↦ x 3) (fun q ↦ f (Sum.inr q)))
        (killVarBT top4V Q) := by
  unfold shiftF8; rw [eval_eval₂]
  have hid : (MvPolynomial.eval f).comp C = RingHom.id K := by ext c; simp
  rw [hid]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
  refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
  unfold prof0w1w2w3; split_ifs <;> simp

private lemma eval₂_C_eval₂_C_c {α β γ : Type*} (f : α → MvPolynomial β K)
    (g : β → MvPolynomial γ K) (P : MvPolynomial α K) :
    eval₂ C g (eval₂ C f P) = eval₂ C (fun a ↦ eval₂ C g (f a)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [eval₂_add, hp, hq]
  | mul_X p a hp => simp [eval₂_mul, eval₂_X, hp]

private lemma eval₂_PS_eval₂_C_c {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (g : τ → PowerSeries K) (P : MvPolynomial σ K) :
    eval₂ PowerSeries.C g (eval₂ C f P) = eval₂ PowerSeries.C (fun v ↦ eval₂ PowerSeries.C g (f v)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, hp, hq]
  | mul_X p v hp => simp only [eval₂_mul, eval₂_X, hp]

private lemma isMA_killVarBT_top4V_c {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    IsMultiAffine (killVarBT top4V Q) := by
  classical
  intro v; rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
  have hne := mem_support_iff.mp hm; rw [coeff_killVarBT] at hne
  split_ifs at hne with h
  · exact (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans (hMA v)
  · exact absurd rfl hne

private lemma isMA_eval₂_disj_c {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {P : MvPolynomial σ K} (hMA : IsMA P) (f : σ → MvPolynomial τ K)
    (hf_deg : ∀ v u, (f v).degreeOf u ≤ 1)
    (hf_disj : ∀ v₁ v₂ u, v₁ ≠ v₂ → (f v₁).degreeOf u ≠ 0 → (f v₂).degreeOf u = 0) :
    IsMA (eval₂ C f P) := by
  classical
  intro u
  conv_lhs => rw [P.as_sum, eval₂_sum]
  rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
  have hmne := mem_support_iff.mp hm; rw [coeff_sum] at hmne
  obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmne
  refine (monomial_le_degreeOf u (mem_support_iff.mpr hcs)).trans ?_
  rw [eval₂_monomial]; refine (degreeOf_mul_le u _ _).trans ?_
  rw [degreeOf_C, zero_add, Finsupp.prod]
  have hpow : ∀ (n : ℕ) (R : MvPolynomial τ K), (R ^ n).degreeOf u ≤ n * R.degreeOf u := by
    intro n R; induction n with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ]; refine (degreeOf_mul_le u _ _).trans ?_
      have := add_le_add ihk (le_refl (R.degreeOf u)); nlinarith
  have hprod_le : ∀ (t : Finset σ),
      (∏ v ∈ t, (f v) ^ s v).degreeOf u ≤ ∑ v ∈ t, s v * (f v).degreeOf u := by
    intro t; induction t using Finset.induction_on with
    | empty => simp
    | insert a w ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (degreeOf_mul_le u _ _).trans (add_le_add (hpow (s a) (f a)) ih)
  refine (hprod_le s.support).trans ?_
  by_cases hex : ∃ v₀ ∈ s.support, (f v₀).degreeOf u ≠ 0
  · obtain ⟨v₀, hv₀, hv₀ne⟩ := hex
    rw [Finset.sum_eq_single v₀]
    · have hsv₀ : s v₀ ≤ 1 := (monomial_le_degreeOf v₀ hs).trans (hMA v₀)
      have hfv₀ : (f v₀).degreeOf u ≤ 1 := hf_deg v₀ u
      nlinarith
    · intro v _ hvne; rw [hf_disj v₀ v u hvne.symm hv₀ne, mul_zero]
    · intro h; exact absurd hv₀ h
  · push Not at hex
    rw [Finset.sum_eq_zero fun v hv ↦ by rw [hex v hv, mul_zero]]; exact Nat.zero_le 1

private lemma isMA_shiftBw2 {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (x : Fin 4 → K) :
    IsMA (shiftBw2 Q x) := by
  refine isMA_eval₂_disj_c (isMA_killVarBT_top4V_c hMA) _ (fun v u ↦ ?_) (fun v₁ v₂ u hne h1 ↦ ?_)
  · by_cases h0 : weight v = 0
    · rw [if_pos h0]; simp
    · rw [if_neg h0]; by_cases h1 : weight v = 1
      · rw [if_pos h1]; simp
      · rw [if_neg h1]; by_cases h2 : weight v = 2
        · rw [if_pos h2]; exact (degreeOf_add_le u _ _).trans (by rw [degreeOf_C, degreeOf_X]; split_ifs <;> omega)
        · rw [if_neg h2]; by_cases h3 : weight v = 3
          · rw [if_pos h3]; simp
          · rw [if_neg h3]; simp
  · have hdeg_C_add (c : K) (a : Pair4) : ((C c + X a : MvPolynomial Pair4 K).degreeOf u ≠ 0) → a = u := by
      intro h; by_contra hnu; apply h
      exact Nat.eq_zero_of_le_zero ((degreeOf_add_le u _ _).trans (by rw [degreeOf_C, degreeOf_X, if_neg (Ne.symm hnu)]; simp))
    have hdeg_C_add0 (c : K) (a : Pair4) (hnu : a ≠ u) : (C c + X a : MvPolynomial Pair4 K).degreeOf u = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_add_le u _ _).trans (by rw [degreeOf_C, degreeOf_X, if_neg (Ne.symm hnu)]; simp))
    by_cases h10 : weight v₁ = 0; · rw [if_pos h10] at h1; simp at h1
    rw [if_neg h10] at h1; by_cases h11 : weight v₁ = 1; · rw [if_pos h11] at h1; simp at h1
    rw [if_neg h11] at h1; by_cases h12 : weight v₁ = 2
    · rw [if_pos h12] at h1
      have hu := hdeg_C_add (x 2) (vertexToPair4 v₁) h1
      by_cases h20 : weight v₂ = 0; · rw [if_pos h20]; simp
      rw [if_neg h20]; by_cases h21 : weight v₂ = 1; · rw [if_pos h21]; simp
      rw [if_neg h21]; by_cases h22 : weight v₂ = 2
      · rw [if_pos h22]
        exact hdeg_C_add0 (x 2) (vertexToPair4 v₂) fun h2u ↦ hne (by
          rw [← pair4ToVertex_vertexToPair4 h12, ← pair4ToVertex_vertexToPair4 h22, hu, h2u])
      · rw [if_neg h22]; by_cases h23 : weight v₂ = 3
        · rw [if_pos h23]; simp
        · rw [if_neg h23]; simp
    · rw [if_neg h12] at h1; by_cases h13 : weight v₁ = 3
      · rw [if_pos h13] at h1; simp at h1
      · rw [if_neg h13] at h1; simp at h1

private lemma isMA_shiftF8 {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (x : Fin 4 → K) :
    IsMA (shiftF8 Q x) := by
  refine isMA_eval₂_disj_c (isMA_killVarBT_top4V_c hMA) _ (fun v u ↦ ?_) (fun v₁ v₂ u hne h1 ↦ ?_)
  · by_cases h0 : weight v = 0; · rw [if_pos h0]; simp
    rw [if_neg h0]; by_cases h1 : weight v = 1
    · rw [if_pos h1]; exact (degreeOf_add_le u _ _).trans (by rw [degreeOf_C, degreeOf_X]; split_ifs <;> omega)
    · rw [if_neg h1]; by_cases h2 : weight v = 2; · rw [if_pos h2]; simp
      rw [if_neg h2]; by_cases h3 : weight v = 3
      · rw [if_pos h3, degreeOf_X]; split_ifs <;> omega
      · rw [if_neg h3]; simp
  · have hdeg_C_add (c : K) (a : Fin 4 ⊕ Fin 4) :
        ((C c + X a : MvPolynomial (Fin 4 ⊕ Fin 4) K).degreeOf u ≠ 0) → a = u := by
      intro h; by_contra hnu; apply h
      exact Nat.eq_zero_of_le_zero ((degreeOf_add_le u _ _).trans (by rw [degreeOf_C, degreeOf_X, if_neg (Ne.symm hnu)]; simp))
    have hdeg_C_add0 (c : K) (a : Fin 4 ⊕ Fin 4) (hnu : a ≠ u) :
        (C c + X a : MvPolynomial (Fin 4 ⊕ Fin 4) K).degreeOf u = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_add_le u _ _).trans (by rw [degreeOf_C, degreeOf_X, if_neg (Ne.symm hnu)]; simp))
    by_cases h10 : weight v₁ = 0; · rw [if_pos h10] at h1; simp at h1
    rw [if_neg h10] at h1; by_cases h11 : weight v₁ = 1
    · rw [if_pos h11] at h1
      have hu := hdeg_C_add (x 2) (Sum.inl (singCoord4 v₁)) h1
      by_cases h20 : weight v₂ = 0; · rw [if_pos h20]; simp
      rw [if_neg h20]; by_cases h21 : weight v₂ = 1
      · rw [if_pos h21]
        exact hdeg_C_add0 (x 2) (Sum.inl (singCoord4 v₂)) fun h2u ↦ hne (by
          rw [← singV_singCoord4 h11, ← singV_singCoord4 h21, Sum.inl.inj (hu.trans h2u.symm)])
      · rw [if_neg h21]; by_cases h22 : weight v₂ = 2; · rw [if_pos h22]; simp
        rw [if_neg h22]; by_cases h23 : weight v₂ = 3
        · rw [if_pos h23, ← hu, degreeOf_X]; simp
        · rw [if_neg h23]; simp
    · rw [if_neg h11] at h1; by_cases h12 : weight v₁ = 2; · rw [if_pos h12] at h1; simp at h1
      rw [if_neg h12] at h1; by_cases h13 : weight v₁ = 3
      · rw [if_pos h13] at h1
        have hu : Sum.inr (missCoord4 v₁) = u := by
          by_contra hnu; apply h1; rw [degreeOf_X, if_neg (Ne.symm hnu)]
        by_cases h20 : weight v₂ = 0; · rw [if_pos h20]; simp
        rw [if_neg h20]; by_cases h21 : weight v₂ = 1
        · rw [if_pos h21]; exact hdeg_C_add0 (x 2) (Sum.inl (singCoord4 v₂)) (by rw [← hu]; simp)
        · rw [if_neg h21]; by_cases h22 : weight v₂ = 2; · rw [if_pos h22]; simp
          rw [if_neg h22]; by_cases h23 : weight v₂ = 3
          · rw [if_pos h23]
            have hnu2 : Sum.inr (missCoord4 v₂) ≠ u := fun h2u ↦ hne (by
              rw [← lagW3_missCoord4 h13, ← lagW3_missCoord4 h23, Sum.inr.inj (hu.trans h2u.symm)])
            rw [degreeOf_X, if_neg (Ne.symm hnu2)]
          · rw [if_neg h23]; simp
      · rw [if_neg h13] at h1; simp at h1

private lemma isMA_shiftF14_c {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (x : Fin 4 → K) :
    IsMA (shiftF14 Q x) := by
  refine isMA_eval₂_disj_c (isMA_killVarBT_top4V_c hMA) _ (fun v u ↦ ?_) (fun v₁ v₂ u hne h1 ↦ ?_)
  · by_cases h0 : weight v = 0; · rw [if_pos h0]; simp
    rw [if_neg h0]; by_cases h1 : weight v = 1
    · rw [if_pos h1]; exact (degreeOf_add_le u _ _).trans (by rw [degreeOf_C, degreeOf_X]; split_ifs <;> omega)
    · rw [if_neg h1]; by_cases h2 : weight v = 2
      · rw [if_pos h2]; exact (degreeOf_add_le u _ _).trans (by rw [degreeOf_C, degreeOf_X]; split_ifs <;> omega)
      · rw [if_neg h2]; by_cases h3 : weight v = 3
        · rw [if_pos h3, degreeOf_X]; split_ifs <;> omega
        · rw [if_neg h3]; simp
  · have hdeg_C_add (c : K) (a : Var14) : ((C c + X a : MvPolynomial Var14 K).degreeOf u ≠ 0) → a = u := by
      intro h; by_contra hnu; apply h
      exact Nat.eq_zero_of_le_zero ((degreeOf_add_le u _ _).trans (by rw [degreeOf_C, degreeOf_X, if_neg (Ne.symm hnu)]; simp))
    have hdeg_C_add0 (c : K) (a : Var14) (hnu : a ≠ u) : (C c + X a : MvPolynomial Var14 K).degreeOf u = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_add_le u _ _).trans (by rw [degreeOf_C, degreeOf_X, if_neg (Ne.symm hnu)]; simp))
    by_cases h10 : weight v₁ = 0; · rw [if_pos h10] at h1; simp at h1
    rw [if_neg h10] at h1; by_cases h11 : weight v₁ = 1
    · rw [if_pos h11] at h1
      have hu := hdeg_C_add (x 2) (Sum.inl (singCoord4 v₁)) h1
      by_cases h20 : weight v₂ = 0; · rw [if_pos h20]; simp
      rw [if_neg h20]; by_cases h21 : weight v₂ = 1
      · rw [if_pos h21]
        exact hdeg_C_add0 (x 2) (Sum.inl (singCoord4 v₂)) fun h2u ↦ hne (by
          rw [← singV_singCoord4 h11, ← singV_singCoord4 h21, Sum.inl.inj (hu.trans h2u.symm)])
      · rw [if_neg h21]; by_cases h22 : weight v₂ = 2
        · rw [if_pos h22]; exact hdeg_C_add0 (x 3) (Sum.inr (Sum.inl (vertexToPair4 v₂))) (by rw [← hu]; simp)
        · rw [if_neg h22]; by_cases h23 : weight v₂ = 3
          · rw [if_pos h23, ← hu, degreeOf_X]; simp
          · rw [if_neg h23]; simp
    · rw [if_neg h11] at h1; by_cases h12 : weight v₁ = 2
      · rw [if_pos h12] at h1
        have hu := hdeg_C_add (x 3) (Sum.inr (Sum.inl (vertexToPair4 v₁))) h1
        by_cases h20 : weight v₂ = 0; · rw [if_pos h20]; simp
        rw [if_neg h20]; by_cases h21 : weight v₂ = 1
        · rw [if_pos h21]; exact hdeg_C_add0 (x 2) (Sum.inl (singCoord4 v₂)) (by rw [← hu]; simp)
        · rw [if_neg h21]; by_cases h22 : weight v₂ = 2
          · rw [if_pos h22]
            exact hdeg_C_add0 (x 3) (Sum.inr (Sum.inl (vertexToPair4 v₂))) fun h2u ↦ hne (by
              rw [← pair4ToVertex_vertexToPair4 h12, ← pair4ToVertex_vertexToPair4 h22,
                Sum.inl.inj (Sum.inr.inj (hu.trans h2u.symm))])
          · rw [if_neg h22]; by_cases h23 : weight v₂ = 3
            · rw [if_pos h23, ← hu, degreeOf_X]; simp
            · rw [if_neg h23]; simp
      · rw [if_neg h12] at h1; by_cases h13 : weight v₁ = 3
        · rw [if_pos h13] at h1
          have hu : Sum.inr (Sum.inr (missCoord4 v₁)) = u := by
            by_contra hnu; apply h1; rw [degreeOf_X, if_neg (Ne.symm hnu)]
          by_cases h20 : weight v₂ = 0; · rw [if_pos h20]; simp
          rw [if_neg h20]; by_cases h21 : weight v₂ = 1
          · rw [if_pos h21]; exact hdeg_C_add0 (x 2) (Sum.inl (singCoord4 v₂)) (by rw [← hu]; simp)
          · rw [if_neg h21]; by_cases h22 : weight v₂ = 2
            · rw [if_pos h22]; exact hdeg_C_add0 (x 3) (Sum.inr (Sum.inl (vertexToPair4 v₂))) (by rw [← hu]; simp)
            · rw [if_neg h22]; by_cases h23 : weight v₂ = 3
              · rw [if_pos h23]
                have hnu2 : Sum.inr (Sum.inr (missCoord4 v₂)) ≠ u := fun h2u ↦ hne (by
                  rw [← lagW3_missCoord4 h13, ← lagW3_missCoord4 h23, Sum.inr.inj (Sum.inr.inj (hu.trans h2u.symm))])
                rw [degreeOf_X, if_neg (Ne.symm hnu2)]
              · rw [if_neg h23]; simp
        · rw [if_neg h13] at h1; simp at h1

/-- Direct evaluation of `lowerB4 (polyFn Q) j` on `edge23Curve 1 b (Sum.elim e_dy e_dz)` (`e_dz = 0` gives exact `shiftBw2`;
for general `e_dz` with `b = 100`, all `t`-coefficients `< 100` match `shiftBw2`!). -/
private lemma eval₂_lowerB4_edge23_c [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (x : Fin 4 → K) (a b : ℕ) (e : Var20 → K) (j : Fin 5) :
    eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge23Curve a b e M) (lowerB4 (polyFn Q) j) =
      eval₂ PowerSeries.C (fun u : Var10 ↦
        match u with
        | Sum.inl p => PowerSeries.C (e (Sum.inl (upEdge5 j p))) * PowerSeries.X ^ a
        | Sum.inr q => PowerSeries.C (e (Sum.inr (starEdge5 j q))) * PowerSeries.X ^ b) (shiftP10 Q x) := by
  have hlowB : lowerB4 (polyFn Q) j =
      eval₂ C (fun v : Vertex 4 ↦
        if hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 then
          X ⟨Fin.insertNth j false v, hlt⟩
        else 0) (killVarBT top4V Q) := by
    refine MvPolynomial.funext fun f ↦ ?_
    rw [eval_lowerB4 (multiAffine4_polyFn hMA), eval_eval₂]
    have hid : (MvPolynomial.eval f).comp C = RingHom.id K := by ext c; simp
    rw [hid]; change MvPolynomial.eval (lower4 f j) Q = MvPolynomial.eval _ (killVarBT top4V Q)
    rw [eval_killVarBT]; refine congrArg (fun g ↦ MvPolynomial.eval g Q) (funext fun v ↦ ?_)
    by_cases hv : v = top4V
    · subst hv
      have hw4 : weight (Fin.insertNth j false top4V : Vertex 5) = 4 :=
        (by decide : ∀ j' : Fin 5, weight (Fin.insertNth j' false top4V : Vertex 5) = 4) j
      simp [lower4, ext0, hw4]
    · rw [Function.update_of_ne hv]
      have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by
        have h1 : weight (Fin.insertNth j false v : Vertex 5) = weight v :=
          (by decide : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v') j v
        have h2 := Cube.CountingCompletion.weight_lt_of_ne_top v hv; omega
      simp [lower4, ext0, hlt]
  rw [hlowB, eval₂_PS_eval₂_C_c]; unfold shiftP10; rw [eval₂_PS_eval₂_C_c]
  congr 1; funext v
  have hwt : weight (Fin.insertNth j false v : Vertex 5) = weight v :=
    (by decide : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v') j v
  have hle := Cube.CountingCompletion.weight_le v
  have hcases : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 ∨ weight v = 4 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
    simp [hlt, h0, oneStepBg5, edge23Curve, hwt]
  · have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
    simp [hlt, h1, oneStepBg5, edge23Curve, hwt]
  · have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
    have hM_eq : (⟨Fin.insertNth j false v, hlt⟩ : Cube.InitialVertex 4) =
        edge5ToInit2 (upEdge5 j (pair4Comp (vertexToPair4 v))) := by
      apply Subtype.ext
      rw [← insertNth_false_pair4Comp_eq_edge5ToInit2, pair4Comp_involutive, pair4ToVertex_vertexToPair4 h2]
    simp only [hlt, ↓reduceDIte, eval₂_X, h2, ↓reduceIte, eval₂_add, eval₂_C,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
    rw [hM_eq]
    have hw2 : weight (edge5ToInit2 (upEdge5 j (pair4Comp (vertexToPair4 v)))).val = 2 := by
      rw [← insertNth_false_pair4Comp_eq_edge5ToInit2, pair4Comp_involutive, pair4ToVertex_vertexToPair4 h2]; omega
    simp [oneStepBg5, edge23Curve, hw2, init2ToEdge5_edge5ToInit2]
  · have hlt : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
    have hM_eq : (⟨Fin.insertNth j false v, hlt⟩ : Cube.InitialVertex 4) =
        edge5ToInit (starEdge5 j (missCoord4 v)) := by
      apply Subtype.ext
      rw [← insertNth_false_lagW3_eq_edge5, lagW3_missCoord4 h3]
    simp only [hlt, ↓reduceDIte, eval₂_X, h3, ↓reduceIte, eval₂_add, eval₂_C,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
    rw [hM_eq]
    have hw3 : weight (edge5ToInit (starEdge5 j (missCoord4 v))).val = 3 := by
      rw [← insertNth_false_lagW3_eq_edge5, lagW3_missCoord4 h3]; omega
    simp [oneStepBg5, edge23Curve, hw3, initToEdge5_edge5ToInit]
  · have hge : ¬ weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
    simp [hge, h4]

private lemma eval₂_genUpBSer_edge23_c {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (a b : ℕ) (e : Var20 → K) (i : Fin 5) :
    genUpBSer Q x (edge23Curve a b e) i 0 =
      eval₂ PowerSeries.C (fun u : Var14 ↦
        match u with
        | Sum.inl q => PowerSeries.C (e (Sum.inl (starEdge5 i q))) * PowerSeries.X ^ a
        | Sum.inr (Sum.inl p) => PowerSeries.C (e (Sum.inr (upEdge5 i p))) * PowerSeries.X ^ b
        | Sum.inr (Sum.inr q) => genLowerZ Q x (edge23Curve a b e) (i.succAbove q)) (shiftF14 Q x) := by
  unfold genUpBSer shiftF14
  have htop0 : genUpSer Q x (edge23Curve a b e) i 0 top4V = 0 := by
    unfold genUpSer
    have hw5 : weight (Fin.insertNth i true top4V : Vertex 5) = 5 :=
      (by decide : ∀ i' : Fin 5, weight (Fin.insertNth i' true top4V : Vertex 5) = 5) i
    simp [hw5]
  have hupd : Function.update (genUpSer Q x (edge23Curve a b e) i 0) top4V 0 =
      genUpSer Q x (edge23Curve a b e) i 0 := by rw [← htop0, Function.update_eq_self]
  rw [← hupd, ← eval₂_killVarBT, eval₂_PS_eval₂_C_c]
  congr 1; funext v
  have hwt_top : weight top4V = 4 := by decide
  have hwt : weight (Fin.insertNth i true v : Vertex 5) = weight v + 1 :=
    (by decide : ∀ (i' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth i' true v' : Vertex 5) = weight v' + 1) i v
  have hle := Cube.CountingCompletion.weight_le v
  have hcases : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 ∨ weight v = 4 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · have hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    have hneq : v ≠ top4V := fun h ↦ by subst h; omega
    simp [genUpSer, Function.update_of_ne hneq, hlt, h0, oneStepBg5, edge23Curve, hwt]
  · have hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    have hneq : v ≠ top4V := fun h ↦ by subst h; omega
    have hM_eq : (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) =
        edge5ToInit2 (starEdge5 i (singCoord4 v)) := by
      apply Subtype.ext; rw [← insertNth_true_singV_eq_edge5ToInit2, singV_singCoord4 h1]
    simp only [Function.update_of_ne hneq, genUpSer, hlt, ↓reduceDIte, h1, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide, eval₂_add, eval₂_C, eval₂_X]
    rw [hM_eq]
    have hw2 : weight (edge5ToInit2 (starEdge5 i (singCoord4 v))).val = 2 := by
      rw [← insertNth_true_singV_eq_edge5ToInit2, singV_singCoord4 h1]; omega
    simp [oneStepBg5, edge23Curve, hw2, init2ToEdge5_edge5ToInit2]
  · have hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    have hneq : v ≠ top4V := fun h ↦ by subst h; omega
    have hM_eq : (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) =
        edge5ToInit (upEdge5 i (vertexToPair4 v)) := by
      apply Subtype.ext; rw [← insertNth_true_pair4_eq_edge5, pair4ToVertex_vertexToPair4 h2]
    simp only [Function.update_of_ne hneq, genUpSer, hlt, ↓reduceDIte, h2, ↓reduceIte,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, eval₂_add, eval₂_C, eval₂_X]
    rw [hM_eq]
    have hw3 : weight (edge5ToInit (upEdge5 i (vertexToPair4 v))).val = 3 := by
      rw [← insertNth_true_pair4_eq_edge5, pair4ToVertex_vertexToPair4 h2]; omega
    simp [oneStepBg5, edge23Curve, hw3, initToEdge5_edge5ToInit]
  · have hge : ¬ weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    have h4eq : weight (Fin.insertNth i true v : Vertex 5) = 4 := by omega
    have hneq : v ≠ top4V := fun h ↦ by subst h; omega
    have hmiss : missCoord (Fin.insertNth i true v) = i.succAbove (missCoord4 v) := by
      conv_lhs => rw [← lagW3_missCoord4 h3]
      exact (by decide : ∀ (i' : Fin 5) (q' : Fin 4),
        missCoord (Fin.insertNth i' true (lagW3 q')) = i'.succAbove q') i (missCoord4 v)
    simp [Function.update_of_ne hneq, genUpSer, hge, h4eq, hmiss, h3]
  · have htop : v = top4V := (by decide : ∀ v' : Vertex 4, weight v' = 4 → v' = top4V) v h4
    subst htop; simp [h4, htop0]

private lemma coeff_zero_eval₂_PS_c {σ : Type*} (f : σ → PowerSeries K) (P : MvPolynomial σ K) :
    PowerSeries.coeff 0 (eval₂ PowerSeries.C f P) = MvPolynomial.eval (fun v ↦ PowerSeries.coeff 0 (f v)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v hp =>
    simp only [eval₂_mul, eval₂_X, map_mul, eval_X, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, hp]

private lemma coeff_zero_lowerA4_c {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) {u : Cube.InitialVertex 4 → PowerSeries K}
    (hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0) (j : Fin 5) :
    PowerSeries.coeff 0 (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + u M)
      (lowerA4 (polyFn Q) j)) = MvPolynomial.eval x (allDegA Q) := by
  rw [coeff_zero_eval₂_PS_c]
  have hfn : (fun M ↦ PowerSeries.coeff 0 (PowerSeries.C (oneStepBg5 Q x M) + u M)) = oneStepBg5 Q x := by
    funext M; rw [map_add, PowerSeries.coeff_zero_C, hu0 M, add_zero]
  have hlow4 : lower4 (oneStepBg5 Q x) j = Function.update (splitProfX Q x) top4V 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv
      have hw4 : weight (Fin.insertNth j false top4V : Vertex 5) = 4 :=
        (by decide : ∀ j' : Fin 5, weight (Fin.insertNth j' false top4V : Vertex 5) = 4) j
      simp [lower4, ext0, hw4]
    · rw [Function.update_of_ne hv]
      have hwt : weight (Fin.insertNth j false v : Vertex 5) = weight v :=
        (by decide : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v') j v
      have hlt5 : weight (Fin.insertNth j false v : Vertex 5) < 4 := by
        have := Cube.CountingCompletion.weight_lt_of_ne_top v hv; omega
      simp only [lower4, ext0, hlt5, ↓reduceDIte, oneStepBg5, splitProfX_eq_weightFin5]
      congr 1; exact Fin.ext hwt
  rw [hfn, eval_lowerA4 (multiAffine4_polyFn hMA), hlow4]
  change slope4 (polyFn Q) (Function.update (splitProfX Q x) top4V 0) = _
  rw [← eval_pderiv_top4V_splitProfX hMA]
  have hslope : slope4 (polyFn Q) (Function.update (splitProfX Q x) top4V 0) =
      MvPolynomial.eval (splitProfX Q x) (pderiv top4V Q) := by
    have hq := eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V)
    have hev (c : K) : MvPolynomial.eval (Function.update (splitProfX Q x) top4V c) Q =
        MvPolynomial.eval (splitProfX Q x) (killVarBT top4V Q) +
          c * MvPolynomial.eval (splitProfX Q x) (pderiv top4V Q) := by
      have hq_ev : MvPolynomial.eval (Function.update (splitProfX Q x) top4V c) Q =
          MvPolynomial.eval (Function.update (splitProfX Q x) top4V c) (killVarBT top4V Q + X top4V * pderiv top4V Q) :=
        congrArg (MvPolynomial.eval (Function.update (splitProfX Q x) top4V c)) hq
      rw [hq_ev]
      simp only [map_add, map_mul, eval_X, Function.update_self]
      rw [eval_killVarBT, Function.update_idem, ← eval_killVarBT]
      have hdeg0 : (pderiv top4V Q).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
      have hp : MvPolynomial.eval (Function.update (splitProfX Q x) top4V c) (pderiv top4V Q) =
          MvPolynomial.eval (splitProfX Q x) (pderiv top4V Q) := by
        conv_lhs => rw [(pderiv top4V Q).as_sum, map_sum]
        conv_rhs => rw [(pderiv top4V Q).as_sum, map_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [eval_monomial, eval_monomial]; congr 1
        refine Finsupp.prod_congr fun v hv ↦ ?_
        have hvne : v ≠ top4V := fun h ↦ by
          subst h; have hle := (monomial_le_degreeOf top4V hm).trans hdeg0.le
          exact Finsupp.mem_support_iff.mp hv (Nat.eq_zero_of_le_zero hle)
        rw [Function.update_of_ne hvne]
      rw [hp]
    have h1 := hev 1; have h0 := hev 0
    unfold slope4 polyFn
    simp only [Function.update_idem] at h1 h0 ⊢
    linear_combination h1 - h0
  exact hslope

private lemma coeff_neg_mul_inv_lead {f g : PowerSeries K} {d : ℕ}
    (hg0 : PowerSeries.coeff 0 g ≠ 0) (hf_lt : ∀ k < d, PowerSeries.coeff k f = 0) :
    (∀ k < d, PowerSeries.coeff k (-f * g⁻¹) = 0) ∧
    PowerSeries.coeff d (-f * g⁻¹) = -(PowerSeries.coeff 0 g)⁻¹ * PowerSeries.coeff d f := by
  have hg_ne : PowerSeries.constantCoeff g ≠ 0 := by rwa [← PowerSeries.coeff_zero_eq_constantCoeff]
  have hmul : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g hg_ne
  have hinv0 : PowerSeries.coeff 0 g⁻¹ = (PowerSeries.coeff 0 g)⁻¹ := by
    have h0 := congrArg (PowerSeries.coeff 0) hmul
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, PowerSeries.coeff_one] at h0
    simp only [↓reduceIte] at h0
    exact eq_inv_of_mul_eq_one_right h0
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hab
    rw [map_neg, hf_lt ab.1 (by omega), neg_zero, zero_mul]
  · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (d, 0)]
    · rw [map_neg, hinv0]; ring
    · intro ab hab hne
      have hsum := Finset.mem_antidiagonal.mp hab
      have hlt : ab.1 < d := by
        by_contra hge
        exact hne (Prod.ext (by omega) (by omega))
      rw [map_neg, hf_lt ab.1 hlt, neg_zero, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr (add_zero d)))

/-- Leading `t`-order extraction for `genLowerZ Q x (edge23Curve 1 b e) j` (`b ≥ 6`) from `shiftBw2 Q x ≠ 0`! -/
private lemma genLowerZ_lead_of_shiftBw2 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q)
    (hP1 : ∀ (x₀ x₁ x₂ : K) (w₃ : Fin 4 → K),
      MvPolynomial.eval (prof012w x₀ x₁ x₂ w₃) (killVarBT top4V Q) = 0)
    {x : Fin 4 → K} (hAx : MvPolynomial.eval x (allDegA Q) ≠ 0)
    (hBw_ne : shiftBw2 Q x ≠ 0) :
    ∃ (d₀ : ℕ) (P₀ : MvPolynomial Pair4 K),
      1 ≤ d₀ ∧ d₀ ≤ 5 ∧ P₀ ≠ 0 ∧ IsMA P₀ ∧ P₀.IsHomogeneous d₀ ∧
      MvPolynomial.eval (fun _ ↦ (1 : K)) P₀ = 0 ∧
      P₀ = C (-(MvPolynomial.eval x (allDegA Q))⁻¹) * wHomogPart (fun _ : Pair4 ↦ 1) d₀ (shiftBw2 Q x) ∧
      ∀ (b : ℕ) (_hb : 6 ≤ b) (e : Var20 → K) (j : Fin 5),
        (∀ k < d₀, PowerSeries.coeff k (genLowerZ Q x (edge23Curve 1 b e) j) = 0) ∧
        PowerSeries.coeff d₀ (genLowerZ Q x (edge23Curve 1 b e) j) =
          MvPolynomial.eval (fun ed ↦ e (Sum.inl ed)) (lowerZEdge5 P₀ j) := by
  classical
  have hBw_MA : IsMA (shiftBw2 Q x) := isMA_shiftBw2 hMA x
  have hBw_const (c : K) : MvPolynomial.eval (fun _ ↦ c) (shiftBw2 Q x) = 0 := by
    rw [eval_shiftBw2]; exact hP1 (x 0) (x 1) (x 2 + c) (fun _ ↦ x 3)
  let d₀ : ℕ := (shiftBw2 Q x).support.inf' (MvPolynomial.support_nonempty.mpr hBw_ne) (fun m ↦ m.sum fun _ k ↦ k)
  have hd₀_min : ∀ m ∈ (shiftBw2 Q x).support, d₀ ≤ m.sum (fun _ k ↦ k) := fun m hm ↦ Finset.inf'_le _ hm
  obtain ⟨m_min, hm_min_mem, hm_min_eq⟩ :=
    Finset.exists_mem_eq_inf' (MvPolynomial.support_nonempty.mpr hBw_ne) (fun m ↦ m.sum fun _ k ↦ k)
  have hd1 : 1 ≤ d₀ := by
    by_contra hlt; have hd0 : d₀ = 0 := by omega
    have hsum0 : m_min.sum (fun _ k ↦ k) = 0 := hm_min_eq.symm.trans hd0
    have hm0 : m_min = 0 := by
      ext p; by_contra hp
      have hppos : 1 ≤ m_min p := Nat.pos_of_ne_zero hp
      have hle : m_min p ≤ ∑ y ∈ m_min.support, m_min y :=
        Finset.single_le_sum (f := fun y ↦ m_min y) (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hp)
      rw [Finsupp.sum] at hsum0; omega
    have hc0 : (shiftBw2 Q x).coeff 0 = 0 := by
      have h0 := hBw_const 0
      have he0 : MvPolynomial.eval (0 : Pair4 → K) (shiftBw2 Q x) = (shiftBw2 Q x).coeff 0 :=
        congrArg (fun φ : MvPolynomial Pair4 K →+* K ↦ φ (shiftBw2 Q x)) MvPolynomial.eval_zero
      exact he0.symm.trans h0
    exact MvPolynomial.mem_support_iff.mp hm_min_mem (hm0 ▸ hc0)
  have hd5 : d₀ ≤ 5 := by
    by_contra hgt
    have hfull : ∀ m ∈ (shiftBw2 Q x).support, m = Finsupp.equivFunOnFinite.symm (fun _ : Pair4 ↦ (1 : ℕ)) := by
      intro m hm
      have hge := hd₀_min m hm
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hge
      have hle (p : Pair4) : m p ≤ 1 := (monomial_le_degreeOf p hm).trans (hBw_MA p)
      have hsum_le : ∑ p : Pair4, m p ≤ 6 :=
        calc ∑ p : Pair4, m p ≤ ∑ _ : Pair4, 1 := Finset.sum_le_sum fun p _ ↦ hle p
          _ = 6 := by decide
      ext p; change m p = 1
      by_contra hmp1
      have hmp0 : m p = 0 := by have := hle p; omega
      have hlt6 : ∑ q : Pair4, m q ≤ 5 := by
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset Pair4) (fun q ↦ m q) (Finset.mem_univ p)
        have herase : ∑ q ∈ Finset.univ.erase p, m q ≤ 5 :=
          calc ∑ q ∈ Finset.univ.erase p, m q ≤ ∑ _ ∈ Finset.univ.erase p, 1 := Finset.sum_le_sum fun q _ ↦ hle q
            _ = (Finset.univ.erase p).card := by simp
            _ = 5 := by rw [Finset.card_erase_of_mem (Finset.mem_univ p)]; decide
        omega
      omega
    let mAll : Pair4 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ : Pair4 ↦ (1 : ℕ))
    have hBw_eq : shiftBw2 Q x = monomial mAll ((shiftBw2 Q x).coeff mAll) := by
      ext m; rw [coeff_monomial]
      by_cases h : m = mAll
      · rw [if_pos h.symm, h]
      · rw [if_neg (Ne.symm h)]; exact MvPolynomial.notMem_support_iff.mp fun hm ↦ h (hfull m hm)
    have hc1 := hBw_const 1
    rw [hBw_eq, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)] at hc1
    simp only [one_pow, Finset.prod_const_one, mul_one] at hc1
    rw [hc1, monomial_zero] at hBw_eq
    exact hBw_ne hBw_eq
  let B₀ : MvPolynomial Pair4 K := wHomogPart (fun _ : Pair4 ↦ 1) d₀ (shiftBw2 Q x)
  let cA : K := -(MvPolynomial.eval x (allDegA Q))⁻¹
  have hcA_ne : cA ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hAx)
  let P₀ : MvPolynomial Pair4 K := C cA * B₀
  have hB₀_ne : B₀ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun R : MvPolynomial Pair4 K ↦ R.coeff m_min) h0
    rw [AddMonoidAlgebra.coeff_zero, coeff_wHomogPart_n0,
      if_pos (by simpa [one_mul] using hm_min_eq.symm)] at hc
    exact MvPolynomial.mem_support_iff.mp hm_min_mem hc
  have hP₀_ne : P₀ ≠ 0 := mul_ne_zero (C_ne_zero.mpr hcA_ne) hB₀_ne
  have hP₀_MA : IsMA P₀ := fun p ↦ (degreeOf_mul_le p _ _).trans (by
    rw [degreeOf_C, zero_add]; exact isMA_wHomogPart_n0 _ _ hBw_MA p)
  have hP₀_Hom : P₀.IsHomogeneous d₀ := fun m hne ↦ by
    rw [coeff_C_mul] at hne
    have hBne : B₀.coeff m ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero])
    rw [coeff_wHomogPart_n0] at hBne; split_ifs at hBne with hdeg
    · simpa [Finsupp.weight_apply, one_mul] using hdeg
    · exact False.elim (hBne rfl)
  have hP₀_1 : MvPolynomial.eval (fun _ ↦ (1 : K)) P₀ = 0 := by
    have hpoly0 : eval₂ Polynomial.C (fun _ : Pair4 ↦ (Polynomial.X : Polynomial K)) (shiftBw2 Q x) = 0 := by
      refine Polynomial.funext fun t ↦ ?_
      rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
      have hid : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext a; simp
      rw [hid]; change MvPolynomial.eval _ (shiftBw2 Q x) = 0
      simpa using hBw_const t
    have hc := congrArg (fun f : Polynomial K ↦ f.coeff d₀) hpoly0
    rw [Polynomial.coeff_zero] at hc
    have hcoeff_eq : (eval₂ Polynomial.C (fun _ : Pair4 ↦ (Polynomial.X : Polynomial K)) (shiftBw2 Q x)).coeff d₀ =
        MvPolynomial.eval (fun _ ↦ (1 : K)) B₀ := by
      conv_lhs => rw [(shiftBw2 Q x).as_sum]
      rw [eval₂_sum, Polynomial.finsetSum_coeff]
      dsimp only [B₀]; unfold wHomogPart; rw [map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [eval₂_monomial, eval_monomial]
      have hprod_all : ∀ m' : Pair4 →₀ ℕ,
          (m'.prod fun _ d ↦ (Polynomial.X : Polynomial K) ^ d) =
          Polynomial.X ^ (m'.sum fun _ d ↦ d) := by
        intro m'; induction m' using Finsupp.induction with
        | zero => simp
        | single_add u d m hu hd ih =>
          have hp1 : (Finsupp.single u d).prod (fun _ e ↦ (Polynomial.X : Polynomial K) ^ e) = Polynomial.X ^ d :=
            Finsupp.prod_single_index (pow_zero _)
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), hp1,
            Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl, ih, pow_add]
      rw [hprod_all m, Polynomial.coeff_C_mul_X_pow]
      have h1 : (m.prod fun _ d ↦ (1 : K) ^ d) = 1 := by
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; simp
      rw [h1, mul_one]
      have hsum_eq : (m.sum fun _ d ↦ 1 * d) = m.sum fun _ d ↦ d := by
        refine Finsupp.sum_congr fun _ _ ↦ one_mul _
      rw [hsum_eq]; by_cases h : m.sum (fun _ d ↦ d) = d₀ <;> simp [h, eq_comm]
    rw [hcoeff_eq] at hc; dsimp only [P₀]; rw [map_mul, eval_C, hc, mul_zero]
  refine ⟨d₀, P₀, hd1, hd5, hP₀_ne, hP₀_MA, hP₀_Hom, hP₀_1, rfl, fun b hb e j ↦ ?_⟩
  have hu0 := coeff_zero_edge23Curve (a := 1) (b := b) le_rfl (by omega) e
  have hA0 : PowerSeries.coeff 0
      (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge23Curve 1 b e M)
        (lowerA4 (polyFn Q) j)) = MvPolynomial.eval x (allDegA Q) :=
    coeff_zero_lowerA4_c hMA x hu0 j
  -- Relate `shiftP10 Q x` (with `Sum.inr _ ↦ 0`) to `rename pair4Comp (shiftBw2 Q x)`!
  have hP10_dz0 : eval₂ C (Sum.elim X (fun _ ↦ (0 : MvPolynomial Pair4 K))) (shiftP10 Q x) =
      rename pair4Comp (shiftBw2 Q x) := by
    refine MvPolynomial.funext fun f ↦ ?_
    rw [eval_eval₂, eval_rename, eval_shiftBw2]
    have hid : (MvPolynomial.eval f).comp C = RingHom.id K := by ext a; simp
    rw [hid]; change MvPolynomial.eval _ (shiftP10 Q x) = _
    unfold shiftP10; rw [eval_eval₂]
    have hid2 : (MvPolynomial.eval (fun u : Var10 ↦ MvPolynomial.eval f (Sum.elim X (fun _ ↦ 0) u))).comp C =
        RingHom.id K := by ext a; simp
    rw [hid2]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
    refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
    unfold prof01w2w3; split_ifs <;> simp [pair4Comp_involutive]
  let wt10 : Var10 → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ b)
  have hmin10 : ∀ m ∈ (shiftP10 Q x).support, d₀ ≤ m.sum (fun u k ↦ wt10 u * k) := by
    intro m hm
    by_cases hdz : ∃ q : Fin 4, m (Sum.inr q) ≠ 0
    · obtain ⟨q, hq⟩ := hdz
      have hq1 : 1 ≤ m (Sum.inr q) := Nat.pos_of_ne_zero hq
      have hle : wt10 (Sum.inr q) * m (Sum.inr q) ≤ ∑ u ∈ m.support, wt10 u * m u :=
        Finset.single_le_sum (f := fun u ↦ wt10 u * m u) (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hq)
      rw [Finsupp.sum]; dsimp only [wt10, Sum.elim_inr] at hle; nlinarith
    · push Not at hdz
      let mL : Pair4 →₀ ℕ := m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
      have hm_eq : m = Finsupp.mapDomain Sum.inl mL := by
        ext u; rcases u with p | q
        · simp [mL, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
        · rw [hdz q]; symm; exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)
      have hc_eq : (rename pair4Comp (shiftBw2 Q x)).coeff mL = (shiftP10 Q x).coeff m := by
        rw [← hP10_dz0]
        conv_lhs => rw [(shiftP10 Q x).as_sum, eval₂_sum, coeff_sum]
        rw [Finset.sum_eq_single m]
        · rw [eval₂_monomial]
          have hprod : (m.prod fun u d ↦ (Sum.elim X (fun _ ↦ (0 : MvPolynomial Pair4 K)) u) ^ d) =
              monomial mL 1 := by
            rw [hm_eq, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
            simp [monomial_eq]
          rw [hprod, C_mul_monomial, mul_one, coeff_monomial, if_pos rfl]
        · intro m' _ hm'ne
          rw [eval₂_monomial]
          by_cases hdz' : ∃ q : Fin 4, m' (Sum.inr q) ≠ 0
          · obtain ⟨q, hq⟩ := hdz'
            have h0 : (m'.prod fun u d ↦ (Sum.elim X (fun _ ↦ (0 : MvPolynomial Pair4 K)) u) ^ d) = 0 :=
              Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) (by simp only [Sum.elim_inr]; exact zero_pow hq)
            simp [h0]
          · push Not at hdz'
            let mL' : Pair4 →₀ ℕ := m'.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
            have hm'_eq : m' = Finsupp.mapDomain Sum.inl mL' := by
              ext u; rcases u with p | q
              · simp [mL', Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
              · rw [hdz' q]; symm; exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)
            have hprod : (m'.prod fun u d ↦ (Sum.elim X (fun _ ↦ (0 : MvPolynomial Pair4 K)) u) ^ d) =
                monomial mL' 1 := by
              rw [hm'_eq, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
              simp [monomial_eq]
            rw [hprod, C_mul_monomial, mul_one, coeff_monomial, if_neg]
            intro hEq; apply hm'ne; rw [hm'_eq, hm_eq, hEq]
        · intro h; exact False.elim (h hm)
      have hmL_mem : mL ∈ (rename pair4Comp (shiftBw2 Q x)).support := by
        rw [MvPolynomial.mem_support_iff, hc_eq]; exact MvPolynomial.mem_support_iff.mp hm
      have hinv_p : Function.Injective pair4Comp := Function.Involutive.injective pair4Comp_involutive
      let mP : Pair4 →₀ ℕ := Finsupp.mapDomain pair4Comp mL
      have hmL_eq_map : mL = Finsupp.mapDomain pair4Comp mP := by
        dsimp only [mP]; rw [← Finsupp.mapDomain_comp]; ext p
        have hcomp : pair4Comp ∘ pair4Comp = id := funext pair4Comp_involutive
        rw [hcomp, Finsupp.mapDomain_id]
      have hmP_mem : mP ∈ (shiftBw2 Q x).support := by
        rw [MvPolynomial.mem_support_iff]; rw [MvPolynomial.mem_support_iff, hmL_eq_map,
          coeff_rename_mapDomain _ hinv_p] at hmL_mem; exact hmL_mem
      have hge := hd₀_min mP hmP_mem
      have hsum_eq : m.sum (fun u k ↦ wt10 u * k) = mP.sum (fun _ k ↦ k) := by
        rw [hm_eq, Finsupp.sum_mapDomain_index (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _)]
        dsimp only [mP, wt10, Sum.elim_inl]
        rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        refine Finsupp.sum_congr fun _ _ ↦ one_mul _
      omega
  have hB4_res := coeff_eval₂_PS_of_min_wdeg_n0 wt10 d₀ (shiftP10 Q x) hmin10
    (fun u : Var10 ↦ match u with
      | Sum.inl p => PowerSeries.C (e (Sum.inl (upEdge5 j p))) * PowerSeries.X ^ 1
      | Sum.inr q => PowerSeries.C (e (Sum.inr (starEdge5 j q))) * PowerSeries.X ^ b)
    (fun u k hk ↦ by
      rcases u with p | q
      · dsimp only [wt10, Sum.elim_inl] at hk; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        simp [Nat.ne_of_lt hk]
      · dsimp only [wt10, Sum.elim_inr] at hk; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        simp [Nat.ne_of_lt hk])
  have hB4_ev : MvPolynomial.eval (fun u : Var10 ↦ PowerSeries.coeff (wt10 u) (match u with
      | Sum.inl p => PowerSeries.C (e (Sum.inl (upEdge5 j p))) * PowerSeries.X ^ 1
      | Sum.inr q => PowerSeries.C (e (Sum.inr (starEdge5 j q))) * PowerSeries.X ^ b))
      (wHomogPart wt10 d₀ (shiftP10 Q x)) =
      MvPolynomial.eval (fun ed ↦ e (Sum.inl ed)) (lowerZEdge5 B₀ j) := by
    have hfn : (fun u : Var10 ↦ PowerSeries.coeff (wt10 u) (match u with
        | Sum.inl p => PowerSeries.C (e (Sum.inl (upEdge5 j p))) * PowerSeries.X ^ 1
        | Sum.inr q => PowerSeries.C (e (Sum.inr (starEdge5 j q))) * PowerSeries.X ^ b)) =
        Sum.elim (fun p ↦ e (Sum.inl (upEdge5 j p))) (fun q ↦ e (Sum.inr (starEdge5 j q))) := by
      funext u; rcases u with p | q <;> simp [wt10, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    rw [hfn]
    -- Every `m ∈ (wHomogPart wt10 d₀ (shiftP10 Q x)).support` has `m (inr q) = 0` since `b ≥ 6 > d₀`!
    have hw_eq : wHomogPart wt10 d₀ (shiftP10 Q x) = rename Sum.inl (rename pair4Comp B₀) := by
      ext m; rw [coeff_wHomogPart_n0]
      by_cases hdz : ∃ q : Fin 4, m (Sum.inr q) ≠ 0
      · obtain ⟨q, hq⟩ := hdz
        have hgt : d₀ < m.sum (fun u k ↦ wt10 u * k) := by
          have hq1 : 1 ≤ m (Sum.inr q) := Nat.pos_of_ne_zero hq
          have hle : wt10 (Sum.inr q) * m (Sum.inr q) ≤ ∑ u ∈ m.support, wt10 u * m u :=
            Finset.single_le_sum (f := fun u ↦ wt10 u * m u) (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hq)
          rw [Finsupp.sum]; dsimp only [wt10, Sum.elim_inr] at hle; nlinarith
        rw [if_neg (Nat.ne_of_gt hgt)]; symm
        rw [MvPolynomial.coeff_rename_eq_zero]; intro s hs
        have h0 := congrArg (fun f : Var10 →₀ ℕ ↦ f (Sum.inr q)) hs
        rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)] at h0
        exact False.elim (hq h0.symm)
      · push Not at hdz
        let mL : Pair4 →₀ ℕ := m.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
        have hm_eq : m = Finsupp.mapDomain Sum.inl mL := by
          ext u; rcases u with p | q
          · simp [mL, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
          · rw [hdz q]; symm; exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)
        have hinv_p : Function.Injective pair4Comp := Function.Involutive.injective pair4Comp_involutive
        let mP : Pair4 →₀ ℕ := Finsupp.mapDomain pair4Comp mL
        have hmL_eq : mL = Finsupp.mapDomain pair4Comp mP := by
          dsimp only [mP]; rw [← Finsupp.mapDomain_comp]; ext p
          have hcomp : pair4Comp ∘ pair4Comp = id := funext pair4Comp_involutive
          rw [hcomp, Finsupp.mapDomain_id]
        have hsum_eq : m.sum (fun u k ↦ wt10 u * k) = mP.sum (fun _ k ↦ 1 * k) := by
          rw [hm_eq, Finsupp.sum_mapDomain_index (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _)]
          dsimp only [mP, wt10, Sum.elim_inl]
          rw [Finsupp.sum_mapDomain_index (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _)]
        have hc_eq : (shiftP10 Q x).coeff m = (shiftBw2 Q x).coeff mP := by
          have h1 : (rename pair4Comp (shiftBw2 Q x)).coeff mL = (shiftBw2 Q x).coeff mP := by
            rw [hmL_eq, coeff_rename_mapDomain _ hinv_p]
          rw [← h1, ← hP10_dz0]
          conv_rhs => rw [(shiftP10 Q x).as_sum, eval₂_sum, coeff_sum]
          by_cases hm : m ∈ (shiftP10 Q x).support
          · rw [Finset.sum_eq_single m]
            · rw [eval₂_monomial]
              have hprod : (m.prod fun u d ↦ (Sum.elim X (fun _ ↦ (0 : MvPolynomial Pair4 K)) u) ^ d) =
                  monomial mL 1 := by
                rw [hm_eq, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
                simp [monomial_eq]
              rw [hprod, C_mul_monomial, mul_one, coeff_monomial, if_pos rfl]
            · intro m' _ hm'ne; rw [eval₂_monomial]
              by_cases hdz' : ∃ q : Fin 4, m' (Sum.inr q) ≠ 0
              · obtain ⟨q, hq⟩ := hdz'
                have h0 : (m'.prod fun u d ↦ (Sum.elim X (fun _ ↦ (0 : MvPolynomial Pair4 K)) u) ^ d) = 0 :=
                  Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) (by simp only [Sum.elim_inr]; exact zero_pow hq)
                simp [h0]
              · push Not at hdz'
                let mL' : Pair4 →₀ ℕ := m'.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
                have hm'_eq : m' = Finsupp.mapDomain Sum.inl mL' := by
                  ext u; rcases u with p | q
                  · simp [mL', Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
                  · rw [hdz' q]; symm; exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)
                have hprod : (m'.prod fun u d ↦ (Sum.elim X (fun _ ↦ (0 : MvPolynomial Pair4 K)) u) ^ d) =
                    monomial mL' 1 := by
                  rw [hm'_eq, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
                  simp [monomial_eq]
                rw [hprod, C_mul_monomial, mul_one, coeff_monomial, if_neg]
                intro hEq; apply hm'ne; rw [hm'_eq, hm_eq, hEq]
            · intro h; exact False.elim (h hm)
          · rw [MvPolynomial.notMem_support_iff.mp hm]; symm
            refine Finset.sum_eq_zero fun m' hm' ↦ ?_
            have hm'ne : m' ≠ m := fun h ↦ hm (h ▸ hm')
            rw [eval₂_monomial]
            by_cases hdz' : ∃ q : Fin 4, m' (Sum.inr q) ≠ 0
            · obtain ⟨q, hq⟩ := hdz'
              have h0 : (m'.prod fun u d ↦ (Sum.elim X (fun _ ↦ (0 : MvPolynomial Pair4 K)) u) ^ d) = 0 :=
                Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) (by simp only [Sum.elim_inr]; exact zero_pow hq)
              simp [h0]
            · push Not at hdz'
              let mL' : Pair4 →₀ ℕ := m'.comapDomain Sum.inl (Set.injOn_of_injective Sum.inl_injective)
              have hm'_eq : m' = Finsupp.mapDomain Sum.inl mL' := by
                ext u; rcases u with p | q
                · simp [mL', Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
                · rw [hdz' q]; symm; exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)
              have hprod : (m'.prod fun u d ↦ (Sum.elim X (fun _ ↦ (0 : MvPolynomial Pair4 K)) u) ^ d) =
                  monomial mL' 1 := by
                rw [hm'_eq, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
                simp [monomial_eq]
              rw [hprod, C_mul_monomial, mul_one, coeff_monomial, if_neg]
              intro hEq; apply hm'ne; rw [hm'_eq, hm_eq, hEq]
        rw [hsum_eq, hc_eq]
        conv_rhs => rw [hm_eq, coeff_rename_mapDomain _ Sum.inl_injective, hmL_eq, coeff_rename_mapDomain _ hinv_p]
        dsimp only [B₀]; rw [coeff_wHomogPart_n0]
    rw [hw_eq, eval_rename, eval_rename, lowerZEdge5, eval_rename]; rfl
  unfold genLowerZ
  have hlead := coeff_neg_mul_inv_lead
    (f := eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge23Curve 1 b e M) (lowerB4 (polyFn Q) j))
    (g := eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 Q x M) + edge23Curve 1 b e M) (lowerA4 (polyFn Q) j))
    (d := d₀) (hA0 ▸ hAx) (fun k hk ↦ by
      rw [eval₂_lowerB4_edge23_c hMA x 1 b e j]; exact hB4_res.1 k hk)
  refine ⟨hlead.1, ?_⟩
  rw [hlead.2, hA0, eval₂_lowerB4_edge23_c hMA x 1 b e j, hB4_res.2, hB4_ev]
  dsimp only [P₀, cA]; unfold lowerZEdge5; rw [map_mul, rename_C, map_mul, eval_C]

/-- **Branch 1 (`¬ H3` ⇒ `B_top(x₀, x₁, w₂, x₃) = 0`)**:
uses `edge23Curve 1 6 (Sum.elim e_dy 0)` + `G_all_faces_eq_zero`! -/
private lemma Btop3_eq_zero_of_not_H3 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hc : Consistent5 (polyFn Q))
    (hΔ : allDegDisc Q = 0) (hreg : splitRegPoly Q ≠ 0) (hβ : allDegBeta Q = 0)
    (hnt : ∀ v : Vertex 4, v ≠ top4V → clearedGradY Q v = 0)
    (hnotH3 : ∃ (a₀ : K) (w₁₀ : Fin 4 → K) (a₂ : K) (w₃₀ : Fin 4 → K),
      MvPolynomial.eval (prof0w1w2w3 a₀ w₁₀ (fun _ ↦ a₂) w₃₀) (killVarBT top4V Q) ≠ 0) :
    ∀ (x₀ x₁ : K) (w₂ : Pair4 → K) (x₃ : K),
      MvPolynomial.eval (prof01w2w3 x₀ x₁ w₂ (fun _ ↦ x₃)) (killVarBT top4V Q) = 0 := by
  classical
  have hP1 := layer3_peel_P1 hMA hc hΔ hreg hβ hnt
  by_contra hnotB3; push Not at hnotB3
  obtain ⟨b₀, b₁, w₂₀, b₃, hB3_ne⟩ := hnotB3
  obtain ⟨a₀, w₁₀, a₂, w₃₀, hH3_ne⟩ := hnotH3
  let HB : MvPolynomial (Fin 4) K :=
    eval₂ C (fun v ↦
      if weight v = 0 then X 0
      else if weight v = 1 then X 1
      else if weight v = 2 then C (w₂₀ (vertexToPair4 v))
      else if weight v = 3 then X 3
      else 0) (killVarBT top4V Q)
  have hHB_ev (y : Fin 4 → K) : MvPolynomial.eval y HB =
      MvPolynomial.eval (prof01w2w3 (y 0) (y 1) w₂₀ (fun _ ↦ y 3)) (killVarBT top4V Q) := by
    dsimp only [HB]; rw [eval_eval₂]
    have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext c; simp
    rw [hid]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
    refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
    unfold prof01w2w3; split_ifs <;> simp
  have hHB_ne : HB ≠ 0 := fun h0 ↦ hB3_ne (by
    have h := congrArg (MvPolynomial.eval ![b₀, b₁, 0, b₃]) h0
    rw [hHB_ev, map_zero] at h; simpa using h)
  let HF : MvPolynomial (Fin 4) K :=
    eval₂ C (fun v ↦
      if weight v = 0 then X 1
      else if weight v = 1 then C (w₁₀ (singCoord4 v))
      else if weight v = 2 then X 3
      else if weight v = 3 then C (w₃₀ (missCoord4 v))
      else 0) (killVarBT top4V Q)
  have hHF_ev (y : Fin 4 → K) : MvPolynomial.eval y HF =
      MvPolynomial.eval (prof0w1w2w3 (y 1) w₁₀ (fun _ ↦ y 3) w₃₀) (killVarBT top4V Q) := by
    dsimp only [HF]; rw [eval_eval₂]
    have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext c; simp
    rw [hid]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
    refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
    unfold prof0w1w2w3; split_ifs <;> simp
  have hHF_ne : HF ≠ 0 := fun h0 ↦ hH3_ne (by
    have h := congrArg (MvPolynomial.eval ![0, a₀, 0, a₂]) h0
    rw [hHF_ev, map_zero] at h; simpa using h)
  have hprod_ne : splitRegPoly Q * HB * HF ≠ 0 := mul_ne_zero (mul_ne_zero hreg hHB_ne) hHF_ne
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → K, MvPolynomial.eval x (splitRegPoly Q * HB * HF) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hprod_ne (MvPolynomial.funext fun x ↦ by rw [map_zero]; exact hall x)
  rw [map_mul, map_mul] at hx
  have hsr : IsSplitRegular Q x := (eval_splitRegPoly_ne_zero_iff Q x).mp (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
  have hHBx : MvPolynomial.eval x HB ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hHFx : MvPolynomial.eval x HF ≠ 0 := right_ne_zero_of_mul hx
  have hBw_ne : shiftBw2 Q x ≠ 0 := fun h0 ↦ hHBx (by
    have h := congrArg (MvPolynomial.eval (fun p ↦ w₂₀ p - x 2)) h0
    rw [eval_shiftBw2, map_zero] at h; rw [hHB_ev]; simpa using h)
  have hF8_ne : shiftF8 Q x ≠ 0 := fun h0 ↦ hHFx (by
    have h := congrArg (MvPolynomial.eval (Sum.elim (fun q ↦ w₁₀ q - x 2) w₃₀)) h0
    rw [eval_shiftF8, map_zero] at h; rw [hHF_ev]; simpa using h)
  obtain ⟨d₀, P₀, hd1, hd5, hP₀_ne, hP₀_MA, hP₀_Hom, hP₀_1, _, hZ_lead⟩ :=
    genLowerZ_lead_of_shiftBw2 hMA hP1 hsr.2.2.1 hBw_ne
  let wt8 : Fin 4 ⊕ Fin 4 → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ d₀)
  let D : ℕ := (shiftF8 Q x).support.inf' (MvPolynomial.support_nonempty.mpr hF8_ne) (fun m ↦ m.sum fun u k ↦ wt8 u * k)
  have hD_min : ∀ m ∈ (shiftF8 Q x).support, D ≤ m.sum (fun u k ↦ wt8 u * k) := fun m hm ↦ Finset.inf'_le _ hm
  obtain ⟨m_minG, hm_minG_mem, hm_minG_eq⟩ :=
    Finset.exists_mem_eq_inf' (MvPolynomial.support_nonempty.mpr hF8_ne) (fun m ↦ m.sum fun u k ↦ wt8 u * k)
  let G : MvPolynomial (Fin 4 ⊕ Fin 4) K := wHomogPart wt8 D (shiftF8 Q x)
  have hG_ne : G ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun R : MvPolynomial (Fin 4 ⊕ Fin 4) K ↦ R.coeff m_minG) h0
    rw [AddMonoidAlgebra.coeff_zero, coeff_wHomogPart_n0, if_pos hm_minG_eq.symm] at hc
    exact MvPolynomial.mem_support_iff.mp hm_minG_mem hc
  have hG_MA : IsMA G := isMA_wHomogPart_n0 wt8 D (isMA_shiftF8 hMA x)
  have hG_Hom : ∀ m ∈ G.support,
      m.sum (fun u k ↦ (match u with | Sum.inl _ => 1 | Sum.inr _ => d₀) * k) = D := fun m hm ↦ by
    have hne := MvPolynomial.mem_support_iff.mp hm; rw [coeff_wHomogPart_n0] at hne
    split_ifs at hne with hdeg
    · convert hdeg using 1
      refine Finsupp.sum_congr fun u _ ↦ by rcases u with q | q <;> rfl
    · exact False.elim (hne rfl)
  -- `hconst`: `∀ c Z, eval (Sum.elim (const c) Z) G = 0` from `hP1`!
  have hconst (c : K) (Z : Fin 4 → K) : MvPolynomial.eval (Sum.elim (fun _ ↦ c) Z) G = 0 := by
    have hpoly0 : eval₂ Polynomial.C (fun u : Fin 4 ⊕ Fin 4 ↦
        Polynomial.C (Sum.elim (fun _ ↦ c) Z u) * Polynomial.X ^ wt8 u) (shiftF8 Q x) = 0 := by
      refine Polynomial.funext fun t ↦ ?_
      rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
      have hid : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext a; simp
      rw [hid]; change MvPolynomial.eval _ (shiftF8 Q x) = 0
      rw [eval_shiftF8]
      have hprof : prof0w1w2w3 (x 1) (fun q ↦ x 2 + (c * t)) (fun _ ↦ x 3) (fun q ↦ Z q * t ^ d₀) =
          prof012w (x 1) (x 2 + c * t) (x 3) (fun q ↦ Z q * t ^ d₀) := by
        funext v; unfold prof0w1w2w3 prof012w prof01w2w3; split_ifs <;> simp
      simp only [wt8, Sum.elim_inl, Sum.elim_inr, pow_one, Polynomial.coe_evalRingHom,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [hprof]; exact hP1 (x 1) (x 2 + c * t) (x 3) (fun q ↦ Z q * t ^ d₀)
    have hc := congrArg (fun f : Polynomial K ↦ f.coeff D) hpoly0
    rw [Polynomial.coeff_zero] at hc
    have hcoeff_eq : (eval₂ Polynomial.C (fun u : Fin 4 ⊕ Fin 4 ↦
        Polynomial.C (Sum.elim (fun _ ↦ c) Z u) * Polynomial.X ^ wt8 u) (shiftF8 Q x)).coeff D =
        MvPolynomial.eval (Sum.elim (fun _ ↦ c) Z) G := by
      conv_lhs => rw [(shiftF8 Q x).as_sum]
      rw [eval₂_sum, Polynomial.finsetSum_coeff]
      dsimp only [G]; unfold wHomogPart; rw [map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [eval₂_monomial, eval_monomial]
      have hprod_all : ∀ m' : Fin 4 ⊕ Fin 4 →₀ ℕ,
          (m'.prod fun u d ↦ (Polynomial.C (Sum.elim (fun _ ↦ c) Z u) * Polynomial.X ^ wt8 u) ^ d) =
          Polynomial.C (m'.prod fun u d ↦ Sum.elim (fun _ ↦ c) Z u ^ d) * Polynomial.X ^ (m'.sum fun u d ↦ wt8 u * d) := by
        intro m'; induction m' using Finsupp.induction with
        | zero => simp
        | single_add u d m hu hd ih =>
          have hp1 : (Finsupp.single u d).prod (fun v e ↦ (Polynomial.C (Sum.elim (fun _ ↦ c) Z v) * Polynomial.X ^ wt8 v) ^ e) =
              (Polynomial.C (Sum.elim (fun _ ↦ c) Z u) * Polynomial.X ^ wt8 u) ^ d := Finsupp.prod_single_index (pow_zero _)
          have hp2 : (Finsupp.single u d).prod (fun v e ↦ Sum.elim (fun _ ↦ c) Z v ^ e) =
              Sum.elim (fun _ ↦ c) Z u ^ d := Finsupp.prod_single_index (pow_zero _)
          have hs1 : (Finsupp.single u d).sum (fun v e ↦ wt8 v * e) = wt8 u * d :=
            Finsupp.sum_single_index (mul_zero _)
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), hp1,
            Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), hp2,
            Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _), hs1, ih,
            mul_pow, ← map_pow, ← pow_mul, map_mul, pow_add]; ring
      rw [hprod_all m, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases h : m.sum (fun u d ↦ wt8 u * d) = D <;> simp [h, eq_comm]
    rw [hcoeff_eq] at hc; exact hc
  -- `hinv`: `∀ i, upperDy P₀ G i = upperDy P₀ G 0` from `edge23Curve 1 6 (Sum.elim e_dy 0)`!
  have hinv (i : Fin 5) : upperDy P₀ G i = upperDy P₀ G 0 := by
    refine MvPolynomial.funext fun e_dy ↦ ?_
    let e20 : Var20 → K := Sum.elim e_dy 0
    have hup_eq (j : Fin 5) :
        genUpBSer Q x (edge23Curve 1 6 e20) j 0 =
        eval₂ PowerSeries.C (Sum.elim
          (fun q ↦ PowerSeries.C (e_dy (starEdge5 j q)) * PowerSeries.X)
          (fun q ↦ genLowerZ Q x (edge23Curve 1 6 e20) (j.succAbove q))) (shiftF8 Q x) := by
      rw [eval₂_genUpBSer_edge23_c]
      unfold shiftF14 shiftF8; rw [eval₂_PS_eval₂_C_c, eval₂_PS_eval₂_C_c]
      congr 1; funext v; split_ifs <;> simp [e20]
    have hcoeff_j (j : Fin 5) :
        (∀ k < D, PowerSeries.coeff k (genUpBSer Q x (edge23Curve 1 6 e20) j 0) = 0) ∧
        PowerSeries.coeff D (genUpBSer Q x (edge23Curve 1 6 e20) j 0) =
          MvPolynomial.eval e_dy (upperDy P₀ G j) := by
      rw [hup_eq j]
      have hres := coeff_eval₂_PS_of_min_wdeg_n0 wt8 D (shiftF8 Q x) hD_min
        (Sum.elim
          (fun q ↦ PowerSeries.C (e_dy (starEdge5 j q)) * PowerSeries.X)
          (fun q ↦ genLowerZ Q x (edge23Curve 1 6 e20) (j.succAbove q)))
        (fun u k hk ↦ by
          rcases u with q | q
          · have hk0 : k = 0 := by dsimp [wt8] at hk; omega
            subst hk0; simp
          · dsimp only [wt8, Sum.elim_inr] at hk
            exact (hZ_lead 6 le_rfl e20 (j.succAbove q)).1 k hk)
      refine ⟨hres.1, ?_⟩
      rw [hres.2]; unfold upperDy; rw [eval_eval₂]
      have hid : (MvPolynomial.eval e_dy).comp C = RingHom.id K := by ext a; simp
      rw [hid]; change MvPolynomial.eval _ G = MvPolynomial.eval _ G
      refine congrArg (fun g ↦ MvPolynomial.eval g G) (funext fun u ↦ ?_)
      rcases u with q | q
      · simp [wt8]
      · simp only [Sum.elim_inr, wt8]
        exact (hZ_lead 6 le_rfl e20 (j.succAbove q)).2
    have hu0 := coeff_zero_edge23Curve (a := 1) (b := 6) le_rfl (by omega) e20
    have heq := coeff_genUpBSer_eq_of_lt_zero_n0 hMA hc hΔ hβ hsr.1 hsr.2.2.1 hsr.2.2.2 hu0 D
      (fun j k hk ↦ (hcoeff_j j).1 k hk) i
    rw [(hcoeff_j i).2, (hcoeff_j 0).2] at heq; exact heq
  exact hG_ne (G_all_faces_eq_zero hd1 hd5 hP₀_ne hP₀_MA hP₀_Hom hP₀_1 hG_MA hG_Hom hinv hconst)

set_option maxHeartbeats 1600000 in
/-- **Branch 2 (`H3` ⇒ `B_top(x₀, x₁, w₂, x₃) = 0`)**:
uses lexicographic `edge23Curve 1 100 (Sum.elim e_dy e_dz)` + `G_all_faces_class_of_upperDy_zero`
+ the `k₀ ≤ 5 < 6` coefficient contradiction on `R_p * A² = U_p * lam²`! -/
private lemma Btop3_eq_zero_of_H3 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hIrr : Irreducible Q) (hFS : FullSupport Q)
    (hc : Consistent5 (polyFn Q))
    (hΔ : allDegDisc Q = 0) (hreg : splitRegPoly Q ≠ 0) (hβ : allDegBeta Q = 0)
    (hnt : ∀ v : Vertex 4, v ≠ top4V → clearedGradY Q v = 0)
    (hH3 : ∀ (x₀ : K) (w₁ : Fin 4 → K) (x₂ : K) (w₃ : Fin 4 → K),
      MvPolynomial.eval (prof0w1w2w3 x₀ w₁ (fun _ ↦ x₂) w₃) (killVarBT top4V Q) = 0) :
    ∀ (x₀ x₁ : K) (w₂ : Pair4 → K) (x₃ : K),
      MvPolynomial.eval (prof01w2w3 x₀ x₁ w₂ (fun _ ↦ x₃)) (killVarBT top4V Q) = 0 := by
  classical
  have hP1 := layer3_peel_P1 hMA hc hΔ hreg hβ hnt
  by_contra hnotB3; push Not at hnotB3
  obtain ⟨b₀, b₁, w₂₀, b₃, hB3_ne⟩ := hnotB3
  have hkill_ne : killVarBT top4V Q ≠ 0 := fun h0 ↦ false_of_killVarBT_top4V_eq_zero hMA hIrr hFS h0
  obtain ⟨f₀, hf₀⟩ : ∃ f : Vertex 4 → K, MvPolynomial.eval f (killVarBT top4V Q) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hkill_ne (MvPolynomial.funext fun f ↦ by rw [map_zero]; exact hall f)
  let HB : MvPolynomial (Fin 4) K :=
    eval₂ C (fun v ↦
      if weight v = 0 then X 0
      else if weight v = 1 then X 1
      else if weight v = 2 then C (w₂₀ (vertexToPair4 v))
      else if weight v = 3 then X 3
      else 0) (killVarBT top4V Q)
  have hHB_ev (y : Fin 4 → K) : MvPolynomial.eval y HB =
      MvPolynomial.eval (prof01w2w3 (y 0) (y 1) w₂₀ (fun _ ↦ y 3)) (killVarBT top4V Q) := by
    dsimp only [HB]; rw [eval_eval₂]
    have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext c; simp
    rw [hid]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
    refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
    unfold prof01w2w3; split_ifs <;> simp
  have hHB_ne : HB ≠ 0 := fun h0 ↦ hB3_ne (by
    have h := congrArg (MvPolynomial.eval ![b₀, b₁, 0, b₃]) h0
    rw [hHB_ev, map_zero] at h; simpa using h)
  let HF14 : MvPolynomial (Fin 4) K :=
    eval₂ C (fun v ↦
      if weight v = 0 then X 1
      else if weight v = 1 then C (f₀ (singV (singCoord4 v)))
      else if weight v = 2 then C (f₀ (pair4ToVertex (vertexToPair4 v)))
      else if weight v = 3 then C (f₀ (lagW3 (missCoord4 v)))
      else 0) (killVarBT top4V Q)
  have hHF14_ev (y : Fin 4 → K) : MvPolynomial.eval y HF14 =
      MvPolynomial.eval (prof0w1w2w3 (y 1) (fun q ↦ f₀ (singV q)) (fun p ↦ f₀ (pair4ToVertex p))
        (fun q ↦ f₀ (lagW3 q))) (killVarBT top4V Q) := by
    dsimp only [HF14]; rw [eval_eval₂]
    have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext c; simp
    rw [hid]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
    refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
    unfold prof0w1w2w3; split_ifs <;> simp
  have hHF14_ne : HF14 ≠ 0 := fun h0 ↦ hf₀ (by
    have h := congrArg (MvPolynomial.eval ![0, f₀ bot4V, 0, 0]) h0
    rw [hHF14_ev, map_zero] at h
    have hprof : prof0w1w2w3 (f₀ bot4V) (fun q ↦ f₀ (singV q)) (fun p ↦ f₀ (pair4ToVertex p))
        (fun q ↦ f₀ (lagW3 q)) = Function.update f₀ top4V 0 := by
      funext v; unfold prof0w1w2w3
      by_cases htop : v = top4V
      · subst htop; simp [show weight (top4V : Vertex 4) = 4 by decide]
      · rw [Function.update_of_ne htop]
        have hlt := Cube.CountingCompletion.weight_lt_of_ne_top v htop
        have hc4 : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 := by omega
        rcases hc4 with h0 | h1 | h2 | h3
        · have hv0 : v = bot4V := (by decide : ∀ v' : Vertex 4, weight v' = 0 → v' = bot4V) v h0
          subst hv0; simp [h0]
        · simp [h1, singV_singCoord4 h1]
        · simp [h2, pair4ToVertex_vertexToPair4 h2]
        · simp [h3, lagW3_missCoord4 h3]
    have hkill_eq : MvPolynomial.eval (Function.update f₀ top4V 0) (killVarBT top4V Q) =
        MvPolynomial.eval f₀ (killVarBT top4V Q) := by rw [eval_killVarBT, eval_killVarBT]; simp
    simpa [hprof, hkill_eq] using h)
  let R_open : MvPolynomial (Fin 4) K := splitRegPoly Q * HB * HF14
  have hR_open_ne : R_open ≠ 0 := mul_ne_zero (mul_ne_zero hreg hHB_ne) hHF14_ne
  let p01c : Pair4 := ⟨(0, 1), by decide⟩
  let p23c : Pair4 := ⟨(2, 3), by decide⟩
  -- Global `lamPoly : K[Fin 4]` = `[X p01c]` of `shiftBw2 Q x` = `pderiv (pair4ToVertex p01c)` at `(x0, x1, x2, x3)`!
  let lamPoly : MvPolynomial (Fin 4) K :=
    eval₂ C (fun v ↦
      if weight v = 0 then X 0
      else if weight v = 1 then X 1
      else if weight v = 2 then X 2
      else if weight v = 3 then X 3
      else 0) (pderiv (pair4ToVertex p01c) (killVarBT top4V Q))
  have hlam_ev (x : Fin 4 → K) : MvPolynomial.eval x lamPoly =
      (shiftBw2 Q x).coeff (Finsupp.single p01c 1) := by
    have hpd : pderiv p01c (shiftBw2 Q x) =
        eval₂ C (fun v ↦
          if weight v = 0 then C (x 0)
          else if weight v = 1 then C (x 1)
          else if weight v = 2 then C (x 2) + X (vertexToPair4 v)
          else if weight v = 3 then C (x 3)
          else 0) (pderiv (pair4ToVertex p01c) (killVarBT top4V Q)) := by
      unfold shiftBw2; rw [pderiv_eval₂_C_n0]
      rw [Finset.sum_eq_single (pair4ToVertex p01c)]
      · have hw2 : weight (pair4ToVertex p01c) = 2 := by decide
        have hvp : vertexToPair4 (pair4ToVertex p01c) = p01c := vertexToPair4_pair4ToVertex p01c
        simp [hw2, hvp]
      · intro v _ hvne
        have h0 : pderiv p01c (if weight v = 0 then C (x 0)
            else if weight v = 1 then C (x 1)
            else if weight v = 2 then C (x 2) + X (vertexToPair4 v)
            else if weight v = 3 then C (x 3)
            else (0 : MvPolynomial Pair4 K)) = 0 := by
          split_ifs with h0 h1 h2 h3
          · simp
          · simp
          · have hvpne : vertexToPair4 v ≠ p01c := fun h ↦ hvne (by rw [← pair4ToVertex_vertexToPair4 h2, h])
            simp [pderiv_X, Pi.single_apply, Ne.symm hvpne]
          · simp
          · simp
        rw [h0, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hc1 : MvPolynomial.eval 0 (pderiv p01c (shiftBw2 Q x)) = (shiftBw2 Q x).coeff (Finsupp.single p01c 1) := by
      have h0 : MvPolynomial.eval (0 : Pair4 → K) (pderiv p01c (shiftBw2 Q x)) =
          (pderiv p01c (shiftBw2 Q x)).coeff 0 :=
        congrArg (fun φ : MvPolynomial Pair4 K →+* K ↦ φ (pderiv p01c (shiftBw2 Q x))) MvPolynomial.eval_zero
      rw [h0, coeff_pderiv]; simp
    rw [← hc1, hpd, eval_eval₂]
    rw [eval_eval₂]
    have hid1 : (MvPolynomial.eval (0 : Pair4 → K)).comp C = RingHom.id K := by ext c; simp
    have hid2 : (MvPolynomial.eval x).comp C = RingHom.id K := by ext c; simp
    rw [hid1, hid2]; change MvPolynomial.eval _ (pderiv _ _) = MvPolynomial.eval _ (pderiv _ _)
    refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext fun v ↦ ?_)
    split_ifs <;> simp
  -- Helper: split `m : Var14 →₀ ℕ` into `m_dz : Pair4 →₀ ℕ` and `m_8 : Fin 4 ⊕ Fin 4 →₀ ℕ`!
  let split14_dz (m : Var14 →₀ ℕ) : Pair4 →₀ ℕ :=
    m.comapDomain (fun p ↦ Sum.inr (Sum.inl p)) (Set.injOn_of_injective (Sum.inr_injective.comp Sum.inl_injective))
  let split14_8 (m : Var14 →₀ ℕ) : Fin 4 ⊕ Fin 4 →₀ ℕ :=
    m.comapDomain (Sum.elim Sum.inl (fun q ↦ Sum.inr (Sum.inr q)))
      (Set.injOn_of_injective fun u₁ u₂ h ↦ by rcases u₁ with q₁ | q₁ <;> rcases u₂ with q₂ | q₂ <;> simp_all)
  let combine14 (m_dz : Pair4 →₀ ℕ) (m_8 : Fin 4 ⊕ Fin 4 →₀ ℕ) : Var14 →₀ ℕ :=
    Finsupp.mapDomain (fun p ↦ Sum.inr (Sum.inl p)) m_dz +
    Finsupp.mapDomain (Sum.elim Sum.inl (fun q ↦ Sum.inr (Sum.inr q))) m_8
  have hcomb_eval (m_dz : Pair4 →₀ ℕ) (m_8 : Fin 4 ⊕ Fin 4 →₀ ℕ) :
      (∀ q : Fin 4, combine14 m_dz m_8 (Sum.inl q) = m_8 (Sum.inl q)) ∧
      (∀ p : Pair4, combine14 m_dz m_8 (Sum.inr (Sum.inl p)) = m_dz p) ∧
      (∀ q : Fin 4, combine14 m_dz m_8 (Sum.inr (Sum.inr q)) = m_8 (Sum.inr q)) := by
    have hinj1 : Function.Injective (fun p : Pair4 ↦ (Sum.inr (Sum.inl p) : Var14)) :=
      Sum.inr_injective.comp Sum.inl_injective
    have hinj2 : Function.Injective (Sum.elim (Sum.inl : Fin 4 → Var14) (fun q ↦ Sum.inr (Sum.inr q))) := by
      intro u₁ u₂ h; rcases u₁ with q₁ | q₁ <;> rcases u₂ with q₂ | q₂ <;> simp_all
    refine ⟨fun q ↦ ?_, fun p ↦ ?_, fun q ↦ ?_⟩
    · dsimp only [combine14]; rw [Finsupp.add_apply]
      have h1 : Finsupp.mapDomain (fun p : Pair4 ↦ (Sum.inr (Sum.inl p) : Var14)) m_dz (Sum.inl q) = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)
      have h2 : Finsupp.mapDomain (Sum.elim (Sum.inl : Fin 4 → Var14) (fun q ↦ Sum.inr (Sum.inr q))) m_8
          (Sum.elim Sum.inl (fun q ↦ Sum.inr (Sum.inr q)) (Sum.inl q)) = m_8 (Sum.inl q) :=
        Finsupp.mapDomain_apply_of_injective hinj2 m_8 (Sum.inl q)
      rw [h1, zero_add]; exact h2
    · dsimp only [combine14]; rw [Finsupp.add_apply]
      have h1 : Finsupp.mapDomain (fun p : Pair4 ↦ (Sum.inr (Sum.inl p) : Var14)) m_dz (Sum.inr (Sum.inl p)) = m_dz p :=
        Finsupp.mapDomain_apply_of_injective hinj1 m_dz p
      have h2 : Finsupp.mapDomain (Sum.elim (Sum.inl : Fin 4 → Var14) (fun q ↦ Sum.inr (Sum.inr q))) m_8
          (Sum.inr (Sum.inl p)) = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨u, h⟩; rcases u with q | q <;> cases h)
      rw [h1, h2, add_zero]
    · dsimp only [combine14]; rw [Finsupp.add_apply]
      have h1 : Finsupp.mapDomain (fun p : Pair4 ↦ (Sum.inr (Sum.inl p) : Var14)) m_dz (Sum.inr (Sum.inr q)) = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)
      have h2 : Finsupp.mapDomain (Sum.elim (Sum.inl : Fin 4 → Var14) (fun q ↦ Sum.inr (Sum.inr q))) m_8
          (Sum.elim Sum.inl (fun q ↦ Sum.inr (Sum.inr q)) (Sum.inr q)) = m_8 (Sum.inr q) :=
        Finsupp.mapDomain_apply_of_injective hinj2 m_8 (Sum.inr q)
      rw [h1, zero_add]; exact h2
  have hcomb_split (m : Var14 →₀ ℕ) : combine14 (split14_dz m) (split14_8 m) = m := by
    ext u; rcases u with q | (p | q)
    · rw [(hcomb_eval _ _).1 q]; rfl
    · rw [(hcomb_eval _ _).2.1 p]; rfl
    · rw [(hcomb_eval _ _).2.2 q]; rfl
  -- Step 1: At EVERY point `x` with `eval x R_open ≠ 0`, classify the lowest `wt14`-part of `shiftF14 Q x`!
  have hopen (x : Fin 4 → K) (hx : MvPolynomial.eval x R_open ≠ 0) :
      let L : K := -(MvPolynomial.eval x (allDegA Q))⁻¹ * MvPolynomial.eval x lamPoly
      MvPolynomial.eval x lamPoly ≠ 0 ∧
      (∀ m ∈ (shiftF14 Q x).support, 1 ≤ ∑ p : Pair4, m (Sum.inr (Sum.inl p))) ∧
      (∀ m ∈ (shiftF14 Q x).support, ∑ p : Pair4, m (Sum.inr (Sum.inl p)) = 1 →
        2 ≤ (∑ q : Fin 4, m (Sum.inl q)) + (∑ q : Fin 4, m (Sum.inr (Sum.inr q)))) ∧
      (∀ p : Pair4, ∃ μ : K,
        (∑ m ∈ (shiftF14 Q x).support.filter (fun m ↦
            split14_dz m = Finsupp.single p 1 ∧
            (∑ q : Fin 4, m (Sum.inl q)) + (∑ q : Fin 4, m (Sum.inr (Sum.inr q))) = 2),
          monomial (split14_8 m) ((shiftF14 Q x).coeff m)) = C μ * gExcLinear L) ∧
      ((∃ m ∈ (shiftF14 Q x).support, ∑ p : Pair4, m (Sum.inr (Sum.inl p)) = 1) →
        ∃ p : Pair4,
          (∑ m ∈ (shiftF14 Q x).support.filter (fun m ↦
              split14_dz m = Finsupp.single p 1 ∧
              (∑ q : Fin 4, m (Sum.inl q)) + (∑ q : Fin 4, m (Sum.inr (Sum.inr q))) = 2),
            monomial (split14_8 m) ((shiftF14 Q x).coeff m)) ≠ 0) := by
    dsimp only [R_open] at hx; rw [map_mul, map_mul] at hx
    have hsr : IsSplitRegular Q x := (eval_splitRegPoly_ne_zero_iff Q x).mp (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
    have hHBx : MvPolynomial.eval x HB ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hHFx : MvPolynomial.eval x HF14 ≠ 0 := right_ne_zero_of_mul hx
    have hBw_ne : shiftBw2 Q x ≠ 0 := fun h0 ↦ hHBx (by
      have h := congrArg (MvPolynomial.eval (fun p ↦ w₂₀ p - x 2)) h0
      rw [eval_shiftBw2, map_zero] at h; rw [hHB_ev]; simpa using h)
    have hF14_ne : shiftF14 Q x ≠ 0 := fun h0 ↦ hHFx (by
      have h := congrArg (MvPolynomial.eval (fun u : Var14 ↦ match u with
        | Sum.inl q => f₀ (singV q) - x 2
        | Sum.inr (Sum.inl p) => f₀ (pair4ToVertex p) - x 3
        | Sum.inr (Sum.inr q) => f₀ (lagW3 q))) h0
      rw [map_zero] at h; rw [hHF14_ev]
      have hev14 : MvPolynomial.eval (fun u : Var14 ↦ match u with
          | Sum.inl q => f₀ (singV q) - x 2
          | Sum.inr (Sum.inl p) => f₀ (pair4ToVertex p) - x 3
          | Sum.inr (Sum.inr q) => f₀ (lagW3 q)) (shiftF14 Q x) =
          MvPolynomial.eval (prof0w1w2w3 (x 1) (fun q ↦ f₀ (singV q)) (fun p ↦ f₀ (pair4ToVertex p))
            (fun q ↦ f₀ (lagW3 q))) (killVarBT top4V Q) := by
        unfold shiftF14; rw [eval_eval₂]
        have hid : ∀ (v : Var14 → K), (MvPolynomial.eval v).comp C = RingHom.id K := fun _ ↦ by ext c; simp
        rw [hid]; change MvPolynomial.eval _ (killVarBT top4V Q) = _
        refine congrArg (fun g ↦ MvPolynomial.eval g (killVarBT top4V Q)) (funext fun v ↦ ?_)
        unfold prof0w1w2w3; split_ifs <;> simp
      exact hev14.symm.trans h)
    have hF14_MA : IsMA (shiftF14 Q x) := isMA_shiftF14_c hMA x
    obtain ⟨d₀, P₀, hd1, hd5, hP₀_ne, hP₀_MA, hP₀_Hom, hP₀_1, hP₀_def, hZ_lead⟩ :=
      genLowerZ_lead_of_shiftBw2 hMA hP1 hsr.2.2.1 hBw_ne
    -- Every monomial in `shiftF14 Q x` has `dzDeg ≥ 1` (by `hH3`)!
    have hdz_ge1 : ∀ m ∈ (shiftF14 Q x).support, 1 ≤ ∑ p : Pair4, m (Sum.inr (Sum.inl p)) := by
      intro m hm; by_contra hlt
      have hdz0 : ∀ p : Pair4, m (Sum.inr (Sum.inl p)) = 0 := fun p ↦ by
        have hle : m (Sum.inr (Sum.inl p)) ≤ ∑ p' : Pair4, m (Sum.inr (Sum.inl p')) :=
          Finset.single_le_sum (f := fun p' ↦ m (Sum.inr (Sum.inl p'))) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
        omega
      have hF8_0 : eval₂ C (fun u : Var14 ↦ match u with
          | Sum.inl q => (X (Sum.inl q) : MvPolynomial (Fin 4 ⊕ Fin 4) K)
          | Sum.inr (Sum.inl _) => 0
          | Sum.inr (Sum.inr q) => X (Sum.inr q)) (shiftF14 Q x) = 0 := by
        refine MvPolynomial.funext fun f ↦ ?_; rw [map_zero, eval_eval₂]
        have hid : (MvPolynomial.eval f).comp C = RingHom.id K := by ext c; simp
        rw [hid]; change MvPolynomial.eval _ (shiftF14 Q x) = 0
        unfold shiftF14; rw [eval_eval₂]
        have hid2 : (MvPolynomial.eval (fun u : Var14 ↦ MvPolynomial.eval f (match u with
            | Sum.inl q => (X (Sum.inl q) : MvPolynomial (Fin 4 ⊕ Fin 4) K)
            | Sum.inr (Sum.inl _) => 0
            | Sum.inr (Sum.inr q) => X (Sum.inr q)))).comp C = RingHom.id K := by ext c; simp
        rw [hid2]; change MvPolynomial.eval _ (killVarBT top4V Q) = 0
        have heq_f : (fun v : Vertex 4 ↦ MvPolynomial.eval (fun u : Var14 ↦ MvPolynomial.eval f (match u with
            | Sum.inl q => (X (Sum.inl q) : MvPolynomial (Fin 4 ⊕ Fin 4) K)
            | Sum.inr (Sum.inl _) => 0
            | Sum.inr (Sum.inr q) => X (Sum.inr q)))
            (if weight v = 0 then C (x 1)
              else if weight v = 1 then C (x 2) + X (Sum.inl (singCoord4 v))
              else if weight v = 2 then C (x 3) + X (Sum.inr (Sum.inl (vertexToPair4 v)))
              else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
              else 0)) =
            prof0w1w2w3 (x 1) (fun q ↦ x 2 + f (Sum.inl q)) (fun _ ↦ x 3) (fun q ↦ f (Sum.inr q)) := by
          funext v; unfold prof0w1w2w3; split_ifs <;> simp
        rw [heq_f]; exact hH3 (x 1) (fun q ↦ x 2 + f (Sum.inl q)) (x 3) (fun q ↦ f (Sum.inr q))
      have hc0 := congrArg (fun R : MvPolynomial (Fin 4 ⊕ Fin 4) K ↦ R.coeff (split14_8 m)) hF8_0
      rw [AddMonoidAlgebra.coeff_zero] at hc0
      conv_lhs at hc0 => rw [(shiftF14 Q x).as_sum, eval₂_sum, coeff_sum]
      have hsingle : (∑ m' ∈ (shiftF14 Q x).support, (eval₂ C (fun u : Var14 ↦ match u with
          | Sum.inl q => (X (Sum.inl q) : MvPolynomial (Fin 4 ⊕ Fin 4) K)
          | Sum.inr (Sum.inl _) => 0
          | Sum.inr (Sum.inr q) => X (Sum.inr q)) (monomial m' ((shiftF14 Q x).coeff m'))).coeff (split14_8 m)) =
          (shiftF14 Q x).coeff m := by
        rw [Finset.sum_eq_single m]
        · rw [eval₂_monomial]
          have hdz_zero : split14_dz m = 0 := by ext p; exact hdz0 p
          have hprod : (m.prod fun u d ↦ (match u with
              | Sum.inl q => (X (Sum.inl q) : MvPolynomial (Fin 4 ⊕ Fin 4) K)
              | Sum.inr (Sum.inl _) => 0
              | Sum.inr (Sum.inr q) => X (Sum.inr q)) ^ d) = monomial (split14_8 m) 1 := by
            conv_lhs => rw [← hcomb_split m, hdz_zero]; dsimp only [combine14]
            rw [Finsupp.mapDomain_zero, zero_add,
              Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
            rw [monomial_eq, map_one, one_mul]
            refine Finsupp.prod_congr fun u _ ↦ by rcases u with q | q <;> rfl
          rw [hprod, C_mul_monomial, mul_one, coeff_monomial, if_pos rfl]
        · intro m' _ hm'ne; rw [eval₂_monomial]
          by_cases hdz' : ∃ p : Pair4, m' (Sum.inr (Sum.inl p)) ≠ 0
          · obtain ⟨p, hp⟩ := hdz'
            have h0 : (m'.prod fun u d ↦ (match u with
                | Sum.inl q => (X (Sum.inl q) : MvPolynomial (Fin 4 ⊕ Fin 4) K)
                | Sum.inr (Sum.inl _) => 0
                | Sum.inr (Sum.inr q) => X (Sum.inr q)) ^ d) = 0 :=
              Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hp) (by dsimp only; exact zero_pow hp)
            simp [h0]
          · push Not at hdz'
            have hdz_z' : split14_dz m' = 0 := by ext p; exact hdz' p
            have hprod : (m'.prod fun u d ↦ (match u with
                | Sum.inl q => (X (Sum.inl q) : MvPolynomial (Fin 4 ⊕ Fin 4) K)
                | Sum.inr (Sum.inl _) => 0
                | Sum.inr (Sum.inr q) => X (Sum.inr q)) ^ d) = monomial (split14_8 m') 1 := by
              conv_lhs => rw [← hcomb_split m', hdz_z']; dsimp only [combine14]
              rw [Finsupp.mapDomain_zero, zero_add,
                Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
              rw [monomial_eq, map_one, one_mul]
              refine Finsupp.prod_congr fun u _ ↦ by rcases u with q | q <;> rfl
            rw [hprod, C_mul_monomial, mul_one, coeff_monomial, if_neg]
            intro hEq; apply hm'ne
            rw [← hcomb_split m', ← hcomb_split m, hdz_z', show split14_dz m = 0 from by ext p; exact hdz0 p, hEq]
        · intro h; exact False.elim (h hm)
      rw [hsingle] at hc0; exact MvPolynomial.mem_support_iff.mp hm hc0
    -- Lexicographic weight `wt14`: `inl ↦ 1`, `inr (inl) ↦ 100`, `inr (inr) ↦ d₀`!
    let wt14 : Var14 → ℕ := fun u ↦ match u with
      | Sum.inl _ => 1 | Sum.inr (Sum.inl _) => 100 | Sum.inr (Sum.inr _) => d₀
    let N₀ : ℕ := (shiftF14 Q x).support.inf' (MvPolynomial.support_nonempty.mpr hF14_ne) (fun m ↦ m.sum fun u k ↦ wt14 u * k)
    have hN₀_min : ∀ m ∈ (shiftF14 Q x).support, N₀ ≤ m.sum (fun u k ↦ wt14 u * k) := fun m hm ↦ Finset.inf'_le _ hm
    obtain ⟨m_minF, hm_minF_mem, hm_minF_eq⟩ :=
      Finset.exists_mem_eq_inf' (MvPolynomial.support_nonempty.mpr hF14_ne) (fun m ↦ m.sum fun u k ↦ wt14 u * k)
    let F₀ : MvPolynomial Var14 K := wHomogPart wt14 N₀ (shiftF14 Q x)
    have hF₀_ne : F₀ ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun R : MvPolynomial Var14 K ↦ R.coeff m_minF) h0
      rw [AddMonoidAlgebra.coeff_zero, coeff_wHomogPart_n0, if_pos hm_minF_eq.symm] at hc
      exact MvPolynomial.mem_support_iff.mp hm_minF_mem hc
    have hF₀_MA : IsMA F₀ := isMA_wHomogPart_n0 wt14 N₀ hF14_MA
    -- Split `wt14`-sum as `100 * dzDeg + wt8_d0` with `wt8_d0 ≤ 24 < 100`!
    have hwt14_split (m : Var14 →₀ ℕ) (hm : m ∈ (shiftF14 Q x).support) :
        m.sum (fun u k ↦ wt14 u * k) =
          100 * (∑ p : Pair4, m (Sum.inr (Sum.inl p))) +
          ((∑ q : Fin 4, m (Sum.inl q)) + d₀ * (∑ q : Fin 4, m (Sum.inr (Sum.inr q)))) ∧
        (∑ q : Fin 4, m (Sum.inl q)) + d₀ * (∑ q : Fin 4, m (Sum.inr (Sum.inr q))) ≤ 24 := by
      have h1 : m.sum (fun u k ↦ wt14 u * k) =
          (∑ q : Fin 4, m (Sum.inl q)) +
          100 * (∑ p : Pair4, m (Sum.inr (Sum.inl p))) +
          d₀ * (∑ q : Fin 4, m (Sum.inr (Sum.inr q))) := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ mul_zero _), Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [wt14, one_mul, ← Finset.mul_sum]; ring
      have hle_l (q : Fin 4) : m (Sum.inl q) ≤ 1 := (monomial_le_degreeOf _ hm).trans (hF14_MA _)
      have hle_r (q : Fin 4) : m (Sum.inr (Sum.inr q)) ≤ 1 := (monomial_le_degreeOf _ hm).trans (hF14_MA _)
      have hs1 : ∑ q : Fin 4, m (Sum.inl q) ≤ 4 :=
        calc ∑ q : Fin 4, m (Sum.inl q) ≤ ∑ _ : Fin 4, 1 := Finset.sum_le_sum fun q _ ↦ hle_l q
          _ = 4 := by simp
      have hs2 : ∑ q : Fin 4, m (Sum.inr (Sum.inr q)) ≤ 4 :=
        calc ∑ q : Fin 4, m (Sum.inr (Sum.inr q)) ≤ ∑ _ : Fin 4, 1 := Finset.sum_le_sum fun q _ ↦ hle_r q
          _ = 4 := by simp
      refine ⟨by omega, by nlinarith⟩
    let k_min : ℕ := N₀ / 100
    let D : ℕ := N₀ % 100
    have hF₀_kD (m : Var14 →₀ ℕ) (hm : m ∈ F₀.support) :
        ∑ p : Pair4, m (Sum.inr (Sum.inl p)) = k_min ∧
        (∑ q : Fin 4, m (Sum.inl q)) + d₀ * (∑ q : Fin 4, m (Sum.inr (Sum.inr q))) = D := by
      have hne := MvPolynomial.mem_support_iff.mp hm; rw [coeff_wHomogPart_n0] at hne
      split_ifs at hne with hdeg
      · have hsp := hwt14_split m (MvPolynomial.mem_support_iff.mpr hne)
        dsimp only [k_min, D]; omega
      · exact False.elim (hne rfl)
    have hk_ge1 : 1 ≤ k_min := by
      have hmem : m_minF ∈ F₀.support := by
        rw [MvPolynomial.mem_support_iff, coeff_wHomogPart_n0, if_pos hm_minF_eq.symm]
        exact MvPolynomial.mem_support_iff.mp hm_minF_mem
      have hk := (hF₀_kD m_minF hmem).1
      have h1 := hdz_ge1 m_minF hm_minF_mem; omega
    -- Define `H_face i : MvPolynomial Var20 K` = `[t^{N₀}]` of `genUpBSer Q x (edge23Curve 1 100 e) i 0`!
    let H_face (i : Fin 5) : MvPolynomial Var20 K :=
      eval₂ C (fun u : Var14 ↦ match u with
        | Sum.inl q => X (Sum.inl (starEdge5 i q))
        | Sum.inr (Sum.inl p) => X (Sum.inr (upEdge5 i p))
        | Sum.inr (Sum.inr q) => rename Sum.inl (lowerZEdge5 P₀ (i.succAbove q))) F₀
    have hH_inv (i : Fin 5) : H_face i = H_face 0 := by
      refine MvPolynomial.funext fun e ↦ ?_
      have hcoeff_j (j : Fin 5) :
          (∀ k < N₀, PowerSeries.coeff k (genUpBSer Q x (edge23Curve 1 100 e) j 0) = 0) ∧
          PowerSeries.coeff N₀ (genUpBSer Q x (edge23Curve 1 100 e) j 0) = MvPolynomial.eval e (H_face j) := by
        rw [eval₂_genUpBSer_edge23_c]
        have hres := coeff_eval₂_PS_of_min_wdeg_n0 wt14 N₀ (shiftF14 Q x) hN₀_min
          (fun u : Var14 ↦ match u with
            | Sum.inl q => PowerSeries.C (e (Sum.inl (starEdge5 j q))) * PowerSeries.X ^ 1
            | Sum.inr (Sum.inl p) => PowerSeries.C (e (Sum.inr (upEdge5 j p))) * PowerSeries.X ^ 100
            | Sum.inr (Sum.inr q) => genLowerZ Q x (edge23Curve 1 100 e) (j.succAbove q))
          (fun u k hk ↦ by
            rcases u with q | (p | q)
            · have hk0 : k = 0 := by dsimp [wt14] at hk; omega
              subst hk0; simp
            · dsimp only [wt14] at hk; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
              simp [Nat.ne_of_lt hk]
            · dsimp only [wt14] at hk
              exact (hZ_lead 100 (by omega) e (j.succAbove q)).1 k hk)
        refine ⟨hres.1, ?_⟩
        rw [hres.2]; dsimp only [H_face]; rw [eval_eval₂]
        have hid : (MvPolynomial.eval e).comp C = RingHom.id K := by ext a; simp
        rw [hid]; change MvPolynomial.eval _ F₀ = MvPolynomial.eval _ F₀
        refine congrArg (fun g ↦ MvPolynomial.eval g F₀) (funext fun u ↦ ?_)
        rcases u with q | (p | q)
        · simp [wt14]
        · simp [wt14, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        · simp only [wt14, eval_rename]
          exact (hZ_lead 100 (by omega) e (j.succAbove q)).2
      have hu0 := coeff_zero_edge23Curve (a := 1) (b := 100) le_rfl (by omega) e
      have heq := coeff_genUpBSer_eq_of_lt_zero_n0 hMA hc hΔ hβ hsr.1 hsr.2.2.1 hsr.2.2.2 hu0 N₀
        (fun j k hk ↦ (hcoeff_j j).1 k hk) i
      rw [(hcoeff_j i).2, (hcoeff_j 0).2] at heq; exact heq
    -- Show `H_face i = 0` identically (`ed` is incident to `ed.val.1`, so `degreeOf (inr ed) (H_face 0) = 0`, while `dz`-deg is `k_min ≥ 1`)!
    have hH_zero (i : Fin 5) : H_face i = 0 := by
      rw [hH_inv i]
      have hdeg0 (ed : Edge5) : (H_face 0).degreeOf (Sum.inr ed) = 0 := by
        rw [← hH_inv ed.val.1]; dsimp only [H_face]
        conv_lhs => rw [F₀.as_sum, eval₂_sum]
        refine Nat.eq_zero_of_le_zero ?_
        rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
        have hmne := MvPolynomial.mem_support_iff.mp hm; rw [coeff_sum] at hmne
        obtain ⟨s, _, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmne
        refine (monomial_le_degreeOf (Sum.inr ed) (MvPolynomial.mem_support_iff.mpr hcs)).trans ?_
        rw [eval₂_monomial]; refine (degreeOf_mul_le _ _ _).trans ?_; rw [degreeOf_C, zero_add]
        have hbase (u : Var14) : (match u with
            | Sum.inl q => (X (Sum.inl (starEdge5 ed.val.1 q)) : MvPolynomial Var20 K)
            | Sum.inr (Sum.inl p) => X (Sum.inr (upEdge5 ed.val.1 p))
            | Sum.inr (Sum.inr q) => rename Sum.inl (lowerZEdge5 P₀ (ed.val.1.succAbove q))).degreeOf (Sum.inr ed) = 0 := by
          rcases u with q | (p | q)
          · rw [degreeOf_X]; simp
          · rw [degreeOf_X]
            have hne : upEdge5 ed.val.1 p ≠ ed := fun h ↦ by
              have h1 := (by decide : ∀ (j : Fin 5) (p' : Pair4), (upEdge5 j p').val.1 ≠ j ∧ (upEdge5 j p').val.2 ≠ j) ed.val.1 p
              exact h1.1 (by rw [h])
            simp [Ne.symm hne]
          · refine Nat.eq_zero_of_le_zero ?_; rw [degreeOf_eq_sup]; refine Finset.sup_le fun m' hm' ↦ ?_
            have hne' := MvPolynomial.mem_support_iff.mp hm'
            by_contra hpos
            have : (rename Sum.inl (lowerZEdge5 P₀ (ed.val.1.succAbove q))).coeff m' = 0 := by
              rw [MvPolynomial.coeff_rename_eq_zero]; intro t ht
              have h0 := congrArg (fun f : Var20 →₀ ℕ ↦ f (Sum.inr ed)) ht
              rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)] at h0
              omega
            exact hne' this
        have hpow (u : Var14) (n : ℕ) : ((match u with
            | Sum.inl q => (X (Sum.inl (starEdge5 ed.val.1 q)) : MvPolynomial Var20 K)
            | Sum.inr (Sum.inl p) => X (Sum.inr (upEdge5 ed.val.1 p))
            | Sum.inr (Sum.inr q) => rename Sum.inl (lowerZEdge5 P₀ (ed.val.1.succAbove q))) ^ n).degreeOf (Sum.inr ed) = 0 := by
          induction n with
          | zero => simp
          | succ k ih => rw [pow_succ]; exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [ih, hbase u]))
        rw [Finsupp.prod]
        have hpr (t : Finset Var14) : (∏ u ∈ t, (match u with
            | Sum.inl q => (X (Sum.inl (starEdge5 ed.val.1 q)) : MvPolynomial Var20 K)
            | Sum.inr (Sum.inl p) => X (Sum.inr (upEdge5 ed.val.1 p))
            | Sum.inr (Sum.inr q) => rename Sum.inl (lowerZEdge5 P₀ (ed.val.1.succAbove q))) ^ s u).degreeOf (Sum.inr ed) = 0 := by
          induction t using Finset.induction_on with
          | empty => simp
          | insert a w ha ih =>
            rw [Finset.prod_insert ha]
            exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [hpow a (s a), ih]))
        exact (hpr s.support).le
      -- Every monomial of `H_face 0` has `∑ ed, m (inr ed) = k_min ≥ 1`, contradicting `hdeg0`!
      ext m; rw [AddMonoidAlgebra.coeff_zero]; by_contra hmne
      have hm := MvPolynomial.mem_support_iff.mpr hmne
      have h0_all : ∀ ed : Edge5, m (Sum.inr ed) = 0 := fun ed ↦
        Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (Sum.inr ed) hm).trans (hdeg0 ed).le)
      -- Evaluate `H_face 0` on `Sum.elim e_dy 0` = 0!
      have hdz_hom0 : eval₂ C (Sum.elim (fun ed ↦ X (Sum.inl ed)) (fun _ ↦ (0 : MvPolynomial Var20 K))) (H_face 0) = 0 := by
        dsimp only [H_face]; rw [eval₂_C_eval₂_C_c]
        conv_lhs => rw [F₀.as_sum, eval₂_sum]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [eval₂_monomial]
        have hk := (hF₀_kD s hs).1
        obtain ⟨p, hp⟩ : ∃ p : Pair4, s (Sum.inr (Sum.inl p)) ≠ 0 := by
          by_contra hall; push Not at hall
          have : ∑ p : Pair4, s (Sum.inr (Sum.inl p)) = 0 := Finset.sum_eq_zero fun p _ ↦ hall p
          omega
        have h0 : (s.prod fun u d ↦ (eval₂ C (Sum.elim (fun ed ↦ X (Sum.inl ed)) (fun _ ↦ (0 : MvPolynomial Var20 K)))
            (match u with
              | Sum.inl q => X (Sum.inl (starEdge5 0 q))
              | Sum.inr (Sum.inl p) => X (Sum.inr (upEdge5 0 p))
              | Sum.inr (Sum.inr q) => rename Sum.inl (lowerZEdge5 P₀ ((0 : Fin 5).succAbove q)))) ^ d) = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hp) (by simp only [eval₂_X, Sum.elim_inr]; exact zero_pow hp)
        rw [h0, mul_zero]
      have hc0 := congrArg (fun R : MvPolynomial Var20 K ↦ R.coeff m) hdz_hom0
      rw [AddMonoidAlgebra.coeff_zero] at hc0
      have hkeep : (eval₂ C (Sum.elim (fun ed ↦ X (Sum.inl ed)) (fun _ ↦ (0 : MvPolynomial Var20 K))) (H_face 0)).coeff m =
          (H_face 0).coeff m := by
        conv_lhs => rw [(H_face 0).as_sum, eval₂_sum, coeff_sum]
        rw [Finset.sum_eq_single m]
        · rw [eval₂_monomial]
          have hprod : (m.prod fun u d ↦ (Sum.elim (fun ed ↦ X (Sum.inl ed)) (fun _ ↦ (0 : MvPolynomial Var20 K)) u) ^ d) =
              monomial m 1 := by
            rw [monomial_eq, map_one, one_mul]
            refine Finsupp.prod_congr fun u hu ↦ ?_
            rcases u with ed | ed
            · rfl
            · exact False.elim (Finsupp.mem_support_iff.mp hu (h0_all ed))
          rw [hprod, C_mul_monomial, mul_one, coeff_monomial, if_pos rfl]
        · intro m' _ hm'ne; rw [eval₂_monomial]
          by_cases hdz' : ∃ ed : Edge5, m' (Sum.inr ed) ≠ 0
          · obtain ⟨ed, hed⟩ := hdz'
            have h0 : (m'.prod fun u d ↦ (Sum.elim (fun ed ↦ X (Sum.inl ed)) (fun _ ↦ (0 : MvPolynomial Var20 K)) u) ^ d) = 0 :=
              Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hed) (by simp only [Sum.elim_inr]; exact zero_pow hed)
            simp [h0]
          · push Not at hdz'
            have hprod : (m'.prod fun u d ↦ (Sum.elim (fun ed ↦ X (Sum.inl ed)) (fun _ ↦ (0 : MvPolynomial Var20 K)) u) ^ d) =
                monomial m' 1 := by
              rw [monomial_eq, map_one, one_mul]
              refine Finsupp.prod_congr fun u hu ↦ ?_
              rcases u with ed | ed
              · rfl
              · exact False.elim (Finsupp.mem_support_iff.mp hu (hdz' ed))
            rw [hprod, C_mul_monomial, mul_one, coeff_monomial, if_neg hm'ne]
        · intro h; exact False.elim (h hm)
      rw [hkeep] at hc0; exact hmne hc0
    -- For EVERY `m_dz : Pair4 →₀ ℕ`, extract `G_slice m_dz : MvPolynomial (Fin 4 ⊕ Fin 4) K` from `F₀` and prove `upperDy P₀ (G_slice m_dz) i = 0`!
    let G_slice (m_dz : Pair4 →₀ ℕ) : MvPolynomial (Fin 4 ⊕ Fin 4) K :=
      ∑ m ∈ F₀.support.filter (fun m ↦ split14_dz m = m_dz), monomial (split14_8 m) (F₀.coeff m)
    have hG_slice_coeff (m_dz : Pair4 →₀ ℕ) (m8 : Fin 4 ⊕ Fin 4 →₀ ℕ) :
        (G_slice m_dz).coeff m8 = F₀.coeff (combine14 m_dz m8) := by
      dsimp only [G_slice]; rw [coeff_sum]
      by_cases hmem : combine14 m_dz m8 ∈ F₀.support
      · have hfilt : combine14 m_dz m8 ∈ F₀.support.filter (fun m ↦ split14_dz m = m_dz) := by
          refine Finset.mem_filter.mpr ⟨hmem, ?_⟩; ext p; exact (hcomb_eval m_dz m8).2.1 p
        rw [Finset.sum_eq_single (combine14 m_dz m8)]
        · rw [coeff_monomial, if_pos (by ext u; rcases u with q | q; exact (hcomb_eval m_dz m8).1 q; exact (hcomb_eval m_dz m8).2.2 q)]
        · intro m hm hmne; rw [coeff_monomial, if_neg]
          intro hEq; apply hmne; rw [← hcomb_split m, (Finset.mem_filter.mp hm).2, hEq]
        · intro h; exact False.elim (h hfilt)
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun m hm ↦ ?_; rw [coeff_monomial, if_neg]
        intro hEq; apply hmem; rw [← hEq, ← (Finset.mem_filter.mp hm).2, hcomb_split m]
        exact (Finset.mem_filter.mp hm).1
    have hG_slice_MA (m_dz : Pair4 →₀ ℕ) : IsMA (G_slice m_dz) := fun u ↦ by
      rw [degreeOf_eq_sup]; refine Finset.sup_le fun m8 hm8 ↦ ?_
      have hne := MvPolynomial.mem_support_iff.mp hm8; rw [hG_slice_coeff] at hne
      have hmem := MvPolynomial.mem_support_iff.mpr hne
      rcases u with q | q
      · rw [← (hcomb_eval m_dz m8).1 q]; exact (monomial_le_degreeOf _ hmem).trans (hF₀_MA _)
      · rw [← (hcomb_eval m_dz m8).2.2 q]; exact (monomial_le_degreeOf _ hmem).trans (hF₀_MA _)
    have hG_slice_Hom (m_dz : Pair4 →₀ ℕ) : ∀ m8 ∈ (G_slice m_dz).support,
        m8.sum (fun u k ↦ (match u with | Sum.inl _ => 1 | Sum.inr _ => d₀) * k) = D := fun m8 hm8 ↦ by
      have hne := MvPolynomial.mem_support_iff.mp hm8; rw [hG_slice_coeff] at hne
      have hD := (hF₀_kD _ (MvPolynomial.mem_support_iff.mpr hne)).2
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ mul_zero _), Fintype.sum_sum_type]
      simp only [one_mul, ← Finset.mul_sum]
      have h1 : ∀ q : Fin 4, combine14 m_dz m8 (Sum.inl q) = m8 (Sum.inl q) := (hcomb_eval m_dz m8).1
      have h2 : ∀ q : Fin 4, combine14 m_dz m8 (Sum.inr (Sum.inr q)) = m8 (Sum.inr q) := (hcomb_eval m_dz m8).2.2
      simpa only [h1, h2] using hD
    have hG_slice_up0 (m_dz : Pair4 →₀ ℕ) (i : Fin 5) : upperDy P₀ (G_slice m_dz) i = 0 := by
      -- For fixed `e_dy : Edge5 → K`, evaluate `H_face i = 0` on `Sum.elim (C ∘ e_dy) X` in `K[Edge5]`
      -- and take coeff of `mapDomain (upEdge5 i) m_dz`!
      refine MvPolynomial.funext fun e_dy ↦ ?_; rw [map_zero]
      have hpoly0 : eval₂ C (Sum.elim (fun ed ↦ C (e_dy ed)) (X : Edge5 → MvPolynomial Edge5 K)) (H_face i) = 0 := by
        rw [hH_zero i, eval₂_zero]
      have hup_inj : Function.Injective (upEdge5 i) :=
        (by decide : ∀ (i' : Fin 5) (p₁ p₂ : Pair4), upEdge5 i' p₁ = upEdge5 i' p₂ → p₁ = p₂) i
      have hc0 := congrArg (fun R : MvPolynomial Edge5 K ↦ R.coeff (Finsupp.mapDomain (upEdge5 i) m_dz)) hpoly0
      rw [AddMonoidAlgebra.coeff_zero] at hc0
      dsimp only [H_face] at hc0; rw [eval₂_C_eval₂_C_c] at hc0
      conv_lhs at hc0 => rw [F₀.as_sum, eval₂_sum, coeff_sum]
      have hRHS_eq : (∑ m ∈ F₀.support,
          (eval₂ C (fun u ↦ eval₂ C (Sum.elim (fun ed ↦ C (e_dy ed)) X)
            (match u with
              | Sum.inl q => X (Sum.inl (starEdge5 i q))
              | Sum.inr (Sum.inl p) => X (Sum.inr (upEdge5 i p))
              | Sum.inr (Sum.inr q) => rename Sum.inl (lowerZEdge5 P₀ (i.succAbove q))))
            (monomial m (F₀.coeff m))).coeff (Finsupp.mapDomain (upEdge5 i) m_dz)) =
          MvPolynomial.eval e_dy (upperDy P₀ (G_slice m_dz) i) := by
        dsimp only [G_slice]; unfold upperDy; rw [eval₂_sum, map_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [eval₂_monomial]
        have hbase_eval (u : Var14) :
            eval₂ C (Sum.elim (fun ed ↦ C (e_dy ed)) (X : Edge5 → MvPolynomial Edge5 K))
              (match u with
                | Sum.inl q => X (Sum.inl (starEdge5 i q))
                | Sum.inr (Sum.inl p) => X (Sum.inr (upEdge5 i p))
                | Sum.inr (Sum.inr q) => rename Sum.inl (lowerZEdge5 P₀ (i.succAbove q))) =
            match u with
            | Sum.inl q => C (e_dy (starEdge5 i q))
            | Sum.inr (Sum.inl p) => X (upEdge5 i p)
            | Sum.inr (Sum.inr q) => C (MvPolynomial.eval e_dy (lowerZEdge5 P₀ (i.succAbove q))) := by
          rcases u with q | (p | q)
          · simp
          · simp
          · dsimp only
            rw [rename_eq_eval₂, eval₂_C_eval₂_C_c]
            have hf : (fun ed : Edge5 ↦ eval₂ C (Sum.elim (fun ed' ↦ C (e_dy ed')) (X : Edge5 → MvPolynomial Edge5 K))
                (X (Sum.inl ed) : MvPolynomial Var20 K)) = fun ed ↦ C (e_dy ed) := by funext ed; simp
            rw [hf]
            have hCC : ∀ R : MvPolynomial Edge5 K,
                eval₂ C (fun ed : Edge5 ↦ (C (e_dy ed) : MvPolynomial Edge5 K)) R = C (MvPolynomial.eval e_dy R) := by
              intro R; induction R using MvPolynomial.induction_on with
              | C a => simp
              | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
              | mul_X p v hp => simp only [eval₂_mul, eval₂_X, map_mul, eval_X, hp]
            exact hCC _
        have hprod_eq : (m.prod fun u d ↦ (eval₂ C (Sum.elim (fun ed ↦ C (e_dy ed)) (X : Edge5 → MvPolynomial Edge5 K))
            (match u with
              | Sum.inl q => X (Sum.inl (starEdge5 i q))
              | Sum.inr (Sum.inl p) => X (Sum.inr (upEdge5 i p))
              | Sum.inr (Sum.inr q) => rename Sum.inl (lowerZEdge5 P₀ (i.succAbove q)))) ^ d) =
            C ((split14_8 m).prod fun u d ↦ (Sum.elim (fun q ↦ e_dy (starEdge5 i q))
              (fun q ↦ MvPolynomial.eval e_dy (lowerZEdge5 P₀ (i.succAbove q))) u) ^ d) *
            monomial (Finsupp.mapDomain (upEdge5 i) (split14_dz m)) 1 := by
          conv_lhs => rw [← hcomb_split m]; dsimp only [combine14]
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
            Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
            Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), mul_comm]
          congr 1
          · rw [map_finsuppProd]
            refine Finsupp.prod_congr fun u _ ↦ ?_
            rcases u with q | q
            · simp [map_pow]
            · dsimp only [Sum.elim_inr]
              have hq := hbase_eval (Sum.inr (Sum.inr q))
              dsimp only at hq
              rw [hq, map_pow]
          · rw [monomial_eq, map_one, one_mul, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
            refine Finsupp.prod_congr fun p _ ↦ by simp [hbase_eval]
        rw [hprod_eq, ← mul_assoc, ← map_mul, C_mul_monomial, mul_one, coeff_monomial]
        have hiff : Finsupp.mapDomain (upEdge5 i) (split14_dz m) = Finsupp.mapDomain (upEdge5 i) m_dz ↔
            split14_dz m = m_dz := by
          constructor
          · intro h; ext p
            have := congrArg (fun f : Edge5 →₀ ℕ ↦ f (upEdge5 i p)) h
            rwa [Finsupp.mapDomain_apply_of_injective hup_inj, Finsupp.mapDomain_apply_of_injective hup_inj] at this
          · intro h; rw [h]
        split_ifs with h1 h2 h2
        · rw [eval₂_monomial, map_mul, eval_C, map_finsuppProd]
          congr 1; refine Finsupp.prod_congr fun u _ ↦ ?_
          rcases u with q | q <;> simp
        · exact False.elim (h2 (hiff.mp h1))
        · exact False.elim (h1 (hiff.mpr h2))
        · rfl
      rw [hRHS_eq] at hc0; exact hc0
    -- Since `F₀ ≠ 0`, `G_slice (split14_dz m_minF) ≠ 0`!
    have hG_min_ne : G_slice (split14_dz m_minF) ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun R : MvPolynomial (Fin 4 ⊕ Fin 4) K ↦ R.coeff (split14_8 m_minF)) h0
      rw [AddMonoidAlgebra.coeff_zero, hG_slice_coeff, hcomb_split m_minF, coeff_wHomogPart_n0,
        if_pos hm_minF_eq.symm] at hc
      exact MvPolynomial.mem_support_iff.mp hm_minF_mem hc
    rcases G_all_faces_class_of_upperDy_zero hd1 hd5 hP₀_ne hP₀_MA hP₀_Hom hP₀_1
      (hG_slice_MA (split14_dz m_minF)) (hG_slice_Hom (split14_dz m_minF))
      (hG_slice_up0 (split14_dz m_minF)) with h0 | ⟨hd01, lam, μ₀, hlam_ne, hμ₀_ne, hP₀_eq, hG_eq⟩
    · exact False.elim (hG_min_ne h0)
    · -- Extract `d₀ = 1`, `lam = -(eval x (allDegA Q))⁻¹ * eval x lamPoly ≠ 0`, and `D = 2`!
      have hlam_val : lam = -(MvPolynomial.eval x (allDegA Q))⁻¹ * MvPolynomial.eval x lamPoly := by
        have hc := congrArg (fun R : MvPolynomial Pair4 K ↦ R.coeff (Finsupp.single p01c 1)) hP₀_eq
        rw [hP₀_def, coeff_C_mul, coeff_wHomogPart_n0] at hc
        have hsum1 : (Finsupp.single p01c 1 : Pair4 →₀ ℕ).sum (fun _ k ↦ 1 * k) = d₀ := by
          rw [Finsupp.sum_single_index (mul_zero _), one_mul, hd01]
        rw [if_pos hsum1, ← hlam_ev x] at hc
        have hrhs : (C lam * (X p01c - X p23c) : MvPolynomial Pair4 K).coeff (Finsupp.single p01c 1) = lam := by
          rw [coeff_C_mul, coeff_sub, coeff_X', coeff_X', if_pos rfl, if_neg (by
            intro h; have := congrArg (fun f : Pair4 →₀ ℕ ↦ f p01c) h; simp [p01c, p23c] at this), sub_zero, mul_one]
        exact hrhs.symm.trans hc.symm
      have hlamx_ne : MvPolynomial.eval x lamPoly ≠ 0 := fun h0 ↦ hlam_ne (by rw [hlam_val, h0, mul_zero])
      -- Show `D = 2` (from `G_slice (split14_dz m_minF) = C μ₀ * gExcLinear lam` having coeff `-μ₀ ≠ 0` at `inr 0 + inr 2`)!
      have hD2 : D = 2 := by
        have hc02 : (C μ₀ * gExcLinear lam : MvPolynomial (Fin 4 ⊕ Fin 4) K).coeff
            (Finsupp.single (Sum.inr 0) 1 + Finsupp.single (Sum.inr 2) 1) = -μ₀ := by
          rw [coeff_C_mul]; unfold gExcLinear
          have hsub : ((C lam * (X (Sum.inl 0) - X (Sum.inl 1)) - (X (Sum.inr 0) - X (Sum.inr 1))) *
              (C lam * (X (Sum.inl 2) - X (Sum.inl 3)) + (X (Sum.inr 2) - X (Sum.inr 3))) :
              MvPolynomial (Fin 4 ⊕ Fin 4) K) =
              C (lam * lam) * (X (Sum.inl 0) * X (Sum.inl 2) - X (Sum.inl 0) * X (Sum.inl 3) -
                X (Sum.inl 1) * X (Sum.inl 2) + X (Sum.inl 1) * X (Sum.inl 3)) +
              C lam * (X (Sum.inl 0) * X (Sum.inr 2) - X (Sum.inl 0) * X (Sum.inr 3) -
                X (Sum.inl 1) * X (Sum.inr 2) + X (Sum.inl 1) * X (Sum.inr 3) -
                X (Sum.inr 0) * X (Sum.inl 2) + X (Sum.inr 0) * X (Sum.inl 3) +
                X (Sum.inr 1) * X (Sum.inl 2) - X (Sum.inr 1) * X (Sum.inl 3)) -
              X (Sum.inr 0) * X (Sum.inr 2) + X (Sum.inr 0) * X (Sum.inr 3) +
              X (Sum.inr 1) * X (Sum.inr 2) - X (Sum.inr 1) * X (Sum.inr 3) := by
            simp only [map_mul]; ring
          rw [hsub]
          have hXX (u v : Fin 4 ⊕ Fin 4) : (X u * X v : MvPolynomial (Fin 4 ⊕ Fin 4) K).coeff
              (Finsupp.single (Sum.inr 0) 1 + Finsupp.single (Sum.inr 2) 1) =
              if (u = Sum.inr 0 ∧ v = Sum.inr 2) ∨ (u = Sum.inr 2 ∧ v = Sum.inr 0) then 1 else 0 := by
            rw [X, X, monomial_mul, mul_one, coeff_monomial]
            split_ifs with h1 h2 h2
            · rfl
            · exfalso; apply h2
              have h0' := congrArg (fun f : Fin 4 ⊕ Fin 4 →₀ ℕ ↦ f (Sum.inr 0)) h1
              have h2' := congrArg (fun f : Fin 4 ⊕ Fin 4 →₀ ℕ ↦ f (Sum.inr 2)) h1
              simp only [Finsupp.add_apply, Finsupp.single_apply] at h0' h2'
              have hu : u = Sum.inr 0 ∨ u = Sum.inr 2 := by
                by_contra hnu; push Not at hnu
                have hu0 : (Finsupp.single (Sum.inr 0) 1 + Finsupp.single (Sum.inr 2) 1 : Fin 4 ⊕ Fin 4 →₀ ℕ) u = 0 := by
                  simp [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hnu.1, Ne.symm hnu.2]
                have := congrArg (fun f : Fin 4 ⊕ Fin 4 →₀ ℕ ↦ f u) h1
                rw [hu0] at this; simp at this
              rcases hu with rfl | rfl
              · left; refine ⟨rfl, ?_⟩; by_contra hv2; simp [hv2] at h2'
              · right; refine ⟨rfl, ?_⟩; by_contra hv0; simp [hv0] at h0'
            · exfalso; apply h1; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact add_comm _ _
            · rfl
          simp only [MvPolynomial.coeff_add, coeff_sub, coeff_C_mul, hXX]; norm_num
        have hmem02 : (Finsupp.single (Sum.inr 0) 1 + Finsupp.single (Sum.inr 2) 1 : Fin 4 ⊕ Fin 4 →₀ ℕ) ∈
            (G_slice (split14_dz m_minF)).support := by
          rw [MvPolynomial.mem_support_iff, hG_eq, hc02]; exact neg_ne_zero.mpr hμ₀_ne
        have hdeg := hG_slice_Hom (split14_dz m_minF) _ hmem02
        rw [Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _),
          Finsupp.sum_single_index (mul_zero _), Finsupp.sum_single_index (mul_zero _)] at hdeg
        dsimp only at hdeg; rw [hd01] at hdeg; omega
      refine ⟨hlamx_ne, hdz_ge1, fun m hm hdz1 ↦ ?_, fun p ↦ ?_, fun hex1 ↦ ?_⟩
      · have hmin := hN₀_min m hm
        have hsp := (hwt14_split m hm).1
        have hN₀_ge : 102 ≤ N₀ := by
          have : N₀ = 100 * k_min + D := (Nat.div_add_mod N₀ 100).symm
          omega
        rw [hsp, hdz1, hd01, one_mul] at hmin; omega
      · by_cases hk1 : k_min = 1
        · have hN₀_102 : N₀ = 102 := by
            have : N₀ = 100 * k_min + D := (Nat.div_add_mod N₀ 100).symm
            omega
          have hfilt_eq :
              (∑ m ∈ (shiftF14 Q x).support.filter (fun m ↦
                  split14_dz m = Finsupp.single p 1 ∧
                  (∑ q : Fin 4, m (Sum.inl q)) + (∑ q : Fin 4, m (Sum.inr (Sum.inr q))) = 2),
                monomial (split14_8 m) ((shiftF14 Q x).coeff m)) = G_slice (Finsupp.single p 1) := by
            dsimp only [G_slice]
            have hset : (shiftF14 Q x).support.filter (fun m ↦
                  split14_dz m = Finsupp.single p 1 ∧
                  (∑ q : Fin 4, m (Sum.inl q)) + (∑ q : Fin 4, m (Sum.inr (Sum.inr q))) = 2) =
                F₀.support.filter (fun m ↦ split14_dz m = Finsupp.single p 1) := by
              ext m; dsimp only [F₀]; simp only [Finset.mem_filter, MvPolynomial.mem_support_iff, coeff_wHomogPart_n0]
              constructor
              · rintro ⟨hmne, hdzp, hwt2⟩
                have hdz1 : ∑ p' : Pair4, m (Sum.inr (Sum.inl p')) = 1 := by
                  have h' : ∀ p' : Pair4, m (Sum.inr (Sum.inl p')) = (Finsupp.single p 1) p' := fun p' ↦ by
                    rw [← hdzp]; rfl
                  simp [h']
                have hsp := (hwt14_split m (MvPolynomial.mem_support_iff.mpr hmne)).1
                have hwt102 : m.sum (fun u k ↦ wt14 u * k) = N₀ := by rw [hsp, hdz1, hd01, one_mul]; omega
                exact ⟨by rw [if_pos hwt102]; exact hmne, hdzp⟩
              · rintro ⟨hFne, hdzp⟩
                split_ifs at hFne with hwt
                · have hsp := (hwt14_split m (MvPolynomial.mem_support_iff.mpr hFne)).1
                  have hdz1 : ∑ p' : Pair4, m (Sum.inr (Sum.inl p')) = 1 := by
                    have h' : ∀ p' : Pair4, m (Sum.inr (Sum.inl p')) = (Finsupp.single p 1) p' := fun p' ↦ by
                      rw [← hdzp]; rfl
                    simp [h']
                  refine ⟨hFne, hdzp, ?_⟩; rw [hsp, hdz1, hd01, one_mul] at hwt; omega
                · exact False.elim (hFne rfl)
            rw [hset]; refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hFmem := (Finset.mem_filter.mp hm).1
            have hFne := MvPolynomial.mem_support_iff.mp hFmem
            dsimp only [F₀] at hFne ⊢; rw [coeff_wHomogPart_n0] at hFne ⊢; split_ifs at hFne ⊢; rfl; exact False.elim (hFne rfl)
          rw [hfilt_eq]
          rcases G_all_faces_class_of_upperDy_zero hd1 hd5 hP₀_ne hP₀_MA hP₀_Hom hP₀_1
            (hG_slice_MA (Finsupp.single p 1)) (hG_slice_Hom (Finsupp.single p 1))
            (hG_slice_up0 (Finsupp.single p 1)) with h0 | ⟨_, lam', μ', _, _, hP₀_eq', hGp⟩
          · exact ⟨0, by rw [h0, C_0, zero_mul]⟩
          · have hlam_eq : lam' = lam := by
              have h1 := congrArg (fun R : MvPolynomial Pair4 K ↦ R.coeff (Finsupp.single p01c 1)) (hP₀_eq'.symm.trans hP₀_eq)
              have hr (c : K) : (C c * (X p01c - X p23c) : MvPolynomial Pair4 K).coeff (Finsupp.single p01c 1) = c := by
                rw [coeff_C_mul, coeff_sub, coeff_X', coeff_X', if_pos rfl, if_neg (by
                  intro h; have := congrArg (fun f : Pair4 →₀ ℕ ↦ f p01c) h; simp [p01c, p23c] at this), sub_zero, mul_one]
              rw [hr, hr] at h1; exact h1
            exact ⟨μ', by rw [hGp, hlam_eq, hlam_val]⟩
        · -- `k_min ≥ 2` ⇒ filter is empty (`= 0 = C 0 * gExcLinear L`)!
          refine ⟨0, ?_⟩; rw [C_0, zero_mul]
          refine Finset.sum_eq_zero fun m hm ↦ ?_; exfalso
          obtain ⟨hm_mem, hdzp, hwt2⟩ := Finset.mem_filter.mp hm
          have hdz1 : ∑ p' : Pair4, m (Sum.inr (Sum.inl p')) = 1 := by
            have h' : ∀ p' : Pair4, m (Sum.inr (Sum.inl p')) = (Finsupp.single p 1) p' := fun p' ↦ by
              rw [← hdzp]; rfl
            simp [h']
          have hmin := hN₀_min m hm_mem
          have hsp := (hwt14_split m hm_mem).1
          have hN₀_ge : 200 ≤ N₀ := by
            have : N₀ = 100 * k_min + D := (Nat.div_add_mod N₀ 100).symm
            omega
          rw [hsp, hdz1, hd01, one_mul] at hmin; omega
      · -- If `∃ m ∈ support` with `dzDeg = 1`, then `k_min = 1` and `m_minF` witnesses some `p` with nonzero slice!
        obtain ⟨m1, hm1_mem, hm1_dz⟩ := hex1
        have hmin1 := hN₀_min m1 hm1_mem
        have hsp1 := hwt14_split m1 hm1_mem
        have hk1 : k_min = 1 := by
          have : N₀ = 100 * k_min + D := (Nat.div_add_mod N₀ 100).symm
          omega
        have hN₀_102 : N₀ = 102 := by
          have : N₀ = 100 * k_min + D := (Nat.div_add_mod N₀ 100).symm
          omega
        have hminF_F0 : m_minF ∈ F₀.support := by
          rw [MvPolynomial.mem_support_iff, coeff_wHomogPart_n0, if_pos hm_minF_eq.symm]
          exact MvPolynomial.mem_support_iff.mp hm_minF_mem
        have hminF_kD := hF₀_kD m_minF hminF_F0
        have hminF_dz1 : ∑ p : Pair4, m_minF (Sum.inr (Sum.inl p)) = 1 := by omega
        obtain ⟨p₁, hp₁_eq⟩ : ∃ p₁ : Pair4, split14_dz m_minF = Finsupp.single p₁ 1 := by
          have hne0 : split14_dz m_minF ≠ 0 := fun h0 ↦ by
            have : ∑ p : Pair4, m_minF (Sum.inr (Sum.inl p)) = 0 :=
              Finset.sum_eq_zero fun p _ ↦ congrArg (fun f : Pair4 →₀ ℕ ↦ f p) h0
            omega
          obtain ⟨p₁, hp₁⟩ := Finsupp.support_nonempty_iff.mpr hne0
          have hp₁_ne : m_minF (Sum.inr (Sum.inl p₁)) ≠ 0 := by
            simpa [split14_dz] using Finsupp.mem_support_iff.mp hp₁
          have hp₁_pos : 1 ≤ m_minF (Sum.inr (Sum.inl p₁)) := Nat.pos_of_ne_zero hp₁_ne
          have hle : m_minF (Sum.inr (Sum.inl p₁)) ≤ ∑ p : Pair4, m_minF (Sum.inr (Sum.inl p)) :=
            Finset.single_le_sum (f := fun p ↦ m_minF (Sum.inr (Sum.inl p))) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p₁)
          have hp₁_1 : m_minF (Sum.inr (Sum.inl p₁)) = 1 := by omega
          refine ⟨p₁, ?_⟩; ext p
          by_cases hp : p = p₁
          · subst hp; simp [split14_dz, hp₁_1]
          · rw [Finsupp.single_eq_of_ne hp]; by_contra hne
            have h2 : m_minF (Sum.inr (Sum.inl p₁)) + m_minF (Sum.inr (Sum.inl p)) ≤
                ∑ p' : Pair4, m_minF (Sum.inr (Sum.inl p')) := by
              calc m_minF (Sum.inr (Sum.inl p₁)) + m_minF (Sum.inr (Sum.inl p))
                  = ∑ p' ∈ ({p₁, p} : Finset Pair4), m_minF (Sum.inr (Sum.inl p')) := by
                      rw [Finset.sum_pair (Ne.symm hp)]
                _ ≤ ∑ p' : Pair4, m_minF (Sum.inr (Sum.inl p')) :=
                      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            have hp_pos : 1 ≤ m_minF (Sum.inr (Sum.inl p)) := Nat.pos_of_ne_zero hne
            omega
        refine ⟨p₁, fun h0 ↦ ?_⟩
        have hc := congrArg (fun R : MvPolynomial (Fin 4 ⊕ Fin 4) K ↦ R.coeff (split14_8 m_minF)) h0
        rw [AddMonoidAlgebra.coeff_zero, coeff_sum] at hc
        have hfilt : m_minF ∈ (shiftF14 Q x).support.filter (fun m ↦
            split14_dz m = Finsupp.single p₁ 1 ∧
            (∑ q : Fin 4, m (Sum.inl q)) + (∑ q : Fin 4, m (Sum.inr (Sum.inr q))) = 2) := by
          refine Finset.mem_filter.mpr ⟨hm_minF_mem, hp₁_eq, ?_⟩
          have := hminF_kD.2; rw [hd01, one_mul] at this; omega
        rw [Finset.sum_eq_single m_minF] at hc
        · rw [coeff_monomial, if_pos rfl] at hc; exact MvPolynomial.mem_support_iff.mp hm_minF_mem hc
        · intro m hm hmne; rw [coeff_monomial, if_neg]
          intro hEq; apply hmne
          rw [← hcomb_split m, ← hcomb_split m_minF, (Finset.mem_filter.mp hm).2.1, hp₁_eq, hEq]
        · intro h; exact False.elim (h hfilt)
  -- Step 2: Prove `lamPoly ≠ 0` and EVERY `m ∈ lamPoly.support` has `3 ≤ m 3`!
  have hlam_ne : lamPoly ≠ 0 := by
    obtain ⟨x, hx⟩ : ∃ x : Fin 4 → K, MvPolynomial.eval x R_open ≠ 0 := by
      by_contra hall; push Not at hall
      exact hR_open_ne (MvPolynomial.funext fun x ↦ by rw [map_zero]; exact hall x)
    exact fun h0 ↦ (hopen x hx).1 (by rw [h0, map_zero])
  have hlam_deg3 : ∀ m ∈ lamPoly.support, 3 ≤ m 3 := by
    intro m hm; by_contra hlt
    let j0 : ℕ := m 3
    have hj0_le : j0 ≤ 2 := by omega
    -- Extract the `X 3 ^ j0`-coefficient of `lamPoly` as a polynomial `c_j0 ∈ K[Fin 3]`!
    let c_j0 : MvPolynomial (Fin 3) K :=
      ∑ s ∈ lamPoly.support.filter (fun s ↦ s 3 = j0),
        monomial (s.comapDomain Fin.castSucc (Set.injOn_of_injective (Fin.castSucc_injective 3))) (lamPoly.coeff s)
    have hc_j0_coeff (t : Fin 3 →₀ ℕ) :
        c_j0.coeff t = lamPoly.coeff (Finsupp.mapDomain Fin.castSucc t + Finsupp.single 3 j0) := by
      dsimp only [c_j0]; rw [coeff_sum]
      let s0 : Fin 4 →₀ ℕ := Finsupp.mapDomain Fin.castSucc t + Finsupp.single 3 j0
      have hs0_3 : s0 3 = j0 := by
        dsimp only [s0]; rw [Finsupp.add_apply, Finsupp.single_eq_same]
        have h0 : Finsupp.mapDomain Fin.castSucc t (3 : Fin 4) = 0 :=
          Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨a, h⟩; fin_cases a <;> cases h)
        rw [h0, zero_add]
      have hs0_cast : s0.comapDomain Fin.castSucc (Set.injOn_of_injective (Fin.castSucc_injective 3)) = t := by
        ext a; simp only [Finsupp.comapDomain_apply, s0, Finsupp.add_apply,
          Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3)]
        have hne : a.castSucc ≠ (3 : Fin 4) := by fin_cases a <;> decide
        rw [Finsupp.single_eq_of_ne hne, add_zero]
      by_cases hmem : s0 ∈ lamPoly.support
      · rw [Finset.sum_eq_single s0]
        · rw [coeff_monomial, if_pos hs0_cast]
        · intro s hs hsne; rw [coeff_monomial, if_neg]
          intro hEq; apply hsne
          ext i; fin_cases i
          · exact (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) hEq).trans (by
              have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) hs0_cast; exact this.symm)
          · exact (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) hEq).trans (by
              have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) hs0_cast; exact this.symm)
          · exact (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) hEq).trans (by
              have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) hs0_cast; exact this.symm)
          · exact (Finset.mem_filter.mp hs).2.trans hs0_3.symm
        · intro h; exact False.elim (h (Finset.mem_filter.mpr ⟨hmem, hs0_3⟩))
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun s hs ↦ ?_; rw [coeff_monomial, if_neg]
        intro hEq; apply hmem
        have hs_eq : s = s0 := by
          ext i; fin_cases i
          · exact (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) hEq).trans (by
              have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) hs0_cast; exact this.symm)
          · exact (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) hEq).trans (by
              have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) hs0_cast; exact this.symm)
          · exact (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) hEq).trans (by
              have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) hs0_cast; exact this.symm)
          · exact (Finset.mem_filter.mp hs).2.trans hs0_3.symm
        exact hs_eq ▸ (Finset.mem_filter.mp hs).1
    have hc_j0_ne : c_j0 ≠ 0 := fun h0 ↦ by
      let tm : Fin 3 →₀ ℕ := m.comapDomain Fin.castSucc (Set.injOn_of_injective (Fin.castSucc_injective 3))
      have hc := congrArg (fun R : MvPolynomial (Fin 3) K ↦ R.coeff tm) h0
      rw [AddMonoidAlgebra.coeff_zero, hc_j0_coeff] at hc
      have hmeq : Finsupp.mapDomain Fin.castSucc tm + Finsupp.single 3 j0 = m := by
        ext i; fin_cases i
        · change (Finsupp.mapDomain Fin.castSucc tm + Finsupp.single 3 j0 : Fin 4 →₀ ℕ) ((0 : Fin 3).castSucc) = m ((0 : Fin 3).castSucc)
          rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3)]
          simp [tm]
        · change (Finsupp.mapDomain Fin.castSucc tm + Finsupp.single 3 j0 : Fin 4 →₀ ℕ) ((1 : Fin 3).castSucc) = m ((1 : Fin 3).castSucc)
          rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3)]
          simp [tm]
        · change (Finsupp.mapDomain Fin.castSucc tm + Finsupp.single 3 j0 : Fin 4 →₀ ℕ) ((2 : Fin 3).castSucc) = m ((2 : Fin 3).castSucc)
          rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3)]
          simp [tm]
        · change (Finsupp.mapDomain Fin.castSucc tm + Finsupp.single 3 j0 : Fin 4 →₀ ℕ) (3 : Fin 4) = m 3
          rw [Finsupp.add_apply, Finsupp.single_eq_same]
          have h0' : Finsupp.mapDomain Fin.castSucc tm (3 : Fin 4) = 0 :=
            Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨a, h⟩; fin_cases a <;> cases h)
          rw [h0', zero_add]
      rw [hmeq] at hc; exact MvPolynomial.mem_support_iff.mp hm hc
    have hmul0 : R_open * rename Fin.succ c_j0 = 0 := by
      refine MvPolynomial.funext fun x ↦ ?_; rw [map_mul, map_zero]
      by_cases hx : MvPolynomial.eval x R_open = 0
      · rw [hx, zero_mul]
      · suffices hc_ev0 : MvPolynomial.eval ![x 1, x 2, x 3] c_j0 = 0 by
          have hren : MvPolynomial.eval x (rename Fin.succ c_j0) = MvPolynomial.eval ![x 1, x 2, x 3] c_j0 := by
            rw [eval_rename]; refine congrArg (fun g ↦ MvPolynomial.eval g c_j0) (funext fun a ↦ ?_)
            fin_cases a <;> rfl
          rw [hren, hc_ev0, mul_zero]
        -- Connect `eval ![x 1, x 2, x 3, T] lamPoly` to `[X (inr (inl p01c))]` of `shiftF14 Q x` at `s = 0, Z = const T`!
        let P_T : Polynomial K :=
          eval₂ Polynomial.C (fun i : Fin 4 ↦ match i with
            | 0 => Polynomial.C (x 1) | 1 => Polynomial.C (x 2) | 2 => Polynomial.C (x 3) | 3 => Polynomial.X) lamPoly
        have hPT_j0 : P_T.coeff j0 = MvPolynomial.eval ![x 1, x 2, x 3] c_j0 := by
          dsimp only [P_T, c_j0]; conv_lhs => rw [lamPoly.as_sum, eval₂_sum, Polynomial.finsetSum_coeff]
          rw [map_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [eval₂_monomial]
          have hprod : (s.prod fun i d ↦ (match i with
              | 0 => Polynomial.C (x 1) | 1 => Polynomial.C (x 2) | 2 => Polynomial.C (x 3) | 3 => Polynomial.X) ^ d) =
              Polynomial.C ((s.comapDomain Fin.castSucc (Set.injOn_of_injective (Fin.castSucc_injective 3))).prod
                fun a d ↦ (![x 1, x 2, x 3] : Fin 3 → K) a ^ d) * Polynomial.X ^ s 3 := by
            rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Fin.prod_univ_four, Fin.prod_univ_three]
            simp [Finsupp.comapDomain_apply, map_mul, map_pow]
          rw [hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
          by_cases hs3 : s 3 = j0
          · simp [hs3, eval_monomial]
          · simp [hs3, Ne.symm hs3]
        rw [← hPT_j0]
        -- Show `P_T = eval₂ Polynomial.C (fun u : Fin 4 ⊕ Fin 4 ↦ match u with | inl _ => 0 | inr _ => Polynomial.X) S_p01`
        -- where `S_p01` is the `[X (inr (inl p01c))]` slice of `shiftF14 Q x`!
        let S_p01 : MvPolynomial (Fin 4 ⊕ Fin 4) K :=
          ∑ s ∈ (shiftF14 Q x).support.filter (fun s ↦ split14_dz s = Finsupp.single p01c 1),
            monomial (split14_8 s) ((shiftF14 Q x).coeff s)
        have hPT_eq : P_T = eval₂ Polynomial.C (fun u : Fin 4 ⊕ Fin 4 ↦ match u with
            | Sum.inl _ => 0 | Sum.inr _ => Polynomial.X) S_p01 := by
          refine Polynomial.funext fun t ↦ ?_
          rw [← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
          have hid : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext a; simp
          rw [hid]; change MvPolynomial.eval _ lamPoly = MvPolynomial.eval _ S_p01
          have hfn1 : (fun i : Fin 4 ↦ Polynomial.evalRingHom t (match i with
              | 0 => Polynomial.C (x 1) | 1 => Polynomial.C (x 2) | 2 => Polynomial.C (x 3) | 3 => Polynomial.X)) =
              ![x 1, x 2, x 3, t] := by funext i; fin_cases i <;> simp
          rw [hfn1, hlam_ev]
          -- Both equal `eval (prof012w (x 1) (x 2) (x 3) (const t)) (pderiv (pair4ToVertex p01c) (killVarBT top4V Q))`!
          have h1 : (shiftBw2 Q ![x 1, x 2, x 3, t]).coeff (Finsupp.single p01c 1) =
              MvPolynomial.eval (fun u : Var14 ↦ match u with
                | Sum.inl _ => 0 | Sum.inr (Sum.inl _) => 0 | Sum.inr (Sum.inr _) => t)
                (pderiv (Sum.inr (Sum.inl p01c)) (shiftF14 Q x)) := by
            rw [← hlam_ev]
            have hpd14 : pderiv (Sum.inr (Sum.inl p01c)) (shiftF14 Q x) =
                eval₂ C (fun v ↦
                  if weight v = 0 then C (x 1)
                  else if weight v = 1 then C (x 2) + X (Sum.inl (singCoord4 v))
                  else if weight v = 2 then C (x 3) + X (Sum.inr (Sum.inl (vertexToPair4 v)))
                  else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
                  else 0) (pderiv (pair4ToVertex p01c) (killVarBT top4V Q)) := by
              unfold shiftF14; rw [pderiv_eval₂_C_n0, Finset.sum_eq_single (pair4ToVertex p01c)]
              · have hw2 : weight (pair4ToVertex p01c) = 2 := by decide
                simp [hw2, vertexToPair4_pair4ToVertex]
              · intro v _ hvne
                have h0 : pderiv (Sum.inr (Sum.inl p01c)) (if weight v = 0 then C (x 1)
                    else if weight v = 1 then C (x 2) + X (Sum.inl (singCoord4 v))
                    else if weight v = 2 then C (x 3) + X (Sum.inr (Sum.inl (vertexToPair4 v)))
                    else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
                    else (0 : MvPolynomial Var14 K)) = 0 := by
                  split_ifs with h0 h1 h2 h3
                  · simp
                  · simp [pderiv_X, Pi.single_apply]
                  · have hvpne : vertexToPair4 v ≠ p01c := fun h ↦ hvne (by rw [← pair4ToVertex_vertexToPair4 h2, h])
                    simp [pderiv_X, Pi.single_apply, Ne.symm hvpne]
                  · simp [pderiv_X, Pi.single_apply]
                  · simp
                rw [h0, mul_zero]
              · intro h; exact False.elim (h (Finset.mem_univ _))
            rw [hpd14, eval_eval₂, eval_eval₂]
            have hid1 : (MvPolynomial.eval (fun u : Var14 ↦ match u with
                | Sum.inl _ => (0 : K) | Sum.inr (Sum.inl _) => 0 | Sum.inr (Sum.inr _) => t)).comp C =
                RingHom.id K := by ext a; simp
            have hid2 : (MvPolynomial.eval ![x 1, x 2, x 3, t]).comp C = RingHom.id K := by ext a; simp
            rw [hid1, hid2]; change MvPolynomial.eval _ _ = MvPolynomial.eval _ _
            refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext fun v ↦ ?_); split_ifs <;> simp
          rw [h1]; dsimp only [S_p01]; rw [map_sum, Finset.sum_filter]
          conv_lhs => rw [(shiftF14 Q x).as_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [pderiv_monomial, eval_monomial]
          by_cases hdzp : split14_dz s = Finsupp.single p01c 1
          · rw [if_pos hdzp, eval_monomial]
            have hs_p01 : s (Sum.inr (Sum.inl p01c)) = 1 := by
              have := congrArg (fun f : Pair4 →₀ ℕ ↦ f p01c) hdzp; simpa [split14_dz] using this
            have hs_other : ∀ p ≠ p01c, s (Sum.inr (Sum.inl p)) = 0 := fun p hp ↦ by
              have := congrArg (fun f : Pair4 →₀ ℕ ↦ f p) hdzp; simpa [split14_dz, hp] using this
            rw [hs_p01, Nat.cast_one, mul_one]
            congr 1
            rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
            have hmid : (∏ p : Pair4, (0 : K) ^ ((s - Finsupp.single (Sum.inr (Sum.inl p01c)) 1 : Var14 →₀ ℕ) (Sum.inr (Sum.inl p)))) = 1 := by
              refine Finset.prod_eq_one fun p _ ↦ ?_
              by_cases hp : p = p01c
              · subst hp; simp [hs_p01]
              · simp [hs_other p hp]
            rw [hmid, one_mul]; congr 1
            · refine Finset.prod_congr rfl fun q _ ↦ ?_
              simp [split14_8, Finsupp.tsub_apply]
            · refine Finset.prod_congr rfl fun q _ ↦ ?_
              simp [split14_8, Finsupp.tsub_apply]
          · rw [if_neg hdzp]
            by_cases hs_p : s (Sum.inr (Sum.inl p01c)) = 0
            · simp [hs_p]
            · have hs_p1 : s (Sum.inr (Sum.inl p01c)) = 1 := by
                have hle := (monomial_le_degreeOf (Sum.inr (Sum.inl p01c)) hs).trans (isMA_shiftF14_c hMA x _)
                omega
              obtain ⟨p', hp'ne, hp'pos⟩ : ∃ p' : Pair4, p' ≠ p01c ∧ s (Sum.inr (Sum.inl p')) ≠ 0 := by
                by_contra hall; push Not at hall; apply hdzp; ext p
                by_cases hp : p = p01c
                · subst hp; simp [split14_dz, hs_p1]
                · simp [split14_dz, hp, hall p hp]
              have h0prod : ((s - Finsupp.single (Sum.inr (Sum.inl p01c)) 1).prod fun u d ↦
                  (match u with | Sum.inl _ => (0 : K) | Sum.inr (Sum.inl _) => 0 | Sum.inr (Sum.inr _) => t) ^ d) = 0 := by
                refine Finset.prod_eq_zero (i := Sum.inr (Sum.inl p')) ?_ ?_
                · rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by intro h; exact hp'ne (Sum.inl.inj (Sum.inr.inj h))), tsub_zero]
                  exact hp'pos
                · rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by intro h; exact hp'ne (Sum.inl.inj (Sum.inr.inj h))), tsub_zero]
                  exact zero_pow hp'pos
              rw [h0prod, mul_zero]
        rw [hPT_eq]
        obtain ⟨_, _, hwt_ge2, hslice, _⟩ := hopen x hx
        obtain ⟨μ, hμ_eq⟩ := hslice p01c
        -- Check `[T^{j0}]` of `eval₂ Polynomial.C (inl => 0, inr => X) S_p01` for `j0 ≤ 2`:
        -- `j0 < 2`: every monomial of `S_p01` has `wt8 ≥ 2`, and with `inl ↦ 0` only `inl = 0` survives, so `deg_T ≥ 2 > j0`!
        -- `j0 = 2`: surviving monomials have `wt8 = 2`, which is `C μ * gExcLinear L` at `(0, const T)` = `0`!
        have hS_hom2 : ∀ s ∈ S_p01.support, 2 ≤ (∑ q : Fin 4, s (Sum.inl q)) + (∑ q : Fin 4, s (Sum.inr q)) := by
          intro s hs; dsimp only [S_p01] at hs
          have hne := MvPolynomial.mem_support_iff.mp hs; rw [coeff_sum] at hne
          obtain ⟨m, hm, hcm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          rw [coeff_monomial] at hcm; split_ifs at hcm with hEq
          · obtain ⟨hm_mem, hdzp⟩ := Finset.mem_filter.mp hm
            have hdz1 : ∑ p' : Pair4, m (Sum.inr (Sum.inl p')) = 1 := by
              have h' : ∀ p' : Pair4, m (Sum.inr (Sum.inl p')) = (Finsupp.single p01c 1) p' := fun p' ↦ by
                rw [← hdzp]; rfl
              simp [h']
            have h2 := hwt_ge2 m hm_mem hdz1
            subst hEq; exact h2
          · exact False.elim (hcm rfl)
        by_cases hj2 : j0 < 2
        · dsimp only [S_p01]; rw [eval₂_sum, Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          rw [eval₂_monomial]
          by_cases h_inl : ∃ q : Fin 4, (split14_8 s) (Sum.inl q) ≠ 0
          · obtain ⟨q, hq⟩ := h_inl
            have h0 : ((split14_8 s).prod fun u d ↦ (match u with | Sum.inl _ => (0 : Polynomial K) | Sum.inr _ => Polynomial.X) ^ d) = 0 :=
              Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) (zero_pow hq)
            rw [h0, mul_zero, Polynomial.coeff_zero]
          · push Not at h_inl
            have hprod : ((split14_8 s).prod fun u d ↦ (match u with | Sum.inl _ => (0 : Polynomial K) | Sum.inr _ => Polynomial.X) ^ d) =
                Polynomial.X ^ (∑ q : Fin 4, s (Sum.inr (Sum.inr q))) := by
              rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type]
              have h1 : (∏ q : Fin 4, (0 : Polynomial K) ^ (split14_8 s) (Sum.inl q)) = 1 :=
                Finset.prod_eq_one fun q _ ↦ by rw [h_inl q, pow_zero]
              rw [h1, one_mul, Finset.prod_pow_eq_pow_sum]; rfl
            rw [hprod, Polynomial.coeff_C_mul_X_pow]
            obtain ⟨hs_mem, hdzp⟩ := Finset.mem_filter.mp hs
            have hdz1 : ∑ p' : Pair4, s (Sum.inr (Sum.inl p')) = 1 := by
              have h' : ∀ p' : Pair4, s (Sum.inr (Sum.inl p')) = (Finsupp.single p01c 1) p' := fun p' ↦ by
                rw [← hdzp]; rfl
              simp [h']
            have hge2 := hwt_ge2 s hs_mem hdz1
            have hinl0 : ∑ q : Fin 4, s (Sum.inl q) = 0 := Finset.sum_eq_zero fun q _ ↦ h_inl q
            rw [if_neg (by omega)]
        · have hj0_eq2 : j0 = 2 := by omega
          rw [hj0_eq2]
          -- `[T^2]` equals `[T^2]` of `eval₂ Polynomial.C (inl => 0, inr => X) (C μ * gExcLinear L)` = `0`!
          have hdeg2_eq : (eval₂ Polynomial.C (fun u : Fin 4 ⊕ Fin 4 ↦ match u with
                | Sum.inl _ => 0 | Sum.inr _ => Polynomial.X) S_p01).coeff 2 =
              (eval₂ Polynomial.C (fun u : Fin 4 ⊕ Fin 4 ↦ match u with
                | Sum.inl _ => 0 | Sum.inr _ => Polynomial.X)
                (C μ * gExcLinear (-(MvPolynomial.eval x (allDegA Q))⁻¹ * MvPolynomial.eval x lamPoly))).coeff 2 := by
            rw [← hμ_eq]; dsimp only [S_p01]
            rw [eval₂_sum, eval₂_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
              Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            by_cases hdzp : split14_dz s = Finsupp.single p01c 1
            · rw [if_pos hdzp]
              by_cases hwt2 : (∑ q : Fin 4, s (Sum.inl q)) + (∑ q : Fin 4, s (Sum.inr (Sum.inr q))) = 2
              · rw [if_pos ⟨hdzp, hwt2⟩]
              · rw [if_neg (fun h ↦ hwt2 h.2), eval₂_monomial]
                by_cases h_inl : ∃ q : Fin 4, (split14_8 s) (Sum.inl q) ≠ 0
                · obtain ⟨q, hq⟩ := h_inl
                  have h0 : ((split14_8 s).prod fun u d ↦ (match u with | Sum.inl _ => (0 : Polynomial K) | Sum.inr _ => Polynomial.X) ^ d) = 0 :=
                    Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) (zero_pow hq)
                  rw [h0, mul_zero, Polynomial.coeff_zero]
                · push Not at h_inl
                  have hprod : ((split14_8 s).prod fun u d ↦ (match u with | Sum.inl _ => (0 : Polynomial K) | Sum.inr _ => Polynomial.X) ^ d) =
                      Polynomial.X ^ (∑ q : Fin 4, s (Sum.inr (Sum.inr q))) := by
                    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type]
                    have h1 : (∏ q : Fin 4, (0 : Polynomial K) ^ (split14_8 s) (Sum.inl q)) = 1 :=
                      Finset.prod_eq_one fun q _ ↦ by rw [h_inl q, pow_zero]
                    rw [h1, one_mul, Finset.prod_pow_eq_pow_sum]; rfl
                  rw [hprod, Polynomial.coeff_C_mul_X_pow]
                  have hinl0 : ∑ q : Fin 4, s (Sum.inl q) = 0 := Finset.sum_eq_zero fun q _ ↦ h_inl q
                  rw [if_neg (by omega)]
            · rw [if_neg hdzp, if_neg (fun h ↦ hdzp h.1)]
          rw [hdeg2_eq]; unfold gExcLinear
          simp only [eval₂_mul, eval₂_sub, eval₂_add, eval₂_C, eval₂_X, sub_self, mul_zero, add_zero, zero_mul, Polynomial.coeff_zero]
    have hren0 : rename Fin.succ c_j0 = 0 := (mul_eq_zero.mp hmul0).resolve_left hR_open_ne
    exact hc_j0_ne (by
      ext t; have hc := congrArg (fun R : MvPolynomial (Fin 4) K ↦ R.coeff (Finsupp.mapDomain Fin.succ t)) hren0
      rwa [AddMonoidAlgebra.coeff_zero, coeff_rename_mapDomain _ (Fin.succ_injective 3)] at hc)
  -- Step 3: Find `p₀ : Pair4` such that `U_{p₀} ≠ 0` (`coeff` of `inr (inl p₀) + inr (inr 0) + inr (inr 2)` in `shiftF14`)!
  -- Wait: for any `p : Pair4`, define `R_p, U_p ∈ K[Fin 3]`!
  let R_p (p : Pair4) : MvPolynomial (Fin 3) K :=
    eval₂ C (fun v ↦
      if weight v = 0 then X 0
      else if weight v = 1 then X 1
      else if weight v = 2 then X 2
      else 0) (pderiv (singV 0) (pderiv (singV 2) (pderiv (pair4ToVertex p) (killVarBT top4V Q))))
  let U_p (p : Pair4) : MvPolynomial (Fin 3) K :=
    -eval₂ C (fun v ↦
      if weight v = 0 then X 0
      else if weight v = 1 then X 1
      else if weight v = 2 then X 2
      else 0) (pderiv (lagW3 0) (pderiv (lagW3 2) (pderiv (pair4ToVertex p) (killVarBT top4V Q))))
  -- Show `eval ![x 1, x 2, x 3] (R_p p) = (shiftF14 Q x).coeff (single (inl 0) 1 + single (inl 2) 1 + single (inr (inl p)) 1)`
  -- and `eval ![x 1, x 2, x 3] (U_p p) = -(shiftF14 Q x).coeff (single (inr (inl p)) 1 + single (inr (inr 0)) 1 + single (inr (inr 2)) 1)`!
  have hRp_ev (p : Pair4) (x : Fin 4 → K) :
      MvPolynomial.eval ![x 1, x 2, x 3] (R_p p) =
        (shiftF14 Q x).coeff (Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inl 2) 1 +
          Finsupp.single (Sum.inr (Sum.inl p)) 1) := by
    have hpd_f14 (v0 : Vertex 4) (u0 : Var14) (hmap : ∀ v : Vertex 4,
        pderiv u0 (if weight v = 0 then C (x 1)
          else if weight v = 1 then C (x 2) + X (Sum.inl (singCoord4 v))
          else if weight v = 2 then C (x 3) + X (Sum.inr (Sum.inl (vertexToPair4 v)))
          else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
          else (0 : MvPolynomial Var14 K)) = if v = v0 then 1 else 0) (P : MvPolynomial (Vertex 4) K) :
        pderiv u0 (eval₂ C (fun v ↦
          if weight v = 0 then C (x 1)
          else if weight v = 1 then C (x 2) + X (Sum.inl (singCoord4 v))
          else if weight v = 2 then C (x 3) + X (Sum.inr (Sum.inl (vertexToPair4 v)))
          else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
          else 0) P) =
        eval₂ C (fun v ↦
          if weight v = 0 then C (x 1)
          else if weight v = 1 then C (x 2) + X (Sum.inl (singCoord4 v))
          else if weight v = 2 then C (x 3) + X (Sum.inr (Sum.inl (vertexToPair4 v)))
          else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
          else 0) (pderiv v0 P) := by
      rw [pderiv_eval₂_C_n0, Finset.sum_eq_single v0]
      · rw [hmap v0, if_pos rfl, mul_one]
      · intro v _ hvne; rw [hmap v, if_neg hvne, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ v0))
    have hmap_sing (q0 : Fin 4) (v : Vertex 4) :
        pderiv (Sum.inl q0) (if weight v = 0 then C (x 1)
          else if weight v = 1 then C (x 2) + X (Sum.inl (singCoord4 v))
          else if weight v = 2 then C (x 3) + X (Sum.inr (Sum.inl (vertexToPair4 v)))
          else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
          else (0 : MvPolynomial Var14 K)) = if v = singV q0 then 1 else 0 := by
      have hw_s : weight (singV q0) = 1 := (by decide : ∀ q' : Fin 4, weight (singV q') = 1) q0
      by_cases h0 : weight v = 0
      · rw [if_pos h0]; have hne : v ≠ singV q0 := fun h ↦ by subst h; omega
        simp [hne]
      · rw [if_neg h0]; by_cases h1 : weight v = 1
        · rw [if_pos h1]; simp only [map_add, pderiv_C, zero_add, pderiv_X, Pi.single_apply]
          by_cases hq : singCoord4 v = q0
          · rw [if_pos (by rw [hq]), if_pos (by rw [← singV_singCoord4 h1, hq])]
          · rw [if_neg (fun h ↦ hq (Sum.inl.inj h)), if_neg (fun h ↦ hq (by rw [h, singCoord4_singV]))]
        · rw [if_neg h1]; have hne : v ≠ singV q0 := fun h ↦ by subst h; exact h1 hw_s
          rw [if_neg hne]
          by_cases h2 : weight v = 2
          · rw [if_pos h2]; simp [pderiv_X, Pi.single_apply]
          · rw [if_neg h2]; by_cases h3 : weight v = 3
            · rw [if_pos h3]; simp [pderiv_X, Pi.single_apply]
            · rw [if_neg h3]; simp
    have hmap_pair (p0 : Pair4) (v : Vertex 4) :
        pderiv (Sum.inr (Sum.inl p0)) (if weight v = 0 then C (x 1)
          else if weight v = 1 then C (x 2) + X (Sum.inl (singCoord4 v))
          else if weight v = 2 then C (x 3) + X (Sum.inr (Sum.inl (vertexToPair4 v)))
          else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
          else (0 : MvPolynomial Var14 K)) = if v = pair4ToVertex p0 then 1 else 0 := by
      have hw_p : weight (pair4ToVertex p0) = 2 := (by decide : ∀ p' : Pair4, weight (pair4ToVertex p') = 2) p0
      by_cases h0 : weight v = 0
      · rw [if_pos h0]; have hne : v ≠ pair4ToVertex p0 := fun h ↦ by subst h; omega
        simp [hne]
      · rw [if_neg h0]; by_cases h1 : weight v = 1
        · rw [if_pos h1]; have hne : v ≠ pair4ToVertex p0 := fun h ↦ by subst h; omega
          simp [hne, pderiv_X, Pi.single_apply]
        · rw [if_neg h1]; by_cases h2 : weight v = 2
          · rw [if_pos h2]; simp only [map_add, pderiv_C, zero_add, pderiv_X, Pi.single_apply]
            by_cases hp : vertexToPair4 v = p0
            · rw [if_pos (by rw [hp]), if_pos (by rw [← pair4ToVertex_vertexToPair4 h2, hp])]
            · rw [if_neg (fun h ↦ hp (Sum.inl.inj (Sum.inr.inj h))),
                if_neg (fun h ↦ hp (by rw [h, vertexToPair4_pair4ToVertex]))]
          · rw [if_neg h2]; have hne : v ≠ pair4ToVertex p0 := fun h ↦ by subst h; exact h2 hw_p
            rw [if_neg hne]
            by_cases h3 : weight v = 3
            · rw [if_pos h3]; simp [pderiv_X, Pi.single_apply]
            · rw [if_neg h3]; simp
    have h3 : pderiv (Sum.inl 0) (pderiv (Sum.inl 2) (pderiv (Sum.inr (Sum.inl p)) (shiftF14 Q x))) =
        eval₂ C (fun v ↦
          if weight v = 0 then C (x 1)
          else if weight v = 1 then C (x 2) + X (Sum.inl (singCoord4 v))
          else if weight v = 2 then C (x 3) + X (Sum.inr (Sum.inl (vertexToPair4 v)))
          else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
          else 0) (pderiv (singV 0) (pderiv (singV 2) (pderiv (pair4ToVertex p) (killVarBT top4V Q)))) := by
      unfold shiftF14; rw [hpd_f14 _ _ (hmap_pair p), hpd_f14 _ _ (hmap_sing 2), hpd_f14 _ _ (hmap_sing 0)]
    have hev0 : MvPolynomial.eval (0 : Var14 → K)
        (pderiv (Sum.inl 0) (pderiv (Sum.inl 2) (pderiv (Sum.inr (Sum.inl p)) (shiftF14 Q x)))) =
        (shiftF14 Q x).coeff (Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inl 2) 1 +
          Finsupp.single (Sum.inr (Sum.inl p)) 1) := by
      have h0 : MvPolynomial.eval (0 : Var14 → K)
          (pderiv (Sum.inl 0) (pderiv (Sum.inl 2) (pderiv (Sum.inr (Sum.inl p)) (shiftF14 Q x)))) =
          (pderiv (Sum.inl 0) (pderiv (Sum.inl 2) (pderiv (Sum.inr (Sum.inl p)) (shiftF14 Q x)))).coeff 0 :=
        congrArg (fun φ : MvPolynomial Var14 K →+* K ↦ φ _) MvPolynomial.eval_zero
      rw [h0, coeff_pderiv, coeff_pderiv, coeff_pderiv]
      have hne02 : (Sum.inl 0 : Var14) ≠ Sum.inl 2 := by decide
      have hne20 : (Sum.inl 2 : Var14) ≠ Sum.inl 0 := by decide
      have hne0p : (Sum.inl 0 : Var14) ≠ Sum.inr (Sum.inl p) := Sum.inl_ne_inr
      have hne2p : (Sum.inl 2 : Var14) ≠ Sum.inr (Sum.inl p) := Sum.inl_ne_inr
      simp [Finsupp.add_apply, Finsupp.single_apply, hne02, hne20, hne0p, hne2p,
        Ne.symm hne0p, Ne.symm hne2p, add_comm, add_left_comm, add_assoc]
    rw [← hev0, h3, eval_eval₂, eval_eval₂]
    have hid1 : (MvPolynomial.eval (0 : Var14 → K)).comp C = RingHom.id K := by ext a; simp
    have hid2 : (MvPolynomial.eval ![x 1, x 2, x 3]).comp C = RingHom.id K := by ext a; simp
    rw [hid1, hid2]; change MvPolynomial.eval _ _ = MvPolynomial.eval _ _
    refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext fun v ↦ ?_); split_ifs <;> simp
  have hUp_ev (p : Pair4) (x : Fin 4 → K) :
      MvPolynomial.eval ![x 1, x 2, x 3] (U_p p) =
        -(shiftF14 Q x).coeff (Finsupp.single (Sum.inr (Sum.inl p)) 1 +
          Finsupp.single (Sum.inr (Sum.inr 0)) 1 + Finsupp.single (Sum.inr (Sum.inr 2)) 1) := by
    have hpd_f14 (v0 : Vertex 4) (u0 : Var14) (hmap : ∀ v : Vertex 4,
        pderiv u0 (if weight v = 0 then C (x 1)
          else if weight v = 1 then C (x 2) + X (Sum.inl (singCoord4 v))
          else if weight v = 2 then C (x 3) + X (Sum.inr (Sum.inl (vertexToPair4 v)))
          else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
          else (0 : MvPolynomial Var14 K)) = if v = v0 then 1 else 0) (P : MvPolynomial (Vertex 4) K) :
        pderiv u0 (eval₂ C (fun v ↦
          if weight v = 0 then C (x 1)
          else if weight v = 1 then C (x 2) + X (Sum.inl (singCoord4 v))
          else if weight v = 2 then C (x 3) + X (Sum.inr (Sum.inl (vertexToPair4 v)))
          else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
          else 0) P) =
        eval₂ C (fun v ↦
          if weight v = 0 then C (x 1)
          else if weight v = 1 then C (x 2) + X (Sum.inl (singCoord4 v))
          else if weight v = 2 then C (x 3) + X (Sum.inr (Sum.inl (vertexToPair4 v)))
          else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
          else 0) (pderiv v0 P) := by
      rw [pderiv_eval₂_C_n0, Finset.sum_eq_single v0]
      · rw [hmap v0, if_pos rfl, mul_one]
      · intro v _ hvne; rw [hmap v, if_neg hvne, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ v0))
    have hmap_lag (q0 : Fin 4) (v : Vertex 4) :
        pderiv (Sum.inr (Sum.inr q0)) (if weight v = 0 then C (x 1)
          else if weight v = 1 then C (x 2) + X (Sum.inl (singCoord4 v))
          else if weight v = 2 then C (x 3) + X (Sum.inr (Sum.inl (vertexToPair4 v)))
          else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
          else (0 : MvPolynomial Var14 K)) = if v = lagW3 q0 then 1 else 0 := by
      have hw_l : weight (lagW3 q0) = 3 := (by decide : ∀ q' : Fin 4, weight (lagW3 q') = 3) q0
      by_cases h0 : weight v = 0
      · rw [if_pos h0]; have hne : v ≠ lagW3 q0 := fun h ↦ by subst h; omega
        simp [hne]
      · rw [if_neg h0]; by_cases h1 : weight v = 1
        · rw [if_pos h1]; have hne : v ≠ lagW3 q0 := fun h ↦ by subst h; omega
          simp [hne, pderiv_X, Pi.single_apply]
        · rw [if_neg h1]; by_cases h2 : weight v = 2
          · rw [if_pos h2]; have hne : v ≠ lagW3 q0 := fun h ↦ by subst h; omega
            simp [hne, pderiv_X, Pi.single_apply]
          · rw [if_neg h2]; by_cases h3 : weight v = 3
            · rw [if_pos h3]; simp only [pderiv_X, Pi.single_apply]
              by_cases hq : missCoord4 v = q0
              · rw [if_pos (by rw [hq]), if_pos (by rw [← lagW3_missCoord4 h3, hq])]
              · rw [if_neg (fun h ↦ hq (Sum.inr.inj (Sum.inr.inj h))),
                  if_neg (fun h ↦ hq (by rw [h, missCoord4_lagW3]))]
            · rw [if_neg h3]; have hne : v ≠ lagW3 q0 := fun h ↦ by subst h; exact h3 hw_l
              simp [hne]
    have hmap_pair (p0 : Pair4) (v : Vertex 4) :
        pderiv (Sum.inr (Sum.inl p0)) (if weight v = 0 then C (x 1)
          else if weight v = 1 then C (x 2) + X (Sum.inl (singCoord4 v))
          else if weight v = 2 then C (x 3) + X (Sum.inr (Sum.inl (vertexToPair4 v)))
          else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
          else (0 : MvPolynomial Var14 K)) = if v = pair4ToVertex p0 then 1 else 0 := by
      have hw_p : weight (pair4ToVertex p0) = 2 := (by decide : ∀ p' : Pair4, weight (pair4ToVertex p') = 2) p0
      by_cases h0 : weight v = 0
      · rw [if_pos h0]; have hne : v ≠ pair4ToVertex p0 := fun h ↦ by subst h; omega
        simp [hne]
      · rw [if_neg h0]; by_cases h1 : weight v = 1
        · rw [if_pos h1]; have hne : v ≠ pair4ToVertex p0 := fun h ↦ by subst h; omega
          simp [hne, pderiv_X, Pi.single_apply]
        · rw [if_neg h1]; by_cases h2 : weight v = 2
          · rw [if_pos h2]; simp only [map_add, pderiv_C, zero_add, pderiv_X, Pi.single_apply]
            by_cases hp : vertexToPair4 v = p0
            · rw [if_pos (by rw [hp]), if_pos (by rw [← pair4ToVertex_vertexToPair4 h2, hp])]
            · rw [if_neg (fun h ↦ hp (Sum.inl.inj (Sum.inr.inj h))),
                if_neg (fun h ↦ hp (by rw [h, vertexToPair4_pair4ToVertex]))]
          · rw [if_neg h2]; have hne : v ≠ pair4ToVertex p0 := fun h ↦ by subst h; exact h2 hw_p
            rw [if_neg hne]
            by_cases h3 : weight v = 3
            · rw [if_pos h3]; simp [pderiv_X, Pi.single_apply]
            · rw [if_neg h3]; simp
    have h3 : pderiv (Sum.inr (Sum.inr 0)) (pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inl p)) (shiftF14 Q x))) =
        eval₂ C (fun v ↦
          if weight v = 0 then C (x 1)
          else if weight v = 1 then C (x 2) + X (Sum.inl (singCoord4 v))
          else if weight v = 2 then C (x 3) + X (Sum.inr (Sum.inl (vertexToPair4 v)))
          else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
          else 0) (pderiv (lagW3 0) (pderiv (lagW3 2) (pderiv (pair4ToVertex p) (killVarBT top4V Q)))) := by
      unfold shiftF14; rw [hpd_f14 _ _ (hmap_pair p), hpd_f14 _ _ (hmap_lag 2), hpd_f14 _ _ (hmap_lag 0)]
    have hev0 : MvPolynomial.eval (0 : Var14 → K)
        (pderiv (Sum.inr (Sum.inr 0)) (pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inl p)) (shiftF14 Q x)))) =
        (shiftF14 Q x).coeff (Finsupp.single (Sum.inr (Sum.inl p)) 1 +
          Finsupp.single (Sum.inr (Sum.inr 0)) 1 + Finsupp.single (Sum.inr (Sum.inr 2)) 1) := by
      have h0 : MvPolynomial.eval (0 : Var14 → K)
          (pderiv (Sum.inr (Sum.inr 0)) (pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inl p)) (shiftF14 Q x)))) =
          (pderiv (Sum.inr (Sum.inr 0)) (pderiv (Sum.inr (Sum.inr 2)) (pderiv (Sum.inr (Sum.inl p)) (shiftF14 Q x)))).coeff 0 :=
        congrArg (fun φ : MvPolynomial Var14 K →+* K ↦ φ _) MvPolynomial.eval_zero
      rw [h0, coeff_pderiv, coeff_pderiv, coeff_pderiv]
      have hne02 : (Sum.inr (Sum.inr 0) : Var14) ≠ Sum.inr (Sum.inr 2) := by decide
      have hne20 : (Sum.inr (Sum.inr 2) : Var14) ≠ Sum.inr (Sum.inr 0) := by decide
      have hne0p : (Sum.inr (Sum.inr 0) : Var14) ≠ Sum.inr (Sum.inl p) := fun h ↦ Sum.inr_ne_inl (Sum.inr.inj h)
      have hne2p : (Sum.inr (Sum.inr 2) : Var14) ≠ Sum.inr (Sum.inl p) := fun h ↦ Sum.inr_ne_inl (Sum.inr.inj h)
      simp [Finsupp.add_apply, Finsupp.single_apply, hne02, hne20, hne0p, hne2p,
        Ne.symm hne0p, Ne.symm hne2p, add_comm, add_left_comm, add_assoc]
    dsimp only [U_p]; rw [map_neg, ← hev0, h3, eval_eval₂, eval_eval₂]
    have hid1 : (MvPolynomial.eval (0 : Var14 → K)).comp C = RingHom.id K := by ext a; simp
    have hid2 : (MvPolynomial.eval ![x 1, x 2, x 3]).comp C = RingHom.id K := by ext a; simp
    rw [hid1, hid2]; congr 1
    change MvPolynomial.eval _ _ = MvPolynomial.eval _ _
    refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext fun v ↦ ?_); split_ifs <;> simp
  -- Prove the global identity `rename Fin.succ (R_p p) * allDegA Q ^ 2 = rename Fin.succ (U_p p) * lamPoly ^ 2` for ALL `p`!
  have hRU_id (p : Pair4) :
      rename Fin.succ (R_p p) * allDegA Q ^ 2 = rename Fin.succ (U_p p) * lamPoly ^ 2 := by
    have hmul0 : R_open * (rename Fin.succ (R_p p) * allDegA Q ^ 2 - rename Fin.succ (U_p p) * lamPoly ^ 2) = 0 := by
      refine MvPolynomial.funext fun x ↦ ?_; rw [map_mul, map_zero]
      by_cases hx : MvPolynomial.eval x R_open = 0
      · rw [hx, zero_mul]
      · suffices heq : MvPolynomial.eval ![x 1, x 2, x 3] (R_p p) * MvPolynomial.eval x (allDegA Q) ^ 2 =
            MvPolynomial.eval ![x 1, x 2, x 3] (U_p p) * MvPolynomial.eval x lamPoly ^ 2 by
          have hren (S : MvPolynomial (Fin 3) K) :
              MvPolynomial.eval x (rename Fin.succ S) = MvPolynomial.eval ![x 1, x 2, x 3] S := by
            rw [eval_rename]; refine congrArg (fun g ↦ MvPolynomial.eval g S) (funext fun a ↦ ?_); fin_cases a <;> rfl
          rw [map_sub, mul_eq_zero]; right
          rw [map_mul, map_mul, map_pow, map_pow, hren, hren, heq, sub_self]
        have hsr : IsSplitRegular Q x := by
          dsimp only [R_open] at hx; rw [map_mul, map_mul] at hx
          exact (eval_splitRegPoly_ne_zero_iff Q x).mp (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
        obtain ⟨_, _, _, hslice, _⟩ := hopen x hx
        obtain ⟨μ, hμ_eq⟩ := hslice p
        let L : K := -(MvPolynomial.eval x (allDegA Q))⁻¹ * MvPolynomial.eval x lamPoly
        have hR_val : MvPolynomial.eval ![x 1, x 2, x 3] (R_p p) = μ * L ^ 2 := by
          rw [hRp_ev p x]
          let m02 : Fin 4 ⊕ Fin 4 →₀ ℕ := Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inl 2) 1
          have hc := congrArg (fun R : MvPolynomial (Fin 4 ⊕ Fin 4) K ↦ R.coeff m02) hμ_eq
          have hLHS : (∑ m ∈ (shiftF14 Q x).support.filter (fun m ↦
                split14_dz m = Finsupp.single p 1 ∧
                (∑ q : Fin 4, m (Sum.inl q)) + (∑ q : Fin 4, m (Sum.inr (Sum.inr q))) = 2),
              monomial (split14_8 m) ((shiftF14 Q x).coeff m)).coeff m02 =
              (shiftF14 Q x).coeff (Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inl 2) 1 +
                Finsupp.single (Sum.inr (Sum.inl p)) 1) := by
            let mT : Var14 →₀ ℕ := combine14 (Finsupp.single p 1) m02
            have hmT_eq : mT = Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inl 2) 1 +
                Finsupp.single (Sum.inr (Sum.inl p)) 1 := by
              ext u; rcases u with q | (p' | q)
              · rw [(hcomb_eval _ _).1 q]; dsimp only [m02]; simp [Finsupp.add_apply, Finsupp.single_apply]
              · rw [(hcomb_eval _ _).2.1 p']; simp [Finsupp.add_apply, Finsupp.single_apply]
              · rw [(hcomb_eval _ _).2.2 q]; dsimp only [m02]; simp [Finsupp.add_apply, Finsupp.single_apply]
            rw [← hmT_eq, coeff_sum]
            by_cases hmT : mT ∈ (shiftF14 Q x).support
            · have hfilt : mT ∈ (shiftF14 Q x).support.filter (fun m ↦
                  split14_dz m = Finsupp.single p 1 ∧
                  (∑ q : Fin 4, m (Sum.inl q)) + (∑ q : Fin 4, m (Sum.inr (Sum.inr q))) = 2) := by
                refine Finset.mem_filter.mpr ⟨hmT, ?_, ?_⟩
                · ext p'; exact (hcomb_eval _ _).2.1 p'
                · rw [hmT_eq, Fin.sum_univ_four, Fin.sum_univ_four]; simp [Finsupp.add_apply, Finsupp.single_apply]
              rw [Finset.sum_eq_single mT]
              · rw [coeff_monomial, if_pos (by ext u; rcases u with q | q; exact (hcomb_eval _ _).1 q; exact (hcomb_eval _ _).2.2 q)]
              · intro m hm hmne; rw [coeff_monomial, if_neg]
                intro hEq; apply hmne; rw [← hcomb_split m, (Finset.mem_filter.mp hm).2.1, hEq]
              · intro h; exact False.elim (h hfilt)
            · rw [MvPolynomial.notMem_support_iff.mp hmT]
              refine Finset.sum_eq_zero fun m hm ↦ ?_; rw [coeff_monomial, if_neg]
              intro hEq; apply hmT; dsimp only [mT]; rw [← hEq, ← (Finset.mem_filter.mp hm).2.1, hcomb_split m]
              exact (Finset.mem_filter.mp hm).1
          have hRHS : (C μ * gExcLinear L : MvPolynomial (Fin 4 ⊕ Fin 4) K).coeff m02 = μ * L ^ 2 := by
            rw [coeff_C_mul]; unfold gExcLinear
            have hsub : ((C L * (X (Sum.inl 0) - X (Sum.inl 1)) - (X (Sum.inr 0) - X (Sum.inr 1))) *
                (C L * (X (Sum.inl 2) - X (Sum.inl 3)) + (X (Sum.inr 2) - X (Sum.inr 3))) :
                MvPolynomial (Fin 4 ⊕ Fin 4) K) =
                C (L * L) * (X (Sum.inl 0) * X (Sum.inl 2) - X (Sum.inl 0) * X (Sum.inl 3) -
                  X (Sum.inl 1) * X (Sum.inl 2) + X (Sum.inl 1) * X (Sum.inl 3)) +
                C L * (X (Sum.inl 0) * X (Sum.inr 2) - X (Sum.inl 0) * X (Sum.inr 3) -
                  X (Sum.inl 1) * X (Sum.inr 2) + X (Sum.inl 1) * X (Sum.inr 3) -
                  X (Sum.inr 0) * X (Sum.inl 2) + X (Sum.inr 0) * X (Sum.inl 3) +
                  X (Sum.inr 1) * X (Sum.inl 2) - X (Sum.inr 1) * X (Sum.inl 3)) -
                X (Sum.inr 0) * X (Sum.inr 2) + X (Sum.inr 0) * X (Sum.inr 3) +
                X (Sum.inr 1) * X (Sum.inr 2) - X (Sum.inr 1) * X (Sum.inr 3) := by
              simp only [map_mul]; ring
            rw [hsub]
            have hXX (u v : Fin 4 ⊕ Fin 4) : (X u * X v : MvPolynomial (Fin 4 ⊕ Fin 4) K).coeff m02 =
                if (u = Sum.inl 0 ∧ v = Sum.inl 2) ∨ (u = Sum.inl 2 ∧ v = Sum.inl 0) then 1 else 0 := by
              rw [X, X, monomial_mul, mul_one, coeff_monomial]
              split_ifs with h1 h2 h2
              · rfl
              · exfalso; apply h2
                have h0' := congrArg (fun f : Fin 4 ⊕ Fin 4 →₀ ℕ ↦ f (Sum.inl 0)) h1
                have h2' := congrArg (fun f : Fin 4 ⊕ Fin 4 →₀ ℕ ↦ f (Sum.inl 2)) h1
                simp only [m02, Finsupp.add_apply, Finsupp.single_apply] at h0' h2'
                have hu : u = Sum.inl 0 ∨ u = Sum.inl 2 := by
                  by_contra hnu; push Not at hnu
                  have hu0 : m02 u = 0 := by simp [m02, Finsupp.add_apply, Finsupp.single_apply, Ne.symm hnu.1, Ne.symm hnu.2]
                  have := congrArg (fun f : Fin 4 ⊕ Fin 4 →₀ ℕ ↦ f u) h1
                  rw [hu0] at this; simp at this
                rcases hu with rfl | rfl
                · left; refine ⟨rfl, ?_⟩; by_contra hv2; simp [hv2] at h2'
                · right; refine ⟨rfl, ?_⟩; by_contra hv0; simp [hv0] at h0'
              · exfalso; apply h1; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact add_comm _ _
              · rfl
            simp only [MvPolynomial.coeff_add, coeff_sub, coeff_C_mul, hXX]; norm_num; exact Or.inl (sq L).symm
          rw [← hLHS, hc, hRHS]
        have hU_val : MvPolynomial.eval ![x 1, x 2, x 3] (U_p p) = μ := by
          rw [hUp_ev p x]
          let m02r : Fin 4 ⊕ Fin 4 →₀ ℕ := Finsupp.single (Sum.inr 0) 1 + Finsupp.single (Sum.inr 2) 1
          have hc := congrArg (fun R : MvPolynomial (Fin 4 ⊕ Fin 4) K ↦ R.coeff m02r) hμ_eq
          have hLHS : (∑ m ∈ (shiftF14 Q x).support.filter (fun m ↦
                split14_dz m = Finsupp.single p 1 ∧
                (∑ q : Fin 4, m (Sum.inl q)) + (∑ q : Fin 4, m (Sum.inr (Sum.inr q))) = 2),
              monomial (split14_8 m) ((shiftF14 Q x).coeff m)).coeff m02r =
              (shiftF14 Q x).coeff (Finsupp.single (Sum.inr (Sum.inl p)) 1 +
                Finsupp.single (Sum.inr (Sum.inr 0)) 1 + Finsupp.single (Sum.inr (Sum.inr 2)) 1) := by
            let mT : Var14 →₀ ℕ := combine14 (Finsupp.single p 1) m02r
            have hmT_eq : mT = Finsupp.single (Sum.inr (Sum.inl p)) 1 +
                Finsupp.single (Sum.inr (Sum.inr 0)) 1 + Finsupp.single (Sum.inr (Sum.inr 2)) 1 := by
              ext u; rcases u with q | (p' | q)
              · rw [(hcomb_eval _ _).1 q]; dsimp only [m02r]; simp [Finsupp.add_apply, Finsupp.single_apply]
              · rw [(hcomb_eval _ _).2.1 p']; simp [Finsupp.add_apply, Finsupp.single_apply]
              · rw [(hcomb_eval _ _).2.2 q]; dsimp only [m02r]; simp [Finsupp.add_apply, Finsupp.single_apply]
            rw [← hmT_eq, coeff_sum]
            by_cases hmT : mT ∈ (shiftF14 Q x).support
            · have hfilt : mT ∈ (shiftF14 Q x).support.filter (fun m ↦
                  split14_dz m = Finsupp.single p 1 ∧
                  (∑ q : Fin 4, m (Sum.inl q)) + (∑ q : Fin 4, m (Sum.inr (Sum.inr q))) = 2) := by
                refine Finset.mem_filter.mpr ⟨hmT, ?_, ?_⟩
                · ext p'; exact (hcomb_eval _ _).2.1 p'
                · rw [hmT_eq, Fin.sum_univ_four, Fin.sum_univ_four]; simp [Finsupp.add_apply, Finsupp.single_apply]
              rw [Finset.sum_eq_single mT]
              · rw [coeff_monomial, if_pos (by ext u; rcases u with q | q; exact (hcomb_eval _ _).1 q; exact (hcomb_eval _ _).2.2 q)]
              · intro m hm hmne; rw [coeff_monomial, if_neg]
                intro hEq; apply hmne; rw [← hcomb_split m, (Finset.mem_filter.mp hm).2.1, hEq]
              · intro h; exact False.elim (h hfilt)
            · rw [MvPolynomial.notMem_support_iff.mp hmT]
              refine Finset.sum_eq_zero fun m hm ↦ ?_; rw [coeff_monomial, if_neg]
              intro hEq; apply hmT; dsimp only [mT]; rw [← hEq, ← (Finset.mem_filter.mp hm).2.1, hcomb_split m]
              exact (Finset.mem_filter.mp hm).1
          have hRHS : (C μ * gExcLinear L : MvPolynomial (Fin 4 ⊕ Fin 4) K).coeff m02r = -μ := by
            rw [coeff_C_mul]; unfold gExcLinear
            have hsub : ((C L * (X (Sum.inl 0) - X (Sum.inl 1)) - (X (Sum.inr 0) - X (Sum.inr 1))) *
                (C L * (X (Sum.inl 2) - X (Sum.inl 3)) + (X (Sum.inr 2) - X (Sum.inr 3))) :
                MvPolynomial (Fin 4 ⊕ Fin 4) K) =
                C (L * L) * (X (Sum.inl 0) * X (Sum.inl 2) - X (Sum.inl 0) * X (Sum.inl 3) -
                  X (Sum.inl 1) * X (Sum.inl 2) + X (Sum.inl 1) * X (Sum.inl 3)) +
                C L * (X (Sum.inl 0) * X (Sum.inr 2) - X (Sum.inl 0) * X (Sum.inr 3) -
                  X (Sum.inl 1) * X (Sum.inr 2) + X (Sum.inl 1) * X (Sum.inr 3) -
                  X (Sum.inr 0) * X (Sum.inl 2) + X (Sum.inr 0) * X (Sum.inl 3) +
                  X (Sum.inr 1) * X (Sum.inl 2) - X (Sum.inr 1) * X (Sum.inl 3)) -
                X (Sum.inr 0) * X (Sum.inr 2) + X (Sum.inr 0) * X (Sum.inr 3) +
                X (Sum.inr 1) * X (Sum.inr 2) - X (Sum.inr 1) * X (Sum.inr 3) := by
              simp only [map_mul]; ring
            rw [hsub]
            have hXX (u v : Fin 4 ⊕ Fin 4) : (X u * X v : MvPolynomial (Fin 4 ⊕ Fin 4) K).coeff m02r =
                if (u = Sum.inr 0 ∧ v = Sum.inr 2) ∨ (u = Sum.inr 2 ∧ v = Sum.inr 0) then 1 else 0 := by
              rw [X, X, monomial_mul, mul_one, coeff_monomial]
              split_ifs with h1 h2 h2
              · rfl
              · exfalso; apply h2
                have h0' := congrArg (fun f : Fin 4 ⊕ Fin 4 →₀ ℕ ↦ f (Sum.inr 0)) h1
                have h2' := congrArg (fun f : Fin 4 ⊕ Fin 4 →₀ ℕ ↦ f (Sum.inr 2)) h1
                simp only [m02r, Finsupp.add_apply, Finsupp.single_apply] at h0' h2'
                have hu : u = Sum.inr 0 ∨ u = Sum.inr 2 := by
                  by_contra hnu; push Not at hnu
                  have hu0 : m02r u = 0 := by simp [m02r, Finsupp.add_apply, Finsupp.single_apply, Ne.symm hnu.1, Ne.symm hnu.2]
                  have := congrArg (fun f : Fin 4 ⊕ Fin 4 →₀ ℕ ↦ f u) h1
                  rw [hu0] at this; simp at this
                rcases hu with rfl | rfl
                · left; refine ⟨rfl, ?_⟩; by_contra hv2; simp [hv2] at h2'
                · right; refine ⟨rfl, ?_⟩; by_contra hv0; simp [hv0] at h0'
              · exfalso; apply h1; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact add_comm _ _
              · rfl
            simp only [MvPolynomial.coeff_add, coeff_sub, coeff_C_mul, hXX]; norm_num
          rw [← hLHS, hc, hRHS, neg_neg]
        rw [hR_val, hU_val]; dsimp only [L]; have hAx := hsr.2.2.1; field_simp [hAx]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hR_open_ne)
  -- Step 4: Show `∃ p₀ : Pair4, U_p p₀ ≠ 0` (since `lamPoly ≠ 0`, `shiftF14` has a `dzDeg = 1` term,
  -- so at a generic point `k_min = 1` and `F₀ ≠ 0` forces some `μ_{p₀} ≠ 0`!)
  -- WAIT: even simpler! `lamPoly` has a nonzero monomial `m₀` with `m₀ 3 ≥ 3`, and `eval ![x 1, x 2, x 3, t] lamPoly`
  -- is `[X (inr (inl p01c))]` of `shiftF14 Q x` at `(s = 0, Z = const t)` — so at a point `x₀` where
  -- `eval x₀ R_open ≠ 0` AND `∃ t, eval ![x₀ 1, x₀ 2, x₀ 3, t] lamPoly ≠ 0`, `shiftF14 Q x₀` has `k_min = 1`!
  -- Wait: if `U_p p = 0` for ALL `p : Pair4`, then `R_p p = 0` for ALL `p`, and at `x₀` EVERY `p` has `μ_p = 0`,
  -- so EVERY `G_slice (single p 1) = 0`, contradicting `F₀ ≠ 0` (since `k_min = 1` and `D = 2`)!
  have hex_U : ∃ p₀ : Pair4, U_p p₀ ≠ 0 := by
    by_contra hall; push Not at hall
    -- Pick `t₀ : K` such that `eval ![X 0, X 1, X 2, t₀] lamPoly ≠ 0`!
    obtain ⟨z₀, hz₀⟩ : ∃ z : Fin 4 → K, MvPolynomial.eval z lamPoly ≠ 0 := by
      by_contra h; push Not at h; exact hlam_ne (MvPolynomial.funext fun z ↦ by rw [map_zero]; exact h z)
    let lam_t0 : MvPolynomial (Fin 3) K :=
      eval₂ C (fun i : Fin 4 ↦ match i with | 0 => X 0 | 1 => X 1 | 2 => X 2 | 3 => C (z₀ 3)) lamPoly
    have hlam_t0_ev (y : Fin 3 → K) : MvPolynomial.eval y lam_t0 = MvPolynomial.eval ![y 0, y 1, y 2, z₀ 3] lamPoly := by
      dsimp only [lam_t0]; rw [eval_eval₂]
      have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext a; simp
      rw [hid]; change MvPolynomial.eval _ lamPoly = _
      refine congrArg (fun g ↦ MvPolynomial.eval g lamPoly) (funext fun i ↦ ?_); fin_cases i <;> simp
    have hlam_t0_ne : lam_t0 ≠ 0 := fun h0 ↦ hz₀ (by
      have h := congrArg (MvPolynomial.eval ![z₀ 0, z₀ 1, z₀ 2]) h0
      rw [hlam_t0_ev, map_zero] at h
      have hvec : ![(![z₀ 0, z₀ 1, z₀ 2] : Fin 3 → K) 0, (![z₀ 0, z₀ 1, z₀ 2] : Fin 3 → K) 1,
          (![z₀ 0, z₀ 1, z₀ 2] : Fin 3 → K) 2, z₀ 3] = z₀ := by funext i; fin_cases i <;> rfl
      rwa [hvec] at h)
    have hren_ne : rename Fin.succ lam_t0 ≠ 0 := fun h0 ↦ hlam_t0_ne (by
      ext t; have hc := congrArg (fun R : MvPolynomial (Fin 4) K ↦ R.coeff (Finsupp.mapDomain Fin.succ t)) h0
      rwa [AddMonoidAlgebra.coeff_zero, coeff_rename_mapDomain _ (Fin.succ_injective 3)] at hc)
    obtain ⟨x₀, hx₀⟩ : ∃ x : Fin 4 → K, MvPolynomial.eval x (R_open * rename Fin.succ lam_t0) ≠ 0 := by
      by_contra h; push Not at h
      exact mul_ne_zero hR_open_ne hren_ne (MvPolynomial.funext fun x ↦ by rw [map_zero]; exact h x)
    rw [map_mul] at hx₀
    have hRx₀ : MvPolynomial.eval x₀ R_open ≠ 0 := left_ne_zero_of_mul hx₀
    have hlamx₀ : MvPolynomial.eval ![x₀ 1, x₀ 2, x₀ 3, z₀ 3] lamPoly ≠ 0 := by
      have h := right_ne_zero_of_mul hx₀
      rw [eval_rename] at h
      have heq : MvPolynomial.eval (x₀ ∘ Fin.succ) lam_t0 = MvPolynomial.eval ![x₀ 1, x₀ 2, x₀ 3] lam_t0 := by
        refine congrArg (fun g ↦ MvPolynomial.eval g lam_t0) (funext fun a ↦ ?_); fin_cases a <;> rfl
      rw [heq, hlam_t0_ev] at h; exact h
    -- From `hlamx₀`, `shiftF14 Q x₀` has a monomial `m₁` with `dzDeg m₁ = 1`!
    have hex1 : ∃ m ∈ (shiftF14 Q x₀).support, ∑ p : Pair4, m (Sum.inr (Sum.inl p)) = 1 := by
      have hpd_ne : MvPolynomial.eval (fun u : Var14 ↦ match u with
          | Sum.inl _ => 0 | Sum.inr (Sum.inl _) => 0 | Sum.inr (Sum.inr _) => z₀ 3)
          (pderiv (Sum.inr (Sum.inl p01c)) (shiftF14 Q x₀)) ≠ 0 := by
        have hpd14 : pderiv (Sum.inr (Sum.inl p01c)) (shiftF14 Q x₀) =
            eval₂ C (fun v ↦
              if weight v = 0 then C (x₀ 1)
              else if weight v = 1 then C (x₀ 2) + X (Sum.inl (singCoord4 v))
              else if weight v = 2 then C (x₀ 3) + X (Sum.inr (Sum.inl (vertexToPair4 v)))
              else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
              else 0) (pderiv (pair4ToVertex p01c) (killVarBT top4V Q)) := by
          unfold shiftF14; rw [pderiv_eval₂_C_n0, Finset.sum_eq_single (pair4ToVertex p01c)]
          · have hw2 : weight (pair4ToVertex p01c) = 2 := by decide
            simp [hw2, vertexToPair4_pair4ToVertex]
          · intro v _ hvne
            have h0 : pderiv (Sum.inr (Sum.inl p01c)) (if weight v = 0 then C (x₀ 1)
                else if weight v = 1 then C (x₀ 2) + X (Sum.inl (singCoord4 v))
                else if weight v = 2 then C (x₀ 3) + X (Sum.inr (Sum.inl (vertexToPair4 v)))
                else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
                else (0 : MvPolynomial Var14 K)) = 0 := by
              split_ifs with h0 h1 h2 h3
              · simp
              · simp [pderiv_X, Pi.single_apply]
              · have hvpne : vertexToPair4 v ≠ p01c := fun h ↦ hvne (by rw [← pair4ToVertex_vertexToPair4 h2, h])
                simp [pderiv_X, Pi.single_apply, Ne.symm hvpne]
              · simp [pderiv_X, Pi.single_apply]
              · simp
            rw [h0, mul_zero]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [hpd14, eval_eval₂]
        have hid1 : (MvPolynomial.eval (fun u : Var14 ↦ match u with
            | Sum.inl _ => (0 : K) | Sum.inr (Sum.inl _) => 0 | Sum.inr (Sum.inr _) => z₀ 3)).comp C =
            RingHom.id K := by ext a; simp
        rw [hid1]; change MvPolynomial.eval _ _ ≠ 0
        have heq : MvPolynomial.eval (fun v ↦ MvPolynomial.eval (fun u : Var14 ↦ match u with
            | Sum.inl _ => 0 | Sum.inr (Sum.inl _) => 0 | Sum.inr (Sum.inr _) => z₀ 3)
            (if weight v = 0 then C (x₀ 1)
              else if weight v = 1 then C (x₀ 2) + X (Sum.inl (singCoord4 v))
              else if weight v = 2 then C (x₀ 3) + X (Sum.inr (Sum.inl (vertexToPair4 v)))
              else if weight v = 3 then X (Sum.inr (Sum.inr (missCoord4 v)))
              else 0)) (pderiv (pair4ToVertex p01c) (killVarBT top4V Q)) =
            MvPolynomial.eval ![x₀ 1, x₀ 2, x₀ 3, z₀ 3] lamPoly := by
          dsimp only [lamPoly]; rw [eval_eval₂]
          have hid2 : (MvPolynomial.eval ![x₀ 1, x₀ 2, x₀ 3, z₀ 3]).comp C = RingHom.id K := by ext a; simp
          rw [hid2]; change MvPolynomial.eval _ _ = MvPolynomial.eval _ _
          refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext fun v ↦ ?_); split_ifs <;> simp
        rw [heq]; exact hlamx₀
      conv_lhs at hpd_ne => rw [(shiftF14 Q x₀).as_sum, map_sum, map_sum]
      obtain ⟨m, hm, hcm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpd_ne
      rw [pderiv_monomial, eval_monomial] at hcm
      have hm_p01 : m (Sum.inr (Sum.inl p01c)) = 1 := by
        have hpos : m (Sum.inr (Sum.inl p01c)) ≠ 0 := fun h0 ↦ hcm (by simp [h0])
        have hle := (monomial_le_degreeOf (Sum.inr (Sum.inl p01c)) hm).trans (isMA_shiftF14_c hMA x₀ _)
        omega
      have hm_other : ∀ p ≠ p01c, m (Sum.inr (Sum.inl p)) = 0 := fun p hp ↦ by
        by_contra hpos; apply hcm
        have h0 : ((m - Finsupp.single (Sum.inr (Sum.inl p01c)) 1).prod fun u d ↦
            (match u with | Sum.inl _ => (0 : K) | Sum.inr (Sum.inl _) => 0 | Sum.inr (Sum.inr _) => z₀ 3) ^ d) = 0 := by
          refine Finset.prod_eq_zero (i := Sum.inr (Sum.inl p)) ?_ ?_
          · rw [Finsupp.mem_support_iff, Finsupp.tsub_apply,
              Finsupp.single_eq_of_ne (by intro h; exact hp (Sum.inl.inj (Sum.inr.inj h))), tsub_zero]; exact hpos
          · rw [Finsupp.tsub_apply,
              Finsupp.single_eq_of_ne (by intro h; exact hp (Sum.inl.inj (Sum.inr.inj h))), tsub_zero]
            exact zero_pow hpos
        rw [h0, mul_zero]
      refine ⟨m, hm, ?_⟩
      rw [Finset.sum_eq_single p01c]
      · exact hm_p01
      · intro p _ hp; exact hm_other p hp
      · intro h; exact False.elim (h (Finset.mem_univ p01c))
    obtain ⟨_, _, _, hslice, hex_nz⟩ := hopen x₀ hRx₀
    obtain ⟨p₁, hp₁_ne⟩ := hex_nz hex1
    obtain ⟨μ₁, hμ₁_eq⟩ := hslice p₁
    -- Since `U_p p₁ = 0`, evaluating `hUp_ev p₁ x₀` gives `μ₁ = 0`, contradicting `hp₁_ne`!
    have hμ₁_0 : μ₁ = 0 := by
      have hU0 : MvPolynomial.eval ![x₀ 1, x₀ 2, x₀ 3] (U_p p₁) = 0 := by rw [hall p₁, map_zero]
      rw [hUp_ev p₁ x₀] at hU0
      let m02r : Fin 4 ⊕ Fin 4 →₀ ℕ := Finsupp.single (Sum.inr 0) 1 + Finsupp.single (Sum.inr 2) 1
      have hc := congrArg (fun R : MvPolynomial (Fin 4 ⊕ Fin 4) K ↦ R.coeff m02r) hμ₁_eq
      have hLHS : (∑ m ∈ (shiftF14 Q x₀).support.filter (fun m ↦
            split14_dz m = Finsupp.single p₁ 1 ∧
            (∑ q : Fin 4, m (Sum.inl q)) + (∑ q : Fin 4, m (Sum.inr (Sum.inr q))) = 2),
          monomial (split14_8 m) ((shiftF14 Q x₀).coeff m)).coeff m02r =
          (shiftF14 Q x₀).coeff (Finsupp.single (Sum.inr (Sum.inl p₁)) 1 +
            Finsupp.single (Sum.inr (Sum.inr 0)) 1 + Finsupp.single (Sum.inr (Sum.inr 2)) 1) := by
        let mT : Var14 →₀ ℕ := combine14 (Finsupp.single p₁ 1) m02r
        have hmT_eq : mT = Finsupp.single (Sum.inr (Sum.inl p₁)) 1 +
            Finsupp.single (Sum.inr (Sum.inr 0)) 1 + Finsupp.single (Sum.inr (Sum.inr 2)) 1 := by
          ext u; rcases u with q | (p' | q)
          · rw [(hcomb_eval _ _).1 q]; dsimp only [m02r]; simp [Finsupp.add_apply, Finsupp.single_apply]
          · rw [(hcomb_eval _ _).2.1 p']; simp [Finsupp.add_apply, Finsupp.single_apply]
          · rw [(hcomb_eval _ _).2.2 q]; dsimp only [m02r]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [← hmT_eq, coeff_sum]
        by_cases hmT : mT ∈ (shiftF14 Q x₀).support
        · have hfilt : mT ∈ (shiftF14 Q x₀).support.filter (fun m ↦
              split14_dz m = Finsupp.single p₁ 1 ∧
              (∑ q : Fin 4, m (Sum.inl q)) + (∑ q : Fin 4, m (Sum.inr (Sum.inr q))) = 2) := by
            refine Finset.mem_filter.mpr ⟨hmT, ?_, ?_⟩
            · ext p'; exact (hcomb_eval _ _).2.1 p'
            · rw [hmT_eq, Fin.sum_univ_four, Fin.sum_univ_four]; simp [Finsupp.add_apply, Finsupp.single_apply]
          rw [Finset.sum_eq_single mT]
          · rw [coeff_monomial, if_pos (by ext u; rcases u with q | q; exact (hcomb_eval _ _).1 q; exact (hcomb_eval _ _).2.2 q)]
          · intro m hm hmne; rw [coeff_monomial, if_neg]
            intro hEq; apply hmne; rw [← hcomb_split m, (Finset.mem_filter.mp hm).2.1, hEq]
          · intro h; exact False.elim (h hfilt)
        · rw [MvPolynomial.notMem_support_iff.mp hmT]
          refine Finset.sum_eq_zero fun m hm ↦ ?_; rw [coeff_monomial, if_neg]
          intro hEq; apply hmT; dsimp only [mT]; rw [← hEq, ← (Finset.mem_filter.mp hm).2.1, hcomb_split m]
          exact (Finset.mem_filter.mp hm).1
      have hRHS : (C μ₁ * gExcLinear (-(MvPolynomial.eval x₀ (allDegA Q))⁻¹ * MvPolynomial.eval x₀ lamPoly) :
          MvPolynomial (Fin 4 ⊕ Fin 4) K).coeff m02r = -μ₁ := by
        set L0 := -(MvPolynomial.eval x₀ (allDegA Q))⁻¹ * MvPolynomial.eval x₀ lamPoly
        rw [coeff_C_mul]; unfold gExcLinear
        have hsub : ((C L0 * (X (Sum.inl 0) - X (Sum.inl 1)) - (X (Sum.inr 0) - X (Sum.inr 1))) *
            (C L0 * (X (Sum.inl 2) - X (Sum.inl 3)) + (X (Sum.inr 2) - X (Sum.inr 3))) :
            MvPolynomial (Fin 4 ⊕ Fin 4) K) =
            C (L0 * L0) * (X (Sum.inl 0) * X (Sum.inl 2) - X (Sum.inl 0) * X (Sum.inl 3) -
              X (Sum.inl 1) * X (Sum.inl 2) + X (Sum.inl 1) * X (Sum.inl 3)) +
            C L0 * (X (Sum.inl 0) * X (Sum.inr 2) - X (Sum.inl 0) * X (Sum.inr 3) -
              X (Sum.inl 1) * X (Sum.inr 2) + X (Sum.inl 1) * X (Sum.inr 3) -
              X (Sum.inr 0) * X (Sum.inl 2) + X (Sum.inr 0) * X (Sum.inl 3) +
              X (Sum.inr 1) * X (Sum.inl 2) - X (Sum.inr 1) * X (Sum.inl 3)) -
            X (Sum.inr 0) * X (Sum.inr 2) + X (Sum.inr 0) * X (Sum.inr 3) +
            X (Sum.inr 1) * X (Sum.inr 2) - X (Sum.inr 1) * X (Sum.inr 3) := by
          simp only [map_mul]; ring
        rw [hsub]
        have hXX (u v : Fin 4 ⊕ Fin 4) : (X u * X v : MvPolynomial (Fin 4 ⊕ Fin 4) K).coeff m02r =
            if (u = Sum.inr 0 ∧ v = Sum.inr 2) ∨ (u = Sum.inr 2 ∧ v = Sum.inr 0) then 1 else 0 := by
          rw [X, X, monomial_mul, mul_one, coeff_monomial]
          split_ifs with h1 h2 h2
          · rfl
          · exfalso; apply h2
            have h0' := congrArg (fun f : Fin 4 ⊕ Fin 4 →₀ ℕ ↦ f (Sum.inr 0)) h1
            have h2' := congrArg (fun f : Fin 4 ⊕ Fin 4 →₀ ℕ ↦ f (Sum.inr 2)) h1
            simp only [m02r, Finsupp.add_apply, Finsupp.single_apply] at h0' h2'
            have hu : u = Sum.inr 0 ∨ u = Sum.inr 2 := by
              by_contra hnu; push Not at hnu
              have hu0 : m02r u = 0 := by simp [m02r, Finsupp.add_apply, Finsupp.single_apply, Ne.symm hnu.1, Ne.symm hnu.2]
              have := congrArg (fun f : Fin 4 ⊕ Fin 4 →₀ ℕ ↦ f u) h1
              rw [hu0] at this; simp at this
            rcases hu with rfl | rfl
            · left; refine ⟨rfl, ?_⟩; by_contra hv2; simp [hv2] at h2'
            · right; refine ⟨rfl, ?_⟩; by_contra hv0; simp [hv0] at h0'
          · exfalso; apply h1; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact add_comm _ _
          · rfl
        simp only [MvPolynomial.coeff_add, coeff_sub, coeff_C_mul, hXX]; norm_num
      rw [hLHS, hRHS] at hc; linear_combination hU0 + hc
    exact hp₁_ne (by rw [hμ₁_eq, hμ₁_0, C_0, zero_mul])
  obtain ⟨p₀, hUp₀_ne⟩ := hex_U
  have hRp₀_ne : R_p p₀ ≠ 0 := fun h0 ↦ by
    have hid := hRU_id p₀; rw [h0, map_zero, zero_mul] at hid
    have hren_ne : rename Fin.succ (U_p p₀) ≠ 0 := fun h ↦ hUp₀_ne (by
      ext t; have hc := congrArg (fun R : MvPolynomial (Fin 4) K ↦ R.coeff (Finsupp.mapDomain Fin.succ t)) h
      rwa [AddMonoidAlgebra.coeff_zero, coeff_rename_mapDomain _ (Fin.succ_injective 3)] at hc)
    exact mul_ne_zero hren_ne (pow_ne_zero 2 hlam_ne) hid.symm
  -- Step 5: Prove `(R_p p₀).degreeOf 2 ≤ 5` (multiaffine on the 5 weight-2 vertices ≠ `pair4ToVertex p₀`!)
  have hRp₀_deg2 : (R_p p₀).degreeOf 2 ≤ 5 := by
    have hdeg_pd (v w : Vertex 4) (P : MvPolynomial (Vertex 4) K) : (pderiv v P).degreeOf w ≤ P.degreeOf w := by
      rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
      have hne := MvPolynomial.mem_support_iff.mp hm; rw [coeff_pderiv] at hne
      have hle := monomial_le_degreeOf w (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
      rw [Finsupp.add_apply] at hle; omega
    let P3 : MvPolynomial (Vertex 4) K := pderiv (singV 0) (pderiv (singV 2) (pderiv (pair4ToVertex p₀) (killVarBT top4V Q)))
    have hP3_MA : IsMultiAffine P3 := fun v ↦
      (hdeg_pd _ _ _).trans ((hdeg_pd _ _ _).trans
        ((hdeg_pd _ _ _).trans (isMA_killVarBT_top4V_c hMA v)))
    have hP3_p0 : P3.degreeOf (pair4ToVertex p₀) = 0 := by
      have h0 : (pderiv (pair4ToVertex p₀) (killVarBT top4V Q)).degreeOf (pair4ToVertex p₀) = 0 :=
        Nat.eq_zero_of_le_zero (by
          rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
          have hne := MvPolynomial.mem_support_iff.mp hm; rw [coeff_pderiv] at hne
          by_contra hpos
          have h2 : 2 ≤ (m + Finsupp.single (pair4ToVertex p₀) 1 : Vertex 4 →₀ ℕ) (pair4ToVertex p₀) := by simp; omega
          have hle := (monomial_le_degreeOf (pair4ToVertex p₀) (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))).trans
            (isMA_killVarBT_top4V_c hMA (pair4ToVertex p₀))
          omega)
      exact Nat.eq_zero_of_le_zero ((hdeg_pd _ _ _).trans ((hdeg_pd _ _ _).trans h0.le))
    change (eval₂ C (fun v ↦
      if weight v = 0 then (X 0 : MvPolynomial (Fin 3) K)
      else if weight v = 1 then X 1
      else if weight v = 2 then X 2
      else 0) P3).degreeOf 2 ≤ 5
    conv_lhs => rw [P3.as_sum, eval₂_sum]
    rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
    have hmne := MvPolynomial.mem_support_iff.mp hm; rw [coeff_sum] at hmne
    obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmne
    refine (monomial_le_degreeOf (2 : Fin 3) (MvPolynomial.mem_support_iff.mpr hcs)).trans ?_
    rw [eval₂_monomial]; refine (degreeOf_mul_le (2 : Fin 3) _ _).trans ?_; rw [degreeOf_C, zero_add]
    have hpow : ∀ (n : ℕ) (R : MvPolynomial (Fin 3) K), (R ^ n).degreeOf 2 ≤ n * R.degreeOf 2 := by
      intro n R; induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Nat.succ_mul]
        exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add ih le_rfl)
    have hpr : ∀ t : Finset (Vertex 4),
        (∏ v ∈ t, (if weight v = 0 then (X 0 : MvPolynomial (Fin 3) K)
          else if weight v = 1 then X 1 else if weight v = 2 then X 2 else 0) ^ s v).degreeOf 2 ≤
        ∑ v ∈ t, s v * (if weight v = 2 then 1 else 0) := by
      intro t; induction t using Finset.induction_on with
      | empty => simp
      | insert a w ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        refine (degreeOf_mul_le _ _ _).trans (add_le_add ((hpow _ _).trans ?_) ih)
        refine Nat.mul_le_mul_left _ ?_
        by_cases h0 : weight a = 0
        · simp [h0, degreeOf_X]
        · by_cases h1 : weight a = 1
          · simp [h0, h1, degreeOf_X]
          · by_cases h2 : weight a = 2
            · simp [h0, h1, h2]
            · simp [h0, h1, h2]
    refine (hpr s.support).trans ?_
    have hsub : s.support.filter (fun v : Vertex 4 ↦ weight v = 2) ⊆
        (Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 2)).erase (pair4ToVertex p₀) := by
      intro v hv
      obtain ⟨hvs, hvw⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvw⟩⟩
      subst heq
      have h0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (pair4ToVertex p₀) hs).trans hP3_p0.le)
      exact Finsupp.mem_support_iff.mp hvs h0
    calc ∑ v ∈ s.support, s v * (if weight v = 2 then 1 else 0)
        = ∑ v ∈ s.support.filter (fun v : Vertex 4 ↦ weight v = 2), s v := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
      _ ≤ ∑ v ∈ s.support.filter (fun v : Vertex 4 ↦ weight v = 2), 1 :=
            Finset.sum_le_sum fun v _ ↦ (monomial_le_degreeOf v hs).trans (hP3_MA v)
      _ = (s.support.filter (fun v : Vertex 4 ↦ weight v = 2)).card := by simp
      _ ≤ ((Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 2)).erase (pair4ToVertex p₀)).card :=
            Finset.card_le_card hsub
      _ = 5 := by
            have hmem2 : pair4ToVertex p₀ ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 2) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (by decide : ∀ p' : Pair4, weight (pair4ToVertex p') = 2) p₀⟩
            rw [Finset.card_erase_of_mem hmem2]
            decide
  -- Step 6: Pick `y : Fin 3 → K` where `eval ![y 0, y 1, y 2, 0] (allDegA Q) ≠ 0` AND `eval ![y 1, y 2, T] (R_p p₀) ≠ 0`,
  -- extract `[T^{k₀}]` (`k₀ ≤ 5 < 6`) of `R_p p₀ * A² = U_p p₀ * lamPoly²` → CONTRADICTION!
  let A_t : MvPolynomial (Fin 3) K :=
    eval₂ C (fun i : Fin 4 ↦ match i with | 0 => X 0 | 1 => X 1 | 2 => X 2 | 3 => 0) (allDegA Q)
  have hA_t_ev (y : Fin 3 → K) : MvPolynomial.eval y A_t = MvPolynomial.eval ![y 0, y 1, y 2, 0] (allDegA Q) := by
    dsimp only [A_t]; rw [eval_eval₂]
    have hid : (MvPolynomial.eval y).comp C = RingHom.id K := by ext a; simp
    rw [hid]; change MvPolynomial.eval _ (allDegA Q) = _
    refine congrArg (fun g ↦ MvPolynomial.eval g (allDegA Q)) (funext fun q ↦ ?_); fin_cases q <;> simp
  have hA_t_ne : A_t ≠ 0 := fun h0 ↦ by
    obtain ⟨z, hz⟩ : ∃ z : Fin 4 → K, MvPolynomial.eval z (splitRegPoly Q) ≠ 0 := by
      by_contra hall; push Not at hall; exact hreg (MvPolynomial.funext fun z ↦ by rw [map_zero]; exact hall z)
    have hsrz := (eval_splitRegPoly_ne_zero_iff Q z).mp hz
    have hx4 : x4Val Q z = 0 := by unfold x4Val; simp [hβ]
    have he := congrArg (MvPolynomial.eval ![z 1, z 2, z 3]) h0
    rw [hA_t_ev, map_zero] at he
    have hs4 : ![(![z 1, z 2, z 3] : Fin 3 → K) 0, (![z 1, z 2, z 3] : Fin 3 → K) 1,
        (![z 1, z 2, z 3] : Fin 3 → K) 2, 0] = shift4Val Q z := by
      funext q; fin_cases q <;> simp [shift4Val, hx4]
    rw [hs4] at he; exact hsrz.2.2.2 he
  obtain ⟨mR, hmR⟩ := MvPolynomial.support_nonempty.mpr hRp₀_ne
  let k_wit : ℕ := mR 2
  have hk_wit_le : k_wit ≤ 5 := (monomial_le_degreeOf (2 : Fin 3) hmR).trans hRp₀_deg2
  let cR : MvPolynomial (Fin 2) K :=
    ∑ s ∈ (R_p p₀).support.filter (fun s ↦ s 2 = k_wit),
      monomial (s.comapDomain Fin.castSucc (Set.injOn_of_injective (Fin.castSucc_injective 2))) ((R_p p₀).coeff s)
  have hcR_ne : cR ≠ 0 := fun h0 ↦ by
    let tm : Fin 2 →₀ ℕ := mR.comapDomain Fin.castSucc (Set.injOn_of_injective (Fin.castSucc_injective 2))
    have hc := congrArg (fun R : MvPolynomial (Fin 2) K ↦ R.coeff tm) h0
    dsimp only [cR] at hc; rw [AddMonoidAlgebra.coeff_zero, coeff_sum] at hc
    rw [Finset.sum_eq_single mR] at hc
    · rw [coeff_monomial, if_pos rfl] at hc; exact MvPolynomial.mem_support_iff.mp hmR hc
    · intro s hs hsne; rw [coeff_monomial, if_neg]
      intro hEq; apply hsne; ext i; fin_cases i
      · exact congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
      · exact congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
      · exact (Finset.mem_filter.mp hs).2
    · intro h; exact False.elim (h (Finset.mem_filter.mpr ⟨hmR, rfl⟩))
  have hren_cR_ne : rename Fin.succ cR ≠ 0 := fun h0 ↦ hcR_ne (by
    ext t; have hc := congrArg (fun R : MvPolynomial (Fin 3) K ↦ R.coeff (Finsupp.mapDomain Fin.succ t)) h0
    rwa [AddMonoidAlgebra.coeff_zero, coeff_rename_mapDomain _ (Fin.succ_injective 2)] at hc)
  obtain ⟨y, hy⟩ : ∃ y : Fin 3 → K, MvPolynomial.eval y (A_t * rename Fin.succ cR) ≠ 0 := by
    by_contra hall; push Not at hall
    exact mul_ne_zero hA_t_ne hren_cR_ne (MvPolynomial.funext fun y ↦ by rw [map_zero]; exact hall y)
  rw [map_mul] at hy
  have hAy_ne : MvPolynomial.eval ![y 0, y 1, y 2, 0] (allDegA Q) ≠ 0 := by
    rw [← hA_t_ev]; exact left_ne_zero_of_mul hy
  have hcRy_ne : MvPolynomial.eval ![y 1, y 2] cR ≠ 0 := by
    have h := right_ne_zero_of_mul hy; rw [eval_rename] at h
    have heq : MvPolynomial.eval (y ∘ Fin.succ) cR = MvPolynomial.eval ![y 1, y 2] cR := by
      refine congrArg (fun g ↦ MvPolynomial.eval g cR) (funext fun a ↦ ?_); fin_cases a <;> rfl
    rwa [← heq]
  -- Evaluate `hRU_id p₀` at `![C (y 0), C (y 1), C (y 2), Polynomial.X]` in `Polynomial K`!
  let subY : Fin 4 → Polynomial K := fun i ↦ match i with
    | 0 => Polynomial.C (y 0) | 1 => Polynomial.C (y 1) | 2 => Polynomial.C (y 2) | 3 => Polynomial.X
  let fR : Polynomial K := eval₂ Polynomial.C subY (rename Fin.succ (R_p p₀))
  let fA : Polynomial K := eval₂ Polynomial.C subY (allDegA Q)
  let fU : Polynomial K := eval₂ Polynomial.C subY (rename Fin.succ (U_p p₀))
  let fL : Polynomial K := eval₂ Polynomial.C subY lamPoly
  have hpoly_eq : fR * fA ^ 2 = fU * fL ^ 2 := by
    have h := congrArg (eval₂ Polynomial.C subY) (hRU_id p₀)
    simpa only [eval₂_mul, eval₂_pow] using h
  have hfR_kwit : fR.coeff k_wit = MvPolynomial.eval ![y 1, y 2] cR := by
    have hfR_eq : fR = eval₂ Polynomial.C (fun a : Fin 3 ↦ subY a.succ) (R_p p₀) := by
      dsimp only [fR]
      induction (R_p p₀) using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
      | mul_X p v hp => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hp]
    rw [hfR_eq]; dsimp only [cR]
    conv_lhs => rw [(R_p p₀).as_sum, eval₂_sum, Polynomial.finsetSum_coeff]
    rw [map_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [eval₂_monomial]
    have hprod : (s.prod fun a d ↦ (subY a.succ) ^ d) =
        Polynomial.C ((s.comapDomain Fin.castSucc (Set.injOn_of_injective (Fin.castSucc_injective 2))).prod
          fun a d ↦ (![y 1, y 2] : Fin 2 → K) a ^ d) * Polynomial.X ^ s 2 := by
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_three, Fin.prod_univ_two]
      simp [subY, Finsupp.comapDomain_apply, map_mul, map_pow]
    rw [hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases hs2 : s 2 = k_wit
    · simp [hs2, eval_monomial]
    · simp [hs2, Ne.symm hs2]
  have hfR_ne : fR ≠ 0 := fun h0 ↦ hcRy_ne (by rw [← hfR_kwit, h0, Polynomial.coeff_zero])
  let k₀ : ℕ := fR.support.min' (Polynomial.support_nonempty.mpr hfR_ne)
  have hk₀_le : k₀ ≤ 5 := (Finset.min'_le _ _ (Polynomial.mem_support_iff.mpr (hfR_kwit ▸ hcRy_ne))).trans hk_wit_le
  have hk₀_ne : fR.coeff k₀ ≠ 0 := Polynomial.mem_support_iff.mp (Finset.min'_mem _ _)
  have hk₀_lt : ∀ j < k₀, fR.coeff j = 0 := fun j hj ↦ by
    by_contra hne
    have hle := Finset.min'_le _ _ (Polynomial.mem_support_iff.mpr hne)
    omega
  have hfA_0 : fA.coeff 0 = MvPolynomial.eval ![y 0, y 1, y 2, 0] (allDegA Q) := by
    dsimp only [fA]; rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
    have hid : (Polynomial.evalRingHom (0 : K)).comp Polynomial.C = RingHom.id K := by ext a; simp
    rw [hid]; change MvPolynomial.eval _ (allDegA Q) = _
    refine congrArg (fun g ↦ MvPolynomial.eval g (allDegA Q)) (funext fun i ↦ ?_); fin_cases i <;> simp [subY]
  have hLHS_k0 : (fR * fA ^ 2).coeff k₀ = fR.coeff k₀ * (fA.coeff 0) ^ 2 := by
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (k₀, 0)]
    · rw [pow_two, Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, pow_two]
    · intro ab hab hne
      have hsum := Finset.mem_antidiagonal.mp hab
      have hlt : ab.1 < k₀ := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
      rw [hk₀_lt ab.1 hlt, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr (add_zero k₀)))
  have hfL_lt3 (j : ℕ) (hj : j < 3) : fL.coeff j = 0 := by
    dsimp only [fL]; conv_lhs => rw [lamPoly.as_sum, eval₂_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun s hs ↦ ?_; rw [eval₂_monomial]
    have hprod : (s.prod fun i d ↦ subY i ^ d) =
        Polynomial.C (y 0 ^ s 0 * y 1 ^ s 1 * y 2 ^ s 2) * Polynomial.X ^ s 3 := by
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_four]
      simp only [subY, map_mul, map_pow]
    rw [hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    have hs3 := hlam_deg3 s hs; rw [if_neg (by omega)]
  have hRHS_k0 : (fU * fL ^ 2).coeff k₀ = 0 := by
    rw [Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hab
    have hfL2 : (fL ^ 2).coeff ab.2 = 0 := by
      rw [pow_two, Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun cd hcd ↦ ?_
      have hsum2 := Finset.mem_antidiagonal.mp hcd
      by_cases h1 : cd.1 < 3
      · rw [hfL_lt3 cd.1 h1, zero_mul]
      · rw [hfL_lt3 cd.2 (by omega), mul_zero]
    rw [hfL2, mul_zero]
  have heq_k0 := congrArg (fun f : Polynomial K ↦ f.coeff k₀) hpoly_eq
  rw [hLHS_k0, hRHS_k0, hfA_0] at heq_k0
  exact mul_ne_zero hk₀_ne (pow_ne_zero 2 hAy_ne) heq_k0

/-- **`Btop3_eq_zero`**: for EVERY `|N| = 0` normal-form `Q`, `B_top(x₀, x₁, w₂, x₃) = 0` identically! -/
theorem Btop3_eq_zero [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hIrr : Irreducible Q) (hFS : FullSupport Q)
    (hc : Consistent5 (polyFn Q))
    (hΔ : allDegDisc Q = 0) (hreg : splitRegPoly Q ≠ 0) (hβ : allDegBeta Q = 0)
    (hnt : ∀ v : Vertex 4, v ≠ top4V → clearedGradY Q v = 0) :
    ∀ (x₀ x₁ : K) (w₂ : Pair4 → K) (x₃ : K),
      MvPolynomial.eval (prof01w2w3 x₀ x₁ w₂ (fun _ ↦ x₃)) (killVarBT top4V Q) = 0 := by
  by_cases hH3 : ∀ (x₀ : K) (w₁ : Fin 4 → K) (x₂ : K) (w₃ : Fin 4 → K),
      MvPolynomial.eval (prof0w1w2w3 x₀ w₁ (fun _ ↦ x₂) w₃) (killVarBT top4V Q) = 0
  · exact Btop3_eq_zero_of_H3 hMA hIrr hFS hc hΔ hreg hβ hnt hH3
  · push Not at hH3
    exact Btop3_eq_zero_of_not_H3 hMA hc hΔ hreg hβ hnt hH3

/-- **Complete Unconditional Closure of `|N| = 0` (`not_worldII_N0_of_isBHCCPoly`)** in ALL degrees `d ≤ 16`! -/
theorem not_worldII_N0_of_isBHCCPoly [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P)
    (hΔ : allDegDisc P = 0) (hreg : splitRegPoly P ≠ 0)
    (hN0 : ∀ n : Fin 4, clearedGradY P (lagW3 n) = 0) :
    False := by
  obtain ⟨c₀, hQ, _, hQΔ, hQreg, hQβ, _, hQnt, _⟩ := zero_N_translate_normal_form h hΔ hreg hN0
  let Q := commonTranslate c₀ P
  have hC := (allDegCandidate_of_isBHCCPoly hQ).1
  have hB3 := Btop3_eq_zero hC.multiAffine hC.irreducible hC.fullSupport hC.consistent hQΔ hQreg hQβ hQnt
  have hH1 := layer2_peel_H1_of_Btop3_zero hC.multiAffine hC.irreducible hC.fullSupport hC.consistent hQΔ hQreg hQβ hQnt hB3
  have hH2 := layer1_peel_H2 hC.multiAffine hC.consistent hQΔ hQreg hQβ hH1
  have hH3 := layer1_peel_H3 hC.multiAffine hC.irreducible hC.fullSupport hC.consistent hQΔ hQreg hQβ hH1 hH2
  exact false_of_H1_H2_H3 hC.multiAffine hC.irreducible hC.fullSupport hC.consistent hQΔ hQreg hQβ hH1 hH2 hH3

end World2N0CompleteSec

end IntegrableSystems.BHCC.GlobalO1Branch2W2
