module

public import IntegrableSystems.BHCC.GlobalO1LevelProp.FourFaceBlowup

/-!
# Unblown 5-Cube `F_w1` Cross-Kill (`Fw1CrossKill.lean`)

Zero `sorry`, zero `native_decide`, zero custom axioms!

Proves the unified 5-cube cross-kill theorem `not_omegaZeroOnPin_F_w1_pair`:
for ANY `AllDegCandidate P` and any `k₁ ≠ k₂ : Fin 5`, if:
1. `OmegaZeroOnPin P F_w1 (slotOfFace k₁ k₂)`,
2. `¬ OmegaZeroOnPin P F_w1 (slotOfFace k₂ k₁)`,
3. `∀ m ∈ Finset.univ.erase (slotOfFace k₁ k₂), ¬ OmegaZeroOnPin P F_w1 (slotOfFace (k₁.succAbove m) k₁)`, AND
4. `aeval subW1 (upperA4 (polyFn P) k₂) ≠ 0`,
then `False`!

Applying this at `(k₁, k₂) = (0, 4)` closes ALL `k_up = 0` cases (via `FourFaceK0Core`),
and applying it at `(k₁, k₂) = (2, 0)` closes ALL `k_up = 2` cases (via `FourFaceK2Core`)!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelProp

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

section Fw1CrossKill

variable {K : Type*} [fieldK : Field K]

/-- Polynomial substitution pinning ALL 5 weight-1 vertices of the 5-cube to a single free variable
`X (Sum.inr ())`, leaving weight-0, all 10 weight-2, and all 10 weight-3 vertices completely free. -/
noncomputable def subW1 : Cube.InitialVertex 4 → MvPolynomial (Cube.InitialVertex 4 ⊕ Unit) K :=
  fun w ↦ if Cube.weight w.1 = 1 then X (Sum.inr ()) else X (Sum.inl w)

/-- Pointwise evaluation corresponding to `subW1`: sets all weight-1 vertices to `x₁` and keeps others at `a`. -/
def aW1 (x₁ : K) (a : Cube.InitialData 4 K) : Cube.InitialData 4 K :=
  fun w ↦ if Cube.weight w.1 = 1 then x₁ else a w

lemma eval_aeval_subW1 (Q : MvPolynomial (Cube.InitialVertex 4) K) (x₁ : K) (a : Cube.InitialData 4 K) :
    eval (Sum.elim a (fun _ ↦ x₁)) (aeval subW1 Q) = eval (aW1 x₁ a) Q := by
  rw [eval_aeval_eq]; congr 2; funext w; unfold subW1 aW1; split_ifs <;> simp

private lemma weight_insertNth_true_eq' (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) k true v) = Cube.weight v + 1 := by
  revert k v; decide

private lemma weight_cases' (w : Vertex 5) : Cube.weight w < 4 ∨ Cube.weight w = 4 ∨ Cube.weight w = 5 := by
  revert w; decide

private lemma missCoord_insertNth_true_lagW3' (k : Fin 5) (m : Fin 4) :
    missCoord (Fin.insertNth (α := fun _ ↦ Bool) k true (lagW3 m)) = k.succAbove m := by
  revert k m; decide

private lemma degreeOf_top4V_solveWronskian_zero {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (v₀ : Vertex 4) :
    (solveWronskian P v₀).degreeOf top4V = 0 := by
  have hA0 : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_zero (hMA top4V)
  have hB0 : (topFreeB P).degreeOf top4V = 0 := by
    unfold topFreeB
    let sub0 : Vertex 4 → MvPolynomial (Vertex 4) K := Function.update X top4V (C 0)
    have hstep : ∀ S : MvPolynomial (Vertex 4) K, (aeval sub0 S).degreeOf top4V = 0 := by
      intro S; induction S using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq =>
        rw [map_add]; have := degreeOf_add_le top4V (aeval sub0 p) (aeval sub0 q); omega
      | mul_X p v hp =>
        rw [map_mul, aeval_X]
        by_cases hv : v = top4V
        · subst hv; simp [sub0]
        · rw [show sub0 v = X v by simp [sub0, hv]]
          have := degreeOf_mul_le top4V (aeval sub0 p) (X v)
          rw [degreeOf_X, ite_eq_right (Ne.symm hv)] at this; omega
    exact hstep P
  have hpd_le {Q : MvPolynomial (Vertex 4) K} (h0 : Q.degreeOf top4V = 0) :
      (pderiv v₀ Q).degreeOf top4V = 0 := by
    rw [degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; refine Finset.sup_le fun d hd ↦ ?_
    have hm : d + Finsupp.single v₀ 1 ∈ Q.support := by
      rw [mem_support_iff] at hd ⊢; rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
    have hle := (monomial_le_degreeOf top4V hm).trans h0.le
    simp only [Finsupp.add_apply] at hle; omega
  unfold solveWronskian
  have h1 := degreeOf_sub_le top4V (topFreeB P * pderiv v₀ (pderiv top4V P)) (pderiv v₀ (topFreeB P) * pderiv top4V P)
  have h2 := degreeOf_mul_le top4V (topFreeB P) (pderiv v₀ (pderiv top4V P))
  have h3 := degreeOf_mul_le top4V (pderiv v₀ (topFreeB P)) (pderiv top4V P)
  rw [hB0, hpd_le hA0] at h2; rw [hpd_le hB0, hA0] at h3; omega

lemma lower4_aW1 (x₁ : K) (a : Cube.InitialData 4 K) (r : Fin 5) :
    lower4 (aW1 x₁ a) r = pinProfile F_w1 x₁ 0 (lower4 a r) := by
  funext v; rw [pinProfile_F_w1_eq]
  by_cases hv : v = top4V
  · subst hv; simp [lower4, ext0, weight_insertNth_false_top, weight_top4V_eq]
  · have hlt : Cube.weight (Fin.insertNth r false v) < 4 := weight_insertNth_false_lt r v hv
    by_cases hw1 : Cube.weight v = 1 <;>
      simp [lower4, ext0, aW1, weight_insertNth_false_eq, hw1]

include fieldK in
lemma aW1_update_of_weight_ne_one (x₁ : K) (a : Cube.InitialData 4 K) (w₀ : Cube.InitialVertex 4)
    (hw : Cube.weight w₀.1 ≠ 1) (t : K) :
    Function.update (aW1 x₁ a) w₀ t = aW1 x₁ (Function.update a w₀ t) := by
  funext w; by_cases hww : w = w₀
  · subst hww; simp [aW1, hw]
  · rw [Function.update_of_ne hww]; unfold aW1; split_ifs with h1
    · rfl
    · exact (Function.update_of_ne hww t a).symm

private lemma exists_initialData_lower4_eq (r : Fin 5) (f : Vertex 4 → K) :
    ∃ a : Cube.InitialData 4 K, ∀ v : Vertex 4, v ≠ top4V → lower4 a r v = f v := by
  refine ⟨fun w ↦ if w.1 r = false then f (Fin.removeNth (α := fun _ ↦ Bool) r w.1) else 0, fun v hv ↦ ?_⟩
  have hlt : Cube.weight (Fin.insertNth r false v) < 4 := weight_insertNth_false_lt r v hv
  simp only [lower4, ext0, hlt, ↓reduceDIte]
  rw [Fin.insertNth_apply_same (α := fun _ ↦ Bool) r false v, ite_eq_left rfl,
      Fin.removeNth_insertNth (α := fun _ ↦ Bool) r false v]

lemma aeval_subW1_lowerOmega_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {j r : Fin 5} (hjr : j ≠ r)
    (hnotOm : ¬ OmegaZeroOnPin P F_w1 (slotOfFace r j)) :
    aeval (subW1 (K := K)) (lowerOmega P j r) ≠ 0 := by
  have _ := hjr
  intro h0; apply hnotOm; intro x₁ x₂ f
  obtain ⟨a, ha⟩ := exists_initialData_lower4_eq r f
  have hlow_eq : lower4 (aW1 x₁ a) r = Function.update (pinProfile F_w1 x₁ x₂ f) top4V 0 := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp [lower4, ext0, weight_insertNth_false_top]
    · rw [Function.update_of_ne hv, lower4_aW1, pinProfile_F_w1_eq, pinProfile_F_w1_eq, ha v hv]
  have hev := congrArg (eval (Sum.elim a (fun _ ↦ x₁))) h0
  rw [map_zero, eval_aeval_subW1, eval_lowerOmega, hlow_eq] at hev
  rwa [eval_update_of_degreeOf_zero' (degreeOf_top4V_solveWronskian_zero hMA _)] at hev

lemma aeval_subW1_lowerA4_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {m : Fin 4} (hnotOm : ¬ OmegaZeroOnPin P F_w1 m) (r : Fin 5) :
    aeval (subW1 (K := K)) (lowerA4 (polyFn P) r) ≠ 0 := by
  intro h0; apply hnotOm; intro x₁ x₂ f
  have hA0 : ∀ y : Vertex 4 → K, (∀ v, Cube.weight v = 1 → y v = x₁) → eval y (pderiv top4V P) = 0 := by
    intro y hy
    obtain ⟨a, ha⟩ := exists_initialData_lower4_eq r y
    have hlow_eq : lower4 (aW1 x₁ a) r = Function.update y top4V 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [lower4, ext0, weight_insertNth_false_top]
      · rw [Function.update_of_ne hv, lower4_aW1, pinProfile_F_w1_eq, ha v hv]
        split_ifs with h1
        · exact (hy v h1).symm
        · rfl
    have hev := congrArg (eval (Sum.elim a (fun _ ↦ x₁))) h0
    rw [map_zero, eval_aeval_subW1, eval_lowerA4_eq_pderiv hMA, hlow_eq] at hev
    rwa [eval_update_of_degreeOf_zero' (degreeOf_pderiv_self_zero (hMA top4V))] at hev
  have hA1 : eval (pinProfile F_w1 x₁ x₂ f) (pderiv top4V P) = 0 :=
    hA0 _ fun v hv ↦ by rw [pinProfile_F_w1_eq, ite_eq_left hv]
  have hAp : eval (pinProfile F_w1 x₁ x₂ f) (pderiv (lagW3 m) (pderiv top4V P)) = 0 := by
    have h1 := eval_update_of_degreeOf_le_one (isMultiAffine_pderiv_top4V hMA (lagW3 m)) (pinProfile F_w1 x₁ x₂ f) 1
    have hu (c : K) : eval (Function.update (pinProfile F_w1 x₁ x₂ f) (lagW3 m) c) (pderiv top4V P) = 0 :=
      hA0 _ fun v hv ↦ by
        have hne : v ≠ lagW3 m := fun hm ↦ by rw [hm, weight_lagW3_eq] at hv; omega
        rw [Function.update_of_ne hne, pinProfile_F_w1_eq, ite_eq_left hv]
    rw [hu 1, hu 0] at h1; linear_combination -h1
  unfold solveWronskian; simp only [map_sub, map_mul, hA1, hAp, mul_zero, sub_self]

private lemma upperInit5_weight_ne_one_of_weight_pos (k₁ : Fin 5) (v : Vertex 4)
    (hv : Cube.weight v < 3) (hpos : Cube.weight v ≠ 0) :
    Cube.weight (upperInit5 k₁ v hv).1 ≠ 1 := by
  have hw := weight_insertNth_true_eq' k₁ v
  change Cube.weight (Fin.insertNth k₁ true v) ≠ 1; omega

private lemma upperInit5_injective (k₁ : Fin 5) {v₁ v₂ : Vertex 4}
    (h₁ : Cube.weight v₁ < 3) (h₂ : Cube.weight v₂ < 3)
    (heq : upperInit5 k₁ v₁ h₁ = upperInit5 k₁ v₂ h₂) : v₁ = v₂ := by
  have h1 := congrArg Subtype.val heq
  change Fin.insertNth (α := fun _ ↦ Bool) k₁ true v₁ = Fin.insertNth (α := fun _ ↦ Bool) k₁ true v₂ at h1
  have := congrArg (Fin.removeNth (α := fun _ ↦ Bool) k₁) h1
  rwa [Fin.removeNth_insertNth, Fin.removeNth_insertNth] at this

lemma aeval_subW1_upperW_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {k₁ k₂ : Fin 5} (hne : k₁ ≠ k₂)
    (hOm_priv : ∀ m ∈ Finset.univ.erase (slotOfFace k₁ k₂),
      ¬ OmegaZeroOnPin P F_w1 (slotOfFace (k₁.succAbove m) k₁)) :
    aeval (subW1 (K := K)) (upperW (polyFn P) k₁ k₂) ≠ 0 := by
  classical
  have hMA := h.multiAffine
  set v₀ := lagW3 (slotOfFace k₁ k₂)
  set remW3 : Finset (Fin 4) := Finset.univ.erase (slotOfFace k₁ k₂)
  -- `W_empty ≠ 0` on `∅` by `not_omegaZeroOnPin_empty`!
  have hnot_empty : ¬ OmegaZeroOnPin P ∅ (slotOfFace k₁ k₂) :=
    not_omegaZeroOnPin_empty h.irreducible h.fullSupport hMA (slotOfFace k₁ k₂)
  unfold OmegaZeroOnPin at hnot_empty; push Not at hnot_empty
  obtain ⟨_, _, f₀, hf₀⟩ := hnot_empty
  rw [pinProfile_empty] at hf₀
  set z₀ : Fin 4 → K := fun m ↦ f₀ (lagW3 m)
  -- Build polynomial `U_poly` in `Cube.InitialVertex 4 ⊕ Unit` evaluating `solveWronskian P v₀` on `upper_{k₁}` with `z₀`!
  let subU : Vertex 4 → MvPolynomial (Cube.InitialVertex 4 ⊕ Unit) K := fun v ↦
    if hv : Cube.weight v < 3 then subW1 (upperInit5 k₁ v hv)
    else if Cube.weight v = 3 then C (z₀ (lagW3Idx v))
    else 0
  let U_poly : MvPolynomial (Cube.InitialVertex 4 ⊕ Unit) K := aeval subU (solveWronskian P v₀)
  have hU_poly_ne : U_poly ≠ 0 := by
    let x₁_0 : K := f₀ (fun _ ↦ false)
    let a_0 : Cube.InitialData 4 K := fun w ↦
      if hpos : Cube.weight w.1 ≠ 0 ∧ w.1 k₁ = true then
        f₀ (Fin.removeNth (α := fun _ ↦ Bool) k₁ w.1)
      else 0
    intro h0
    have hev := congrArg (eval (Sum.elim a_0 (fun _ ↦ x₁_0))) h0
    rw [map_zero] at hev; dsimp only [U_poly] at hev; rw [eval_aeval_eq] at hev
    have hprof : (fun v ↦ eval (Sum.elim a_0 (fun _ ↦ x₁_0)) (subU v)) = Function.update f₀ top4V 0 := by
      funext v; by_cases hv : Cube.weight v < 3
      · have hneT : v ≠ top4V := fun hT ↦ by rw [hT, weight_top4V_eq] at hv; omega
        rw [Function.update_of_ne hneT]; dsimp only [subU]; rw [dite_eq_left hv]
        by_cases h0' : Cube.weight v = 0
        · have hv0 : v = fun _ ↦ false := eq_bot4V_of_weight_zero v h0'
          subst hv0
          have hw1 : Cube.weight (upperInit5 k₁ (fun _ ↦ false) hv).1 = 1 := by
            change Cube.weight (Fin.insertNth k₁ true (fun _ ↦ false)) = 1
            rw [weight_insertNth_true_eq', h0']
          simp [subW1, hw1, x₁_0]
        · have hwne1 := upperInit5_weight_ne_one_of_weight_pos k₁ v hv h0'
          have hwne0 : Cube.weight (upperInit5 k₁ v hv).1 ≠ 0 := by
            change Cube.weight (Fin.insertNth k₁ true v) ≠ 0
            rw [weight_insertNth_true_eq']; omega
          have hbit : (upperInit5 k₁ v hv).1 k₁ = true :=
            Fin.insertNth_apply_same (α := fun _ ↦ Bool) k₁ true v
          have hrem : Fin.removeNth (α := fun _ ↦ Bool) k₁ (upperInit5 k₁ v hv).1 = v :=
            Fin.removeNth_insertNth (α := fun _ ↦ Bool) k₁ true v
          simp [subW1, hwne1, a_0, hwne0, hbit, hrem]
      · dsimp only [subU]; rw [dite_eq_right hv]
        by_cases h3 : Cube.weight v = 3
        · have hneT : v ≠ top4V := fun hT ↦ by rw [hT, weight_top4V_eq] at h3; omega
          rw [Function.update_of_ne hneT, ite_eq_left h3, eval_C]
          dsimp only [z₀]; rw [lagW3_lagW3Idx h3]
        · have hle := Cube.CountingCompletion.weight_le v
          have h4 : Cube.weight v = 4 := by omega
          have hT : v = top4V := (weight_eq_four_iff v).mp h4
          subst hT; simp [h3]
    rw [hprof, eval_update_of_degreeOf_zero' (degreeOf_top4V_solveWronskian_zero hMA v₀)] at hev
    exact hf₀ hev
  -- Combine `U_poly ≠ 0` with `∏ m ∈ remW3, aeval subW1 (lowerOmega P k₁ (k₁.succAbove m)) ≠ 0`!
  have hprod_ne : U_poly * ∏ m ∈ remW3, aeval (subW1 (K := K)) (lowerOmega P k₁ (k₁.succAbove m)) ≠ 0 :=
    mul_ne_zero hU_poly_ne (Finset.prod_ne_zero_iff.mpr fun m hm ↦
      aeval_subW1_lowerOmega_ne_zero hMA (Fin.succAbove_ne k₁ m).symm (hOm_priv m hm))
  obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
  rw [map_mul, map_prod] at hg
  set a₀ : Cube.InitialData 4 K := g ∘ Sum.inl
  set x₁ : K := g (Sum.inr ())
  have hg_eq : g = Sum.elim a₀ (fun _ ↦ x₁) := by
    funext x; rcases x with w | u; rfl; cases u; rfl
  rw [hg_eq] at hg
  have hU_ev : eval (fun v ↦ if hv : Cube.weight v < 3 then aW1 x₁ a₀ (upperInit5 k₁ v hv)
      else if Cube.weight v = 3 then z₀ (lagW3Idx v) else 0) (solveWronskian P v₀) ≠ 0 := by
    have h1 := left_ne_zero_of_mul hg
    dsimp only [U_poly] at h1; rw [eval_aeval_eq] at h1
    have hfun : (fun v ↦ eval (Sum.elim a₀ (fun _ ↦ x₁)) (subU v)) =
        (fun v ↦ if hv : Cube.weight v < 3 then aW1 x₁ a₀ (upperInit5 k₁ v hv)
          else if Cube.weight v = 3 then z₀ (lagW3Idx v) else 0) := by
      funext v; dsimp only [subU]; split_ifs with hv h3
      · unfold subW1 aW1; split_ifs <;> simp
      · simp
      · simp
    rwa [hfun] at h1
  have hOm_ev (m : Fin 4) (hm : m ∈ remW3) : eval (aW1 x₁ a₀) (lowerOmega P k₁ (k₁.succAbove m)) ≠ 0 := by
    have h1 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hg) m hm
    rwa [eval_aeval_subW1] at h1
  obtain ⟨a, ha_agree, ha_W⟩ := exists_upperW_ne_zero_updating_private_edges hMA hne (aW1 x₁ a₀) ⟨z₀, hU_ev⟩ hOm_ev
  have ha_w1 : a = aW1 x₁ a := by
    funext w; unfold aW1; split_ifs with h1
    · have hne_priv : ∀ m ∈ remW3, w ≠ wEdge5 k₁ (k₁.succAbove m) (Fin.succAbove_ne k₁ m).symm := fun m _ hEq ↦ by
        rw [hEq, weight_wEdge5_eq] at h1; omega
      rw [ha_agree w hne_priv]; simp [aW1, h1]
    · rfl
  intro h0
  have hev := congrArg (eval (Sum.elim a (fun _ ↦ x₁))) h0
  rw [map_zero, eval_aeval_subW1, ← ha_w1] at hev
  exact ha_W hev

/-- **THE MASTER UNBLOWN 5-CUBE `F_w1` CROSS-KILL (`not_omegaZeroOnPin_F_w1_pair`)**:
For any `AllDegCandidate P` and any `k₁ ≠ k₂ : Fin 5`, if:
- `OmegaZeroOnPin P F_w1 (slotOfFace k₁ k₂)`,
- `¬ OmegaZeroOnPin P F_w1 (slotOfFace k₂ k₁)`,
- `∀ m ∈ Finset.univ.erase (slotOfFace k₁ k₂), ¬ OmegaZeroOnPin P F_w1 (slotOfFace (k₁.succAbove m) k₁)`, AND
- `aeval subW1 (upperA4 (polyFn P) k₂) ≠ 0`,
then `False`! -/
theorem not_omegaZeroOnPin_F_w1_pair [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {k₁ k₂ : Fin 5} (hne : k₁ ≠ k₂)
    (hOm_drop : OmegaZeroOnPin P F_w1 (slotOfFace k₁ k₂))
    (hOm_vary : ¬ OmegaZeroOnPin P F_w1 (slotOfFace k₂ k₁))
    (hOm_priv : ∀ m ∈ Finset.univ.erase (slotOfFace k₁ k₂),
      ¬ OmegaZeroOnPin P F_w1 (slotOfFace (k₁.succAbove m) k₁))
    (hUA_ne : aeval (subW1 (K := K)) (upperA4 (polyFn P) k₂) ≠ 0) : False := by
  classical
  have hMA := h.multiAffine
  have hQ := multiAffine4_polyFn hMA
  have hUW_ne := aeval_subW1_upperW_ne_zero h hne hOm_priv
  have hOm12_ne := aeval_subW1_lowerOmega_ne_zero hMA hne hOm_vary
  have hLA_ne (r : Fin 5) : aeval (subW1 (K := K)) (lowerA4 (polyFn P) r) ≠ 0 :=
    aeval_subW1_lowerA4_ne_zero hMA hOm_vary r
  have hbig_ne :
      aeval (subW1 (K := K)) (upperW (polyFn P) k₁ k₂) *
      aeval (subW1 (K := K)) (upperA4 (polyFn P) k₂) *
      aeval (subW1 (K := K)) (lowerOmega P k₁ k₂) *
      ∏ r : Fin 5, aeval (subW1 (K := K)) (lowerA4 (polyFn P) r) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hUW_ne hUA_ne) hOm12_ne)
      (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hLA_ne r)
  obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr hbig_ne
  simp only [map_mul, map_prod] at hg
  set a₀ : Cube.InitialData 4 K := g ∘ Sum.inl
  set x₁ : K := g (Sum.inr ())
  have hg_eq : g = Sum.elim a₀ (fun _ ↦ x₁) := by
    funext x; rcases x with w | u; rfl; cases u; rfl
  rw [hg_eq] at hg
  simp only [eval_aeval_subW1] at hg
  set a := aW1 x₁ a₀
  have hUW_a : eval a (upperW (polyFn P) k₁ k₂) ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hg))
  have hUA_a : eval a (upperA4 (polyFn P) k₂) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hg))
  have hOm12_a : eval a (lowerOmega P k₁ k₂) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hg)
  have hLA_a (r : Fin 5) : eval a (lowerA4 (polyFn P) r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hg) r (Finset.mem_univ r)
  -- Vary `e := wEdge5 k₁ k₂ hne` (`weight = 3`)!
  set e := wEdge5 k₁ k₂ hne
  have he_wt : Cube.weight e.1 ≠ 1 := by rw [weight_wEdge5_eq]; omega
  -- Define univariate polynomials in `t` for `lowerA4 k₁` and `lowerA4 k₂` along `Function.update a e t`:
  let subT : Cube.InitialVertex 4 → Polynomial K := fun w ↦ if w = e then Polynomial.X else Polynomial.C (a w)
  let pA1 : Polynomial K := aeval subT (lowerA4 (polyFn P) k₁)
  let pA2 : Polynomial K := aeval subT (lowerA4 (polyFn P) k₂)
  have hsubT_ev (Q : MvPolynomial (Cube.InitialVertex 4) K) (t : K) :
      (aeval subT Q).eval t = eval (Function.update a e t) Q := by
    change (Polynomial.evalRingHom t) (eval₂ Polynomial.C subT Q) = _
    rw [MvPolynomial.eval₂_comp_left]; congr 1
    · ext x; simp
    · funext w; dsimp only [subT]; by_cases hw : w = e <;> simp [hw]
  have hpA1_ne : pA1 ≠ 0 := fun h0 ↦ hLA_a k₁ (by
    have := congrArg (Polynomial.eval (a e)) h0
    rw [Polynomial.eval_zero, hsubT_ev, Function.update_eq_self] at this; exact this)
  have hpA2_ne : pA2 ≠ 0 := fun h0 ↦ hLA_a k₂ (by
    have := congrArg (Polynomial.eval (a e)) h0
    rw [Polynomial.eval_zero, hsubT_ev, Function.update_eq_self] at this; exact this)
  -- Helper: `lower4 (Function.update a e t) r = lower4 a r` for `r ∉ {k₁, k₂}`!
  have hlow_other (t : K) (r : Fin 5) (hr1 : r ≠ k₁) (hr2 : r ≠ k₂) :
      lower4 (Function.update a e t) r = lower4 a r := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp [lower4, ext0, weight_insertNth_false_top]
    · simp only [lower4, ext0, weight_insertNth_false_lt r v hv, ↓reduceDIte]
      exact Function.update_of_ne (wEdge5_ne_lowerInit_of_ne hne hr1 hr2 v hv) t a
  have he_symm : e = wEdge5 k₂ k₁ hne.symm := Subtype.ext (by
    funext i; dsimp only [e, wEdge5]; by_cases h1 : i = k₁ <;> by_cases h2 : i = k₂ <;> simp [h1, h2])
  -- Helper: `z_{k₁}(a_t) = z_{k₁}(a)` whenever `pA1.eval t ≠ 0` (by `hOm_drop : OmegaZeroOnPin P F_w1 (slotOfFace k₁ k₂)`)!
  have hz1_const (t : K) (ht1 : eval (Function.update a e t) (lowerA4 (polyFn P) k₁) ≠ 0) :
      eval (Function.update a e t) (lowerB4 (polyFn P) k₁) * eval a (lowerA4 (polyFn P) k₁) =
        eval a (lowerB4 (polyFn P) k₁) * eval (Function.update a e t) (lowerA4 (polyFn P) k₁) := by
    rw [eval_lowerA4_eq_pderiv hMA, eval_lowerA4_eq_pderiv hMA,
        eval_lowerB4_eq_topFreeB hMA, eval_lowerB4_eq_topFreeB hMA]
    have hupd : lower4 (Function.update a e t) k₁ =
        Function.update (lower4 a k₁) (lagW3 (slotOfFace k₁ k₂)) t := by
      rw [he_symm]; exact lower4_update_wEdge5 hne.symm a t
    rw [hupd]
    set f1 := lower4 a k₁; set m1 := slotOfFace k₁ k₂
    have hW0 : eval f1 (solveWronskian P (lagW3 m1)) = 0 := by
      have hf1_eq : f1 = pinProfile F_w1 x₁ 0 (lower4 a₀ k₁) := lower4_aW1 x₁ a₀ k₁
      rw [hf1_eq]; exact hOm_drop x₁ 0 (lower4 a₀ k₁)
    have hB1 := eval_update_of_degreeOf_le_one (isMultiAffine_topFreeB hMA (lagW3 m1)) f1 t
    have hB0 := eval_update_of_degreeOf_le_one (isMultiAffine_topFreeB hMA (lagW3 m1)) f1 (f1 (lagW3 m1))
    rw [Function.update_eq_self] at hB0
    have hA1 := eval_update_of_degreeOf_le_one (isMultiAffine_pderiv_top4V hMA (lagW3 m1)) f1 t
    have hA0 := eval_update_of_degreeOf_le_one (isMultiAffine_pderiv_top4V hMA (lagW3 m1)) f1 (f1 (lagW3 m1))
    rw [Function.update_eq_self] at hA0
    unfold solveWronskian at hW0; simp only [map_sub, map_mul] at hW0
    linear_combination eval f1 (pderiv top4V P) * (hB1 - hB0) - eval f1 (topFreeB P) * (hA1 - hA0) -
      (t - f1 (lagW3 m1)) * hW0
  -- Helper: `upper4 (polyFn P) (Function.update a e t) k₂ = upper4 (polyFn P) a k₂`!
  have hup2_const (t : K) (ht1 : eval (Function.update a e t) (lowerA4 (polyFn P) k₁) ≠ 0) :
      upper4 (polyFn P) (Function.update a e t) k₂ = upper4 (polyFn P) a k₂ := by
    funext v; unfold upper4 ext1
    by_cases hlt : Cube.weight (Fin.insertNth k₂ true v) < 4
    · rw [dite_eq_left hlt, dite_eq_left hlt]
      have hne_e : (⟨Fin.insertNth k₂ true v, hlt⟩ : Cube.InitialVertex 4) ≠ e := by
        rw [he_symm]; exact wEdge5_ne_upperInit hne.symm v hlt
      exact Function.update_of_ne hne_e t a
    · rw [dite_eq_right hlt, dite_eq_right hlt]
      by_cases h4 : Cube.weight (Fin.insertNth k₂ true v) = 4
      · rw [ite_eq_left h4, ite_eq_left h4]
        set r := missCoord (Fin.insertNth k₂ true v)
        have hr_ne2 : r ≠ k₂ := by
          have hv3 : Cube.weight v = 3 := by have := weight_insertNth_true_eq' k₂ v; omega
          have hveq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx hv3).symm
          have hmiss : r = k₂.succAbove (lagW3Idx v) := by
            dsimp only [r]; conv_lhs => rw [hveq]; exact missCoord_insertNth_true_lagW3' k₂ (lagW3Idx v)
          rw [hmiss]; exact Fin.succAbove_ne k₂ _
        by_cases hr1 : r = k₁
        · rw [hr1]
          unfold lowerVal4 solve4
          have hs_eq (b : Cube.InitialData 4 K) : slope4 (polyFn P) (lower4 b k₁) = eval b (lowerA4 (polyFn P) k₁) := by
            rw [eval_lowerA4_eq_pderiv hMA]; unfold slope4 polyFn
            have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 b k₁) 1
            rw [lower4_update_top] at h1 ⊢; linear_combination h1
          have hp_eq (b : Cube.InitialData 4 K) :
              polyFn P (Function.update (lower4 b k₁) top4V 0) = eval b (lowerB4 (polyFn P) k₁) := by
            rw [eval_lowerB4_eq_topFreeB hMA, eval_topFreeB]; rfl
          rw [hs_eq, hs_eq, hp_eq, hp_eq]
          have hc := hz1_const t ht1
          field_simp [ht1, hLA_a k₁]; linear_combination -hc
        · unfold lowerVal4; rw [hlow_other t r hr1 hr_ne2]
      · rw [ite_eq_right h4, ite_eq_right h4]
  -- Helper: `eval a_t (upperA4 k₁)` and `eval a_t (upperB4 k₁)` via `upperA4_split_edge` / `upperB4_split_edge`,
  -- noting that `upperA0/A1/B0/B1 k₁ k₂` are invariant under updating `e`!
  have hup01_inv (t : K) :
      eval (Function.update a e t) (upperA0 (polyFn P) k₁ k₂) = eval a (upperA0 (polyFn P) k₁ k₂) ∧
      eval (Function.update a e t) (upperA1 (polyFn P) k₁ k₂) = eval a (upperA1 (polyFn P) k₁ k₂) ∧
      eval (Function.update a e t) (upperB0 (polyFn P) k₁ k₂) = eval a (upperB0 (polyFn P) k₁ k₂) ∧
      eval (Function.update a e t) (upperB1 (polyFn P) k₁ k₂) = eval a (upperB1 (polyFn P) k₁ k₂) := by
    have hN (c : MvPolynomial (Cube.InitialVertex 4) K) (hc : eval (Function.update a e t) c = eval a c)
        (v : Vertex 4) (hv : v ≠ lagW3 (slotOfFace k₁ k₂)) :
        eval (Function.update a e t) (upperN4 (polyFn P) c k₁ v) = eval a (upperN4 (polyFn P) c k₁ v) := by
      unfold upperN4
      rcases weight_cases' (Fin.insertNth k₁ true v) with hw3 | hw4 | hw5
      · simp only [hw3, ↓reduceDIte, eval_X]; exact Function.update_of_ne (wEdge5_ne_upperInit hne v hw3) t a
      · simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, map_neg]
        have hv3 : Cube.weight v = 3 := by have := weight_insertNth_true_eq' k₁ v; omega
        have hmiss : missCoord (Fin.insertNth k₁ true v) = k₁.succAbove (lagW3Idx v) := by
          have hveq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx hv3).symm
          conv_lhs => rw [hveq]; exact missCoord_insertNth_true_lagW3' k₁ (lagW3Idx v)
        have hne2 : missCoord (Fin.insertNth k₁ true v) ≠ k₂ := by
          rw [hmiss]; intro hEq; apply hv
          have : lagW3Idx v = slotOfFace k₁ k₂ := by
            have := congrArg (slotOfFace k₁) hEq; rwa [slotOfFace_succAbove'] at this
          rw [← this, lagW3_lagW3Idx hv3]
        have hne1 : missCoord (Fin.insertNth k₁ true v) ≠ k₁ := by rw [hmiss]; exact Fin.succAbove_ne k₁ _
        rw [eval_lowerB4_eq_topFreeB hMA, eval_lowerB4_eq_topFreeB hMA, hlow_other t _ hne1 hne2]
      · simp only [hw5, show ¬ (5 < 4) by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceDIte, ↓reduceIte]; exact hc
    have hD (c : MvPolynomial (Cube.InitialVertex 4) K) (hc : eval (Function.update a e t) c = eval a c)
        (v : Vertex 4) (hv : v ≠ lagW3 (slotOfFace k₁ k₂)) :
        eval (Function.update a e t) (upperD4 (polyFn P) c k₁ v) = eval a (upperD4 (polyFn P) c k₁ v) := by
      unfold upperD4
      rcases weight_cases' (Fin.insertNth k₁ true v) with hw3 | hw4 | hw5
      · simp only [hw3, ↓reduceIte, map_one]
      · simp only [hw4, lt_irrefl, ↓reduceIte]
        have hv3 : Cube.weight v = 3 := by have := weight_insertNth_true_eq' k₁ v; omega
        have hmiss : missCoord (Fin.insertNth k₁ true v) = k₁.succAbove (lagW3Idx v) := by
          have hveq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx hv3).symm
          conv_lhs => rw [hveq]; exact missCoord_insertNth_true_lagW3' k₁ (lagW3Idx v)
        have hne2 : missCoord (Fin.insertNth k₁ true v) ≠ k₂ := by
          rw [hmiss]; intro hEq; apply hv
          have : lagW3Idx v = slotOfFace k₁ k₂ := by
            have := congrArg (slotOfFace k₁) hEq; rwa [slotOfFace_succAbove'] at this
          rw [← this, lagW3_lagW3Idx hv3]
        have hne1 : missCoord (Fin.insertNth k₁ true v) ≠ k₁ := by rw [hmiss]; exact Fin.succAbove_ne k₁ _
        rw [eval_lowerA4_eq_pderiv hMA, eval_lowerA4_eq_pderiv hMA, hlow_other t _ hne1 hne2]
      · simp only [hw5, show ¬ (5 < 4) by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceIte]; exact hc
    have hupdN (c : MvPolynomial (Cube.InitialVertex 4) K) (hc : eval (Function.update a e t) c = eval a c)
        (b : MvPolynomial (Cube.InitialVertex 4) K) (hb : eval (Function.update a e t) b = eval a b) :
        (fun v ↦ eval (Function.update a e t) (Function.update (upperN4 (polyFn P) c k₁) (lagW3 (slotOfFace k₁ k₂)) b v)) =
        (fun v ↦ eval a (Function.update (upperN4 (polyFn P) c k₁) (lagW3 (slotOfFace k₁ k₂)) b v)) := by
      funext v; by_cases hv : v = lagW3 (slotOfFace k₁ k₂)
      · subst hv; simpa using hb
      · simp only [Function.update_of_ne hv]; exact hN c hc v hv
    have hupdD (c : MvPolynomial (Cube.InitialVertex 4) K) (hc : eval (Function.update a e t) c = eval a c)
        (b : MvPolynomial (Cube.InitialVertex 4) K) (hb : eval (Function.update a e t) b = eval a b) :
        (fun v ↦ eval (Function.update a e t) (Function.update (upperD4 (polyFn P) c k₁) (lagW3 (slotOfFace k₁ k₂)) b v)) =
        (fun v ↦ eval a (Function.update (upperD4 (polyFn P) c k₁) (lagW3 (slotOfFace k₁ k₂)) b v)) := by
      funext v; by_cases hv : v = lagW3 (slotOfFace k₁ k₂)
      · subst hv; simpa using hb
      · simp only [Function.update_of_ne hv]; exact hD c hc v hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [upperA0]; rw [eval_homog4, eval_homog4, hupdN 1 (by simp) 0 (by simp), hupdD 0 (by simp) 1 (by simp)]
    · dsimp only [upperA1]; rw [eval_homog4, eval_homog4, hupdN 1 (by simp) 1 (by simp), hupdD 0 (by simp) 0 (by simp)]
    · dsimp only [upperB0]; rw [eval_homog4, eval_homog4, hupdN 0 (by simp) 0 (by simp), hupdD 1 (by simp) 1 (by simp)]
    · dsimp only [upperB1]; rw [eval_homog4, eval_homog4, hupdN 0 (by simp) 1 (by simp), hupdD 1 (by simp) 0 (by simp)]
  -- For any `t` with `pA1.eval t ≠ 0 ∧ pA2.eval t ≠ 0`, `crossPoly4 = 0` gives:
  -- `(B0 * A2(t) - B1 * B2(t)) * A_up2 = (A0 * A2(t) - A1 * B2(t)) * B_up2`!
  set A0 := eval a (upperA0 (polyFn P) k₁ k₂)
  set A1 := eval a (upperA1 (polyFn P) k₁ k₂)
  set B0 := eval a (upperB0 (polyFn P) k₁ k₂)
  set B1 := eval a (upperB1 (polyFn P) k₁ k₂)
  set A_up2 := eval (upper4 (polyFn P) a k₂) (pderiv top4V P)
  set B_up2 := polyFn P (upper4 (polyFn P) a k₂)
  have hsu_eq : slope4 (polyFn P) (upper4 (polyFn P) a k₂) = A_up2 := by
    have h0 : Function.update (upper4 (polyFn P) a k₂) top4V 0 = upper4 (polyFn P) a k₂ := by
      funext u; by_cases hu : u = top4V
      · subst hu
        have hwt5 : Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) k₂ true top4V) = 5 := by
          rw [weight_insertNth_true_eq', weight_top4V_eq]
        simp [upper4, ext1, hwt5]
      · simp [hu]
    have hu := eval_update_of_degreeOf_le_one (hMA top4V) (upper4 (polyFn P) a k₂) 1
    rw [h0] at hu
    change eval (Function.update (upper4 (polyFn P) a k₂) top4V 1) P -
      eval (Function.update (upper4 (polyFn P) a k₂) top4V 0) P = A_up2
    rw [h0]; dsimp only [A_up2]; linear_combination hu
  have hA_up2_ne : A_up2 ≠ 0 := by
    have hslope_ne (r : Fin 5) : slope4 (polyFn P) (lower4 a r) ≠ 0 := by
      have h1 := hLA_a r; rw [eval_lowerA4_eq_pderiv hMA] at h1
      have hs : slope4 (polyFn P) (lower4 a r) = eval (lower4 a r) (pderiv top4V P) := by
        unfold slope4 polyFn
        have hu := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 a r) 1
        rw [lower4_update_top] at hu ⊢; linear_combination hu
      rwa [hs]
    have hsc := upperScale4_ne_zero hQ a hslope_ne k₂
    have hev := eval_upperA4 hQ a hslope_ne k₂
    rw [hev, hsu_eq] at hUA_a; exact right_ne_zero_of_mul hUA_a
  have hcross_t (t : K) (ht1 : pA1.eval t ≠ 0) (ht2 : pA2.eval t ≠ 0) :
      (B0 * eval (Function.update a e t) (lowerA4 (polyFn P) k₂) -
        B1 * eval (Function.update a e t) (lowerB4 (polyFn P) k₂)) * A_up2 =
      (A0 * eval (Function.update a e t) (lowerA4 (polyFn P) k₂) -
        A1 * eval (Function.update a e t) (lowerB4 (polyFn P) k₂)) * B_up2 := by
    rw [hsubT_ev] at ht1 ht2
    have hslope_ne (r : Fin 5) : slope4 (polyFn P) (lower4 (Function.update a e t) r) ≠ 0 := by
      have hs : slope4 (polyFn P) (lower4 (Function.update a e t) r) =
          eval (Function.update a e t) (lowerA4 (polyFn P) r) := by
        rw [eval_lowerA4_eq_pderiv hMA]; unfold slope4 polyFn
        have hu := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 (Function.update a e t) r) 1
        rw [lower4_update_top] at hu ⊢; linear_combination hu
      rw [hs]
      by_cases hr1 : r = k₁
      · subst hr1; exact ht1
      · by_cases hr2 : r = k₂
        · subst hr2; exact ht2
        · rw [eval_lowerA4_eq_pderiv hMA, hlow_other t r hr1 hr2, ← eval_lowerA4_eq_pderiv hMA]; exact hLA_a r
    have hcr := congrArg (eval (Function.update a e t)) (crossPoly4_eq_zero_of_consistent5 hQ h.consistent k₁ k₂)
    rw [map_zero] at hcr; dsimp only [crossPoly4] at hcr; rw [map_sub, map_mul, map_mul] at hcr
    rw [eval_upperA4 hQ _ hslope_ne k₂, eval_upperB4 hQ _ hslope_ne k₂, hup2_const t ht1] at hcr
    have hsc2 := upperScale4_ne_zero hQ (Function.update a e t) hslope_ne k₂
    rw [hsu_eq] at hcr
    have hA_sp := congrArg (eval (Function.update a e t)) (upperA4_split_edge (polyFn P) hne)
    have hB_sp := congrArg (eval (Function.update a e t)) (upperB4_split_edge (polyFn P) hne)
    simp only [map_sub, map_mul] at hA_sp hB_sp
    obtain ⟨hA0i, hA1i, hB0i, hB1i⟩ := hup01_inv t
    rw [hA0i, hA1i] at hA_sp; rw [hB0i, hB1i] at hB_sp
    rw [hA_sp, hB_sp] at hcr
    have hmul : upperScale4 (polyFn P) (Function.update a e t) k₂ *
        ((B0 * eval (Function.update a e t) (lowerA4 (polyFn P) k₂) -
            B1 * eval (Function.update a e t) (lowerB4 (polyFn P) k₂)) * A_up2 -
         (A0 * eval (Function.update a e t) (lowerA4 (polyFn P) k₂) -
            A1 * eval (Function.update a e t) (lowerB4 (polyFn P) k₂)) * B_up2) = 0 := by
      linear_combination hcr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsc2)
  -- Pick TWO distinct `t₁, t₂` avoiding `pA1.roots ∪ pA2.roots`!
  let bad : Finset K := pA1.roots.toFinset ∪ pA2.roots.toFinset
  have hinf : Set.Infinite {t : K | t ∉ bad} :=
    (Set.infinite_univ.sdiff bad.finite_toSet).mono fun t ht ↦ by simpa using ht
  obtain ⟨t₁, ht₁⟩ := hinf.nonempty
  obtain ⟨t₂, ht₂, ht₂_ne⟩ := (hinf.sdiff (Set.finite_singleton t₁)).nonempty
  have hok (t : K) (ht : t ∉ bad) : pA1.eval t ≠ 0 ∧ pA2.eval t ≠ 0 := by
    simp only [bad, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hpA1_ne,
      Polynomial.mem_roots hpA2_ne, Polynomial.IsRoot.def, not_or] at ht
    exact ht
  have h1 := hcross_t t₁ (hok t₁ ht₁).1 (hok t₁ ht₁).2
  have h2 := hcross_t t₂ (hok t₂ ht₂).1 (hok t₂ ht₂).2
  -- Eliminate `(A_up2, B_up2)` to get `(B0 * A1 - B1 * A0) * (A2(t₁) * B2(t₂) - A2(t₂) * B2(t₁)) = 0`!
  have hdet_eq : (B0 * A1 - B1 * A0) *
      (eval (Function.update a e t₁) (lowerA4 (polyFn P) k₂) * eval (Function.update a e t₂) (lowerB4 (polyFn P) k₂) -
       eval (Function.update a e t₂) (lowerA4 (polyFn P) k₂) * eval (Function.update a e t₁) (lowerB4 (polyFn P) k₂)) = 0 := by
    apply mul_left_cancel₀ hA_up2_ne
    linear_combination
      -(A0 * eval (Function.update a e t₂) (lowerA4 (polyFn P) k₂) -
        A1 * eval (Function.update a e t₂) (lowerB4 (polyFn P) k₂)) * h1 +
      (A0 * eval (Function.update a e t₁) (lowerA4 (polyFn P) k₂) -
        A1 * eval (Function.update a e t₁) (lowerB4 (polyFn P) k₂)) * h2
  -- Compute `A2(t₁) * B2(t₂) - A2(t₂) * B2(t₁) = (t₁ - t₂) * eval a (lowerOmega P k₁ k₂) ≠ 0`!
  have hdet2 : eval (Function.update a e t₁) (lowerA4 (polyFn P) k₂) * eval (Function.update a e t₂) (lowerB4 (polyFn P) k₂) -
      eval (Function.update a e t₂) (lowerA4 (polyFn P) k₂) * eval (Function.update a e t₁) (lowerB4 (polyFn P) k₂) =
      (t₁ - t₂) * eval a (lowerOmega P k₁ k₂) := by
    rw [eval_lowerA4_eq_pderiv hMA, eval_lowerA4_eq_pderiv hMA,
        eval_lowerB4_eq_topFreeB hMA, eval_lowerB4_eq_topFreeB hMA,
        eval_lowerOmega, lower4_update_wEdge5 hne a t₁, lower4_update_wEdge5 hne a t₂]
    set f2 := lower4 a k₂; set m2 := slotOfFace k₂ k₁
    have hA1' := eval_update_of_degreeOf_le_one (isMultiAffine_pderiv_top4V hMA (lagW3 m2)) f2 t₁
    have hA2' := eval_update_of_degreeOf_le_one (isMultiAffine_pderiv_top4V hMA (lagW3 m2)) f2 t₂
    have hA0' := eval_update_of_degreeOf_le_one (isMultiAffine_pderiv_top4V hMA (lagW3 m2)) f2 (f2 (lagW3 m2))
    rw [Function.update_eq_self] at hA0'
    have hB1' := eval_update_of_degreeOf_le_one (isMultiAffine_topFreeB hMA (lagW3 m2)) f2 t₁
    have hB2' := eval_update_of_degreeOf_le_one (isMultiAffine_topFreeB hMA (lagW3 m2)) f2 t₂
    have hB0' := eval_update_of_degreeOf_le_one (isMultiAffine_topFreeB hMA (lagW3 m2)) f2 (f2 (lagW3 m2))
    rw [Function.update_eq_self] at hB0'
    unfold solveWronskian; simp only [map_sub, map_mul]
    linear_combination
      eval (Function.update f2 (lagW3 m2) t₂) (topFreeB P) * (hA1' - hA0') -
      eval (Function.update f2 (lagW3 m2) t₁) (topFreeB P) * (hA2' - hA0') +
      eval f2 (pderiv top4V P) * (hB2' - hB0') - eval f2 (pderiv top4V P) * (hB1' - hB0') +
      (t₁ - f2 (lagW3 m2)) * eval f2 (pderiv (lagW3 m2) (pderiv top4V P)) * (hB2' - hB0') -
      (t₂ - f2 (lagW3 m2)) * eval f2 (pderiv (lagW3 m2) (pderiv top4V P)) * (hB1' - hB0')
  have ht12_ne : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm (Set.notMem_singleton_iff.mp ht₂_ne))
  rw [hdet2] at hdet_eq
  have hW0 : B0 * A1 - B1 * A0 = 0 := (mul_eq_zero.mp hdet_eq).resolve_right (mul_ne_zero ht12_ne hOm12_a)
  apply hUW_a; unfold upperW; simp only [map_sub, map_mul]; exact hW0

end Fw1CrossKill

end IntegrableSystems.BHCC.GlobalO1LevelProp
