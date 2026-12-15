module

public import IntegrableSystems.BHCC.GlobalO1LevelIdeal.BalancedExclusion

/-!
# All-Degree `invertPoly` Duality & Weight-2 Collapse (`d ≤ 16`)

This module proves three unconditional arbitrary-degree (`d ≤ 16`) structural theorems for
multiaffine polynomials `P : MvPolynomial (Vertex 4) K` satisfying `crossPoly4 = 0` and
`layerPoly P = 0`:

1. **All-degree `crossPoly4` preservation under `invertPoly` (`crossPoly4_invertPoly_eq_zero`)**:
   Whenever `∀ j, lowerA4 (polyFn P) j ≠ 0 ∧ lowerB4 (polyFn P) j ≠ 0` (which we prove holds
   automatically for every `Irreducible P ∧ FullSupport P`, hence every `AllDegCandidate P`
   and `IsBHCCPoly P`), `invertPoly P` ALSO satisfies `∀ i, crossPoly4 (polyFn (invertPoly P)) i 0 = 0`
   (together with `layerPoly (invertPoly P) = 0` from `TopDiagOrder`).
2. **Exact weight-3 `topA ↔ topB` duality (`eval_topA_invertPoly`, `eval_topB_invertPoly`,
   `diagTaylor1_topB_invertPoly_of_topA`, `diagTaylor1_topA_invertPoly_of_topB`)**:
   Using the exact fixed-point identities `(∏ m, y m) * b1Poly(y⁻¹) = b1Poly(y)` and
   `(∏ m, y m) * b2Poly(y⁻¹) = b2Poly(y)`, `invertPoly` swaps `topA ↔ topB`, swaps
   `topA = 0 ↔ topB = 0`, and swaps the two asymmetric diagonal-order regimes
   `(r_A, r_B) = (2, 1) ↔ (1, 2)`.
3. **All-degree Case A3-exact / Case B1 weight-2 collapse (`midAB_proportional_of_top_proportional`)**:
   Whenever `topA P x₀ x₁ x₂ ≠ 0` and `topB P x₀ x₁ x₂ = C (-c) * topA P x₀ x₁ x₂` (covering
   BOTH exact proportionality and `topB = 0` with `c = 0`, and by `invertPoly` duality also
   `topA = 0, topB ≠ 0`!), all 5 lower-face solves collapse to the constant `z_j = c` for all
   10 free weight-3 variables, forcing the 6-variable weight-2 restrictions `midB P x₁ x₂ c`
   and `midA P x₁ x₂ c` to be **identically proportional** via a 3-step shift on `Fin 6`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelIdeal

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg

section InvertPolyCross

private theorem weight_insertNth_false_top4V (j : Fin 5) :
    Cube.weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by
  revert j; decide

private theorem weight_insertNth_true_top4V' (k : Fin 5) :
    Cube.weight (Fin.insertNth k true top4V) = 5 := by
  revert k; decide

private theorem weight_insertNth_true_eq_succ' (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v) = Cube.weight v + 1 := by
  revert k v; decide

variable {K : Type*} [Field K]

/-- Universal identity: for any multiaffine `P`, `slope4 (polyFn P) g = eval g (pderiv top4V P)`. -/
private theorem slope4_polyFn_eq_pderiv {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (g : Vertex 4 → K) :
    slope4 (polyFn P) g = eval g (pderiv top4V P) := by
  unfold slope4 polyFn
  have h1 := eval_update_of_degreeOf_le_one (hMA top4V) g 1
  linear_combination h1

private theorem prod_univ_eq_erase_of_apply_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → K) (a : α) (ha : f a = 1) :
    (∏ x : α, f x) = ∏ x ∈ Finset.univ.erase a, f x := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a), ha, one_mul]

/-- Two evaluations of `p` agree whenever they agree on all variables in `p.vars`. -/
private theorem eval_congr_of_vars {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ K}
    {f g : σ → K} (h : ∀ v ∈ p.vars, f v = g v) :
    eval f p = eval g p := by
  classical
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [eval_monomial, eval_monomial]
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  dsimp only
  rw [h v ((mem_vars_iff_mem_support v).mpr ⟨d, hd, hv⟩)]

/-- Generic exact evaluation of `invertPolyGen P` at `update f t 0` (when `f v ≠ 0` for all `v ≠ t`),
proved over an abstract finite variable type `σ` so no kernel ever unfolds `Finset (Vertex 4)`. -/
private theorem eval_invertPolyGen_update_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P : MvPolynomial σ K} (hMA : ∀ v, P.degreeOf v ≤ 1)
    (t : σ) (f : σ → K) (hf : ∀ v : σ, v ≠ t → f v ≠ 0) :
    eval (Function.update f t 0) (invertPolyGen P) =
      (∏ v ∈ Finset.univ.erase t, f v) *
        eval (fun v ↦ if v = t then 0 else (f v)⁻¹) (pderiv t P) := by
  let g : σ → K := fun v ↦ if v = t then 0 else (f v)⁻¹
  have hpderiv_eq : pderiv t P =
      ∑ S ∈ (Finset.univ : Finset (Finset σ)).filter (fun S ↦ t ∈ S),
        C (P.coeff (sqExp S)) * ∏ v ∈ S.erase t, X v := by
    conv_lhs => rw [eq_sum_sqExp_of_multiaffine hMA]
    rw [map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [pderiv_C_mul]
    by_cases hT : t ∈ S
    · simp only [hT, ↓reduceIte]
      congr 1
      have hsplit : (∏ v ∈ S, (X v : MvPolynomial σ K)) =
          X t * ∏ v ∈ S.erase t, X v := (Finset.mul_prod_erase S _ hT).symm
      rw [hsplit, Derivation.leibniz, pderiv_X_self]
      have h0 : pderiv t (∏ v ∈ S.erase t, (X v : MvPolynomial σ K)) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars
        intro hmem
        have hsub := vars_prod (s := S.erase t) (f := fun v ↦ (X v : MvPolynomial σ K)) hmem
        obtain ⟨w, hw, htw⟩ := Finset.mem_biUnion.mp hsub
        rw [vars_X, Finset.mem_singleton] at htw
        exact (Finset.mem_erase.mp hw).1 htw.symm
      simp only [h0, smul_eq_mul, mul_zero, mul_one, zero_add]
    · simp only [hT, ↓reduceIte]
      have h0 : pderiv t (∏ v ∈ S, (X v : MvPolynomial σ K)) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars
        intro hmem
        have hsub := vars_prod (s := S) (f := fun v ↦ (X v : MvPolynomial σ K)) hmem
        obtain ⟨w, hw, htw⟩ := Finset.mem_biUnion.mp hsub
        rw [vars_X, Finset.mem_singleton] at htw
        exact hT (htw ▸ hw)
      rw [h0, mul_zero]
  rw [hpderiv_eq, map_sum, Finset.mul_sum]
  unfold invertPolyGen
  rw [map_sum, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset σ)) (fun S ↦ t ∈ S)]
  have hrest0 : ∑ S ∈ Finset.univ.filter (fun S : Finset σ ↦ t ∉ S),
      MvPolynomial.eval (Function.update f t 0) (C (P.coeff (sqExp S)) * ∏ v ∈ Sᶜ, X v) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hnot : t ∉ S := (Finset.mem_filter.mp hS).2
    have hmem : t ∈ Sᶜ := Finset.mem_compl.mpr hnot
    rw [map_mul, map_prod, Finset.prod_eq_zero hmem (by simp), mul_zero]
  rw [hrest0, add_zero]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hT : t ∈ S := (Finset.mem_filter.mp hS).2
  simp only [map_mul, eval_C, map_prod, eval_X]
  have hdisj : Disjoint (S.erase t) Sᶜ := Finset.disjoint_left.mpr fun v hv1 hv2 ↦
    (Finset.mem_compl.mp hv2) (Finset.mem_of_mem_erase hv1)
  have hunion : S.erase t ∪ Sᶜ = Finset.univ.erase t := by
    ext v; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_compl, Finset.mem_univ, and_true]
    by_cases hvs : v ∈ S
    · simp [hvs]
    · have hvne : v ≠ t := fun h ↦ hvs (h ▸ hT)
      simp [hvs, hvne]
  have hpi : (∏ v ∈ Finset.univ.erase t, f v) =
      (∏ v ∈ S.erase t, f v) * (∏ v ∈ Sᶜ, f v) := by
    rw [← hunion, Finset.prod_union hdisj]
  have hSc : (∏ v ∈ Sᶜ, Function.update f t 0 v) = ∏ v ∈ Sᶜ, f v := by
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hvne : v ≠ t := fun h ↦ (Finset.mem_compl.mp hv) (h ▸ hT)
    exact Function.update_of_ne hvne _ _
  have hSer : (∏ v ∈ S.erase t, g v) = ∏ v ∈ S.erase t, (f v)⁻¹ := by
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hvne : v ≠ t := (Finset.mem_erase.mp hv).1
    simp [g, hvne]
  have hcancel : (∏ v ∈ S.erase t, f v) * (∏ v ∈ S.erase t, (f v)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v hv ↦ mul_inv_cancel₀ (hf v (Finset.mem_erase.mp hv).1)
  rw [hSc, hSer, hpi]
  calc P.coeff (sqExp S) * ∏ v ∈ Sᶜ, f v
      = ((∏ v ∈ S.erase t, f v) * ∏ v ∈ S.erase t, (f v)⁻¹) *
          (P.coeff (sqExp S) * ∏ v ∈ Sᶜ, f v) := by rw [hcancel, one_mul]
    _ = ((∏ v ∈ S.erase t, f v) * ∏ v ∈ Sᶜ, f v) *
          (P.coeff (sqExp S) * ∏ v ∈ S.erase t, (f v)⁻¹) := by ring

/-- Exact evaluation of `invertPoly P` at `update f top4V 0` (when `f v ≠ 0` for all `v ≠ top4V`):
it equals `(∏ v ∈ univ.erase top4V, f v) * slope4 (polyFn P) (fun v ↦ if v = top4V then 0 else (f v)⁻¹)`. -/
theorem eval_invertPoly_update_top4V_zero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (f : Vertex 4 → K) (hf : ∀ v : Vertex 4, v ≠ top4V → f v ≠ 0) :
    eval (Function.update f top4V 0) (invertPoly P) =
      (∏ v ∈ Finset.univ.erase top4V, f v) *
        slope4 (polyFn P) (fun v ↦ if v = top4V then 0 else (f v)⁻¹) := by
  rw [slope4_polyFn_eq_pderiv hMA]
  exact eval_invertPolyGen_update_zero hMA top4V f hf

/-- Exact evaluation of `slope4 (polyFn (invertPoly P))` at `update f top4V 0`:
it equals `(∏ v ∈ univ.erase top4V, f v) * polyFn P (fun v ↦ if v = top4V then 0 else (f v)⁻¹)`. -/
theorem slope4_invertPoly_update_top4V_zero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (f : Vertex 4 → K) (hf : ∀ v : Vertex 4, v ≠ top4V → f v ≠ 0) :
    slope4 (polyFn (invertPoly P)) (Function.update f top4V 0) =
      (∏ v ∈ Finset.univ.erase top4V, f v) *
        polyFn P (fun v ↦ if v = top4V then 0 else (f v)⁻¹) := by
  let g : Vertex 4 → K := fun v ↦ if v = top4V then 0 else (f v)⁻¹
  have h1 : eval (Function.update f top4V 1) (invertPoly P) =
      (∏ v ∈ Finset.univ.erase top4V, f v) * (slope4 (polyFn P) g + polyFn P g) := by
    have hf1 : ∀ v : Vertex 4, Function.update f top4V 1 v ≠ 0 := fun v ↦ by
      by_cases hv : v = top4V
      · subst hv; simp
      · rw [Function.update_of_ne hv]; exact hf v hv
    rw [eval_invertPoly hMA _ hf1]
    have hprod : (∏ v : Vertex 4, Function.update f top4V 1 v) = ∏ v ∈ Finset.univ.erase top4V, f v := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ top4V), Function.update_self, one_mul]
      refine Finset.prod_congr rfl fun v hv ↦ Function.update_of_ne (Finset.mem_erase.mp hv).1 _ _
    have hinv : (fun v ↦ (Function.update f top4V 1 v)⁻¹) = Function.update g top4V 1 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp
      · simp [g, hv]
    have hg0 : Function.update g top4V 0 = g := by
      funext v; by_cases hv : v = top4V <;> simp [hv, g]
    rw [hprod, hinv]
    congr 1
    unfold slope4 polyFn
    rw [hg0]
    ring
  have h0 := eval_invertPoly_update_top4V_zero hMA f hf
  change eval (Function.update f top4V 0) (invertPoly P) =
      (∏ v ∈ Finset.univ.erase top4V, f v) * slope4 (polyFn P) g at h0
  unfold slope4 polyFn
  simp only [Function.update_idem]
  change eval (Function.update f top4V 1) (invertPoly P) -
      eval (Function.update f top4V 0) (invertPoly P) =
      (∏ v ∈ Finset.univ.erase top4V, f v) * polyFn P g
  rw [h1, h0]; ring

/-- On any `a : InitialData 4 K` with all coordinates nonzero, `lowerA4 (polyFn (invertPoly P)) j`
equals `(∏ v ∈ univ.erase top4V, lower4 a j v) * eval a⁻¹ (lowerB4 (polyFn P) j)`. -/
theorem eval_lowerA4_invertPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (a : InitialData 4 K) (ha : ∀ w, a w ≠ 0) (j : Fin 5) :
    eval a (lowerA4 (polyFn (invertPoly P)) j) =
      (∏ v ∈ Finset.univ.erase top4V, lower4 a j v) *
        eval (fun w ↦ (a w)⁻¹) (lowerB4 (polyFn P) j) := by
  have hQ := multiAffine4_polyFn hMA
  have hQi := multiAffine4_polyFn (isMultiAffine_invertPoly P)
  rw [eval_lowerA4 hQi, eval_lowerB4 hQ]
  have hne : ∀ v : Vertex 4, v ≠ top4V → lower4 a j v ≠ 0 := fun v hv ↦ by
    have hlt := lower4_of_ne_top j hv
    simp only [lower4, ext0, hlt, dite_true]
    exact ha _
  have hlow0 : Function.update (lower4 a j) top4V 0 = lower4 a j := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp [lower4, ext0, weight_insertNth_false_top4V j]
    · simp [hv]
  rw [← hlow0, slope4_invertPoly_update_top4V_zero hMA (lower4 a j) hne]
  congr 1
  have harg : (fun v ↦ if v = top4V then (0 : K) else (lower4 a j v)⁻¹) =
      lower4 (fun w ↦ (a w)⁻¹) j := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [lower4, ext0, weight_insertNth_false_top4V j]
    · have hlt := lower4_of_ne_top j hv
      simp [hv, lower4, ext0, hlt]
  rw [harg]

/-- On any `a : InitialData 4 K` with all coordinates nonzero, `lowerB4 (polyFn (invertPoly P)) j`
equals `(∏ v ∈ univ.erase top4V, lower4 a j v) * eval a⁻¹ (lowerA4 (polyFn P) j)`. -/
theorem eval_lowerB4_invertPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (a : InitialData 4 K) (ha : ∀ w, a w ≠ 0) (j : Fin 5) :
    eval a (lowerB4 (polyFn (invertPoly P)) j) =
      (∏ v ∈ Finset.univ.erase top4V, lower4 a j v) *
        eval (fun w ↦ (a w)⁻¹) (lowerA4 (polyFn P) j) := by
  have hQ := multiAffine4_polyFn hMA
  have hQi := multiAffine4_polyFn (isMultiAffine_invertPoly P)
  rw [eval_lowerB4 hQi, eval_lowerA4 hQ]
  have hne : ∀ v : Vertex 4, v ≠ top4V → lower4 a j v ≠ 0 := fun v hv ↦ by
    have hlt := lower4_of_ne_top j hv
    simp only [lower4, ext0, hlt, dite_true]
    exact ha _
  have hlow0 : Function.update (lower4 a j) top4V 0 = lower4 a j := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp [lower4, ext0, weight_insertNth_false_top4V j]
    · simp [hv]
  change eval (lower4 a j) (invertPoly P) = _
  rw [← hlow0, eval_invertPoly_update_top4V_zero hMA (lower4 a j) hne]
  congr 1
  have harg : (fun v ↦ if v = top4V then (0 : K) else (lower4 a j v)⁻¹) =
      lower4 (fun w ↦ (a w)⁻¹) j := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [lower4, ext0, weight_insertNth_false_top4V j]
    · have hlt := lower4_of_ne_top j hv
      simp [hv, lower4, ext0, hlt]
  rw [harg]

/-- Helper: `homog4 Q (update n top4V 1) (update d top4V 0)` equals
`(∏ v ∈ univ.erase top4V, d v) * slope4 Q (update f top4V 0)` whenever `n v = d v * f v` for `v ≠ top4V`. -/
private theorem homog4_slope4_of_scaled {Q : (Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    (n d f : Vertex 4 → K) (hnT : n top4V = 1) (hdT : d top4V = 0)
    (hnd : ∀ v : Vertex 4, v ≠ top4V → n v = d v * f v) :
    homog4 Q n d = (∏ v ∈ Finset.univ.erase top4V, d v) * slope4 Q (Function.update f top4V 0) := by
  have hsplit : homog4 Q n d =
      homog4 Q (Function.update n top4V 1) (Function.update d top4V 1) -
      homog4 Q (Function.update n top4V 0) (Function.update d top4V 1) := by
    unfold homog4
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← mul_sub]
    congr 1
    by_cases hT : top4V ∈ S
    · have hTc : top4V ∉ Sᶜ := by simp [hT]
      have h1 : (∏ v ∈ S, Function.update n top4V 0 v) = 0 := Finset.prod_eq_zero hT (by simp)
      rw [h1, zero_mul, sub_zero]
      have hp1 : (∏ v ∈ S, n v) = ∏ v ∈ S, Function.update n top4V 1 v :=
        Finset.prod_congr rfl fun v _ ↦ by
          by_cases hv : v = top4V
          · subst hv; simp [hnT]
          · simp [hv]
      have hp2 : (∏ v ∈ Sᶜ, (d v - n v)) = ∏ v ∈ Sᶜ, (Function.update d top4V 1 v - Function.update n top4V 1 v) :=
        Finset.prod_congr rfl fun v hv ↦ by
          have hvt : v ≠ top4V := fun h ↦ hTc (h ▸ hv)
          simp [hvt]
      rw [hp1, hp2]
    · have hTc : top4V ∈ Sᶜ := by simp [hT]
      have h2 : (∏ v ∈ Sᶜ, (Function.update d top4V 1 v - Function.update n top4V 1 v)) = 0 :=
        Finset.prod_eq_zero hTc (by simp)
      rw [h2, mul_zero, zero_sub]
      rw [← Finset.mul_prod_erase Sᶜ (fun v ↦ d v - n v) hTc,
          ← Finset.mul_prod_erase Sᶜ (fun v ↦ Function.update d top4V 1 v - Function.update n top4V 0 v) hTc]
      simp only [hdT, hnT, Function.update_self, zero_sub, sub_zero]
      have hp1 : (∏ v ∈ S, n v) = ∏ v ∈ S, Function.update n top4V 0 v :=
        Finset.prod_congr rfl fun v hv ↦ by
          have hvt : v ≠ top4V := fun h ↦ hT (h ▸ hv)
          simp [hvt]
      have hp2 : (∏ v ∈ Sᶜ.erase top4V, (d v - n v)) =
          ∏ v ∈ Sᶜ.erase top4V, (Function.update d top4V 1 v - Function.update n top4V 0 v) :=
        Finset.prod_congr rfl fun v hv ↦ by
          have hvt : v ≠ top4V := (Finset.mem_erase.mp hv).1
          simp [hvt]
      rw [hp1, hp2]; ring
  rw [hsplit]
  have hsc1 := homog4_scaled hQ (n := Function.update n top4V 1) (d := Function.update d top4V 1)
    (f := Function.update f top4V 1) (fun v ↦ by
      by_cases hv : v = top4V
      · subst hv; simp
      · simp [hv, hnd v hv])
  have hsc0 := homog4_scaled hQ (n := Function.update n top4V 0) (d := Function.update d top4V 1)
    (f := Function.update f top4V 0) (fun v ↦ by
      by_cases hv : v = top4V
      · subst hv; simp
      · simp [hv, hnd v hv])
  rw [hsc1, hsc0]
  have hprod : (∏ v : Vertex 4, Function.update d top4V 1 v) = ∏ v ∈ Finset.univ.erase top4V, d v := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ top4V), Function.update_self, one_mul]
    exact Finset.prod_congr rfl fun v hv ↦ Function.update_of_ne (Finset.mem_erase.mp hv).1 _ _
  rw [hprod]
  unfold slope4
  simp only [Function.update_idem]
  ring

private theorem upperN4_top4V (Q : (Vertex 4 → K) → K) (c : MvPolynomial (InitialVertex 4) K) (k : Fin 5) :
    upperN4 Q c k top4V = c := by
  simp only [upperN4, weight_insertNth_true_top4V' k, show ¬(5 < 4) by decide,
    show (5 : ℕ) ≠ 4 by decide, ↓reduceDIte, ↓reduceIte]

private theorem upperD4_top4V (Q : (Vertex 4 → K) → K) (c : MvPolynomial (InitialVertex 4) K) (k : Fin 5) :
    upperD4 Q c k top4V = c := by
  simp only [upperD4, weight_insertNth_true_top4V' k, show ¬(5 < 4) by decide,
    show (5 : ℕ) ≠ 4 by decide, ↓reduceIte]

private theorem upperN4_of_ne_top4V (Q : (Vertex 4 → K) → K) (c₁ c₂ : MvPolynomial (InitialVertex 4) K)
    (k : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    upperN4 Q c₁ k v = upperN4 Q c₂ k v := by
  dsimp only [upperN4]
  rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
  · simp only [hw3, ↓reduceDIte]
  · simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte]
  · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv

private theorem upperD4_of_ne_top4V (Q : (Vertex 4 → K) → K) (c₁ c₂ : MvPolynomial (InitialVertex 4) K)
    (k : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    upperD4 Q c₁ k v = upperD4 Q c₂ k v := by
  dsimp only [upperD4]
  rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
  · simp only [hw3, ↓reduceIte]
  · simp only [hw4, lt_irrefl, ↓reduceIte]
  · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv

/-- **All-Degree `crossPoly4` Preservation Under `invertPoly` (`d ≤ 16`)**:
For ANY multiaffine `P : MvPolynomial (Vertex 4) K` over an infinite field `K` satisfying
`∀ i, crossPoly4 (polyFn P) i 0 = 0`, `∀ j, lowerA4 (polyFn P) j ≠ 0`, and
`∀ j, lowerB4 (polyFn P) j ≠ 0`, its common inversion `invertPoly P` ALSO satisfies
`∀ i, crossPoly4 (polyFn (invertPoly P)) i 0 = 0`! -/
theorem crossPoly4_invertPoly_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P)
    (hcross : ∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0)
    (hA_ne : ∀ j : Fin 5, lowerA4 (polyFn P) j ≠ 0)
    (hB_ne : ∀ j : Fin 5, lowerB4 (polyFn P) j ≠ 0)
    (i : Fin 5) :
    crossPoly4 (polyFn (invertPoly P)) i 0 = 0 := by
  classical
  set Q := polyFn P
  set Qi := polyFn (invertPoly P)
  have hQ := multiAffine4_polyFn hMA
  have hQi := multiAffine4_polyFn (isMultiAffine_invertPoly P)
  have hAi_ne : ∀ j : Fin 5, lowerA4 Qi j ≠ 0 := by
    intro j h0
    apply hB_ne j
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := ∏ w : InitialVertex 4, (X w : MvPolynomial (InitialVertex 4) K))
      (Finset.prod_ne_zero_iff.mpr fun w _ ↦ X_ne_zero w) fun b hb ↦ ?_
    rw [map_prod, Finset.prod_ne_zero_iff] at hb
    have hbne : ∀ w, b w ≠ 0 := fun w ↦ by simpa using hb w (Finset.mem_univ w)
    let a : InitialData 4 K := fun w ↦ (b w)⁻¹
    have hane : ∀ w, a w ≠ 0 := fun w ↦ inv_ne_zero (hbne w)
    have hinv_a : (fun w ↦ (a w)⁻¹) = b := funext fun w ↦ inv_inv (b w)
    have hev := eval_lowerA4_invertPoly hMA a hane j
    rw [h0, map_zero, hinv_a] at hev
    have hprod_ne : (∏ v ∈ Finset.univ.erase top4V, lower4 a j v) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v hv ↦ by
        have hlt := lower4_of_ne_top j (Finset.mem_erase.mp hv).1
        simp only [lower4, ext0, hlt, dite_true]; exact hane _
    exact (mul_eq_zero.mp hev.symm).resolve_left hprod_ne
  have hBi_ne : ∀ j : Fin 5, lowerB4 Qi j ≠ 0 := by
    intro j h0
    apply hA_ne j
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := ∏ w : InitialVertex 4, (X w : MvPolynomial (InitialVertex 4) K))
      (Finset.prod_ne_zero_iff.mpr fun w _ ↦ X_ne_zero w) fun b hb ↦ ?_
    rw [map_prod, Finset.prod_ne_zero_iff] at hb
    have hbne : ∀ w, b w ≠ 0 := fun w ↦ by simpa using hb w (Finset.mem_univ w)
    let a : InitialData 4 K := fun w ↦ (b w)⁻¹
    have hane : ∀ w, a w ≠ 0 := fun w ↦ inv_ne_zero (hbne w)
    have hinv_a : (fun w ↦ (a w)⁻¹) = b := funext fun w ↦ inv_inv (b w)
    have hev := eval_lowerB4_invertPoly hMA a hane j
    rw [h0, map_zero, hinv_a] at hev
    have hprod_ne : (∏ v ∈ Finset.univ.erase top4V, lower4 a j v) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v hv ↦ by
        have hlt := lower4_of_ne_top j (Finset.mem_erase.mp hv).1
        simp only [lower4, ext0, hlt, dite_true]; exact hane _
    exact (mul_eq_zero.mp hev.symm).resolve_left hprod_ne
  let guard : MvPolynomial (InitialVertex 4) K :=
    (∏ w : InitialVertex 4, X w) * (∏ j : Fin 5, lowerA4 Qi j) * (∏ j : Fin 5, lowerB4 Qi j)
  have hguard_ne : guard ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun w _ ↦ X_ne_zero w)
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hAi_ne j))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hBi_ne j)
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hguard_ne fun a ha ↦ ?_
  simp only [guard, map_mul, map_prod, eval_X] at ha
  have ha_w : ∀ w, a w ≠ 0 := fun w ↦
    Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul ha)) w (Finset.mem_univ w)
  have ha_Ai : ∀ j, eval a (lowerA4 Qi j) ≠ 0 := fun j ↦
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul ha)) j (Finset.mem_univ j)
  have ha_Bi : ∀ j, eval a (lowerB4 Qi j) ≠ 0 := fun j ↦
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha) j (Finset.mem_univ j)
  let ainv : InitialData 4 K := fun w ↦ (a w)⁻¹
  have ha_A : ∀ j, eval ainv (lowerA4 Q j) ≠ 0 := fun j h0 ↦
    ha_Bi j (by rw [eval_lowerB4_invertPoly hMA a ha_w j]; exact mul_eq_zero_of_right _ h0)
  have ha_B : ∀ j, eval ainv (lowerB4 Q j) ≠ 0 := fun j h0 ↦
    ha_Ai j (by rw [eval_lowerA4_invertPoly hMA a ha_w j]; exact mul_eq_zero_of_right _ h0)
  let zi : Fin 5 → K := fun j ↦ -eval a (lowerB4 Qi j) / eval a (lowerA4 Qi j)
  let zo : Fin 5 → K := fun j ↦ -eval ainv (lowerB4 Q j) / eval ainv (lowerA4 Q j)
  have hzi_eq_inv (j : Fin 5) : zi j = (zo j)⁻¹ := by
    dsimp only [zi, zo]
    have hBeq : eval a (lowerB4 Qi j) = (∏ v ∈ Finset.univ.erase top4V, lower4 a j v) * eval ainv (lowerA4 Q j) :=
      eval_lowerB4_invertPoly hMA a ha_w j
    have hAeq : eval a (lowerA4 Qi j) = (∏ v ∈ Finset.univ.erase top4V, lower4 a j v) * eval ainv (lowerB4 Q j) :=
      eval_lowerA4_invertPoly hMA a ha_w j
    rw [hBeq, hAeq]
    set Pj := ∏ v ∈ Finset.univ.erase top4V, lower4 a j v
    have hPj : Pj ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v hv ↦ by
      have hlt := lower4_of_ne_top j (Finset.mem_erase.mp hv).1
      simp only [lower4, ext0, hlt, dite_true]; exact ha_w _
    set Aj := eval ainv (lowerA4 Q j)
    set Bj := eval ainv (lowerB4 Q j)
    have hAj : Aj ≠ 0 := ha_A j
    have hBj : Bj ≠ 0 := ha_B j
    field_simp [hPj, hAj, hBj]
  have hzi_ne (j : Fin 5) : zi j ≠ 0 := div_ne_zero (neg_ne_zero.mpr (ha_Bi j)) (ha_Ai j)
  let gi (k : Fin 5) (v : Vertex 4) : K :=
    if hw : Cube.weight (Fin.insertNth k true v) < 4 then a ⟨Fin.insertNth k true v, hw⟩
    else if Cube.weight (Fin.insertNth k true v) = 4 then zi (missCoord (Fin.insertNth k true v))
    else 0
  let go (k : Fin 5) (v : Vertex 4) : K :=
    if hw : Cube.weight (Fin.insertNth k true v) < 4 then ainv ⟨Fin.insertNth k true v, hw⟩
    else if Cube.weight (Fin.insertNth k true v) = 4 then zo (missCoord (Fin.insertNth k true v))
    else 0
  have hgi_ne (k : Fin 5) (v : Vertex 4) (hv : v ≠ top4V) : gi k v ≠ 0 := by
    dsimp only [gi]
    rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
    · simp only [hw3, ↓reduceDIte]; exact ha_w _
    · simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte]; exact hzi_ne _
    · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv
  have hgo_0 (k : Fin 5) : Function.update (go k) top4V 0 = go k := by
    funext v; by_cases hv : v = top4V
    · subst hv
      simp only [Function.update_self, go, weight_insertNth_true_top4V' k,
        show ¬(5 < 4) by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceDIte, ↓reduceIte]
    · exact Function.update_of_ne hv _ _
  have hgi_0 (k : Fin 5) : Function.update (gi k) top4V 0 = gi k := by
    funext v; by_cases hv : v = top4V
    · subst hv
      simp only [Function.update_self, gi, weight_insertNth_true_top4V' k,
        show ¬(5 < 4) by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceDIte, ↓reduceIte]
    · exact Function.update_of_ne hv _ _
  have hgi_inv (k : Fin 5) :
      (fun v ↦ if v = top4V then (0 : K) else (gi k v)⁻¹) = go k := by
    funext v
    by_cases hv : v = top4V
    · subst hv
      simp only [↓reduceIte, go, weight_insertNth_true_top4V' k,
        show ¬(5 < 4) by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceDIte]
    · simp only [hv, ↓reduceIte, gi, go]
      rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
      · simp only [hw3, ↓reduceDIte, ainv]
      · simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, hzi_eq_inv, inv_inv]
      · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv
  let di (k : Fin 5) (v : Vertex 4) : K := eval a (upperD4 Qi 1 k v)
  let do_ (k : Fin 5) (v : Vertex 4) : K := eval ainv (upperD4 Q 1 k v)
  have hdo_ne (k : Fin 5) : (∏ v ∈ Finset.univ.erase top4V, do_ k v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv ↦ by
      dsimp only [do_, upperD4]
      rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
      · simp only [hw3, ↓reduceIte, map_one, ne_eq, one_ne_zero, not_false_eq_true]
      · simp only [hw4, lt_irrefl, ↓reduceIte]; exact ha_A _
      · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 (Finset.mem_erase.mp hv).1
  have hubi (k : Fin 5) : eval a (upperB4 Qi k) =
      (∏ v ∈ Finset.univ.erase top4V, di k v) * eval (gi k) (invertPoly P) := by
    rw [upperB4, eval_homog4]
    have hsc := homog4_scaled hQi (n := fun v ↦ eval a (upperN4 Qi 0 k v))
      (d := di k) (f := gi k) (fun v ↦ by
        by_cases hv : v = top4V
        · subst hv
          simp only [di, upperN4_top4V, upperD4_top4V, map_zero, map_one, one_mul, gi,
            weight_insertNth_true_top4V' k, show ¬(5 < 4) by decide, show (5 : ℕ) ≠ 4 by decide,
            ↓reduceDIte, ↓reduceIte]
        · dsimp only [di, upperN4, upperD4, gi]
          rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
          · simp only [hw3, ↓reduceDIte, ↓reduceIte, eval_X, map_one, one_mul]
          · simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, map_neg]
            dsimp only [zi]
            exact (mul_div_cancel₀ _ (ha_Ai _)).symm
          · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv)
    rw [hsc]
    have hdT : di k top4V = 1 := by simp only [di, upperD4_top4V, map_one]
    rw [prod_univ_eq_erase_of_apply_eq_one (di k) top4V hdT]
    rfl
  have huai (k : Fin 5) : eval a (upperA4 Qi k) =
      (∏ v ∈ Finset.univ.erase top4V, di k v) * slope4 Qi (gi k) := by
    rw [upperA4, eval_homog4]
    have hsc := homog4_slope4_of_scaled hQi (n := fun v ↦ eval a (upperN4 Qi 1 k v))
      (d := fun v ↦ eval a (upperD4 Qi 0 k v)) (f := gi k)
      (by simp only [upperN4_top4V, map_one])
      (by simp only [upperD4_top4V, map_zero])
      (fun v hv ↦ by
        dsimp only [upperN4, upperD4, gi]
        rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
        · simp only [hw3, ↓reduceDIte, ↓reduceIte, eval_X, map_one, one_mul]
        · simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, map_neg]
          dsimp only [zi]
          exact (mul_div_cancel₀ _ (ha_Ai _)).symm
        · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv)
    rw [hsc, hgi_0 k]
    have hprod_eq : (∏ v ∈ Finset.univ.erase top4V, eval a (upperD4 Qi 0 k v)) =
        ∏ v ∈ Finset.univ.erase top4V, di k v :=
      Finset.prod_congr rfl fun v hv ↦
        congrArg (eval a) (upperD4_of_ne_top4V Qi 0 1 k (Finset.mem_erase.mp hv).1)
    rw [hprod_eq]
  have hubo (k : Fin 5) : eval ainv (upperB4 Q k) =
      (∏ v ∈ Finset.univ.erase top4V, do_ k v) * Q (go k) := by
    rw [upperB4, eval_homog4]
    have hsc := homog4_scaled hQ (n := fun v ↦ eval ainv (upperN4 Q 0 k v))
      (d := do_ k) (f := go k) (fun v ↦ by
        by_cases hv : v = top4V
        · subst hv
          simp only [do_, upperN4_top4V, upperD4_top4V, map_zero, map_one, one_mul, go,
            weight_insertNth_true_top4V' k, show ¬(5 < 4) by decide, show (5 : ℕ) ≠ 4 by decide,
            ↓reduceDIte, ↓reduceIte]
        · dsimp only [do_, upperN4, upperD4, go]
          rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
          · simp only [hw3, ↓reduceDIte, ↓reduceIte, eval_X, map_one, one_mul]
          · simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, map_neg]
            dsimp only [zo]
            exact (mul_div_cancel₀ _ (ha_A _)).symm
          · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv)
    rw [hsc]
    have hdT : do_ k top4V = 1 := by simp only [do_, upperD4_top4V, map_one]
    rw [prod_univ_eq_erase_of_apply_eq_one (do_ k) top4V hdT]
  have huao (k : Fin 5) : eval ainv (upperA4 Q k) =
      (∏ v ∈ Finset.univ.erase top4V, do_ k v) * slope4 Q (go k) := by
    rw [upperA4, eval_homog4]
    have hsc := homog4_slope4_of_scaled hQ (n := fun v ↦ eval ainv (upperN4 Q 1 k v))
      (d := fun v ↦ eval ainv (upperD4 Q 0 k v)) (f := go k)
      (by simp only [upperN4_top4V, map_one])
      (by simp only [upperD4_top4V, map_zero])
      (fun v hv ↦ by
        dsimp only [upperN4, upperD4, go]
        rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
        · simp only [hw3, ↓reduceDIte, ↓reduceIte, eval_X, map_one, one_mul]
        · simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, map_neg]
          dsimp only [zo]
          exact (mul_div_cancel₀ _ (ha_A _)).symm
        · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv)
    rw [hsc, hgo_0 k]
    have hprod_eq : (∏ v ∈ Finset.univ.erase top4V, eval ainv (upperD4 Q 0 k v)) =
        ∏ v ∈ Finset.univ.erase top4V, do_ k v :=
      Finset.prod_congr rfl fun v hv ↦
        congrArg (eval ainv) (upperD4_of_ne_top4V Q 0 1 k (Finset.mem_erase.mp hv).1)
    rw [hprod_eq]
  have hQcross : Q (go i) * slope4 Q (go 0) = Q (go 0) * slope4 Q (go i) := by
    have hc0 : eval ainv (crossPoly4 Q i 0) = 0 := by rw [hcross i, map_zero]
    simp only [crossPoly4, map_sub, map_mul, hubo, huao] at hc0
    have hfac : (∏ v ∈ Finset.univ.erase top4V, do_ i v) *
        (∏ v ∈ Finset.univ.erase top4V, do_ 0 v) *
        (Q (go i) * slope4 Q (go 0) - Q (go 0) * slope4 Q (go i)) = 0 := by
      linear_combination hc0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (hdo_ne i) (hdo_ne 0)))
  have hswapB (k : Fin 5) : eval (gi k) (invertPoly P) =
      (∏ v ∈ Finset.univ.erase top4V, gi k v) * slope4 Q (go k) := by
    conv_lhs => rw [← hgi_0 k]
    rw [eval_invertPoly_update_top4V_zero hMA (gi k) (hgi_ne k), hgi_inv k]
  have hswapA (k : Fin 5) : slope4 Qi (gi k) =
      (∏ v ∈ Finset.univ.erase top4V, gi k v) * Q (go k) := by
    conv_lhs => rw [← hgi_0 k]
    rw [slope4_invertPoly_update_top4V_zero hMA (gi k) (hgi_ne k), hgi_inv k]
  simp only [crossPoly4, map_sub, map_mul, hubi, huai, hswapB, hswapA]
  set ci := (∏ v ∈ Finset.univ.erase top4V, di i v) * (∏ v ∈ Finset.univ.erase top4V, gi i v)
  set c0 := (∏ v ∈ Finset.univ.erase top4V, di 0 v) * (∏ v ∈ Finset.univ.erase top4V, gi 0 v)
  linear_combination -(ci * c0) * hQcross

/-- Every multiaffine polynomial with `FullSupport P` has `lowerA4 (polyFn P) j ≠ 0`. -/
theorem lowerA4_ne_zero_of_fullSupport [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hFS : FullSupport P) (j : Fin 5) :
    lowerA4 (polyFn P) j ≠ 0 := by
  intro h0
  have hpd_ne : pderiv top4V P ≠ 0 := by
    intro hp0
    have hmem : top4V ∈ P.vars := hFS top4V
    obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support top4V).mp hmem
    have hm1 : m top4V = 1 := by
      have := (monomial_le_degreeOf top4V hm).trans (hMA top4V)
      have hpos : 0 < m top4V := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmv)
      omega
    have hsub0 : (m - Finsupp.single top4V 1 : Vertex 4 →₀ ℕ) top4V = 0 := by
      simp [Finsupp.tsub_apply, hm1]
    have hcoeff : (pderiv top4V P).coeff (m - Finsupp.single top4V 1) = P.coeff m := by
      rw [coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega)), hsub0]
      simp
    rw [hp0, AddMonoidAlgebra.coeff_zero] at hcoeff
    exact (mem_support_iff.mp hm) hcoeff.symm
  obtain ⟨f, hf⟩ : ∃ f : Vertex 4 → K, eval f (pderiv top4V P) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hpd_ne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Vertex 4) K))
      one_ne_zero fun f _ ↦ hall f)
  let a : InitialData 4 K := fun w ↦
    if w.1 j = false then f (Fin.removeNth j w.1) else 0
  have hlow : ∀ v : Vertex 4, v ≠ top4V → lower4 a j v = f v := by
    intro v hv
    have hlt := lower4_of_ne_top j hv
    simp only [lower4, ext0, hlt, dite_true, a, Fin.insertNth_apply_same, ↓reduceIte,
      Fin.removeNth_insertNth]
  have hev0 : eval a (lowerA4 (polyFn P) j) = 0 := by rw [h0, map_zero]
  rw [eval_lowerA4 (multiAffine4_polyFn hMA), slope4_polyFn_eq_pderiv hMA] at hev0
  have heq : eval (lower4 a j) (pderiv top4V P) = eval f (pderiv top4V P) := by
    refine eval_congr_of_vars fun v hv ↦ ?_
    have hvne : v ≠ top4V := by
      intro heq'; subst heq'
      obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support top4V).mp hv
      rw [mem_support_iff, coeff_pderiv] at hm
      have hm1 : 1 ≤ m top4V := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmv)
      have hmemP : m + Finsupp.single top4V 1 ∈ P.support :=
        mem_support_iff.mpr fun h0' ↦ hm (by rw [h0']; simp)
      have hleP := (monomial_le_degreeOf top4V hmemP).trans (hMA top4V)
      simp at hleP; omega
    exact hlow v hvne
  exact hf (heq ▸ hev0)

/-- Every irreducible, full-support, multiaffine polynomial `P` has `lowerB4 (polyFn P) j ≠ 0`. -/
theorem lowerB4_ne_zero_of_irreducible_fullSupport [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hMA : IsMultiAffine P) (hFS : FullSupport P) (j : Fin 5) :
    lowerB4 (polyFn P) j ≠ 0 := by
  intro h0
  have hzero_on_top0 : ∀ f : Vertex 4 → K, eval (Function.update f top4V 0) P = 0 := by
    intro f
    let a : InitialData 4 K := fun w ↦
      if w.1 j = false then f (Fin.removeNth j w.1) else 0
    have hlow : lower4 a j = Function.update f top4V 0 := by
      funext v
      by_cases hv : v = top4V
      · subst hv; simp [lower4, ext0, weight_insertNth_false_top4V j]
      · have hlt := lower4_of_ne_top j hv
        simp only [lower4, ext0, hlt, dite_true, a, Fin.insertNth_apply_same, ↓reduceIte,
          Fin.removeNth_insertNth, Function.update_of_ne hv]
    have hev0 : eval a (lowerB4 (polyFn P) j) = 0 := by rw [h0, map_zero]
    rw [eval_lowerB4 (multiAffine4_polyFn hMA), hlow] at hev0
    exact hev0
  have hdiv : P = X top4V * pderiv top4V P := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial (Vertex 4) K)) one_ne_zero fun f _ ↦ ?_)
    rw [map_sub, map_mul, eval_X]
    have h1 := eval_update_of_degreeOf_le_one (hMA top4V) f (f top4V)
    have hf_upd : Function.update f top4V (f top4V) = f := Function.update_eq_self top4V f
    rw [hf_upd, hzero_on_top0 f, add_zero] at h1
    exact sub_eq_zero.mpr h1
  rcases hIrr.isUnit_or_isUnit hdiv with hXu | hpdu
  · obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp hXu
    have hev := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) hc
    simp at hev
  · obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp hpdu
    have hne1 : pderiv top4V P ≠ 0 := fun h ↦ by rw [h, zero_mul] at hc; exact zero_ne_one hc
    have hne2 : c ≠ 0 := fun h ↦ by rw [h, mul_zero] at hc; exact zero_ne_one hc
    have hdeg_bot : (pderiv top4V P).degreeOf bot4V = 0 := by
      have hmul := degreeOf_mul_eq (n := bot4V) hne1 hne2
      rw [hc, degreeOf_one] at hmul
      omega
    have hnot_bot : bot4V ∉ (pderiv top4V P).vars := fun hv ↦
      mem_vars_iff_degreeOf_ne_zero.mp hv hdeg_bot
    have hbot : bot4V ∈ P.vars := hFS bot4V
    rw [hdiv] at hbot
    rcases Finset.mem_union.mp (vars_mul (X top4V) (pderiv top4V P) hbot) with hX | hpd
    · rw [vars_X, Finset.mem_singleton] at hX
      exact absurd hX (by decide)
    · exact hnot_bot hpd

/-- Every `AllDegCandidate P` has `crossPoly4 (polyFn (invertPoly P)) i 0 = 0` for all `i : Fin 5`. -/
theorem crossPoly4_invertPoly_of_allDegCandidate [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (i : Fin 5) :
    crossPoly4 (polyFn (invertPoly P)) i 0 = 0 :=
  crossPoly4_invertPoly_eq_zero h.multiAffine
    (fun k ↦ crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent k 0)
    (lowerA4_ne_zero_of_fullSupport h.multiAffine h.fullSupport)
    (lowerB4_ne_zero_of_irreducible_fullSupport h.irreducible h.multiAffine h.fullSupport) i

end InvertPolyCross

/-! ## Weight-3 `topA ↔ topB` Duality Under `invertPoly` -/

section Weight3InversionDuality

variable {K : Type*} [Field K]

private theorem prod_topProfile_erase_top4V (x₀ x₁ x₂ : K) (y : Fin 4 → K) :
    (∏ v ∈ Finset.univ.erase top4V, topProfile x₀ x₁ x₂ y 0 v) =
      x₀ * x₁ ^ 4 * x₂ ^ 6 * (y 0 * y 1 * y 2 * y 3) := by
  have hpart : ∀ (f : Vertex 4 → K),
      (∏ v ∈ Finset.univ.erase top4V, f v) =
        (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 0), f v) *
        (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 1), f v) *
        (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2), f v) *
        (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3), f v) := by
    intro f
    have hU : (Finset.univ.erase top4V : Finset (Vertex 4)) =
        (((Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 0) ∪
           Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 1)) ∪
          Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2)) ∪
         Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3)) := by decide
    have hd1 : Disjoint (Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 0))
        (Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 1)) :=
      Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd2 : Disjoint (Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 0) ∪
          Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 1))
        (Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2)) :=
      Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        have := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h | h <;>
        · have := (Finset.mem_filter.mp h).2; omega
    have hd3 : Disjoint ((Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 0) ∪
          Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 1)) ∪
          Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2))
        (Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3)) :=
      Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        have := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h12 | h
        · rcases Finset.mem_union.mp h12 with h | h <;>
          · have := (Finset.mem_filter.mp h).2; omega
        · have := (Finset.mem_filter.mp h).2; omega
    rw [hU, Finset.prod_union hd3, Finset.prod_union hd2, Finset.prod_union hd1]
  rw [hpart]
  have hw0 : (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 0), topProfile x₀ x₁ x₂ y 0 v) = x₀ := by
    have hS : Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 0) = {bot4V} := by decide
    rw [hS, Finset.prod_singleton]; simp [topProfile, show Cube.weight bot4V = 0 by decide]
  have hw1 : (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 1), topProfile x₀ x₁ x₂ y 0 v) = x₁ ^ 4 := by
    have hcard : (Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 1)).card = 4 := by decide
    rw [Finset.prod_congr rfl (g := fun _ ↦ x₁) (fun v hv ↦ by
      have hw : Cube.weight v = 1 := (Finset.mem_filter.mp hv).2
      simp [topProfile, hw]), Finset.prod_const, hcard]
  have hw2 : (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2), topProfile x₀ x₁ x₂ y 0 v) = x₂ ^ 6 := by
    have hcard : (Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2)).card = 6 := by decide
    rw [Finset.prod_congr rfl (g := fun _ ↦ x₂) (fun v hv ↦ by
      have hw : Cube.weight v = 2 := (Finset.mem_filter.mp hv).2
      simp [topProfile, hw]), Finset.prod_const, hcard]
  have hw3 : (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3), topProfile x₀ x₁ x₂ y 0 v) =
      y 0 * y 1 * y 2 * y 3 := by
    have hS : Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3) =
        {lagW3 0, lagW3 1, lagW3 2, lagW3 3} := by decide
    rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    have hlag (m : Fin 4) : topProfile x₀ x₁ x₂ y 0 (lagW3 m) = y m := by
      simp [topProfile, weight_lagW3 m, lagW3Idx_lagW3 m]
    rw [hlag 0, hlag 1, hlag 2, hlag 3]
    ring
  rw [hw0, hw1, hw2, hw3]

/-- Exact evaluation duality: `topA (invertPoly P)` equals `topB P` at inverted arguments
(up to the monomial factor `x₀ x₁⁴ x₂⁶ y₀ y₁ y₂ y₃`). -/
theorem eval_topA_invertPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {x₀ x₁ x₂ : K} (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    {y : Fin 4 → K} (hy : ∀ m, y m ≠ 0) :
    eval y (topA (invertPoly P) x₀ x₁ x₂) =
      x₀ * x₁ ^ 4 * x₂ ^ 6 * (y 0 * y 1 * y 2 * y 3) *
        eval (fun m ↦ (y m)⁻¹) (topB P x₀⁻¹ x₁⁻¹ x₂⁻¹) := by
  have hQi := isMultiAffine_invertPoly P
  have hne : ∀ v : Vertex 4, v ≠ top4V → topProfile x₀ x₁ x₂ y 0 v ≠ 0 := by
    intro v hv
    have hle : Cube.weight v ≤ 3 := by
      have := Cube.CountingCompletion.weight_le v
      have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv ((weight_eq_four_iff v).mp h4)
      omega
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
    rcases hcases with h | h | h | h
    · simp [topProfile, h, hx₀]
    · simp [topProfile, h, hx₁]
    · simp [topProfile, h, hx₂]
    · simp [topProfile, h, hy]
  have hslope : eval y (topA (invertPoly P) x₀ x₁ x₂) =
      slope4 (polyFn (invertPoly P)) (Function.update (topProfile x₀ x₁ x₂ y 0) top4V 0) := by
    rw [slope4_polyFn_eq_pderiv hQi, topProfile_update_top4V, eval_topA]
  rw [hslope, slope4_invertPoly_update_top4V_zero hMA _ hne, prod_topProfile_erase_top4V, eval_topB]
  congr 1
  have harg : (fun v ↦ if v = top4V then (0 : K) else (topProfile x₀ x₁ x₂ y 0 v)⁻¹) =
      topProfile x₀⁻¹ x₁⁻¹ x₂⁻¹ (fun m ↦ (y m)⁻¹) 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [topProfile_top4V]
    · simp only [hv, ↓reduceIte]
      have hle : Cube.weight v ≤ 3 := by
        have := Cube.CountingCompletion.weight_le v
        have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv ((weight_eq_four_iff v).mp h4)
        omega
      have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
      rcases hcases with h | h | h | h <;> simp [topProfile, h]
  change polyFn P _ = eval _ P
  rw [harg]; rfl

/-- Exact evaluation duality: `topB (invertPoly P)` equals `topA P` at inverted arguments
(up to the monomial factor `x₀ x₁⁴ x₂⁶ y₀ y₁ y₂ y₃`). -/
theorem eval_topB_invertPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {x₀ x₁ x₂ : K} (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    {y : Fin 4 → K} (hy : ∀ m, y m ≠ 0) :
    eval y (topB (invertPoly P) x₀ x₁ x₂) =
      x₀ * x₁ ^ 4 * x₂ ^ 6 * (y 0 * y 1 * y 2 * y 3) *
        eval (fun m ↦ (y m)⁻¹) (topA P x₀⁻¹ x₁⁻¹ x₂⁻¹) := by
  have hne : ∀ v : Vertex 4, v ≠ top4V → topProfile x₀ x₁ x₂ y 0 v ≠ 0 := by
    intro v hv
    have hle : Cube.weight v ≤ 3 := by
      have := Cube.CountingCompletion.weight_le v
      have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv ((weight_eq_four_iff v).mp h4)
      omega
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
    rcases hcases with h | h | h | h
    · simp [topProfile, h, hx₀]
    · simp [topProfile, h, hx₁]
    · simp [topProfile, h, hx₂]
    · simp [topProfile, h, hy]
  rw [eval_topB, ← topProfile_update_top4V x₀ x₁ x₂ y 0 0,
    eval_invertPoly_update_top4V_zero hMA _ hne, prod_topProfile_erase_top4V]
  congr 1
  have hprof : (fun v ↦ if v = top4V then (0 : K) else (topProfile x₀ x₁ x₂ y 0 v)⁻¹) =
      topProfile x₀⁻¹ x₁⁻¹ x₂⁻¹ (fun m ↦ (y m)⁻¹) 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [topProfile_top4V]
    · simp only [hv, ↓reduceIte]
      have hle : Cube.weight v ≤ 3 := by
        have := Cube.CountingCompletion.weight_le v
        have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv ((weight_eq_four_iff v).mp h4)
        omega
      have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
      rcases hcases with h | h | h | h <;> simp [topProfile, h]
  rw [hprof, slope4_polyFn_eq_pderiv hMA, eval_topA]

/-- Exact fixed-point identity for `b1Poly` under coordinate inversion! -/
theorem eval_b1Poly_inv {y : Fin 4 → K} (hy : ∀ m, y m ≠ 0) :
    (y 0 * y 1 * y 2 * y 3) * eval (fun m ↦ (y m)⁻¹) b1Poly = eval y b1Poly := by
  rw [eval_b1Poly, eval_b1Poly]
  have h0 := hy 0; have h1 := hy 1; have h2 := hy 2; have h3 := hy 3
  field_simp [h0, h1, h2, h3]
  ring

/-- Exact fixed-point identity for `b2Poly` under coordinate inversion! -/
theorem eval_b2Poly_inv {y : Fin 4 → K} (hy : ∀ m, y m ≠ 0) :
    (y 0 * y 1 * y 2 * y 3) * eval (fun m ↦ (y m)⁻¹) b2Poly = eval y b2Poly := by
  rw [eval_b2Poly, eval_b2Poly]
  have h0 := hy 0; have h1 := hy 1; have h2 := hy 2; have h3 := hy 3
  field_simp [h0, h1, h2, h3]
  ring

/-- `topA (invertPoly P) ≡ 0 ↔ topB P ≡ 0` over any infinite field! -/
theorem topA_invertPoly_eq_zero_iff [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) :
    (∀ x₀ x₁ x₂ : K, topA (invertPoly P) x₀ x₁ x₂ = 0) ↔
    (∀ x₀ x₁ x₂ : K, topB P x₀ x₁ x₂ = 0) := by
  have fwd : ∀ {Q : MvPolynomial (Vertex 4) K}, IsMultiAffine Q →
      (∀ x₀ x₁ x₂ : K, topA (invertPoly Q) x₀ x₁ x₂ = 0) →
      (∀ x₀ x₁ x₂ : K, topB Q x₀ x₁ x₂ = 0) := by
    intro Q hQMA h0
    have hpoly : topBPoly Q = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := ∏ i : Fin 3 ⊕ Fin 4, (X i : MvPolynomial (Fin 3 ⊕ Fin 4) K))
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_ne_zero i) fun p hp ↦ ?_
      rw [map_prod, Finset.prod_ne_zero_iff] at hp
      have hpne : ∀ i, p i ≠ 0 := fun i ↦ by simpa using hp i (Finset.mem_univ i)
      let x : Fin 3 → K := fun j ↦ p (Sum.inl j)
      let y : Fin 4 → K := fun m ↦ p (Sum.inr m)
      have hxne : ∀ j, x j ≠ 0 := fun j ↦ hpne (Sum.inl j)
      have hyne : ∀ m, y m ≠ 0 := fun m ↦ hpne (Sum.inr m)
      have hpeq : p = Sum.elim x y := by funext i; cases i <;> rfl
      rw [hpeq, eval_topBPoly]
      have hinv := eval_topA_invertPoly hQMA (inv_ne_zero (hxne 0)) (inv_ne_zero (hxne 1))
        (inv_ne_zero (hxne 2)) (fun m ↦ inv_ne_zero (hyne m))
      rw [h0 _ _ _, map_zero, inv_inv, inv_inv, inv_inv] at hinv
      have hyeq : (fun m ↦ ((y m)⁻¹)⁻¹) = y := funext fun m ↦ inv_inv (y m)
      rw [hyeq] at hinv
      have hfac_ne : (x 0)⁻¹ * (x 1)⁻¹ ^ 4 * (x 2)⁻¹ ^ 6 * ((y 0)⁻¹ * (y 1)⁻¹ * (y 2)⁻¹ * (y 3)⁻¹) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero (hxne 0)) (pow_ne_zero 4 (inv_ne_zero (hxne 1))))
          (pow_ne_zero 6 (inv_ne_zero (hxne 2))))
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero (hyne 0)) (inv_ne_zero (hyne 1)))
            (inv_ne_zero (hyne 2))) (inv_ne_zero (hyne 3)))
      exact (mul_eq_zero.mp hinv.symm).resolve_left hfac_ne
    intro x₀ x₁ x₂
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Fin 4) K))
      one_ne_zero fun y _ ↦ ?_
    have hev := congrArg (MvPolynomial.eval (Sum.elim ![x₀, x₁, x₂] y)) hpoly
    simpa [eval_topBPoly] using hev
  constructor
  · exact fwd hMA
  · intro hB x₀ x₁ x₂
    have hpoly : topAPoly (invertPoly P) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := ∏ i : Fin 3 ⊕ Fin 4, (X i : MvPolynomial (Fin 3 ⊕ Fin 4) K))
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_ne_zero i) fun p hp ↦ ?_
      rw [map_prod, Finset.prod_ne_zero_iff] at hp
      have hpne : ∀ i, p i ≠ 0 := fun i ↦ by simpa using hp i (Finset.mem_univ i)
      let x : Fin 3 → K := fun j ↦ p (Sum.inl j)
      let y' : Fin 4 → K := fun m ↦ p (Sum.inr m)
      have hpeq : p = Sum.elim x y' := by funext i; cases i <;> rfl
      rw [hpeq, eval_topAPoly, eval_topA_invertPoly hMA (hpne (Sum.inl 0)) (hpne (Sum.inl 1))
        (hpne (Sum.inl 2)) (fun m ↦ hpne (Sum.inr m)), hB _ _ _, map_zero, mul_zero]
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Fin 4) K))
      one_ne_zero fun y _ ↦ ?_
    have hev := congrArg (MvPolynomial.eval (Sum.elim ![x₀, x₁, x₂] y)) hpoly
    simpa [eval_topAPoly] using hev

/-- `topB (invertPoly P) ≡ 0 ↔ topA P ≡ 0` over any infinite field! -/
theorem topB_invertPoly_eq_zero_iff [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) :
    (∀ x₀ x₁ x₂ : K, topB (invertPoly P) x₀ x₁ x₂ = 0) ↔
    (∀ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ = 0) := by
  have h := topA_invertPoly_eq_zero_iff (P := invertPoly P) (isMultiAffine_invertPoly P)
  rw [invertPoly_involutive hMA] at h
  exact h.symm

private theorem eval_diag_pderiv_b1 (t : K) (m : Fin 4) :
    eval (fun _ ↦ t) (pderiv m (b1Poly : MvPolynomial (Fin 4) K)) = 0 := by
  fin_cases m <;> simp [b1Poly, map_sub, Derivation.leibniz, pderiv_X]

private theorem eval_diag_pderiv_b2 (t : K) (m : Fin 4) :
    eval (fun _ ↦ t) (pderiv m (b2Poly : MvPolynomial (Fin 4) K)) = 0 := by
  fin_cases m <;> simp [b2Poly, map_sub, Derivation.leibniz, pderiv_X]

/-- **Order-2 Inversion Duality (`topA → topB`)**:
If `topA P` has diagonal vanishing order `≥ 2` (`diagTaylor1Vec = 0` everywhere), then
`topB (invertPoly P)` ALSO has diagonal vanishing order `≥ 2` everywhere! -/
theorem diagTaylor1_topB_invertPoly_of_topA [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hL : layerPoly P = 0)
    (hA1 : ∀ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m = 0) :
    ∀ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topB (invertPoly P) x₀ x₁ x₂) m = 0 := by
  intro x₀ x₁ x₂ x₃ m
  have hpoly : topBDiagDerivPoly (invertPoly P) m = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (X 0 * X 1 * X 2 : MvPolynomial (Fin 4) K))
      (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (X_ne_zero 2)) fun x hx ↦ ?_
    simp only [map_mul, eval_X] at hx
    have hx0 : x 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hx1 : x 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hx2 : x 2 ≠ 0 := right_ne_zero_of_mul hx
    rw [eval_topBDiagDerivPoly]
    have hA_span := eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topA hMA (x 0)⁻¹ (x 1)⁻¹ (x 2)⁻¹)
      (eval_diag_topA_eq_zero hMA hL (x 0)⁻¹ (x 1)⁻¹ (x 2)⁻¹) (hA1 (x 0)⁻¹ (x 1)⁻¹ (x 2)⁻¹)
    set p₁ := (topA P (x 0)⁻¹ (x 1)⁻¹ (x 2)⁻¹).coeff (sqExp4 {0, 2})
    set p₂ := (topA P (x 0)⁻¹ (x 1)⁻¹ (x 2)⁻¹).coeff (sqExp4 {0, 1})
    set s := x 0 * x 1 ^ 4 * x 2 ^ 6
    have hB_eq : topB (invertPoly P) (x 0) (x 1) (x 2) = C (s * p₁) * b1Poly + C (s * p₂) * b2Poly := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := ∏ k : Fin 4, (X k : MvPolynomial (Fin 4) K))
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ X_ne_zero k) fun y hy ↦ ?_)
      rw [map_prod, Finset.prod_ne_zero_iff] at hy
      have hyne : ∀ k, y k ≠ 0 := fun k ↦ by simpa using hy k (Finset.mem_univ k)
      rw [map_sub, eval_topB_invertPoly hMA hx0 hx1 hx2 hyne, hA_span]
      simp only [map_add, map_mul, eval_C]
      have hb1 := eval_b1Poly_inv hyne
      have hb2 := eval_b2Poly_inv hyne
      dsimp only [s]
      linear_combination (x 0 * x 1 ^ 4 * x 2 ^ 6 * p₁) * hb1 +
        (x 0 * x 1 ^ 4 * x 2 ^ 6 * p₂) * hb2
    rw [hB_eq]
    unfold diagTaylor1Vec
    rw [map_add, pderiv_C_mul, pderiv_C_mul, map_add, eval_mul, eval_mul,
      eval_diag_pderiv_b1, eval_diag_pderiv_b2]
    ring
  have hev := congrArg (MvPolynomial.eval ![x₀, x₁, x₂, x₃]) hpoly
  simpa [eval_topBDiagDerivPoly] using hev

/-- **Order-2 Inversion Duality (`topB → topA`)**:
If `topB P` has diagonal vanishing order `≥ 2` (`diagTaylor1Vec = 0` everywhere), then
`topA (invertPoly P)` ALSO has diagonal vanishing order `≥ 2` everywhere! -/
theorem diagTaylor1_topA_invertPoly_of_topB [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hL : layerPoly P = 0)
    (hB1 : ∀ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m = 0) :
    ∀ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topA (invertPoly P) x₀ x₁ x₂) m = 0 := by
  intro x₀ x₁ x₂ x₃ m
  have hpoly : topADiagDerivPoly (invertPoly P) m = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (X 0 * X 1 * X 2 : MvPolynomial (Fin 4) K))
      (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (X_ne_zero 2)) fun x hx ↦ ?_
    simp only [map_mul, eval_X] at hx
    have hx0 : x 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hx1 : x 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hx2 : x 2 ≠ 0 := right_ne_zero_of_mul hx
    rw [eval_topADiagDerivPoly]
    have hB_span := eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topB hMA (x 0)⁻¹ (x 1)⁻¹ (x 2)⁻¹)
      (eval_diag_topB_eq_zero hMA hL (x 0)⁻¹ (x 1)⁻¹ (x 2)⁻¹) (hB1 (x 0)⁻¹ (x 1)⁻¹ (x 2)⁻¹)
    set q₁ := (topB P (x 0)⁻¹ (x 1)⁻¹ (x 2)⁻¹).coeff (sqExp4 {0, 2})
    set q₂ := (topB P (x 0)⁻¹ (x 1)⁻¹ (x 2)⁻¹).coeff (sqExp4 {0, 1})
    set s := x 0 * x 1 ^ 4 * x 2 ^ 6
    have hA_eq : topA (invertPoly P) (x 0) (x 1) (x 2) = C (s * q₁) * b1Poly + C (s * q₂) * b2Poly := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := ∏ k : Fin 4, (X k : MvPolynomial (Fin 4) K))
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ X_ne_zero k) fun y hy ↦ ?_)
      rw [map_prod, Finset.prod_ne_zero_iff] at hy
      have hyne : ∀ k, y k ≠ 0 := fun k ↦ by simpa using hy k (Finset.mem_univ k)
      rw [map_sub, eval_topA_invertPoly hMA hx0 hx1 hx2 hyne, hB_span]
      simp only [map_add, map_mul, eval_C]
      have hb1 := eval_b1Poly_inv hyne
      have hb2 := eval_b2Poly_inv hyne
      dsimp only [s]
      linear_combination (x 0 * x 1 ^ 4 * x 2 ^ 6 * q₁) * hb1 +
        (x 0 * x 1 ^ 4 * x 2 ^ 6 * q₂) * hb2
    rw [hA_eq]
    unfold diagTaylor1Vec
    rw [map_add, pderiv_C_mul, pderiv_C_mul, map_add, eval_mul, eval_mul,
      eval_diag_pderiv_b1, eval_diag_pderiv_b2]
    ring
  have hev := congrArg (MvPolynomial.eval ![x₀, x₁, x₂, x₃]) hpoly
  simpa [eval_topADiagDerivPoly] using hev

end Weight3InversionDuality

/-! ## All-Degree Case A3-Exact & Case B1 Weight-2 Collapse (`midA`, `midB`) -/

section Weight2Collapse

/-- Ordered enumeration of the 6 weight-2 vertices of the 4-cube, indexed by the missing pair:
`0 ↔ {2,3}`, `1 ↔ {1,3}`, `2 ↔ {1,2}`, `3 ↔ {0,3}`, `4 ↔ {0,2}`, `5 ↔ {0,1}`. -/
def lagW2 (s : Fin 6) : Vertex 4 :=
  match s with
  | ⟨0, _⟩ => ![false, false, true, true]
  | ⟨1, _⟩ => ![false, true, false, true]
  | ⟨2, _⟩ => ![false, true, true, false]
  | ⟨3, _⟩ => ![true, false, false, true]
  | ⟨4, _⟩ => ![true, false, true, false]
  | ⟨5, _⟩ => ![true, true, false, false]

/-- Inverse lookup for weight-2 vertices of `Vertex 4`. -/
def lagW2Idx (v : Vertex 4) : Fin 6 :=
  if v 0 = false ∧ v 1 = false then 0
  else if v 0 = false ∧ v 2 = false then 1
  else if v 0 = false ∧ v 3 = false then 2
  else if v 1 = false ∧ v 2 = false then 3
  else if v 1 = false ∧ v 3 = false then 4
  else 5

theorem weight_lagW2 (s : Fin 6) : Cube.weight (lagW2 s) = 2 := by
  revert s; decide

theorem lagW2Idx_lagW2 (s : Fin 6) : lagW2Idx (lagW2 s) = s := by
  revert s; decide

theorem lagW2_lagW2Idx {v : Vertex 4} (hv : Cube.weight v = 2) : lagW2 (lagW2Idx v) = v := by
  revert v hv; decide

/-- The 6 edges of `Edge5` appearing on the weight-2 slots of upper face `k : Fin 5`. -/
def faceW2Edge (k : Fin 5) (s : Fin 6) : Edge5 :=
  edge5OfW3 ⟨Fin.insertNth k true (lagW2 s), by revert k s; decide⟩

/-- The 3-step shift map on `Fin 6 → K` induced by comparing upper faces `4` and `0`! -/
def midShift {K : Type*} (p q r : K) (w : Fin 6 → K) : Fin 6 → K :=
  ![p, q, r, w 0, w 1, w 3]

/-- Three consecutive applications of `midShift` turn ANY `w : Fin 6 → K` into ANY `v : Fin 6 → K`! -/
theorem midShift_three {K : Type*} (w v : Fin 6 → K) (z₁ z₂ z₃ : K) :
    midShift (v 0) (v 1) (v 2)
      (midShift (v 3) (v 4) z₃
        (midShift (v 5) z₁ z₂ w)) = v := by
  funext s; fin_cases s <;> rfl

/-- Exact edge correspondence between upper face `0` and upper face `4`! -/
theorem faceW2Edge_four_vs_zero :
    faceW2Edge 4 3 = faceW2Edge 0 0 ∧
    faceW2Edge 4 4 = faceW2Edge 0 1 ∧
    faceW2Edge 4 5 = faceW2Edge 0 3 := by
  decide

/-- The 6 edges of upper face `0` and the 3 new edges of upper face `4` are 9 pairwise distinct edges! -/
def midEdge9 : Fin 9 → Edge5 :=
  ![faceW2Edge 4 0, faceW2Edge 4 1, faceW2Edge 4 2,
    faceW2Edge 0 0, faceW2Edge 0 1, faceW2Edge 0 2,
    faceW2Edge 0 3, faceW2Edge 0 4, faceW2Edge 0 5]

theorem midEdge9_injective : Function.Injective midEdge9 := by
  intro a b h; revert a b h; decide

/-- Weight-2 profile on the 4-cube: weights `0, 1, 3, 4` are fixed at `x₁, x₂, c, z`,
and the 6 weight-2 vertices take free values `w : Fin 6 → K`. -/
def midProfile {K : Type*} (x₁ x₂ c : K) (w : Fin 6 → K) (z : K) (v : Vertex 4) : K :=
  if Cube.weight v = 0 then x₁
  else if Cube.weight v = 1 then x₂
  else if Cube.weight v = 2 then w (lagW2Idx v)
  else if Cube.weight v = 3 then c
  else z

theorem midProfile_top4V {K : Type*} (x₁ x₂ c : K) (w : Fin 6 → K) (z : K) :
    midProfile x₁ x₂ c w z top4V = z := by
  simp [midProfile, show Cube.weight top4V = 4 by decide]

theorem midProfile_update_top4V {K : Type*} (x₁ x₂ c : K) (w : Fin 6 → K) (z z' : K) :
    Function.update (midProfile x₁ x₂ c w z) top4V z' = midProfile x₁ x₂ c w z' := by
  funext v
  by_cases hv : v = top4V
  · subst hv; simp [midProfile_top4V]
  · rw [Function.update_of_ne hv]
    have hle : Cube.weight v ≤ 3 := by
      have := Cube.CountingCompletion.weight_le v
      have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv ((weight_eq_four_iff v).mp h4)
      omega
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
    rcases hcases with h | h | h | h <;> simp [midProfile, h]

variable {K : Type*} [Field K]

/-- Substitution vector for the 6-variable weight-2 restriction `midA`, `midB`. -/
noncomputable def midSubstVec (x₁ x₂ c z : K) (v : Vertex 4) : MvPolynomial (Fin 6) K :=
  if Cube.weight v = 0 then C x₁
  else if Cube.weight v = 1 then C x₂
  else if Cube.weight v = 2 then X (lagW2Idx v)
  else if Cube.weight v = 3 then C c
  else C z

/-- Top-derivative weight-2 restriction `A_mid(x₁, x₂, c; w) ∈ K[Fin 6]`. -/
noncomputable def midA (P : MvPolynomial (Vertex 4) K) (x₁ x₂ c : K) : MvPolynomial (Fin 6) K :=
  aeval (midSubstVec x₁ x₂ c 0) (pderiv top4V P)

/-- Top-free weight-2 restriction `B_mid(x₁, x₂, c; w) ∈ K[Fin 6]`. -/
noncomputable def midB (P : MvPolynomial (Vertex 4) K) (x₁ x₂ c : K) : MvPolynomial (Fin 6) K :=
  aeval (midSubstVec x₁ x₂ c 0) P

theorem eval_midSubstVec (x₁ x₂ c z : K) (w : Fin 6 → K) (v : Vertex 4) :
    eval w (midSubstVec x₁ x₂ c z v) = midProfile x₁ x₂ c w z v := by
  unfold midSubstVec midProfile
  split_ifs <;> simp

theorem eval_midA (P : MvPolynomial (Vertex 4) K) (x₁ x₂ c : K) (w : Fin 6 → K) :
    eval w (midA P x₁ x₂ c) = eval (midProfile x₁ x₂ c w 0) (pderiv top4V P) := by
  unfold midA
  rw [eval_aeval_eq]
  congr 2; funext v; exact eval_midSubstVec x₁ x₂ c 0 w v

theorem eval_midB (P : MvPolynomial (Vertex 4) K) (x₁ x₂ c : K) (w : Fin 6 → K) :
    eval w (midB P x₁ x₂ c) = eval (midProfile x₁ x₂ c w 0) P := by
  unfold midB
  rw [eval_aeval_eq]
  congr 2; funext v; exact eval_midSubstVec x₁ x₂ c 0 w v

/-- **All-Degree Case A3-Exact / Case B1 Weight-2 Collapse Theorem (`d ≤ 16`)**:
For ANY multiaffine polynomial `P : MvPolynomial (Vertex 4) K` over an infinite field `K`
satisfying `∀ i, crossPoly4 (polyFn P) i 0 = 0`, if at `(x₀, x₁, x₂) ∈ K³` there exists `c : K`
such that `topA P x₀ x₁ x₂ ≠ 0` and `topB P x₀ x₁ x₂ = C (-c) * topA P x₀ x₁ x₂`
(covering exact proportionality AND `topB = 0` at `c = 0`), then `midB P x₁ x₂ c` and
`midA P x₁ x₂ c` MUST BE **PROPORTIONAL** on ALL of `K⁶`:
`eval w (midB P x₁ x₂ c) * eval v (midA P x₁ x₂ c) = eval v (midB P x₁ x₂ c) * eval w (midA P x₁ x₂ c)`! -/
theorem midAB_proportional_of_top_proportional [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0)
    {x₀ x₁ x₂ c : K} (hAne : topA P x₀ x₁ x₂ ≠ 0)
    (hprop : topB P x₀ x₁ x₂ = C (-c) * topA P x₀ x₁ x₂) :
    ∀ w v : Fin 6 → K,
      eval w (midB P x₁ x₂ c) * eval v (midA P x₁ x₂ c) =
      eval v (midB P x₁ x₂ c) * eval w (midA P x₁ x₂ c) := by
  classical
  set A := midA P x₁ x₂ c
  set B := midB P x₁ x₂ c
  by_cases hA0 : A = 0
  · intro w v; simp [hA0]
  let topAFace (j : Fin 5) : MvPolynomial Edge5 K := rename (edge5Of j) (topA P x₀ x₁ x₂)
  have htopAFace_ne (j : Fin 5) : topAFace j ≠ 0 := fun h0 ↦
    hAne (MvPolynomial.rename_injective (edge5Of j) (edge5Of_injective_right j) (by simpa [topAFace] using h0))
  have hstep_on (u : Edge5 → K) (hu : ∀ j : Fin 5, eval u (topAFace j) ≠ 0) :
      eval (fun s ↦ u (faceW2Edge 4 s)) B * eval (fun s ↦ u (faceW2Edge 0 s)) A =
      eval (fun s ↦ u (faceW2Edge 0 s)) B * eval (fun s ↦ u (faceW2Edge 4 s)) A := by
    let a : InitialData 4 K := w3PerturbInit x₀ x₁ x₂ 0 u 1
    have hQ := multiAffine4_polyFn hMA
    have hlow_prof (j : Fin 5) : lower4 a j =
        topProfile x₀ x₁ x₂ (fun m ↦ u (edge5Of j m)) 0 := by
      funext v
      by_cases hv : v = top4V
      · subst hv; simp [lower4, ext0, weight_insertNth_false_top4V j, topProfile_top4V]
      · simpa [a] using lower4_w3PerturbInit_of_ne_top x₀ x₁ x₂ 0 u 1 j hv
    have hla (j : Fin 5) : eval a (lowerA4 (polyFn P) j) = eval u (topAFace j) := by
      rw [eval_lowerA4 hQ, slope4_polyFn_eq_pderiv hMA, hlow_prof j, ← eval_topA]
      dsimp only [topAFace]; rw [eval_rename]; rfl
    have hlb (j : Fin 5) : eval a (lowerB4 (polyFn P) j) = (-c) * eval u (topAFace j) := by
      rw [eval_lowerB4 hQ, hlow_prof j]
      change eval (topProfile x₀ x₁ x₂ (fun m ↦ u (edge5Of j m)) 0) P = _
      rw [← eval_topB, hprop, map_mul, eval_C]
      dsimp only [topAFace]; rw [eval_rename]; rfl
    have hprod_ne (k : Fin 5) : (∏ v ∈ Finset.univ.erase top4V, eval a (upperD4 (polyFn P) 1 k v)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v hv ↦ by
        dsimp only [upperD4]
        rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
        · simp only [hw3, ↓reduceIte, map_one, ne_eq, one_ne_zero, not_false_eq_true]
        · simp only [hw4, lt_irrefl, ↓reduceIte, hla]; exact hu _
        · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 (Finset.mem_erase.mp hv).1
    have hupper_match (k : Fin 5) (v : Vertex 4) (hv : v ≠ top4V) :
        eval a (upperN4 (polyFn P) 0 k v) =
          eval a (upperD4 (polyFn P) 1 k v) * midProfile x₁ x₂ c (fun s ↦ u (faceW2Edge k s)) 0 v := by
      dsimp only [upperN4, upperD4]
      rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
      · have hws := weight_insertNth_true_eq_succ' k v
        simp only [hw3, ↓reduceDIte, ↓reduceIte, map_one, one_mul, eval_X, a, w3PerturbInit]
        have hlt3 : Cube.weight v ≤ 2 := by omega
        have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 := by omega
        rcases hcases with h | h | h
        · simp [hws, h, midProfile]
        · simp [hws, h, midProfile]
        · simp only [hws, h, show (2 + 1 : ℕ) ≠ 0 by decide, show (2 + 1 : ℕ) ≠ 1 by decide,
            show (2 + 1 : ℕ) ≠ 2 by decide, ↓reduceIte, zero_add, midProfile,
            show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
          have hv2 : v = lagW2 (lagW2Idx v) := (lagW2_lagW2Idx h).symm
          congr 1; unfold faceW2Edge; congr 1; apply Subtype.ext; simp [← hv2]
      · have hws := weight_insertNth_true_eq_succ' k v
        have hv3 : Cube.weight v = 3 := by omega
        simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, map_neg, hlb, hla, midProfile, hv3,
          show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
        ring
      · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv
    have hub_eq (k : Fin 5) : eval a (upperB4 (polyFn P) k) =
        (∏ v ∈ Finset.univ.erase top4V, eval a (upperD4 (polyFn P) 1 k v)) *
          eval (fun s ↦ u (faceW2Edge k s)) B := by
      rw [upperB4, eval_homog4, eval_midB]
      have hsc := homog4_scaled hQ (n := fun v ↦ eval a (upperN4 (polyFn P) 0 k v))
        (d := fun v ↦ eval a (upperD4 (polyFn P) 1 k v))
        (f := midProfile x₁ x₂ c (fun s ↦ u (faceW2Edge k s)) 0) (fun v ↦ by
          by_cases hv : v = top4V
          · subst hv
            simp only [upperN4_top4V, upperD4_top4V, map_zero, map_one, one_mul, midProfile_top4V]
          · exact hupper_match k v hv)
      rw [hsc]
      have hdT : eval a (upperD4 (polyFn P) 1 k top4V) = 1 := by
        simp only [upperD4_top4V, map_one]
      rw [prod_univ_eq_erase_of_apply_eq_one (fun v ↦ eval a (upperD4 (polyFn P) 1 k v)) top4V hdT]
      rfl
    have hua_eq (k : Fin 5) : eval a (upperA4 (polyFn P) k) =
        (∏ v ∈ Finset.univ.erase top4V, eval a (upperD4 (polyFn P) 1 k v)) *
          eval (fun s ↦ u (faceW2Edge k s)) A := by
      rw [upperA4, eval_homog4, eval_midA]
      have hsc := homog4_slope4_of_scaled hQ (n := fun v ↦ eval a (upperN4 (polyFn P) 1 k v))
        (d := fun v ↦ eval a (upperD4 (polyFn P) 0 k v))
        (f := midProfile x₁ x₂ c (fun s ↦ u (faceW2Edge k s)) 0)
        (by simp only [upperN4_top4V, map_one])
        (by simp only [upperD4_top4V, map_zero])
        (fun v hv ↦ by
          rw [upperN4_of_ne_top4V _ 1 0 k hv, upperD4_of_ne_top4V _ 0 1 k hv]
          exact hupper_match k v hv)
      rw [hsc, slope4_polyFn_eq_pderiv hMA, midProfile_update_top4V]
      have hprod_eq : (∏ v ∈ Finset.univ.erase top4V, eval a (upperD4 (polyFn P) 0 k v)) =
          ∏ v ∈ Finset.univ.erase top4V, eval a (upperD4 (polyFn P) 1 k v) :=
        Finset.prod_congr rfl fun v hv ↦
          congrArg (eval a) (upperD4_of_ne_top4V (polyFn P) 0 1 k (Finset.mem_erase.mp hv).1)
      rw [hprod_eq]
    have hc0 : eval a (crossPoly4 (polyFn P) 4 0) = 0 := by rw [hcross 4, map_zero]
    simp only [crossPoly4, map_sub, map_mul, hub_eq, hua_eq] at hc0
    have hfac : (∏ v ∈ Finset.univ.erase top4V, eval a (upperD4 (polyFn P) 1 4 v)) *
        (∏ v ∈ Finset.univ.erase top4V, eval a (upperD4 (polyFn P) 1 0 v)) *
        (eval (fun s ↦ u (faceW2Edge 4 s)) B * eval (fun s ↦ u (faceW2Edge 0 s)) A -
         eval (fun s ↦ u (faceW2Edge 0 s)) B * eval (fun s ↦ u (faceW2Edge 4 s)) A) = 0 := by
      linear_combination hc0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (hprod_ne 4) (hprod_ne 0)))
  let crossEdge : MvPolynomial Edge5 K :=
    rename (faceW2Edge 4) B * rename (faceW2Edge 0) A -
    rename (faceW2Edge 0) B * rename (faceW2Edge 4) A
  have hcrossEdge0 : crossEdge = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := ∏ j : Fin 5, topAFace j) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ htopAFace_ne j) fun u hu ↦ ?_
    rw [map_prod, Finset.prod_ne_zero_iff] at hu
    simp only [crossEdge, map_sub, map_mul, eval_rename]
    exact sub_eq_zero.mpr (hstep_on u fun j ↦ hu j (Finset.mem_univ j))
  have hstep (p q r : K) (w : Fin 6 → K) :
      eval (midShift p q r w) B * eval w A = eval w B * eval (midShift p q r w) A := by
    let vals : Fin 9 → K := ![p, q, r, w 0, w 1, w 2, w 3, w 4, w 5]
    let u : Edge5 → K := fun e ↦
      if h : ∃ idx : Fin 9, midEdge9 idx = e then vals (Classical.choose h) else 0
    have hu_eq (idx : Fin 9) : u (midEdge9 idx) = vals idx := by
      have hex : ∃ i : Fin 9, midEdge9 i = midEdge9 idx := ⟨idx, rfl⟩
      simp only [u, hex, ↓reduceDIte]
      rw [midEdge9_injective (Classical.choose_spec hex)]
    have h0 : (fun s ↦ u (faceW2Edge 0 s)) = w := by
      funext s; fin_cases s
      · exact hu_eq 3
      · exact hu_eq 4
      · exact hu_eq 5
      · exact hu_eq 6
      · exact hu_eq 7
      · exact hu_eq 8
    have h4 : (fun s ↦ u (faceW2Edge 4 s)) = midShift p q r w := by
      obtain ⟨he3, he4, he5⟩ := faceW2Edge_four_vs_zero
      funext s; fin_cases s
      · exact hu_eq 0
      · exact hu_eq 1
      · exact hu_eq 2
      · change u (faceW2Edge 4 3) = w 0; rw [he3]; exact hu_eq 3
      · change u (faceW2Edge 4 4) = w 1; rw [he4]; exact hu_eq 4
      · change u (faceW2Edge 4 5) = w 3; rw [he5]; exact hu_eq 6
    have hev := congrArg (MvPolynomial.eval u) hcrossEdge0
    simp only [crossEdge, map_sub, map_mul, eval_rename, map_zero] at hev
    change eval (fun s ↦ u (faceW2Edge 4 s)) B * eval (fun s ↦ u (faceW2Edge 0 s)) A -
      eval (fun s ↦ u (faceW2Edge 0 s)) B * eval (fun s ↦ u (faceW2Edge 4 s)) A = 0 at hev
    rw [h0, h4] at hev
    exact sub_eq_zero.mp hev
  let idxType := Fin 6 ⊕ Fin 6 ⊕ Fin 3
  let f1 : Fin 6 → idxType :=
    ![Sum.inr (Sum.inl 5), Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 1),
      Sum.inl 0, Sum.inl 1, Sum.inl 3]
  let f2 : Fin 6 → idxType :=
    ![Sum.inr (Sum.inl 3), Sum.inr (Sum.inl 4), Sum.inr (Sum.inr 2),
      Sum.inr (Sum.inl 5), Sum.inr (Sum.inr 0), Sum.inl 0]
  have hren_ne (f : Fin 6 → idxType) (hf : Function.Injective f) : rename f A ≠ 0 := fun h0 ↦
    hA0 (MvPolynomial.rename_injective f hf (by simpa using h0))
  let guard : MvPolynomial idxType K := rename f1 A * rename f2 A
  have hguard_ne : guard ≠ 0 :=
    mul_ne_zero
      (hren_ne f1 (by intro a b h; revert a b h; decide))
      (hren_ne f2 (by intro a b h; revert a b h; decide))
  let diffPoly : MvPolynomial idxType K :=
    rename Sum.inl B * rename (Sum.inr ∘ Sum.inl) A -
    rename (Sum.inr ∘ Sum.inl) B * rename Sum.inl A
  have hdiff0 : diffPoly = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hguard_ne fun p hp ↦ ?_
    let w : Fin 6 → K := fun s ↦ p (Sum.inl s)
    let v : Fin 6 → K := fun s ↦ p (Sum.inr (Sum.inl s))
    let z₁ : K := p (Sum.inr (Sum.inr 0))
    let z₂ : K := p (Sum.inr (Sum.inr 1))
    let z₃ : K := p (Sum.inr (Sum.inr 2))
    set y1 := midShift (v 5) z₁ z₂ w
    set y2 := midShift (v 3) (v 4) z₃ y1
    have hy3 : midShift (v 0) (v 1) (v 2) y2 = v := midShift_three w v z₁ z₂ z₃
    have hs1 : eval p (rename f1 A) = eval y1 A := by
      rw [eval_rename]; congr 2; funext s; fin_cases s <;> rfl
    have hs2 : eval p (rename f2 A) = eval y2 A := by
      rw [eval_rename]; congr 2; funext s; fin_cases s <;> rfl
    simp only [guard, map_mul, hs1, hs2] at hp
    have hA1 : eval y1 A ≠ 0 := left_ne_zero_of_mul hp
    have hA2 : eval y2 A ≠ 0 := right_ne_zero_of_mul hp
    have he1 := hstep (v 5) z₁ z₂ w
    have he2 := hstep (v 3) (v 4) z₃ y1
    have he3 := hstep (v 0) (v 1) (v 2) y2
    rw [hy3] at he3
    have hprod : (eval y1 A * eval y2 A) * (eval w B * eval v A - eval v B * eval w A) = 0 := by
      linear_combination
        -(eval y2 A * eval v A) * he1
        - (eval w A * eval v A) * he2
        - (eval w A * eval y1 A) * he3
    have hres := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hA1 hA2)
    change eval (p ∘ Sum.inl) B * eval (p ∘ (Sum.inr ∘ Sum.inl)) A -
      eval (p ∘ (Sum.inr ∘ Sum.inl)) B * eval (p ∘ Sum.inl) A = 0 at hres
    simpa only [diffPoly, map_sub, map_mul, eval_rename] using hres
  intro w v
  have hev := congrArg (MvPolynomial.eval (Sum.elim w (Sum.elim v (fun _ : Fin 3 ↦ 0)))) hdiff0
  simp only [diffPoly, map_sub, map_mul, eval_rename, map_zero] at hev
  have hl : (Sum.elim w (Sum.elim v (fun _ : Fin 3 ↦ (0 : K))) ∘ Sum.inl) = w := funext fun _ ↦ rfl
  have hr : (Sum.elim w (Sum.elim v (fun _ : Fin 3 ↦ (0 : K))) ∘ (Sum.inr ∘ Sum.inl)) = v :=
    funext fun _ ↦ rfl
  rw [hl, hr] at hev
  exact sub_eq_zero.mp hev

/-- **Case B1 (`topB = 0, topA ≠ 0`) Weight-2 Collapse Corollary**:
If `topB P x₀ x₁ x₂ = 0` and `topA P x₀ x₁ x₂ ≠ 0`, then `midB P x₁ x₂ 0` and `midA P x₁ x₂ 0`
are identically proportional on `K⁶`! -/
theorem midAB_proportional_of_topB_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0)
    {x₀ x₁ x₂ : K} (hAne : topA P x₀ x₁ x₂ ≠ 0) (hB0 : topB P x₀ x₁ x₂ = 0) :
    ∀ w v : Fin 6 → K,
      eval w (midB P x₁ x₂ 0) * eval v (midA P x₁ x₂ 0) =
      eval v (midB P x₁ x₂ 0) * eval w (midA P x₁ x₂ 0) :=
  midAB_proportional_of_top_proportional hMA hcross hAne (by simp [hB0])

end Weight2Collapse

end IntegrableSystems.BHCC.GlobalO1LevelIdeal
