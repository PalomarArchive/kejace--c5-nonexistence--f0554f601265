module

public import IntegrableSystems.BHCC.GlobalO1LevelIdeal.InversionAndMidCollapse

/-!
# All-Degree Pole-Regime Leading-Order Constraints (`r_A = 2, r_B = 1` & Dual `r_A = 1, r_B = 2`)

This module proves unconditional arbitrary-degree (`d ≤ 16`) pole-limit theorems for the
asymmetric diagonal-order regimes `(r_A, r_B) = (2, 1)` and `(1, 2)` of Branch II Subcase II.1
(`layerPoly P = 0`):

1. **Compact weight-factored pole polynomial `poleFacePoly` (`poleFacePoly_eval_ne_zero`,
   `poleFacePoly_eval_zero`, `poleFacePoly_coeff_one_of_topA_degLe2`)**:
   In the weight-3 perturbation `a_w(ε) = (x₀, x₁, x₂, x₃ + ε u_w)` when `topA` has order 2
   (`diagTaylor1Vec(topA) ≡ 0`) and `topB` has order 1 (`diagTaylor1Vec(topB) ≢ 0`), dividing
   each of the 4 weight-3 slots of `upperB4` and `upperA4` by `ε` yields univariate polynomials
   `ubP k, uaP k ∈ K[X]` whose `ε = 0` and `ε = X^1` coefficients are computed explicitly for
   EVERY degree `d ≤ 16`:
   - `(ubP k).eval 0 = (∏ m, (-β (k.succAbove m))) * (topB P x₁ x₂ x₃).coeff (sqExp4 univ)`;
   - `(uaP k).eval 0 = 0`;
   - `(uaP k).coeff 1 = (∏ m, (-β (k.succAbove m))) * ∑ s : Fin 6, w2w3TopDeriv P x₁ x₂ x₃ s * u (faceW2Edge k s)`.
2. **All-degree Pole Leading-Order Dichotomy (`pole_deg4_or_w2w3_vanish`, `d ≤ 16`)**:
   For ANY multiaffine `P` of arbitrary degree `d ≤ 16` over a characteristic-zero field `K`
   with `∀ i, crossPoly4 (polyFn P) i 0 = 0`, `layerPoly P = 0`, `diagTaylor1Vec(topA) ≡ 0`,
   `topA ≢ 0`, and `diagTaylor1Vec(topB) ≢ 0`:
   at EVERY `(x₁, x₂, x₃) ∈ K³`, EITHER `(topB P x₁ x₂ x₃).coeff (sqExp4 univ) = 0` OR all 6
   `(weight-2 × 4-weight-3 × top4V)` couplings `w2w3TopDeriv P x₁ x₂ x₃ s` vanish!
3. **Inversion-Dual Zero-Regime Theorem (`zero_regime_dual_vanish`, `d ≤ 16`)**:
   Via `InversionAndMidCollapse`'s `invertPoly` duality, every `AllDegCandidate P` in Case A3b
   (`r_A = 1, r_B = 2`) transfers directly to Case A2 for `invertPoly P`, forcing the exact dual
   leading-order vanishing dichotomy on `invertPoly P`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelIdeal

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg

section WeightFactoring

/-- The 4 weight-1 vertices of `Vertex 4`. -/
def w1Set : Finset (Vertex 4) :=
  Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 1)

/-- The 4 weight-3 vertices of `Vertex 4`. -/
def w3Set : Finset (Vertex 4) :=
  Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3)

theorem lagW2_injective : Function.Injective lagW2 := by
  intro a b h; revert a b h; decide

/-- Clean weight-layer factorization of any product over all 16 vertices of `Vertex 4`! -/
theorem prod_vertex4_by_weight {R : Type*} [CommMonoid R] (g : Vertex 4 → R) :
    (∏ v : Vertex 4, g v) =
      g bot4V * (∏ v ∈ w1Set, g v) * (∏ s : Fin 6, g (lagW2 s)) *
        (∏ m : Fin 4, g (lagW3 m)) * g top4V := by
  have hpart : (Finset.univ : Finset (Vertex 4)) =
      ((({bot4V} ∪ w1Set) ∪ Finset.univ.image lagW2) ∪ Finset.univ.image lagW3) ∪ {top4V} := by
    decide
  have hd1 : Disjoint ({bot4V} : Finset (Vertex 4)) w1Set := by decide
  have hd2 : Disjoint ({bot4V} ∪ w1Set) (Finset.univ.image lagW2) := by decide
  have hd3 : Disjoint (({bot4V} ∪ w1Set) ∪ Finset.univ.image lagW2) (Finset.univ.image lagW3) := by decide
  have hd4 : Disjoint ((({bot4V} ∪ w1Set) ∪ Finset.univ.image lagW2) ∪ Finset.univ.image lagW3) {top4V} := by decide
  conv_lhs => rw [hpart]
  rw [Finset.prod_union hd4, Finset.prod_union hd3, Finset.prod_union hd2, Finset.prod_union hd1,
    Finset.prod_singleton, Finset.prod_singleton,
    Finset.prod_image (fun _ _ _ _ h ↦ lagW2_injective h),
    Finset.prod_image (fun _ _ _ _ h ↦ lagW3_injective h)]

private theorem weight_insertNth_false_top4V' (j : Fin 5) :
    Cube.weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by revert j; decide

private theorem weight_insertNth_true_top4V'' (k : Fin 5) :
    Cube.weight (Fin.insertNth k true top4V) = 5 := by revert k; decide

private theorem weight_insertNth_true_eq_succ'' (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v) = Cube.weight v + 1 := by revert k v; decide

private theorem weight_insertNth_true_eq_four_iff'' (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v) = 4 ↔ Cube.weight v = 3 := by revert k v; decide

private theorem missCoord_insertNth_true_lagW3'' (k : Fin 5) (m : Fin 4) :
    missCoord (Fin.insertNth k true (lagW3 m)) = k.succAbove m := by revert k m; decide

end WeightFactoring

section PoleExpansion

variable {K : Type*} [Field K]

/-- The 4-fold weight-3 partial derivative `∂_{lagW3 0} ∂_{lagW3 1} ∂_{lagW3 2} ∂_{lagW3 3} Q`. -/
noncomputable def w3AllDeriv (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  pderiv (lagW3 0) (pderiv (lagW3 1) (pderiv (lagW3 2) (pderiv (lagW3 3) Q)))

/-- The 6 `(weight-2 × 4-weight-3 × top4V)` derivatives of `P` evaluated at `(x₁, x₂, x₃)`. -/
noncomputable def w2w3TopDeriv (P : MvPolynomial (Vertex 4) K) (x₁ x₂ x₃ : K) (s : Fin 6) : K :=
  eval (topProfile x₁ x₂ x₃ 0 0) (pderiv (lagW2 s) (w3AllDeriv (pderiv top4V P)))

private theorem pderiv_prod_X {σ R : Type*} [DecidableEq σ] [CommSemiring R] [Nontrivial R]
    (T : Finset σ) (u : σ) :
    pderiv u (∏ v ∈ T, (X v : MvPolynomial σ R)) =
      if u ∈ T then ∏ v ∈ T.erase u, X v else 0 := by
  by_cases hu : u ∈ T
  · simp only [hu, ↓reduceIte]
    rw [← Finset.mul_prod_erase T (fun v ↦ (X v : MvPolynomial σ R)) hu,
      Derivation.leibniz, pderiv_X_self]
    have h0 : pderiv u (∏ v ∈ T.erase u, (X v : MvPolynomial σ R)) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro hmem
      obtain ⟨w, hw, htw⟩ := Finset.mem_biUnion.mp
        (vars_prod (s := T.erase u) (f := fun v ↦ (X v : MvPolynomial σ R)) hmem)
      rw [vars_X, Finset.mem_singleton] at htw
      exact (Finset.mem_erase.mp hw).1 htw.symm
    simp only [h0, smul_eq_mul, mul_zero, mul_one, zero_add]
  · simp only [hu, ↓reduceIte]
    apply pderiv_eq_zero_of_notMem_vars
    intro hmem
    obtain ⟨w, hw, htw⟩ := Finset.mem_biUnion.mp
      (vars_prod (s := T) (f := fun v ↦ (X v : MvPolynomial σ R)) hmem)
    rw [vars_X, Finset.mem_singleton] at htw
    exact hu (htw ▸ hw)

/-- Generic 4-fold derivative of a squarefree monomial over an abstract variable type `σ`. -/
private theorem pderiv4_prod_X_gen {σ R : Type*} [DecidableEq σ] [CommSemiring R] [Nontrivial R]
    (S : Finset σ) (u₁ u₂ u₃ u₄ : σ)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h14 : u₁ ≠ u₄)
    (h23 : u₂ ≠ u₃) (h24 : u₂ ≠ u₄) (h34 : u₃ ≠ u₄) :
    pderiv u₄ (pderiv u₃ (pderiv u₂ (pderiv u₁ (∏ v ∈ S, (X v : MvPolynomial σ R))))) =
      if u₁ ∈ S ∧ u₂ ∈ S ∧ u₃ ∈ S ∧ u₄ ∈ S then
        ∏ v ∈ (((S.erase u₁).erase u₂).erase u₃).erase u₄, X v
      else 0 := by
  by_cases h1 : u₁ ∈ S
  · rw [pderiv_prod_X, ite_eq_left h1]
    by_cases h2 : u₂ ∈ S
    · have h2' : u₂ ∈ S.erase u₁ := Finset.mem_erase.mpr ⟨h12.symm, h2⟩
      rw [pderiv_prod_X, ite_eq_left h2']
      by_cases h3 : u₃ ∈ S
      · have h3' : u₃ ∈ (S.erase u₁).erase u₂ :=
          Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, h3⟩⟩
        rw [pderiv_prod_X, ite_eq_left h3']
        by_cases h4 : u₄ ∈ S
        · have h4' : u₄ ∈ ((S.erase u₁).erase u₂).erase u₃ :=
            Finset.mem_erase.mpr ⟨h34.symm, Finset.mem_erase.mpr ⟨h24.symm, Finset.mem_erase.mpr ⟨h14.symm, h4⟩⟩⟩
          rw [pderiv_prod_X, ite_eq_left h4', ite_eq_left ⟨h1, h2, h3, h4⟩]
        · have h4' : u₄ ∉ ((S.erase u₁).erase u₂).erase u₃ := fun h ↦
            h4 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
          rw [pderiv_prod_X, ite_eq_right h4', ite_eq_right (fun h ↦ h4 h.2.2.2)]
      · have h3' : u₃ ∉ (S.erase u₁).erase u₂ := fun h ↦
          h3 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        rw [pderiv_prod_X, ite_eq_right h3', map_zero, ite_eq_right (fun h ↦ h3 h.2.2.1)]
    · have h2' : u₂ ∉ S.erase u₁ := fun h ↦ h2 (Finset.mem_of_mem_erase h)
      rw [pderiv_prod_X, ite_eq_right h2', map_zero, map_zero, ite_eq_right (fun h ↦ h2 h.2.1)]
  · rw [pderiv_prod_X, ite_eq_right h1, map_zero, map_zero, map_zero, ite_eq_right (fun h ↦ h1 h.1)]

/-- Generic 5-fold derivative of a squarefree monomial over an abstract variable type `σ`. -/
private theorem pderiv5_prod_X_gen {σ R : Type*} [DecidableEq σ] [CommSemiring R] [Nontrivial R]
    (S : Finset σ) (u₁ u₂ u₃ u₄ u₅ : σ)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h14 : u₁ ≠ u₄) (h15 : u₁ ≠ u₅)
    (h23 : u₂ ≠ u₃) (h24 : u₂ ≠ u₄) (h25 : u₂ ≠ u₅)
    (h34 : u₃ ≠ u₄) (h35 : u₃ ≠ u₅) (h45 : u₄ ≠ u₅) :
    pderiv u₅ (pderiv u₄ (pderiv u₃ (pderiv u₂ (pderiv u₁ (∏ v ∈ S, (X v : MvPolynomial σ R)))))) =
      if u₁ ∈ S ∧ u₂ ∈ S ∧ u₃ ∈ S ∧ u₄ ∈ S ∧ u₅ ∈ S then
        ∏ v ∈ ((((S.erase u₁).erase u₂).erase u₃).erase u₄).erase u₅, X v
      else 0 := by
  rw [pderiv4_prod_X_gen S u₁ u₂ u₃ u₄ h12 h13 h14 h23 h24 h34]
  by_cases h14m : u₁ ∈ S ∧ u₂ ∈ S ∧ u₃ ∈ S ∧ u₄ ∈ S
  · rw [ite_eq_left h14m, pderiv_prod_X]
    by_cases h5 : u₅ ∈ S
    · have h5' : u₅ ∈ (((S.erase u₁).erase u₂).erase u₃).erase u₄ :=
        Finset.mem_erase.mpr ⟨h45.symm, Finset.mem_erase.mpr ⟨h35.symm,
          Finset.mem_erase.mpr ⟨h25.symm, Finset.mem_erase.mpr ⟨h15.symm, h5⟩⟩⟩⟩
      rw [ite_eq_left h5', ite_eq_left ⟨h14m.1, h14m.2.1, h14m.2.2.1, h14m.2.2.2, h5⟩]
    · have h5' : u₅ ∉ (((S.erase u₁).erase u₂).erase u₃).erase u₄ := fun h ↦
        h5 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
      rw [ite_eq_right h5', ite_eq_right (fun h ↦ h5 h.2.2.2.2)]
  · rw [ite_eq_right h14m, map_zero, ite_eq_right (fun h ↦ h14m ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)]

private theorem eval_sum_eq_mul_eval_of_multiaffine {σ R : Type*} [Fintype σ] [CommSemiring R]
    {Q : MvPolynomial σ R} (hMA : ∀ v, Q.degreeOf v ≤ 1)
    (g : σ → R) (c : R) (p : Finset σ → Polynomial R) (ε : R)
    (hpt : ∀ S : Finset σ, (p S).eval ε = c * ∏ v ∈ S, g v) :
    (∑ S : Finset σ, Polynomial.C (Q.coeff (sqExp S)) * p S).eval ε = c * eval g Q := by
  conv_rhs => rw [eq_sum_sqExp_of_multiaffine hMA]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    map_sum, map_mul, eval_C, map_prod, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [hpt S]; ring

private theorem eval_zero_sum_eq_mul_sum {ι R : Type*} [Fintype ι] [CommSemiring R]
    (c : ι → R) (p : ι → Polynomial R) (a : ι → R) (k : R)
    (hpt : ∀ i : ι, c i * (p i).eval 0 = k * a i) :
    (∑ i : ι, Polynomial.C (c i) * p i).eval 0 = k * ∑ i : ι, a i := by
  rw [Finset.mul_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, hpt i]

private theorem eval_pderiv4_of_multiaffine {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]
    {Q : MvPolynomial σ R} (hMA : ∀ v, Q.degreeOf v ≤ 1)
    (g : σ → R) (u₁ u₂ u₃ u₄ : σ) (h : Finset σ → R)
    (hpt : ∀ S : Finset σ,
      Q.coeff (sqExp S) * eval g (pderiv u₄ (pderiv u₃ (pderiv u₂ (pderiv u₁ (∏ v ∈ S, X v))))) = h S) :
    eval g (pderiv u₄ (pderiv u₃ (pderiv u₂ (pderiv u₁ Q)))) = ∑ S : Finset σ, h S := by
  conv_lhs => rw [eq_sum_sqExp_of_multiaffine hMA]
  simp only [map_sum, pderiv_C_mul, map_mul, eval_C]
  exact Finset.sum_congr rfl fun S _ ↦ hpt S

private theorem eval_pderiv5_of_multiaffine {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]
    {Q : MvPolynomial σ R} (hMA : ∀ v, Q.degreeOf v ≤ 1)
    (g : σ → R) (u₁ u₂ u₃ u₄ u₅ : σ) (h : Finset σ → R)
    (hpt : ∀ S : Finset σ,
      Q.coeff (sqExp S) *
        eval g (pderiv u₅ (pderiv u₄ (pderiv u₃ (pderiv u₂ (pderiv u₁ (∏ v ∈ S, X v)))))) = h S) :
    eval g (pderiv u₅ (pderiv u₄ (pderiv u₃ (pderiv u₂ (pderiv u₁ Q))))) = ∑ S : Finset σ, h S := by
  conv_lhs => rw [eq_sum_sqExp_of_multiaffine hMA]
  simp only [map_sum, pderiv_C_mul, map_mul, eval_C]
  exact Finset.sum_congr rfl fun S _ ↦ hpt S

/-- Weight-0/1/2 scalar weight of a subset `S : Finset (Vertex 4)` (assuming `top4V ∉ S`). -/
private def lowWeightVal (S : Finset (Vertex 4)) (x₁ x₂ x₃ : K) : K :=
  (if bot4V ∈ S then x₁ else 1) *
  (∏ v ∈ w1Set, if v ∈ S then x₂ else 1) *
  (∏ s : Fin 6, if lagW2 s ∈ S then x₃ else 1)

/-- Compact univariate pole polynomial for a single monomial `S : Finset (Vertex 4)`! -/
private noncomputable def poleMonomial (S : Finset (Vertex 4))
    (x₁ x₂ x₃ : K) (u6 : Fin 6 → K) (α : Fin 4 → K) (qB : Fin 4 → Polynomial K) : Polynomial K :=
  if top4V ∈ S then 0
  else
    (if bot4V ∈ S then Polynomial.C x₁ else 1) *
    (∏ v ∈ w1Set, if v ∈ S then Polynomial.C x₂ else 1) *
    (∏ s : Fin 6, if lagW2 s ∈ S then Polynomial.C x₃ + Polynomial.C (u6 s) * Polynomial.X else 1) *
    (∏ m : Fin 4, if lagW3 m ∈ S then -qB m else Polynomial.C (α m) * Polynomial.X)

/-- Full univariate pole polynomial `∑ S, C (Q.coeff (sqExp S)) * poleMonomial S ...`. -/
private noncomputable def poleFacePoly (Q : MvPolynomial (Vertex 4) K)
    (x₁ x₂ x₃ : K) (u6 : Fin 6 → K) (α : Fin 4 → K) (qB : Fin 4 → Polynomial K) : Polynomial K :=
  ∑ S : Finset (Vertex 4), Polynomial.C (Q.coeff (sqExp S)) * poleMonomial S x₁ x₂ x₃ u6 α qB

private theorem poleFacePoly_eq_sum (Q : MvPolynomial (Vertex 4) K)
    (x₁ x₂ x₃ : K) (u6 : Fin 6 → K) (α : Fin 4 → K) (qB : Fin 4 → Polynomial K) :
    poleFacePoly Q x₁ x₂ x₃ u6 α qB =
      ∑ S : Finset (Vertex 4), Polynomial.C (Q.coeff (sqExp S)) * poleMonomial S x₁ x₂ x₃ u6 α qB :=
  rfl

private theorem prod_eq_prod_ite {α R : Type*} [Fintype α] [DecidableEq α] [CommMonoid R]
    (S : Finset α) (f : α → R) :
    (∏ v ∈ S, f v) = ∏ v : α, if v ∈ S then f v else 1 := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem sqExp4_inj : Function.Injective sqExp4 := by
  intro S T h
  ext m
  have hm := congrFun (congrArg DFunLike.coe h) m
  simp only [sqExp4] at hm
  by_cases hS : m ∈ S <;> by_cases hT : m ∈ T <;> simp [hS, hT] at hm ⊢

private theorem poleMonomial_eval_ne_zero (S : Finset (Vertex 4))
    (x₁ x₂ x₃ : K) (u6 : Fin 6 → K) (α : Fin 4 → K) (qB : Fin 4 → Polynomial K)
    {ε : K} (hε : ε ≠ 0) (hα : ∀ m, α m ≠ 0) :
    (poleMonomial S x₁ x₂ x₃ u6 α qB).eval ε =
      (∏ m : Fin 4, (ε * α m)) *
        ∏ v ∈ S, (if Cube.weight v = 0 then x₁
          else if Cube.weight v = 1 then x₂
          else if Cube.weight v = 2 then x₃ + ε * u6 (lagW2Idx v)
          else if Cube.weight v = 3 then -(qB (lagW3Idx v)).eval ε / (ε * α (lagW3Idx v))
          else 0) := by
  let f : Vertex 4 → K := fun v ↦
    if Cube.weight v = 0 then x₁
    else if Cube.weight v = 1 then x₂
    else if Cube.weight v = 2 then x₃ + ε * u6 (lagW2Idx v)
    else if Cube.weight v = 3 then -(qB (lagW3Idx v)).eval ε / (ε * α (lagW3Idx v))
    else 0
  change _ = (∏ m : Fin 4, (ε * α m)) * ∏ v ∈ S, f v
  rw [prod_eq_prod_ite S f, prod_vertex4_by_weight (fun v ↦ if v ∈ S then f v else 1)]
  have hf_bot : f bot4V = x₁ := by simp [f, show Cube.weight bot4V = 0 by decide]
  have hf_top : f top4V = 0 := by simp [f, show Cube.weight top4V = 4 by decide]
  have hf_w1 : ∀ v ∈ w1Set, f v = x₂ := fun v hv ↦ by
    have hw : Cube.weight v = 1 := (Finset.mem_filter.mp hv).2
    simp [f, hw]
  have hf_w2 : ∀ s : Fin 6, f (lagW2 s) = x₃ + u6 s * ε := fun s ↦ by
    simp [f, weight_lagW2 s, lagW2Idx_lagW2 s, mul_comm]
  have hf_w3 : ∀ m : Fin 4, f (lagW3 m) = -(qB m).eval ε / (ε * α m) := fun m ↦ by
    simp [f, weight_lagW3 m, lagW3Idx_lagW3 m]
  by_cases hT : top4V ∈ S
  · simp [poleMonomial, hT, hf_top]
  · simp only [poleMonomial, hT, ↓reduceIte, mul_one, hf_bot,
      Polynomial.eval_mul, Polynomial.eval_prod]
    have he0 : (if bot4V ∈ S then Polynomial.C x₁ else 1).eval ε = if bot4V ∈ S then x₁ else 1 := by
      split_ifs <;> simp
    have he1 : (∏ v ∈ w1Set, (if v ∈ S then Polynomial.C x₂ else 1).eval ε) =
        ∏ v ∈ w1Set, if v ∈ S then f v else 1 :=
      Finset.prod_congr rfl fun v hv ↦ by split_ifs <;> simp [hf_w1 v hv]
    have he2 : (∏ s : Fin 6, (if lagW2 s ∈ S then Polynomial.C x₃ + Polynomial.C (u6 s) * Polynomial.X else 1).eval ε) =
        ∏ s : Fin 6, if lagW2 s ∈ S then f (lagW2 s) else 1 :=
      Finset.prod_congr rfl fun s _ ↦ by split_ifs <;> simp [hf_w2 s]
    have he3 : (∏ m : Fin 4, (if lagW3 m ∈ S then -qB m else Polynomial.C (α m) * Polynomial.X).eval ε) =
        (∏ m : Fin 4, (ε * α m)) * ∏ m : Fin 4, if lagW3 m ∈ S then f (lagW3 m) else 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      split_ifs
      · simp only [Polynomial.eval_neg, hf_w3 m]
        exact (mul_div_cancel₀ _ (mul_ne_zero hε (hα m))).symm
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one]
        ring
    rw [he0, he1, he2, he3]; ring

private theorem poleFacePoly_eval_ne_zero {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₁ x₂ x₃ : K) (u6 : Fin 6 → K) (α : Fin 4 → K) (qB : Fin 4 → Polynomial K)
    {ε : K} (hε : ε ≠ 0) (hα : ∀ m, α m ≠ 0) :
    (poleFacePoly Q x₁ x₂ x₃ u6 α qB).eval ε =
      (∏ m : Fin 4, (ε * α m)) *
        eval (fun v : Vertex 4 ↦
          if Cube.weight v = 0 then x₁
          else if Cube.weight v = 1 then x₂
          else if Cube.weight v = 2 then x₃ + ε * u6 (lagW2Idx v)
          else if Cube.weight v = 3 then -(qB (lagW3Idx v)).eval ε / (ε * α (lagW3Idx v))
          else 0) Q :=
  eval_sum_eq_mul_eval_of_multiaffine hMA _ _ _ ε fun S ↦
    poleMonomial_eval_ne_zero S x₁ x₂ x₃ u6 α qB hε hα

/-- For any subset `S : Finset (Vertex 4)`, the monomial `∏ v ∈ S, topSubstVec x₁ x₂ x₃ 0 v`
equals `C (lowWeightVal S x₁ x₂ x₃) * ∏ m : Fin 4, (if lagW3 m ∈ S then X m else 1)` (if `top4V ∉ S`)
and `0` (if `top4V ∈ S`). -/
private theorem prod_topSubstVec_eq (S : Finset (Vertex 4)) (x₁ x₂ x₃ : K) :
    (∏ v ∈ S, topSubstVec x₁ x₂ x₃ 0 v) =
      if top4V ∈ S then 0
      else C (lowWeightVal S x₁ x₂ x₃) * ∏ m : Fin 4, (if lagW3 m ∈ S then X m else 1) := by
  rw [prod_eq_prod_ite S (topSubstVec x₁ x₂ x₃ 0),
    prod_vertex4_by_weight (fun v ↦ if v ∈ S then topSubstVec x₁ x₂ x₃ 0 v else 1)]
  have htop : topSubstVec x₁ x₂ x₃ 0 top4V = (0 : MvPolynomial (Fin 4) K) := by
    simp [topSubstVec, show Cube.weight top4V = 4 by decide]
  have hbot : topSubstVec x₁ x₂ x₃ 0 bot4V = C x₁ := by
    simp [topSubstVec, show Cube.weight bot4V = 0 by decide]
  have hw1 : ∀ v ∈ w1Set, topSubstVec x₁ x₂ x₃ 0 v = C x₂ := fun v hv ↦ by
    simp [topSubstVec, (Finset.mem_filter.mp hv).2]
  have hw2 : ∀ s : Fin 6, topSubstVec x₁ x₂ x₃ 0 (lagW2 s) = C x₃ := fun s ↦ by
    simp [topSubstVec, weight_lagW2 s]
  have hw3 : ∀ m : Fin 4, topSubstVec x₁ x₂ x₃ 0 (lagW3 m) = X m := fun m ↦ by
    simp [topSubstVec, weight_lagW3 m, lagW3Idx_lagW3 m]
  by_cases hT : top4V ∈ S
  · simp [hT, htop]
  · simp only [hT, ↓reduceIte, mul_one, lowWeightVal, map_mul, map_prod]
    have h0 : (if bot4V ∈ S then topSubstVec x₁ x₂ x₃ 0 bot4V else 1) = C (if bot4V ∈ S then x₁ else 1) := by
      split_ifs <;> simp [hbot]
    have h1 : (∏ v ∈ w1Set, if v ∈ S then topSubstVec x₁ x₂ x₃ 0 v else 1) =
        ∏ v ∈ w1Set, C (if v ∈ S then x₂ else 1) :=
      Finset.prod_congr rfl fun v hv ↦ by split_ifs <;> simp [hw1 v hv]
    have h2 : (∏ s : Fin 6, if lagW2 s ∈ S then topSubstVec x₁ x₂ x₃ 0 (lagW2 s) else 1) =
        ∏ s : Fin 6, C (if lagW2 s ∈ S then x₃ else 1) :=
      Finset.prod_congr rfl fun s _ ↦ by split_ifs <;> simp [hw2 s]
    have h3 : (∏ m : Fin 4, if lagW3 m ∈ S then topSubstVec x₁ x₂ x₃ 0 (lagW3 m) else 1) =
        ∏ m : Fin 4, if lagW3 m ∈ S then X m else 1 :=
      Finset.prod_congr rfl fun m _ ↦ by split_ifs <;> simp [hw3 m]
    rw [h0, h1, h2, h3]

private theorem coeff_prod_fin4_ite (p : Fin 4 → Prop) [DecidablePred p] (T : Finset (Fin 4)) :
    (∏ m : Fin 4, (if p m then (X m : MvPolynomial (Fin 4) K) else 1)).coeff (sqExp4 T) =
      if ∀ m : Fin 4, p m ↔ m ∈ T then 1 else 0 := by
  classical
  let T_p : Finset (Fin 4) := Finset.univ.filter (fun m : Fin 4 ↦ p m)
  have hmon : (∏ m : Fin 4, (if p m then (X m : MvPolynomial (Fin 4) K) else 1)) =
      monomial (sqExp4 T_p) 1 := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    by_cases hm : p m <;> simp [T_p, sqExp4, hm]
  rw [hmon, coeff_monomial]
  have hiff : sqExp4 T_p = sqExp4 T ↔ ∀ m : Fin 4, p m ↔ m ∈ T := by
    constructor
    · intro h m
      have hTp : T_p = T := sqExp4_inj h
      simpa [T_p] using Finset.ext_iff.mp hTp m
    · intro h; congr 1; ext m; simpa [T_p] using h m
  by_cases heq : ∀ m : Fin 4, p m ↔ m ∈ T
  · rw [ite_eq_left (hiff.mpr heq), ite_eq_left heq]
  · rw [ite_eq_right (mt hiff.mp heq), ite_eq_right heq]

private theorem coeff_aeval_sum_sqExp_eq {σ τ R : Type*} [Fintype σ] [CommSemiring R]
    {Q : MvPolynomial σ R} (hMA : ∀ v, Q.degreeOf v ≤ 1)
    (f : σ → MvPolynomial τ R) (m : τ →₀ ℕ) (h : Finset σ → R)
    (hpt : ∀ S : Finset σ, (aeval f (C (Q.coeff (sqExp S)) * ∏ v ∈ S, X v)).coeff m = h S) :
    (aeval f Q).coeff m = ∑ S : Finset σ, h S := by
  conv_lhs => rw [eq_sum_sqExp_of_multiaffine hMA]
  rw [map_sum, coeff_sum]
  exact Finset.sum_congr rfl fun S _ ↦ hpt S

private theorem coeff_topSubst_monomial (Q : MvPolynomial (Vertex 4) K)
    (x₁ x₂ x₃ : K) (T : Finset (Fin 4)) (S : Finset (Vertex 4)) :
    (aeval (topSubstVec x₁ x₂ x₃ 0) (C (Q.coeff (sqExp S)) * ∏ v ∈ S, X v)).coeff (sqExp4 T) =
      if top4V ∉ S ∧ (∀ m : Fin 4, lagW3 m ∈ S ↔ m ∈ T) then
        Q.coeff (sqExp S) * lowWeightVal S x₁ x₂ x₃
      else 0 := by
  rw [map_mul, aeval_C, algebraMap_eq, coeff_C_mul, map_prod]
  have hpx : (∏ v ∈ S, aeval (topSubstVec x₁ x₂ x₃ 0) (X v : MvPolynomial (Vertex 4) K)) =
      ∏ v ∈ S, topSubstVec x₁ x₂ x₃ 0 v :=
    Finset.prod_congr rfl fun v _ ↦ aeval_X _ v
  rw [hpx, prod_topSubstVec_eq]
  by_cases hT : top4V ∈ S
  · rw [ite_eq_left hT, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, mul_zero,
      ite_eq_right (fun h ↦ h.1 hT)]
  · rw [ite_eq_right hT, coeff_C_mul, coeff_prod_fin4_ite]
    by_cases heq : ∀ m : Fin 4, lagW3 m ∈ S ↔ m ∈ T
    · rw [ite_eq_left heq, ite_eq_left ⟨hT, heq⟩]; ring
    · rw [ite_eq_right heq, ite_eq_right (fun h ↦ heq h.2)]; ring

/-- Exact formula for `(aeval (topSubstVec x₁ x₂ x₃ 0) Q).coeff (sqExp4 T)` for ANY `T : Finset (Fin 4)`! -/
private theorem coeff_topSubst_sqExp4 {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₁ x₂ x₃ : K) (T : Finset (Fin 4)) :
    (aeval (topSubstVec x₁ x₂ x₃ 0) Q).coeff (sqExp4 T) =
      ∑ S : Finset (Vertex 4),
        if top4V ∉ S ∧ (∀ m : Fin 4, lagW3 m ∈ S ↔ m ∈ T) then
          Q.coeff (sqExp S) * lowWeightVal S x₁ x₂ x₃
        else 0 :=
  coeff_aeval_sum_sqExp_eq hMA (topSubstVec x₁ x₂ x₃ 0) (sqExp4 T) _ fun S ↦
    coeff_topSubst_monomial Q x₁ x₂ x₃ T S

/-- Exact formula for `eval (topProfile x₁ x₂ x₃ 0 0) (w3AllDeriv Q)`! -/
theorem eval_w3AllDeriv_eq_coeff_univ {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₁ x₂ x₃ : K) :
    eval (topProfile x₁ x₂ x₃ 0 0) (w3AllDeriv Q) =
      (aeval (topSubstVec x₁ x₂ x₃ 0) Q).coeff (sqExp4 Finset.univ) := by
  rw [coeff_topSubst_sqExp4 hMA]
  unfold w3AllDeriv
  refine eval_pderiv4_of_multiaffine hMA (topProfile x₁ x₂ x₃ 0 0)
    (lagW3 3) (lagW3 2) (lagW3 1) (lagW3 0) _ fun S ↦ ?_
  have hne32 : lagW3 3 ≠ lagW3 2 := by decide
  have hne31 : lagW3 3 ≠ lagW3 1 := by decide
  have hne30 : lagW3 3 ≠ lagW3 0 := by decide
  have hne21 : lagW3 2 ≠ lagW3 1 := by decide
  have hne20 : lagW3 2 ≠ lagW3 0 := by decide
  have hne10 : lagW3 1 ≠ lagW3 0 := by decide
  rw [pderiv4_prod_X_gen S (lagW3 3) (lagW3 2) (lagW3 1) (lagW3 0)
    hne32 hne31 hne30 hne21 hne20 hne10]
  have hall_iff : (lagW3 3 ∈ S ∧ lagW3 2 ∈ S ∧ lagW3 1 ∈ S ∧ lagW3 0 ∈ S) ↔
      (∀ m : Fin 4, lagW3 m ∈ S) := by
    constructor
    · rintro ⟨h3, h2, h1, h0⟩ m; fin_cases m <;> assumption
    · intro h; exact ⟨h 3, h 2, h 1, h 0⟩
  by_cases hall : ∀ m : Fin 4, lagW3 m ∈ S
  · rw [ite_eq_left (hall_iff.mpr hall), map_prod]
    let S' := (((S.erase (lagW3 3)).erase (lagW3 2)).erase (lagW3 1)).erase (lagW3 0)
    have hprod : (∏ v ∈ S', eval (topProfile x₁ x₂ x₃ 0 0) (X v)) =
        ∏ v : Vertex 4, if v ∈ S' then topProfile x₁ x₂ x₃ 0 0 v else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.prod_congr rfl fun _ _ ↦ eval_X _
    rw [hprod, prod_vertex4_by_weight]
    have hno3 (m : Fin 4) : lagW3 m ∉ S' := by fin_cases m <;> simp [S']
    have htop_mem : top4V ∈ S' ↔ top4V ∈ S := by
      simp [S', show top4V ≠ lagW3 0 by decide, show top4V ≠ lagW3 1 by decide,
        show top4V ≠ lagW3 2 by decide, show top4V ≠ lagW3 3 by decide]
    have hbot_mem : bot4V ∈ S' ↔ bot4V ∈ S := by
      simp [S', show bot4V ≠ lagW3 0 by decide, show bot4V ≠ lagW3 1 by decide,
        show bot4V ≠ lagW3 2 by decide, show bot4V ≠ lagW3 3 by decide]
    have hw1_mem (v : Vertex 4) (hv : v ∈ w1Set) : v ∈ S' ↔ v ∈ S := by
      have hw : Cube.weight v = 1 := (Finset.mem_filter.mp hv).2
      have hne (m : Fin 4) : v ≠ lagW3 m := fun h ↦ by rw [h, weight_lagW3] at hw; omega
      simp [S', hne 0, hne 1, hne 2, hne 3]
    have hw2_mem (s : Fin 6) : lagW2 s ∈ S' ↔ lagW2 s ∈ S := by
      have hne (m : Fin 4) : lagW2 s ≠ lagW3 m := fun h ↦ by
        have := weight_lagW2 s; rw [h, weight_lagW3] at this; omega
      simp [S', hne 0, hne 1, hne 2, hne 3]
    by_cases hT : top4V ∈ S
    · simp [hT, htop_mem.mpr hT, topProfile_top4V]
    · simp only [hT, hall, htop_mem, hbot_mem, hno3, not_false_eq_true, Finset.mem_univ,
        forall_const, true_and, ↓reduceIte, Finset.prod_const_one, mul_one, lowWeightVal]
      have hb : topProfile x₁ x₂ x₃ 0 0 bot4V = x₁ := by simp [topProfile, show Cube.weight bot4V = 0 by decide]
      have hp1 : (∏ v ∈ w1Set, if v ∈ S' then topProfile x₁ x₂ x₃ 0 0 v else 1) =
          ∏ v ∈ w1Set, if v ∈ S then x₂ else 1 :=
        Finset.prod_congr rfl fun v hv ↦ by simp [hw1_mem v hv, topProfile, (Finset.mem_filter.mp hv).2]
      have hp2 : (∏ s : Fin 6, if lagW2 s ∈ S' then topProfile x₁ x₂ x₃ 0 0 (lagW2 s) else 1) =
          ∏ s : Fin 6, if lagW2 s ∈ S then x₃ else 1 :=
        Finset.prod_congr rfl fun s _ ↦ by simp [hw2_mem s, topProfile, weight_lagW2 s]
      rw [hb, hp1, hp2]
  · rw [ite_eq_right (mt hall_iff.mp hall), map_zero, mul_zero]
    simp only [Finset.mem_univ, iff_true, hall, and_false, ↓reduceIte]

/-- Exact formula for `w2w3TopDeriv P x₁ x₂ x₃ s` in the `sqExp S` basis! -/
private theorem w2w3TopDeriv_eq_sum {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₁ x₂ x₃ : K) (s : Fin 6) :
    w2w3TopDeriv P x₁ x₂ x₃ s =
      ∑ S : Finset (Vertex 4),
        if top4V ∉ S ∧ (∀ m : Fin 4, lagW3 m ∈ S) ∧ lagW2 s ∈ S then
          (pderiv top4V P).coeff (sqExp S) *
            (if bot4V ∈ S then x₁ else 1) *
            (∏ v ∈ w1Set, if v ∈ S then x₂ else 1) *
            (∏ t ∈ Finset.univ.erase s, if lagW2 t ∈ S then x₃ else 1)
        else 0 := by
  set Q := pderiv top4V P
  have hQMA : IsMultiAffine Q := fun v ↦ (degreeOf_pderiv_le' top4V v P).trans (hMA v)
  unfold w2w3TopDeriv w3AllDeriv
  refine eval_pderiv5_of_multiaffine hQMA (topProfile x₁ x₂ x₃ 0 0)
    (lagW3 3) (lagW3 2) (lagW3 1) (lagW3 0) (lagW2 s) _ fun S ↦ ?_
  have hne32 : lagW3 3 ≠ lagW3 2 := by decide
  have hne31 : lagW3 3 ≠ lagW3 1 := by decide
  have hne30 : lagW3 3 ≠ lagW3 0 := by decide
  have hne21 : lagW3 2 ≠ lagW3 1 := by decide
  have hne20 : lagW3 2 ≠ lagW3 0 := by decide
  have hne10 : lagW3 1 ≠ lagW3 0 := by decide
  have hnes (m : Fin 4) : lagW3 m ≠ lagW2 s := fun h ↦ by
    have := weight_lagW2 s; rw [← h, weight_lagW3] at this; omega
  rw [pderiv5_prod_X_gen S (lagW3 3) (lagW3 2) (lagW3 1) (lagW3 0) (lagW2 s)
    hne32 hne31 hne30 (hnes 3) hne21 hne20 (hnes 2) hne10 (hnes 1) (hnes 0)]
  have hc_iff : (lagW3 3 ∈ S ∧ lagW3 2 ∈ S ∧ lagW3 1 ∈ S ∧ lagW3 0 ∈ S ∧ lagW2 s ∈ S) ↔
      ((∀ m : Fin 4, lagW3 m ∈ S) ∧ lagW2 s ∈ S) := by
    constructor
    · rintro ⟨h3, h2, h1, h0, hs⟩; refine ⟨fun m ↦ ?_, hs⟩; fin_cases m <;> assumption
    · rintro ⟨hall, hs⟩; exact ⟨hall 3, hall 2, hall 1, hall 0, hs⟩
  by_cases hc : (∀ m : Fin 4, lagW3 m ∈ S) ∧ lagW2 s ∈ S
  · obtain ⟨hall, hs⟩ := hc
    rw [ite_eq_left (hc_iff.mpr ⟨hall, hs⟩), map_prod]
    let S' := ((((S.erase (lagW3 3)).erase (lagW3 2)).erase (lagW3 1)).erase (lagW3 0)).erase (lagW2 s)
    have hprod : (∏ v ∈ S', eval (topProfile x₁ x₂ x₃ 0 0) (X v)) =
        ∏ v : Vertex 4, if v ∈ S' then topProfile x₁ x₂ x₃ 0 0 v else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.prod_congr rfl fun _ _ ↦ eval_X _
    rw [hprod, prod_vertex4_by_weight]
    have hno3 (m : Fin 4) : lagW3 m ∉ S' := by fin_cases m <;> simp [S']
    have htop_mem : top4V ∈ S' ↔ top4V ∈ S := by
      have hne_s : top4V ≠ lagW2 s := fun h ↦ by
        have := weight_lagW2 s; rw [← h] at this; exact absurd this (by decide)
      simp [S', hne_s, show top4V ≠ lagW3 0 by decide, show top4V ≠ lagW3 1 by decide,
        show top4V ≠ lagW3 2 by decide, show top4V ≠ lagW3 3 by decide]
    have hbot_mem : bot4V ∈ S' ↔ bot4V ∈ S := by
      have hne_s : bot4V ≠ lagW2 s := fun h ↦ by
        have := weight_lagW2 s; rw [← h] at this; exact absurd this (by decide)
      simp [S', hne_s, show bot4V ≠ lagW3 0 by decide, show bot4V ≠ lagW3 1 by decide,
        show bot4V ≠ lagW3 2 by decide, show bot4V ≠ lagW3 3 by decide]
    have hw1_mem (v : Vertex 4) (hv : v ∈ w1Set) : v ∈ S' ↔ v ∈ S := by
      have hw : Cube.weight v = 1 := (Finset.mem_filter.mp hv).2
      have hne_s : v ≠ lagW2 s := fun h ↦ by rw [h, weight_lagW2] at hw; omega
      have hne (m : Fin 4) : v ≠ lagW3 m := fun h ↦ by rw [h, weight_lagW3] at hw; omega
      simp [S', hne_s, hne 0, hne 1, hne 2, hne 3]
    have hw2_mem (t : Fin 6) (ht : t ≠ s) : lagW2 t ∈ S' ↔ lagW2 t ∈ S := by
      have hne_s : lagW2 t ≠ lagW2 s := fun h ↦ ht (lagW2_injective h)
      have hne (m : Fin 4) : lagW2 t ≠ lagW3 m := fun h ↦ by
        have := weight_lagW2 t; rw [h, weight_lagW3] at this; omega
      simp [S', hne_s, hne 0, hne 1, hne 2, hne 3]
    by_cases hT : top4V ∈ S
    · simp [hT, htop_mem.mpr hT, topProfile_top4V]
    · simp only [hT, hall, hs, htop_mem, hbot_mem, hno3, not_false_eq_true, forall_const,
        and_true, ↓reduceIte, Finset.prod_const_one, mul_one]
      have hb : topProfile x₁ x₂ x₃ 0 0 bot4V = x₁ := by simp [topProfile, show Cube.weight bot4V = 0 by decide]
      have hp1 : (∏ v ∈ w1Set, if v ∈ S' then topProfile x₁ x₂ x₃ 0 0 v else 1) =
          ∏ v ∈ w1Set, if v ∈ S then x₂ else 1 :=
        Finset.prod_congr rfl fun v hv ↦ by simp [hw1_mem v hv, topProfile, (Finset.mem_filter.mp hv).2]
      have hp2 : (∏ t : Fin 6, if lagW2 t ∈ S' then topProfile x₁ x₂ x₃ 0 0 (lagW2 t) else 1) =
          ∏ t ∈ Finset.univ.erase s, if lagW2 t ∈ S then x₃ else 1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
        have hns : lagW2 s ∉ S' := by simp [S']
        simp only [hns, ↓reduceIte, one_mul]
        exact Finset.prod_congr rfl fun t ht ↦ by
          simp [hw2_mem t (Finset.mem_erase.mp ht).1, topProfile, weight_lagW2 t]
      rw [hb, hp1, hp2]; ring
  · have hfalse : ¬ (top4V ∉ S ∧ (∀ m : Fin 4, lagW3 m ∈ S) ∧ lagW2 s ∈ S) := fun h ↦ hc h.2
    rw [ite_eq_right (mt hc_iff.mp hc), map_zero, mul_zero, ite_eq_right hfalse]

/-- Evaluating `poleFacePoly Q` at `0` yields `(∏ m, -(qB m).eval 0) * (aeval (topSubstVec x₁ x₂ x₃ 0) Q).coeff (sqExp4 univ)`! -/
private theorem poleFacePoly_eval_zero {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₁ x₂ x₃ : K) (u6 : Fin 6 → K) (α : Fin 4 → K) (qB : Fin 4 → Polynomial K) :
    (poleFacePoly Q x₁ x₂ x₃ u6 α qB).eval 0 =
      (∏ m : Fin 4, (-(qB m).eval 0)) * (aeval (topSubstVec x₁ x₂ x₃ 0) Q).coeff (sqExp4 Finset.univ) := by
  rw [coeff_topSubst_sqExp4 hMA]
  unfold poleFacePoly
  refine eval_zero_sum_eq_mul_sum _ _ _ _ fun S ↦ ?_
  by_cases hT : top4V ∈ S
  · simp [poleMonomial, hT]
  · by_cases hall : ∀ m : Fin 4, lagW3 m ∈ S
    · simp only [poleMonomial, hT, hall, not_false_eq_true, Finset.mem_univ, forall_const,
        true_and, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_neg, lowWeightVal]
      have h0 : (if bot4V ∈ S then Polynomial.C x₁ else 1).eval 0 = if bot4V ∈ S then x₁ else 1 := by
        split_ifs <;> simp
      have h1 : (∏ v ∈ w1Set, (if v ∈ S then Polynomial.C x₂ else 1).eval 0) =
          ∏ v ∈ w1Set, if v ∈ S then x₂ else 1 :=
        Finset.prod_congr rfl fun _ _ ↦ by split_ifs <;> simp
      have h2 : (∏ s : Fin 6, (if lagW2 s ∈ S then Polynomial.C x₃ + Polynomial.C (u6 s) * Polynomial.X else 1).eval 0) =
          ∏ s : Fin 6, if lagW2 s ∈ S then x₃ else 1 :=
        Finset.prod_congr rfl fun _ _ ↦ by split_ifs <;> simp
      rw [h0, h1, h2]; ring
    · simp only [poleMonomial, hT, Finset.mem_univ, iff_true, hall, and_false, ↓reduceIte,
        Polynomial.eval_mul, Polynomial.eval_prod, mul_zero]
      push Not at hall; obtain ⟨m, hm⟩ := hall
      have hm0 : (∏ k : Fin 4, (if lagW3 k ∈ S then -qB k else Polynomial.C (α k) * Polynomial.X).eval 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])
      rw [hm0, mul_zero, mul_zero]

private theorem coeff_one_mul (p q : Polynomial K) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp

private theorem coeff_one_prod_fin6 (p : Fin 6 → Polynomial K) :
    (∏ s : Fin 6, p s).coeff 1 = ∑ s : Fin 6, (p s).coeff 1 * ∏ t ∈ Finset.univ.erase s, (p t).coeff 0 := by
  have hgen : ∀ (I : Finset (Fin 6)),
      (∏ s ∈ I, p s).coeff 1 = ∑ s ∈ I, (p s).coeff 1 * ∏ t ∈ I.erase s, (p t).coeff 0 := by
    intro I
    induction I using Finset.induction_on with
    | empty => simp [Polynomial.coeff_one]
    | @insert a I ha ih =>
      rw [Finset.prod_insert ha, coeff_one_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha]
      have h0I : (∏ s ∈ I, p s).coeff 0 = ∏ s ∈ I, (p s).coeff 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
        exact Finset.prod_congr rfl fun s _ ↦ (Polynomial.coeff_zero_eq_eval_zero _).symm
      rw [h0I, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsa : s ≠ a := fun h ↦ ha (h ▸ hs)
      rw [Finset.erase_insert_of_ne hsa.symm, Finset.prod_insert (by simp [ha])]; ring
  exact hgen Finset.univ

private theorem coeff_one_prod_fin4 (p : Fin 4 → Polynomial K) :
    (∏ m : Fin 4, p m).coeff 1 = ∑ m : Fin 4, (p m).coeff 1 * ∏ k ∈ Finset.univ.erase m, (p k).coeff 0 := by
  have hgen : ∀ (I : Finset (Fin 4)),
      (∏ m ∈ I, p m).coeff 1 = ∑ m ∈ I, (p m).coeff 1 * ∏ k ∈ I.erase m, (p k).coeff 0 := by
    intro I
    induction I using Finset.induction_on with
    | empty => simp [Polynomial.coeff_one]
    | @insert a I ha ih =>
      rw [Finset.prod_insert ha, coeff_one_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha]
      have h0I : (∏ m ∈ I, p m).coeff 0 = ∏ m ∈ I, (p m).coeff 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
        exact Finset.prod_congr rfl fun m _ ↦ (Polynomial.coeff_zero_eq_eval_zero _).symm
      rw [h0I, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hma : m ≠ a := fun h ↦ ha (h ▸ hm)
      rw [Finset.erase_insert_of_ne hma.symm, Finset.prod_insert (by simp [ha])]; ring
  exact hgen Finset.univ

private theorem poleMonomial_coeff_one (S : Finset (Vertex 4))
    (x₁ x₂ x₃ : K) (u6 : Fin 6 → K) (α : Fin 4 → K) (qB : Fin 4 → Polynomial K) :
    (poleMonomial S x₁ x₂ x₃ u6 α qB).coeff 1 =
      (if top4V ∉ S ∧ (∀ m : Fin 4, lagW3 m ∈ S) then
        lowWeightVal S x₁ x₂ x₃ * (∏ m : Fin 4, (-qB m)).coeff 1 +
        (∏ m : Fin 4, (-(qB m).eval 0)) *
          ∑ s : Fin 6, (if lagW2 s ∈ S then u6 s * (if bot4V ∈ S then x₁ else 1) *
            (∏ v ∈ w1Set, if v ∈ S then x₂ else 1) *
            (∏ t ∈ Finset.univ.erase s, if lagW2 t ∈ S then x₃ else 1) else 0)
      else 0) +
      ∑ m : Fin 4,
        (if top4V ∉ S ∧ (∀ k : Fin 4, lagW3 k ∈ S ↔ k ∈ Finset.univ.erase m) then
          lowWeightVal S x₁ x₂ x₃ * (α m * ∏ k ∈ Finset.univ.erase m, (-(qB k).eval 0))
        else 0) := by
  by_cases hT : top4V ∈ S
  · simp [poleMonomial, hT]
  · simp only [poleMonomial, hT, ↓reduceIte, not_false_eq_true, true_and]
    set c01 : K := (if bot4V ∈ S then x₁ else 1) * ∏ v ∈ w1Set, if v ∈ S then x₂ else 1
    have hC0 : (if bot4V ∈ S then Polynomial.C x₁ else 1) = Polynomial.C (if bot4V ∈ S then x₁ else 1) := by
      split_ifs <;> simp
    have hC1 : (∏ v ∈ w1Set, if v ∈ S then Polynomial.C x₂ else 1) =
        Polynomial.C (∏ v ∈ w1Set, if v ∈ S then x₂ else 1) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun _ _ ↦ by split_ifs <;> simp
    have hC01 : (if bot4V ∈ S then Polynomial.C x₁ else 1) *
        (∏ v ∈ w1Set, if v ∈ S then Polynomial.C x₂ else 1) = Polynomial.C c01 := by
      rw [hC0, hC1, ← map_mul]
    set P2 : Polynomial K := ∏ s : Fin 6, if lagW2 s ∈ S then Polynomial.C x₃ + Polynomial.C (u6 s) * Polynomial.X else 1
    set P3 : Polynomial K := ∏ m : Fin 4, if lagW3 m ∈ S then -qB m else Polynomial.C (α m) * Polynomial.X
    rw [hC01, mul_assoc (Polynomial.C c01), Polynomial.coeff_C_mul, coeff_one_mul]
    have hP2_0 : P2.coeff 0 = ∏ s : Fin 6, if lagW2 s ∈ S then x₃ else 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      exact Finset.prod_congr rfl fun _ _ ↦ by split_ifs <;> simp
    have hP2_1 : P2.coeff 1 = ∑ s : Fin 6, (if lagW2 s ∈ S then u6 s else 0) *
        ∏ t ∈ Finset.univ.erase s, if lagW2 t ∈ S then x₃ else 1 := by
      rw [coeff_one_prod_fin6]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs1 : (if lagW2 s ∈ S then Polynomial.C x₃ + Polynomial.C (u6 s) * Polynomial.X else 1).coeff 1 =
          if lagW2 s ∈ S then u6 s else 0 := by
        split_ifs
        · simp [Polynomial.coeff_C]
        · simp [Polynomial.coeff_one]
      have hst0 : (∏ t ∈ Finset.univ.erase s,
          (if lagW2 t ∈ S then Polynomial.C x₃ + Polynomial.C (u6 t) * Polynomial.X else 1).coeff 0) =
          ∏ t ∈ Finset.univ.erase s, if lagW2 t ∈ S then x₃ else 1 :=
        Finset.prod_congr rfl fun _ _ ↦ by split_ifs <;> simp
      rw [hs1, hst0]
    have hP3_0 : P3.coeff 0 = if ∀ m : Fin 4, lagW3 m ∈ S then ∏ m : Fin 4, (-(qB m).eval 0) else 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      by_cases hall : ∀ m : Fin 4, lagW3 m ∈ S
      · rw [ite_eq_left hall]
        exact Finset.prod_congr rfl fun m _ ↦ by rw [ite_eq_left (hall m), Polynomial.eval_neg]
      · rw [ite_eq_right hall]
        push Not at hall; obtain ⟨m, hm⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])
    have hP3_1 : P3.coeff 1 =
        (if ∀ m : Fin 4, lagW3 m ∈ S then (∏ m : Fin 4, (-qB m)).coeff 1 else 0) +
        ∑ m : Fin 4, if ∀ k : Fin 4, lagW3 k ∈ S ↔ k ∈ Finset.univ.erase m then
          α m * ∏ k ∈ Finset.univ.erase m, (-(qB k).eval 0) else 0 := by
      by_cases hall : ∀ m : Fin 4, lagW3 m ∈ S
      · have hno (m : Fin 4) : ¬ (∀ k : Fin 4, lagW3 k ∈ S ↔ k ∈ Finset.univ.erase m) := fun h ↦
          (Finset.mem_erase.mp ((h m).mp (hall m))).1 rfl
        rw [ite_eq_left hall]
        have hsum0 : (∑ m : Fin 4, if ∀ k : Fin 4, lagW3 k ∈ S ↔ k ∈ Finset.univ.erase m then
            α m * ∏ k ∈ Finset.univ.erase m, (-(qB k).eval 0) else 0) = 0 :=
          Finset.sum_eq_zero fun m _ ↦ ite_eq_right (hno m)
        rw [hsum0, add_zero]
        have hP3_eq : P3 = ∏ m : Fin 4, (-qB m) :=
          Finset.prod_congr rfl fun m _ ↦ ite_eq_left (hall m)
        rw [hP3_eq]
      · rw [ite_eq_right hall, zero_add]
        rw [coeff_one_prod_fin4]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hm : lagW3 m ∈ S
        · have hex : ∃ k ∈ Finset.univ.erase m, lagW3 k ∉ S := by
            by_contra hnone; push Not at hnone
            apply hall; intro k
            by_cases hkm : k = m
            · subst hkm; exact hm
            · exact hnone k (Finset.mem_erase.mpr ⟨hkm, Finset.mem_univ k⟩)
          obtain ⟨k, hk, hkn⟩ := hex
          have hno : ¬ (∀ j : Fin 4, lagW3 j ∈ S ↔ j ∈ Finset.univ.erase m) := fun h ↦
            (Finset.mem_erase.mp ((h m).mp hm)).1 rfl
          rw [ite_eq_right hno, Finset.prod_eq_zero hk (by simp [hkn]), mul_zero]
        · by_cases hrest : ∀ k ∈ Finset.univ.erase m, lagW3 k ∈ S
          · have hiff : ∀ k : Fin 4, lagW3 k ∈ S ↔ k ∈ Finset.univ.erase m := fun k ↦ by
              by_cases hkm : k = m
              · subst hkm; simp [hm]
              · simp [hkm, hrest k (Finset.mem_erase.mpr ⟨hkm, Finset.mem_univ k⟩)]
            rw [ite_eq_right hm, ite_eq_left hiff, Polynomial.coeff_C_mul_X, ite_eq_left (rfl : (1 : ℕ) = 1)]
            have hpr : (∏ k ∈ Finset.univ.erase m,
                (if lagW3 k ∈ S then -qB k else Polynomial.C (α k) * Polynomial.X).coeff 0) =
                ∏ k ∈ Finset.univ.erase m, (-(qB k).eval 0) :=
              Finset.prod_congr rfl fun k hk ↦ by
                rw [ite_eq_left (hrest k hk), Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_neg]
            rw [hpr]
          · have hno : ¬ (∀ k : Fin 4, lagW3 k ∈ S ↔ k ∈ Finset.univ.erase m) := fun h ↦
              hrest fun k hk ↦ (h k).mpr hk
            push Not at hrest; obtain ⟨k, hk, hkn⟩ := hrest
            rw [ite_eq_right hno, Finset.prod_eq_zero hk (by simp [hkn]), mul_zero]
    rw [hP2_0, hP2_1, hP3_0, hP3_1]
    by_cases hall : ∀ m : Fin 4, lagW3 m ∈ S
    · have hno (m : Fin 4) : ¬ (∀ k : Fin 4, lagW3 k ∈ S ↔ k ∈ Finset.univ.erase m) := fun h ↦
        (Finset.mem_erase.mp ((h m).mp (hall m))).1 rfl
      rw [ite_eq_left hall, ite_eq_left hall, ite_eq_left hall]
      have hsum0a : (∑ m : Fin 4, if ∀ k : Fin 4, lagW3 k ∈ S ↔ k ∈ Finset.univ.erase m then
          α m * ∏ k ∈ Finset.univ.erase m, (-(qB k).eval 0) else 0) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ ite_eq_right (hno m)
      have hsum0b : (∑ m : Fin 4, if ∀ k : Fin 4, lagW3 k ∈ S ↔ k ∈ Finset.univ.erase m then
          lowWeightVal S x₁ x₂ x₃ * (α m * ∏ k ∈ Finset.univ.erase m, (-(qB k).eval 0)) else 0) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ ite_eq_right (hno m)
      rw [hsum0a, hsum0b, add_zero, add_zero, mul_add]
      have h1 : c01 * ((∏ s : Fin 6, if lagW2 s ∈ S then x₃ else 1) * (∏ m : Fin 4, (-qB m)).coeff 1) =
          lowWeightVal S x₁ x₂ x₃ * (∏ m : Fin 4, (-qB m)).coeff 1 := by
        dsimp only [c01, lowWeightVal]; ring
      have h2 : c01 * ((∑ s : Fin 6, (if lagW2 s ∈ S then u6 s else 0) *
            ∏ t ∈ Finset.univ.erase s, if lagW2 t ∈ S then x₃ else 1) *
            ∏ m : Fin 4, (-(qB m).eval 0)) =
          (∏ m : Fin 4, (-(qB m).eval 0)) *
            ∑ s : Fin 6, (if lagW2 s ∈ S then u6 s * (if bot4V ∈ S then x₁ else 1) *
              (∏ v ∈ w1Set, if v ∈ S then x₂ else 1) *
              (∏ t ∈ Finset.univ.erase s, if lagW2 t ∈ S then x₃ else 1) else 0) := by
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only [c01]; split_ifs <;> ring
      rw [h1, h2]
    · rw [ite_eq_right hall, ite_eq_right hall, ite_eq_right hall,
        zero_add, mul_zero, add_zero, zero_add, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [c01, lowWeightVal]; split_ifs <;> ring

private theorem poleFacePoly_coeff_one_core {ι R : Type*} [Fintype ι] [Field R]
    (P_tot : Polynomial R) (c : ι → R) (p : ι → Polynomial R)
    (hsum : P_tot = ∑ i : ι, Polynomial.C (c i) * p i)
    (a b : ι → R) (h1 : ∀ i : ι, (p i).coeff 1 = a i + b i)
    (f : ι → Fin 4 → R) (kval : Fin 4 → R) (g4 : ι → Fin 4 → R)
    (hb_eq : ∀ i : ι, b i = ∑ m : Fin 4, f i m)
    (hpt4 : ∀ i m, c i * f i m = kval m * g4 i m)
    (h04 : ∀ m : Fin 4, ∑ i : ι, g4 i m = 0)
    (a0 : ι → R) (c1 c2 : R) (g6 : Fin 6 → ι → R) (u6 : Fin 6 → R) (w6 : Fin 6 → R)
    (hpt6 : ∀ i : ι, c i * a i = c1 * a0 i + ∑ s : Fin 6, c2 * (g6 s i * u6 s))
    (ha0 : ∑ i : ι, a0 i = 0)
    (hw6 : ∀ s : Fin 6, w6 s = ∑ i : ι, g6 s i) :
    P_tot.coeff 1 = c2 * ∑ s : Fin 6, w6 s * u6 s := by
  rw [hsum]
  have hB : ∑ i : ι, c i * b i = 0 := by
    have heq : (∑ i : ι, c i * b i) = ∑ i : ι, ∑ m : Fin 4, kval m * g4 i m :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [hb_eq i, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ hpt4 i m
    rw [heq, Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [← Finset.mul_sum, h04 m, mul_zero]
  rw [Polynomial.finsetSum_coeff]
  have hsplit : (∑ i : ι, (Polynomial.C (c i) * p i).coeff 1) =
      ∑ i : ι, (c i * a i + c i * b i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.coeff_C_mul, h1 i, mul_add]
  rw [hsplit, Finset.sum_add_distrib, hB, add_zero]
  have hmain : (∑ i : ι, c i * a i) = ∑ i : ι, (c1 * a0 i + ∑ s : Fin 6, c2 * (g6 s i * u6 s)) :=
    Finset.sum_congr rfl fun i _ ↦ hpt6 i
  rw [hmain, Finset.sum_add_distrib, ← Finset.mul_sum, ha0, mul_zero, zero_add, Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← hw6 s]

private theorem finset_sum_congr_eq_zero {ι R : Type*} [Fintype ι] [Field R]
    {f g : ι → R} (hfg : ∀ i : ι, f i = g i) (hf : ∑ i : ι, f i = 0) :
    ∑ i : ι, g i = 0 := by
  rw [← hf]
  exact Finset.sum_congr rfl fun i _ ↦ (hfg i).symm

/-- Coefficient of `X^1` in `poleFacePoly (pderiv top4V P)` when `topA P x₁ x₂ x₃` has no degree-4
and no degree-3 terms: it equals `(∏ m, -(qB m).eval 0) * ∑ s : Fin 6, w2w3TopDeriv P x₁ x₂ x₃ s * u6 s`! -/
private theorem poleFacePoly_coeff_one_of_topA_degLe2 {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x₁ x₂ x₃ : K) (u6 : Fin 6 → K) (α : Fin 4 → K)
    (qB : Fin 4 → Polynomial K)
    (hA_deg4 : (topA P x₁ x₂ x₃).coeff (sqExp4 Finset.univ) = 0)
    (hA_deg3 : ∀ m : Fin 4, (topA P x₁ x₂ x₃).coeff (sqExp4 (Finset.univ.erase m)) = 0) :
    (poleFacePoly (pderiv top4V P) x₁ x₂ x₃ u6 α qB).coeff 1 =
      (∏ m : Fin 4, (-(qB m).eval 0)) * ∑ s : Fin 6, w2w3TopDeriv P x₁ x₂ x₃ s * u6 s := by
  have hQMA : IsMultiAffine (pderiv top4V P) := fun v ↦ (degreeOf_pderiv_le' top4V v P).trans (hMA v)
  have hpiece1 : ∑ S : Finset (Vertex 4),
      (if top4V ∉ S ∧ (∀ m : Fin 4, lagW3 m ∈ S) then
        (pderiv top4V P).coeff (sqExp S) * lowWeightVal S x₁ x₂ x₃ else 0) = 0 := by
    have h := coeff_topSubst_sqExp4 hQMA x₁ x₂ x₃ Finset.univ
    change (topA P x₁ x₂ x₃).coeff (sqExp4 Finset.univ) = _ at h
    rw [hA_deg4] at h
    refine finset_sum_congr_eq_zero (fun S ↦ ?_) h.symm
    have hiff : (top4V ∉ S ∧ ∀ m : Fin 4, lagW3 m ∈ S ↔ m ∈ (Finset.univ : Finset (Fin 4))) ↔
        (top4V ∉ S ∧ ∀ m : Fin 4, lagW3 m ∈ S) := by simp
    by_cases hc : top4V ∉ S ∧ ∀ m : Fin 4, lagW3 m ∈ S
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
  have hpiece2 (m : Fin 4) : ∑ S : Finset (Vertex 4),
      (if top4V ∉ S ∧ (∀ k : Fin 4, lagW3 k ∈ S ↔ k ∈ Finset.univ.erase m) then
        (pderiv top4V P).coeff (sqExp S) * lowWeightVal S x₁ x₂ x₃ else 0) = 0 := by
    have h := coeff_topSubst_sqExp4 hQMA x₁ x₂ x₃ (Finset.univ.erase m)
    change (topA P x₁ x₂ x₃).coeff (sqExp4 (Finset.univ.erase m)) = _ at h
    rw [hA_deg3 m] at h
    exact h.symm
  exact poleFacePoly_coeff_one_core (ι := Finset (Vertex 4))
    (P_tot := poleFacePoly (pderiv top4V P) x₁ x₂ x₃ u6 α qB)
    (c := fun S : Finset (Vertex 4) ↦ (pderiv top4V P).coeff (sqExp S))
    (p := fun S : Finset (Vertex 4) ↦ poleMonomial S x₁ x₂ x₃ u6 α qB)
    (hsum := (poleFacePoly_eq_sum (pderiv top4V P) x₁ x₂ x₃ u6 α qB).trans
      (Finset.sum_congr rfl fun _ _ ↦ rfl))
    (a := fun S : Finset (Vertex 4) ↦
      if top4V ∉ S ∧ (∀ m : Fin 4, lagW3 m ∈ S) then
        lowWeightVal S x₁ x₂ x₃ * (∏ m : Fin 4, (-qB m)).coeff 1 +
        (∏ m : Fin 4, (-(qB m).eval 0)) *
          ∑ s : Fin 6, (if lagW2 s ∈ S then u6 s * (if bot4V ∈ S then x₁ else 1) *
            (∏ v ∈ w1Set, if v ∈ S then x₂ else 1) *
            (∏ t ∈ Finset.univ.erase s, if lagW2 t ∈ S then x₃ else 1) else 0)
      else 0)
    (b := fun S : Finset (Vertex 4) ↦ ∑ m : Fin 4,
      if top4V ∉ S ∧ (∀ k : Fin 4, lagW3 k ∈ S ↔ k ∈ Finset.univ.erase m) then
        lowWeightVal S x₁ x₂ x₃ * (α m * ∏ k ∈ Finset.univ.erase m, (-(qB k).eval 0))
      else 0)
    (h1 := fun S ↦ poleMonomial_coeff_one S x₁ x₂ x₃ u6 α qB)
    (f := fun S m ↦ if top4V ∉ S ∧ (∀ k : Fin 4, lagW3 k ∈ S ↔ k ∈ Finset.univ.erase m) then
        lowWeightVal S x₁ x₂ x₃ * (α m * ∏ k ∈ Finset.univ.erase m, (-(qB k).eval 0)) else 0)
    (kval := fun m ↦ α m * ∏ k ∈ Finset.univ.erase m, (-(qB k).eval 0))
    (g4 := fun S m ↦ if top4V ∉ S ∧ (∀ k : Fin 4, lagW3 k ∈ S ↔ k ∈ Finset.univ.erase m) then
        (pderiv top4V P).coeff (sqExp S) * lowWeightVal S x₁ x₂ x₃ else 0)
    (hb_eq := fun _ ↦ rfl)
    (hpt4 := fun S m ↦ by split_ifs <;> ring)
    (h04 := hpiece2)
    (a0 := fun S ↦ if top4V ∉ S ∧ (∀ m : Fin 4, lagW3 m ∈ S) then
        (pderiv top4V P).coeff (sqExp S) * lowWeightVal S x₁ x₂ x₃ else 0)
    (c1 := (∏ m : Fin 4, (-qB m)).coeff 1)
    (c2 := ∏ m : Fin 4, (-(qB m).eval 0))
    (g6 := fun s S ↦ if top4V ∉ S ∧ (∀ m : Fin 4, lagW3 m ∈ S) ∧ lagW2 s ∈ S then
        (pderiv top4V P).coeff (sqExp S) * (if bot4V ∈ S then x₁ else 1) *
        (∏ v ∈ w1Set, if v ∈ S then x₂ else 1) *
        (∏ t ∈ Finset.univ.erase s, if lagW2 t ∈ S then x₃ else 1) else 0)
    (u6 := u6)
    (w6 := fun s ↦ w2w3TopDeriv P x₁ x₂ x₃ s)
    (hpt6 := fun S ↦ by
      by_cases hc : top4V ∉ S ∧ (∀ m : Fin 4, lagW3 m ∈ S)
      · rw [ite_eq_left hc, ite_eq_left hc, mul_add]
        have h1 : (pderiv top4V P).coeff (sqExp S) * (lowWeightVal S x₁ x₂ x₃ * (∏ m : Fin 4, (-qB m)).coeff 1) =
            (∏ m : Fin 4, (-qB m)).coeff 1 * ((pderiv top4V P).coeff (sqExp S) * lowWeightVal S x₁ x₂ x₃) := by ring
        have h2 : (pderiv top4V P).coeff (sqExp S) * ((∏ m : Fin 4, (-(qB m).eval 0)) *
              ∑ s : Fin 6, (if lagW2 s ∈ S then u6 s * (if bot4V ∈ S then x₁ else 1) *
                (∏ v ∈ w1Set, if v ∈ S then x₂ else 1) *
                (∏ t ∈ Finset.univ.erase s, if lagW2 t ∈ S then x₃ else 1) else 0)) =
            ∑ s : Fin 6, (∏ m : Fin 4, (-(qB m).eval 0)) *
              ((if top4V ∉ S ∧ (∀ m : Fin 4, lagW3 m ∈ S) ∧ lagW2 s ∈ S then
                  (pderiv top4V P).coeff (sqExp S) * (if bot4V ∈ S then x₁ else 1) *
                  (∏ v ∈ w1Set, if v ∈ S then x₂ else 1) *
                  (∏ t ∈ Finset.univ.erase s, if lagW2 t ∈ S then x₃ else 1) else 0) * u6 s) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          by_cases hs : lagW2 s ∈ S
          · have hcs : top4V ∉ S ∧ (∀ m : Fin 4, lagW3 m ∈ S) ∧ lagW2 s ∈ S := ⟨hc.1, hc.2, hs⟩
            rw [ite_eq_left hs, ite_eq_left hcs]; ring
          · have hncs : ¬ (top4V ∉ S ∧ (∀ m : Fin 4, lagW3 m ∈ S) ∧ lagW2 s ∈ S) := fun h ↦ hs h.2.2
            rw [ite_eq_right hs, ite_eq_right hncs]; ring
        rw [h1, h2]
      · have hc' (s : Fin 6) : ¬ (top4V ∉ S ∧ (∀ m : Fin 4, lagW3 m ∈ S) ∧ lagW2 s ∈ S) :=
          fun h ↦ hc ⟨h.1, h.2.1⟩
        rw [ite_eq_right hc, ite_eq_right hc, mul_zero, mul_zero, zero_add]
        symm; refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [ite_eq_right (hc' s), zero_mul, mul_zero])
    (ha0 := hpiece1)
    (hw6 := fun s ↦ w2w3TopDeriv_eq_sum hMA x₁ x₂ x₃ s)

private theorem prod_univ_eq_erase_one {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → K) (a : α) (ha : f a = 1) :
    (∏ x : α, f x) = ∏ x ∈ Finset.univ.erase a, f x := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a), ha, one_mul]

private theorem upperN4_top4V' (Q : (Vertex 4 → K) → K) (c : MvPolynomial (InitialVertex 4) K) (k : Fin 5) :
    upperN4 Q c k top4V = c := by
  simp only [upperN4, weight_insertNth_true_top4V'' k, show ¬(5 < 4) by decide,
    show (5 : ℕ) ≠ 4 by decide, ↓reduceDIte, ↓reduceIte]

private theorem upperD4_top4V' (Q : (Vertex 4 → K) → K) (c : MvPolynomial (InitialVertex 4) K) (k : Fin 5) :
    upperD4 Q c k top4V = c := by
  simp only [upperD4, weight_insertNth_true_top4V'' k, show ¬(5 < 4) by decide,
    show (5 : ℕ) ≠ 4 by decide, ↓reduceIte]

private theorem upperN4_of_ne_top4V' (Q : (Vertex 4 → K) → K) (c₁ c₂ : MvPolynomial (InitialVertex 4) K)
    (k : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    upperN4 Q c₁ k v = upperN4 Q c₂ k v := by
  dsimp only [upperN4]
  rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
  · simp only [hw3, ↓reduceDIte]
  · simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte]
  · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv

private theorem upperD4_of_ne_top4V' (Q : (Vertex 4 → K) → K) (c₁ c₂ : MvPolynomial (InitialVertex 4) K)
    (k : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    upperD4 Q c₁ k v = upperD4 Q c₂ k v := by
  dsimp only [upperD4]
  rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
  · simp only [hw3, ↓reduceIte]
  · simp only [hw4, lt_irrefl, ↓reduceIte]
  · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv

private theorem homog4_slope4_of_scaled' {Q : (Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    (n d f : Vertex 4 → K) (hnT : n top4V = 1) (hdT : d top4V = 0)
    (hnd : ∀ v : Vertex 4, v ≠ top4V → n v = d v * f v) :
    homog4 Q n d = (∏ v ∈ Finset.univ.erase top4V, d v) * slope4 Q (Function.update f top4V 0) := by
  have hsplit : homog4 Q n d =
      homog4 Q (Function.update n top4V 1) (Function.update d top4V 1) -
      homog4 Q (Function.update n top4V 0) (Function.update d top4V 1) := by
    unfold homog4; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← mul_sub]; congr 1
    by_cases hT : top4V ∈ S
    · have hTc : top4V ∉ Sᶜ := Finset.notMem_compl.mpr hT
      have h1 : (∏ v ∈ S, Function.update n top4V 0 v) = 0 := Finset.prod_eq_zero hT (by simp)
      rw [h1, zero_mul, sub_zero]
      have hp1 : (∏ v ∈ S, n v) = ∏ v ∈ S, Function.update n top4V 1 v :=
        Finset.prod_congr rfl fun v _ ↦ by
          by_cases hv : v = top4V
          · subst hv; simp [hnT]
          · simp [hv]
      have hp2 : (∏ v ∈ Sᶜ, (d v - n v)) = ∏ v ∈ Sᶜ, (Function.update d top4V 1 v - Function.update n top4V 1 v) :=
        Finset.prod_congr rfl fun v hv ↦ by
          have hvt : v ≠ top4V := fun h ↦ hTc (h ▸ hv); simp [hvt]
      rw [hp1, hp2]
    · have hTc : top4V ∈ Sᶜ := Finset.mem_compl.mpr hT
      have h2 : (∏ v ∈ Sᶜ, (Function.update d top4V 1 v - Function.update n top4V 1 v)) = 0 :=
        Finset.prod_eq_zero hTc (by simp)
      rw [h2, mul_zero, zero_sub]
      rw [← Finset.mul_prod_erase Sᶜ (fun v ↦ d v - n v) hTc,
          ← Finset.mul_prod_erase Sᶜ (fun v ↦ Function.update d top4V 1 v - Function.update n top4V 0 v) hTc]
      simp only [hdT, hnT, Function.update_self, zero_sub, sub_zero]
      have hp1 : (∏ v ∈ S, n v) = ∏ v ∈ S, Function.update n top4V 0 v :=
        Finset.prod_congr rfl fun v hv ↦ by
          have hvt : v ≠ top4V := fun h ↦ hT (h ▸ hv); simp [hvt]
      have hp2 : (∏ v ∈ Sᶜ.erase top4V, (d v - n v)) =
          ∏ v ∈ Sᶜ.erase top4V, (Function.update d top4V 1 v - Function.update n top4V 0 v) :=
        Finset.prod_congr rfl fun v hv ↦ by
          have hvt : v ≠ top4V := (Finset.mem_erase.mp hv).1; simp [hvt]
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
  rw [hsc1, hsc0, prod_univ_eq_erase_one (Function.update d top4V 1) top4V (by simp)]
  have hpeq : (∏ v ∈ Finset.univ.erase top4V, Function.update d top4V 1 v) = ∏ v ∈ Finset.univ.erase top4V, d v :=
    Finset.prod_congr rfl fun v hv ↦ Function.update_of_ne (Finset.mem_erase.mp hv).1 _ _
  rw [hpeq]; unfold slope4; simp only [Function.update_idem]; ring

private theorem coeff_one_cross_of_eval_zero {u4 u0 a4 a0 : Polynomial K}
    (ha0 : a0.coeff 0 = 0) (ha4 : a4.coeff 0 = 0)
    (hcross : u4 * a0 - u0 * a4 = 0) :
    u4.coeff 0 * a0.coeff 1 - u0.coeff 0 * a4.coeff 1 = 0 := by
  have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hcross
  rw [Polynomial.coeff_sub, coeff_one_mul, coeff_one_mul, ha0, ha4,
    Polynomial.coeff_zero, mul_zero, mul_zero, add_zero, add_zero] at hc1
  exact hc1

private theorem b1Poly_totalDegree_le_two : (b1Poly : MvPolynomial (Fin 4) K).totalDegree ≤ 2 := by
  unfold b1Poly
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (b := 1) (d := 1) ?_ ?_)
  · exact (totalDegree_sub _ _).trans (max_le (le_of_eq (totalDegree_X 0)) (le_of_eq (totalDegree_X 1)))
  · exact (totalDegree_sub _ _).trans (max_le (le_of_eq (totalDegree_X 2)) (le_of_eq (totalDegree_X 3)))

private theorem b2Poly_totalDegree_le_two : (b2Poly : MvPolynomial (Fin 4) K).totalDegree ≤ 2 := by
  unfold b2Poly
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (b := 1) (d := 1) ?_ ?_)
  · exact (totalDegree_sub _ _).trans (max_le (le_of_eq (totalDegree_X 0)) (le_of_eq (totalDegree_X 2)))
  · exact (totalDegree_sub _ _).trans (max_le (le_of_eq (totalDegree_X 1)) (le_of_eq (totalDegree_X 3)))

private theorem pole_hlin_at_point [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0)
    (hL : layerPoly P = 0)
    (hA_span : ∀ x₀ x₁ x₂ : K,
      topA P x₀ x₁ x₂ =
        C ((topA P x₀ x₁ x₂).coeff (sqExp4 {0, 2})) * b1Poly +
        C ((topA P x₀ x₁ x₂).coeff (sqExp4 {0, 1})) * b2Poly)
    (x : Fin 4 → K) (u : Edge5 → K)
    (hαu : ∀ j : Fin 5,
      eval u (C ((topA P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2})) * b1Face j +
              C ((topA P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1})) * b2Face j) ≠ 0)
    (hβu : ∀ j : Fin 5,
      eval u (∑ m : Fin 4, C (diagTaylor1Vec (x 3) (topB P (x 0) (x 1) (x 2)) m) * X (edge5Of j m)) ≠ 0) :
    (topB P (x 1) (x 2) (x 3)).coeff (sqExp4 Finset.univ) *
      (∑ t : Fin 6, w2w3TopDeriv P (x 1) (x 2) (x 3) t * u (faceW2Edge 0 t) -
       ∑ t : Fin 6, w2w3TopDeriv P (x 1) (x 2) (x 3) t * u (faceW2Edge 4 t)) = 0 := by
  classical
  set p₁ := (topA P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2})
  set p₂ := (topA P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1})
  set pa : Fin 5 → MvPolynomial Edge5 K := fun j ↦ C p₁ * b1Face j + C p₂ * b2Face j
  set pb : Fin 5 → MvPolynomial Edge5 K :=
    fun j ↦ ∑ m : Fin 4, C (diagTaylor1Vec (x 3) (topB P (x 0) (x 1) (x 2)) m) * X (edge5Of j m)
  set β₄ := (topB P (x 1) (x 2) (x 3)).coeff (sqExp4 Finset.univ)
  set αL : Fin 6 → K := fun t ↦ w2w3TopDeriv P (x 1) (x 2) (x 3) t
  have hB_exp (j : Fin 5) : ∃ qB : Polynomial K, qB.eval 0 = eval u (pb j) ∧
      ∀ ε : K, eval (fun m ↦ x 3 + ε * u (edge5Of j m)) (topB P (x 0) (x 1) (x 2)) =
        ε * qB.eval ε := by
    obtain ⟨c2, c3, c4, hexp⟩ := eval_diag_shift_order1 (isMultiAffine_topB hMA (x 0) (x 1) (x 2))
      (eval_diag_topB_eq_zero hMA hL (x 0) (x 1) (x 2)) (x 3) (fun m ↦ u (edge5Of j m))
    refine ⟨Polynomial.C (eval u (pb j)) + Polynomial.C c2 * Polynomial.X +
      Polynomial.C c3 * Polynomial.X ^ 2 + Polynomial.C c4 * Polynomial.X ^ 3, by simp, fun ε ↦ ?_⟩
    rw [hexp ε]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hpb_ev : eval u (pb j) = ∑ m : Fin 4, diagTaylor1Vec (x 3) (topB P (x 0) (x 1) (x 2)) m * u (edge5Of j m) := by
      simp only [pb, map_sum, map_mul, eval_C, eval_X]
    rw [hpb_ev]; ring
  choose qB hqB0 hqB_ev using hB_exp
  have hQ := multiAffine4_polyFn hMA
  have hQMA_d : IsMultiAffine (pderiv top4V P) := fun v ↦ (degreeOf_pderiv_le' top4V v P).trans (hMA v)
  have hcrossP_nz (ε : K) (hε : ε ≠ 0) :
      (poleFacePoly P (x 1) (x 2) (x 3) (fun t ↦ u (faceW2Edge 4 t))
          (fun m ↦ eval u (pa ((4 : Fin 5).succAbove m))) (fun m ↦ qB ((4 : Fin 5).succAbove m)) *
       poleFacePoly (pderiv top4V P) (x 1) (x 2) (x 3) (fun t ↦ u (faceW2Edge 0 t))
          (fun m ↦ eval u (pa ((0 : Fin 5).succAbove m))) (fun m ↦ qB ((0 : Fin 5).succAbove m)) -
       poleFacePoly P (x 1) (x 2) (x 3) (fun t ↦ u (faceW2Edge 0 t))
          (fun m ↦ eval u (pa ((0 : Fin 5).succAbove m))) (fun m ↦ qB ((0 : Fin 5).succAbove m)) *
       poleFacePoly (pderiv top4V P) (x 1) (x 2) (x 3) (fun t ↦ u (faceW2Edge 4 t))
          (fun m ↦ eval u (pa ((4 : Fin 5).succAbove m))) (fun m ↦ qB ((4 : Fin 5).succAbove m))).eval ε = 0 := by
    let a : InitialData 4 K := w3PerturbInit (x 0) (x 1) (x 2) (x 3) u ε
    have hlow_prof (j : Fin 5) : lower4 a j =
        topProfile (x 0) (x 1) (x 2) (fun m ↦ x 3 + ε * u (edge5Of j m)) 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [lower4, ext0, weight_insertNth_false_top4V' j, topProfile_top4V]
      · exact lower4_w3PerturbInit_of_ne_top (x 0) (x 1) (x 2) (x 3) u ε j hv
    have hla (j : Fin 5) : eval a (lowerA4 (polyFn P) j) = ε ^ 2 * eval u (pa j) := by
      rw [eval_lowerA4 hQ, hlow_prof j]
      unfold slope4 polyFn
      have h1 := eval_update_of_degreeOf_le_one (hMA top4V)
        (topProfile (x 0) (x 1) (x 2) (fun m ↦ x 3 + ε * u (edge5Of j m)) 0) 1
      have hsub : eval (Function.update (topProfile (x 0) (x 1) (x 2) (fun m ↦ x 3 + ε * u (edge5Of j m)) 0) top4V 1) P -
          eval (Function.update (topProfile (x 0) (x 1) (x 2) (fun m ↦ x 3 + ε * u (edge5Of j m)) 0) top4V 0) P =
          eval (topProfile (x 0) (x 1) (x 2) (fun m ↦ x 3 + ε * u (edge5Of j m)) 0) (pderiv top4V P) := by
        linear_combination h1
      rw [hsub, ← eval_topA, hA_span (x 0) (x 1) (x 2), map_add, map_mul, map_mul, eval_C, eval_C,
        eval_b1Poly_shift, eval_b2Poly_shift, eval_b1Poly_smul, eval_b2Poly_smul]
      simp only [pa, p₁, p₂, map_add, map_mul, eval_C, eval_b1Face, eval_b2Face]; ring
    have hlb (j : Fin 5) : eval a (lowerB4 (polyFn P) j) = ε * (qB j).eval ε := by
      rw [eval_lowerB4 hQ, hlow_prof j]
      change eval (topProfile (x 0) (x 1) (x 2) (fun m ↦ x 3 + ε * u (edge5Of j m)) 0) P = _
      rw [← eval_topB, hqB_ev j ε]
    let fk (k : Fin 5) (v : Vertex 4) : K :=
      if Cube.weight v = 0 then x 1
      else if Cube.weight v = 1 then x 2
      else if Cube.weight v = 2 then x 3 + ε * u (faceW2Edge k (lagW2Idx v))
      else if Cube.weight v = 3 then -(qB (k.succAbove (lagW3Idx v))).eval ε / (ε * eval u (pa (k.succAbove (lagW3Idx v))))
      else 0
    have hfk_top (k : Fin 5) : fk k top4V = 0 := by simp [fk, show Cube.weight top4V = 4 by decide]
    have hfk0 (k : Fin 5) : Function.update (fk k) top4V 0 = fk k := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [hfk_top]
      · exact Function.update_of_ne hv _ _
    have hmatch (k : Fin 5) (v : Vertex 4) (hv : v ≠ top4V) :
        eval a (upperN4 (polyFn P) 0 k v) = eval a (upperD4 (polyFn P) 1 k v) * fk k v := by
      dsimp only [upperN4, upperD4, fk]
      rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
      · have hws := weight_insertNth_true_eq_succ'' k v
        simp only [hw3, ↓reduceDIte, ↓reduceIte, map_one, one_mul, eval_X, a, w3PerturbInit]
        have hlt3 : Cube.weight v ≤ 2 := by omega
        have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 := by omega
        rcases hcases with h | h | h
        · simp [hws, h]
        · simp [hws, h]
        · simp only [hws, h, show (2 + 1 : ℕ) ≠ 0 by decide, show (2 + 1 : ℕ) ≠ 1 by decide,
            show (2 + 1 : ℕ) ≠ 2 by decide, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide,
            show (2 : ℕ) ≠ 1 by decide]
          have hv2 : v = lagW2 (lagW2Idx v) := (lagW2_lagW2Idx h).symm
          congr 2; unfold faceW2Edge; congr 1; apply Subtype.ext; simp [← hv2]
      · have hv3 : Cube.weight v = 3 := (weight_insertNth_true_eq_four_iff'' k v).mp hw4
        have hm_eq : missCoord (Fin.insertNth k true v) = k.succAbove (lagW3Idx v) := by
          conv_lhs => rw [(lagW3_lagW3Idx hv3).symm]
          exact missCoord_insertNth_true_lagW3'' k (lagW3Idx v)
        simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, map_neg, hlb, hla, hm_eq, hv3,
          show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
        have hpa : eval u (pa (k.succAbove (lagW3Idx v))) ≠ 0 := hαu _
        field_simp [hε, hpa]
      · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv
    have hprodD (k : Fin 5) :
        (∏ v ∈ Finset.univ.erase top4V, eval a (upperD4 (polyFn P) 1 k v)) =
          ε ^ 4 * ∏ m : Fin 4, (ε * eval u (pa (k.succAbove m))) := by
      have hdT : eval a (upperD4 (polyFn P) 1 k top4V) = 1 := by simp only [upperD4_top4V', map_one]
      rw [← prod_univ_eq_erase_one (fun v ↦ eval a (upperD4 (polyFn P) 1 k v)) top4V hdT,
        prod_vertex4_by_weight, hdT, mul_one]
      have hbot : eval a (upperD4 (polyFn P) 1 k bot4V) = 1 := by
        have hlt : Cube.weight (Fin.insertNth k true bot4V) < 4 := by
          rw [weight_insertNth_true_eq_succ'']; decide
        simp only [upperD4, hlt, ↓reduceIte, map_one]
      have hw1 : (∏ v ∈ w1Set, eval a (upperD4 (polyFn P) 1 k v)) = 1 :=
        Finset.prod_eq_one fun v hv ↦ by
          have hlt : Cube.weight (Fin.insertNth k true v) < 4 := by
            rw [weight_insertNth_true_eq_succ'', (Finset.mem_filter.mp hv).2]; decide
          simp only [upperD4, hlt, ↓reduceIte, map_one]
      have hw2 : (∏ s : Fin 6, eval a (upperD4 (polyFn P) 1 k (lagW2 s))) = 1 :=
        Finset.prod_eq_one fun s _ ↦ by
          have hlt : Cube.weight (Fin.insertNth k true (lagW2 s)) < 4 := by
            rw [weight_insertNth_true_eq_succ'', weight_lagW2 s]; decide
          simp only [upperD4, hlt, ↓reduceIte, map_one]
      have hw3 : (∏ m : Fin 4, eval a (upperD4 (polyFn P) 1 k (lagW3 m))) =
          ε ^ 4 * ∏ m : Fin 4, (ε * eval u (pa (k.succAbove m))) := by
        have hlagD (m : Fin 4) : eval a (upperD4 (polyFn P) 1 k (lagW3 m)) =
            ε ^ 2 * eval u (pa (k.succAbove m)) := by
          have hw4 : Cube.weight (Fin.insertNth k true (lagW3 m)) = 4 :=
            (weight_insertNth_true_eq_four_iff'' k _).mpr (weight_lagW3 m)
          simp only [upperD4, hw4, lt_irrefl, ↓reduceIte, missCoord_insertNth_true_lagW3'' k m, hla]
        simp_rw [hlagD, Fin.prod_univ_four]; ring
      rw [hbot, hw1, hw2, hw3, one_mul, one_mul, one_mul]
    have hub_rel (k : Fin 5) : eval a (upperB4 (polyFn P) k) =
        ε ^ 4 * (poleFacePoly P (x 1) (x 2) (x 3) (fun t ↦ u (faceW2Edge k t))
          (fun m ↦ eval u (pa (k.succAbove m))) (fun m ↦ qB (k.succAbove m))).eval ε := by
      rw [upperB4, eval_homog4]
      have hsc := homog4_scaled hQ (n := fun v ↦ eval a (upperN4 (polyFn P) 0 k v))
        (d := fun v ↦ eval a (upperD4 (polyFn P) 1 k v)) (f := fk k) (fun v ↦ by
          by_cases hv : v = top4V
          · subst hv; simp only [upperN4_top4V', upperD4_top4V', map_zero, map_one, one_mul, hfk_top]
          · exact hmatch k v hv)
      rw [hsc]
      have hdT : eval a (upperD4 (polyFn P) 1 k top4V) = 1 := by simp only [upperD4_top4V', map_one]
      rw [prod_univ_eq_erase_one (fun v ↦ eval a (upperD4 (polyFn P) 1 k v)) top4V hdT,
        hprodD k, mul_assoc]
      congr 1
      exact (poleFacePoly_eval_ne_zero hMA (x 1) (x 2) (x 3) (fun t ↦ u (faceW2Edge k t))
        (fun m ↦ eval u (pa (k.succAbove m))) (fun m ↦ qB (k.succAbove m)) hε (fun m ↦ hαu _)).symm
    have hua_rel (k : Fin 5) : eval a (upperA4 (polyFn P) k) =
        ε ^ 4 * (poleFacePoly (pderiv top4V P) (x 1) (x 2) (x 3) (fun t ↦ u (faceW2Edge k t))
          (fun m ↦ eval u (pa (k.succAbove m))) (fun m ↦ qB (k.succAbove m))).eval ε := by
      rw [upperA4, eval_homog4]
      have hsc := homog4_slope4_of_scaled' hQ (n := fun v ↦ eval a (upperN4 (polyFn P) 1 k v))
        (d := fun v ↦ eval a (upperD4 (polyFn P) 0 k v)) (f := fk k)
        (by simp only [upperN4_top4V', map_one]) (by simp only [upperD4_top4V', map_zero])
        (fun v hv ↦ by
          rw [upperN4_of_ne_top4V' _ 1 0 k hv, upperD4_of_ne_top4V' _ 0 1 k hv]
          exact hmatch k v hv)
      rw [hsc, hfk0 k]
      have hpeq : (∏ v ∈ Finset.univ.erase top4V, eval a (upperD4 (polyFn P) 0 k v)) =
          ∏ v ∈ Finset.univ.erase top4V, eval a (upperD4 (polyFn P) 1 k v) :=
        Finset.prod_congr rfl fun v hv ↦
          congrArg (eval a) (upperD4_of_ne_top4V' (polyFn P) 0 1 k (Finset.mem_erase.mp hv).1)
      have hslope_eq : slope4 (polyFn P) (fk k) = eval (fk k) (pderiv top4V P) := by
        unfold slope4 polyFn
        have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (fk k) 1
        linear_combination h1
      rw [hpeq, hprodD k, hslope_eq, mul_assoc]
      congr 1
      exact (poleFacePoly_eval_ne_zero hQMA_d (x 1) (x 2) (x 3) (fun t ↦ u (faceW2Edge k t))
        (fun m ↦ eval u (pa (k.succAbove m))) (fun m ↦ qB (k.succAbove m)) hε (fun m ↦ hαu _)).symm
    have hc0 : eval a (crossPoly4 (polyFn P) 4 0) = 0 := by rw [hcross 4, map_zero]
    simp only [crossPoly4, map_sub, map_mul, hub_rel, hua_rel] at hc0
    have hfac : ε ^ 8 *
        (poleFacePoly P (x 1) (x 2) (x 3) (fun t ↦ u (faceW2Edge 4 t))
            (fun m ↦ eval u (pa ((4 : Fin 5).succAbove m))) (fun m ↦ qB ((4 : Fin 5).succAbove m)) *
         poleFacePoly (pderiv top4V P) (x 1) (x 2) (x 3) (fun t ↦ u (faceW2Edge 0 t))
            (fun m ↦ eval u (pa ((0 : Fin 5).succAbove m))) (fun m ↦ qB ((0 : Fin 5).succAbove m)) -
         poleFacePoly P (x 1) (x 2) (x 3) (fun t ↦ u (faceW2Edge 0 t))
            (fun m ↦ eval u (pa ((0 : Fin 5).succAbove m))) (fun m ↦ qB ((0 : Fin 5).succAbove m)) *
         poleFacePoly (pderiv top4V P) (x 1) (x 2) (x 3) (fun t ↦ u (faceW2Edge 4 t))
            (fun m ↦ eval u (pa ((4 : Fin 5).succAbove m))) (fun m ↦ qB ((4 : Fin 5).succAbove m))).eval ε = 0 := by
      simp only [Polynomial.eval_sub, Polynomial.eval_mul]
      linear_combination hc0
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 8 hε)
  have hcrossP0 :
      poleFacePoly P (x 1) (x 2) (x 3) (fun t ↦ u (faceW2Edge 4 t))
          (fun m ↦ eval u (pa ((4 : Fin 5).succAbove m))) (fun m ↦ qB ((4 : Fin 5).succAbove m)) *
       poleFacePoly (pderiv top4V P) (x 1) (x 2) (x 3) (fun t ↦ u (faceW2Edge 0 t))
          (fun m ↦ eval u (pa ((0 : Fin 5).succAbove m))) (fun m ↦ qB ((0 : Fin 5).succAbove m)) -
       poleFacePoly P (x 1) (x 2) (x 3) (fun t ↦ u (faceW2Edge 0 t))
          (fun m ↦ eval u (pa ((0 : Fin 5).succAbove m))) (fun m ↦ qB ((0 : Fin 5).succAbove m)) *
       poleFacePoly (pderiv top4V P) (x 1) (x 2) (x 3) (fun t ↦ u (faceW2Edge 4 t))
          (fun m ↦ eval u (pa ((4 : Fin 5).succAbove m))) (fun m ↦ qB ((4 : Fin 5).succAbove m)) = 0 := by
    by_contra hne
    have hinf : ({0}ᶜ : Set K).Infinite := (Set.finite_singleton (0 : K)).infinite_compl
    have hsub : ({0}ᶜ : Set K) ⊆ ((_ : Polynomial K).roots.toFinset : Set K) := fun ε hε ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hcrossP_nz ε hε
    exact hinf ((Polynomial.roots _).toFinset.finite_toSet.subset hsub)
  have hA_d4 : (topA P (x 1) (x 2) (x 3)).coeff (sqExp4 Finset.univ) = 0 := by
    rw [hA_span (x 1) (x 2) (x 3), AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C_mul]
    have hsum4 : (sqExp4 Finset.univ).sum (fun _ e ↦ e) = 4 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp [sqExp4]
    have hb1 : (b1Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 Finset.univ) = 0 := by
      by_contra hne; have := (le_totalDegree (mem_support_iff.mpr hne)).trans b1Poly_totalDegree_le_two; omega
    have hb2 : (b2Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 Finset.univ) = 0 := by
      by_contra hne; have := (le_totalDegree (mem_support_iff.mpr hne)).trans b2Poly_totalDegree_le_two; omega
    rw [hb1, hb2]; ring
  have hA_d3 (m : Fin 4) : (topA P (x 1) (x 2) (x 3)).coeff (sqExp4 (Finset.univ.erase m)) = 0 := by
    rw [hA_span (x 1) (x 2) (x 3), AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C_mul]
    have hsum3 : (sqExp4 (Finset.univ.erase m)).sum (fun _ e ↦ e) = 3 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simp only [sqExp4, Finset.mem_erase, Finset.mem_univ, and_true]
      fin_cases m <;> decide
    have hb1 : (b1Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 (Finset.univ.erase m)) = 0 := by
      by_contra hne; have := (le_totalDegree (mem_support_iff.mpr hne)).trans b1Poly_totalDegree_le_two; omega
    have hb2 : (b2Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 (Finset.univ.erase m)) = 0 := by
      by_contra hne; have := (le_totalDegree (mem_support_iff.mpr hne)).trans b2Poly_totalDegree_le_two; omega
    rw [hb1, hb2]; ring
  have hua0 (k : Fin 5) :
      (poleFacePoly (pderiv top4V P) (x 1) (x 2) (x 3) (fun t ↦ u (faceW2Edge k t))
        (fun m ↦ eval u (pa (k.succAbove m))) (fun m ↦ qB (k.succAbove m))).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero,
      poleFacePoly_eval_zero hQMA_d (x 1) (x 2) (x 3) (fun t ↦ u (faceW2Edge k t))
        (fun m ↦ eval u (pa (k.succAbove m))) (fun m ↦ qB (k.succAbove m))]
    change _ * (topA P (x 1) (x 2) (x 3)).coeff (sqExp4 Finset.univ) = 0
    rw [hA_d4, mul_zero]
  have hub0 (k : Fin 5) :
      (poleFacePoly P (x 1) (x 2) (x 3) (fun t ↦ u (faceW2Edge k t))
        (fun m ↦ eval u (pa (k.succAbove m))) (fun m ↦ qB (k.succAbove m))).coeff 0 =
        (∏ m : Fin 4, (-eval u (pb (k.succAbove m)))) * β₄ := by
    rw [Polynomial.coeff_zero_eq_eval_zero,
      poleFacePoly_eval_zero hMA (x 1) (x 2) (x 3) (fun t ↦ u (faceW2Edge k t))
        (fun m ↦ eval u (pa (k.succAbove m))) (fun m ↦ qB (k.succAbove m))]
    have hpr : (∏ m : Fin 4, -(qB (k.succAbove m)).eval 0) = ∏ m : Fin 4, (-eval u (pb (k.succAbove m))) :=
      Finset.prod_congr rfl fun m _ ↦ by rw [hqB0]
    rw [hpr]; rfl
  have hua1 (k : Fin 5) :
      (poleFacePoly (pderiv top4V P) (x 1) (x 2) (x 3) (fun t ↦ u (faceW2Edge k t))
        (fun m ↦ eval u (pa (k.succAbove m))) (fun m ↦ qB (k.succAbove m))).coeff 1 =
        (∏ m : Fin 4, (-eval u (pb (k.succAbove m)))) * ∑ t : Fin 6, αL t * u (faceW2Edge k t) := by
    rw [poleFacePoly_coeff_one_of_topA_degLe2 hMA (x 1) (x 2) (x 3)
        (fun t ↦ u (faceW2Edge k t)) (fun m ↦ eval u (pa (k.succAbove m)))
        (fun m ↦ qB (k.succAbove m)) hA_d4 hA_d3]
    have hpr : (∏ m : Fin 4, -(qB (k.succAbove m)).eval 0) = ∏ m : Fin 4, (-eval u (pb (k.succAbove m))) :=
      Finset.prod_congr rfl fun m _ ↦ by rw [hqB0]
    rw [hpr]
  have hc1 := coeff_one_cross_of_eval_zero (hua0 0) (hua0 4) hcrossP0
  rw [hub0 4, hub0 0, hua1 0, hua1 4] at hc1
  have hprod_ne (k : Fin 5) : (∏ m : Fin 4, (-eval u (pb (k.succAbove m)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ neg_ne_zero.mpr (hβu _)
  have hfac : (∏ m : Fin 4, (-eval u (pb ((4 : Fin 5).succAbove m)))) *
      (∏ m : Fin 4, (-eval u (pb ((0 : Fin 5).succAbove m)))) *
      (β₄ * (∑ t : Fin 6, αL t * u (faceW2Edge 0 t) - ∑ t : Fin 6, αL t * u (faceW2Edge 4 t))) = 0 := by
    linear_combination hc1
  exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (hprod_ne 4) (hprod_ne 0))

private theorem faceW2_0_ne_4_0 : ∀ t : Fin 6, faceW2Edge 0 t ≠ faceW2Edge 4 0 := by decide
private theorem faceW2_4_eq_4_0 : ∀ t : Fin 6, faceW2Edge 4 t = faceW2Edge 4 0 ↔ t = 0 := by decide
private theorem faceW2_0_ne_4_1 : ∀ t : Fin 6, faceW2Edge 0 t ≠ faceW2Edge 4 1 := by decide
private theorem faceW2_4_eq_4_1 : ∀ t : Fin 6, faceW2Edge 4 t = faceW2Edge 4 1 ↔ t = 1 := by decide
private theorem faceW2_0_ne_4_2 : ∀ t : Fin 6, faceW2Edge 0 t ≠ faceW2Edge 4 2 := by decide
private theorem faceW2_4_eq_4_2 : ∀ t : Fin 6, faceW2Edge 4 t = faceW2Edge 4 2 ↔ t = 2 := by decide
private theorem faceW2_0_eq_0_4 : ∀ t : Fin 6, faceW2Edge 0 t = faceW2Edge 0 4 ↔ t = 4 := by decide
private theorem faceW2_4_ne_0_4 : ∀ t : Fin 6, faceW2Edge 4 t ≠ faceW2Edge 0 4 := by decide
private theorem faceW2_0_eq_0_5 : ∀ t : Fin 6, faceW2Edge 0 t = faceW2Edge 0 5 ↔ t = 5 := by decide
private theorem faceW2_4_ne_0_5 : ∀ t : Fin 6, faceW2Edge 4 t ≠ faceW2Edge 0 5 := by decide
private theorem faceW2_0_eq_4_3 : ∀ t : Fin 6, faceW2Edge 0 t = faceW2Edge 4 3 ↔ t = 0 := by decide
private theorem faceW2_4_eq_4_3 : ∀ t : Fin 6, faceW2Edge 4 t = faceW2Edge 4 3 ↔ t = 3 := by decide

private theorem kill_six_of_faceW2_diff {β : K} {α : Fin 6 → K}
    (hkill : ∀ e : Edge5,
      β * ((∑ t : Fin 6, if faceW2Edge 0 t = e then α t else 0) -
           (∑ t : Fin 6, if faceW2Edge 4 t = e then α t else 0)) = 0)
    (s : Fin 6) : β * α s = 0 := by
  have hk0 : β * α 0 = 0 := by
    have h := hkill (faceW2Edge 4 0)
    simp only [faceW2_0_ne_4_0, faceW2_4_eq_4_0, ↓reduceIte, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, zero_sub, mul_neg, neg_eq_zero] at h; exact h
  have hk1 : β * α 1 = 0 := by
    have h := hkill (faceW2Edge 4 1)
    simp only [faceW2_0_ne_4_1, faceW2_4_eq_4_1, ↓reduceIte, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, zero_sub, mul_neg, neg_eq_zero] at h; exact h
  have hk2 : β * α 2 = 0 := by
    have h := hkill (faceW2Edge 4 2)
    simp only [faceW2_0_ne_4_2, faceW2_4_eq_4_2, ↓reduceIte, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, zero_sub, mul_neg, neg_eq_zero] at h; exact h
  have hk4 : β * α 4 = 0 := by
    have h := hkill (faceW2Edge 0 4)
    simp only [faceW2_0_eq_0_4, faceW2_4_ne_0_4, ↓reduceIte, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, sub_zero] at h; exact h
  have hk5 : β * α 5 = 0 := by
    have h := hkill (faceW2Edge 0 5)
    simp only [faceW2_0_eq_0_5, faceW2_4_ne_0_5, ↓reduceIte, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, sub_zero] at h; exact h
  have hk3 : β * α 3 = 0 := by
    have h := hkill (faceW2Edge 4 3)
    simp only [faceW2_0_eq_4_3, faceW2_4_eq_4_3, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ] at h
    linear_combination hk0 - h
  fin_cases s <;> assumption

private theorem pole_vanish_at_point [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0)
    (hL : layerPoly P = 0)
    (hA_span : ∀ x₀ x₁ x₂ : K,
      topA P x₀ x₁ x₂ =
        C ((topA P x₀ x₁ x₂).coeff (sqExp4 {0, 2})) * b1Poly +
        C ((topA P x₀ x₁ x₂).coeff (sqExp4 {0, 1})) * b2Poly)
    (x : Fin 4 → K)
    (hp_ne : (topA P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2}) ≠ 0 ∨
             (topA P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1}) ≠ 0)
    {mB : Fin 4} (hxB : diagTaylor1Vec (x 3) (topB P (x 0) (x 1) (x 2)) mB ≠ 0)
    (s : Fin 6) :
    (topB P (x 1) (x 2) (x 3)).coeff (sqExp4 Finset.univ) * w2w3TopDeriv P (x 1) (x 2) (x 3) s = 0 := by
  classical
  set p₁ := (topA P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2})
  set p₂ := (topA P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1})
  let pa : Fin 5 → MvPolynomial Edge5 K := fun j ↦ C p₁ * b1Face j + C p₂ * b2Face j
  let b : Fin 4 → K := diagTaylor1Vec (x 3) (topB P (x 0) (x 1) (x 2))
  let pb : Fin 5 → MvPolynomial Edge5 K := fun j ↦ ∑ m : Fin 4, C (b m) * X (edge5Of j m)
  have hpa_ne : ∀ j : Fin 5, pa j ≠ 0 := by
    intro j h0
    have hp1 : p₁ = 0 := by
      let u : Edge5 → K := fun e ↦ if e = edge5Of j 1 ∨ e = edge5Of j 3 then 1 else 0
      have hev := congrArg (MvPolynomial.eval u) h0
      rw [map_zero, map_add, map_mul, map_mul, eval_C, eval_C, eval_b1Face, eval_b2Face,
        eval_b1Poly, eval_b2Poly] at hev
      have h01 : edge5Of j 0 ≠ edge5Of j 1 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
      have h03 : edge5Of j 0 ≠ edge5Of j 3 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
      have h21 : edge5Of j 2 ≠ edge5Of j 1 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
      have h23 : edge5Of j 2 ≠ edge5Of j 3 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
      simp only [u, h01, h03, h21, h23, or_self, ↓reduceIte, true_or, or_true] at hev
      linear_combination hev
    have hp2 : p₂ = 0 := by
      let u : Edge5 → K := fun e ↦ if e = edge5Of j 2 ∨ e = edge5Of j 3 then 1 else 0
      have hev := congrArg (MvPolynomial.eval u) h0
      rw [map_zero, map_add, map_mul, map_mul, eval_C, eval_C, eval_b1Face, eval_b2Face,
        eval_b1Poly, eval_b2Poly] at hev
      have h02 : edge5Of j 0 ≠ edge5Of j 2 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
      have h03 : edge5Of j 0 ≠ edge5Of j 3 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
      have h12 : edge5Of j 1 ≠ edge5Of j 2 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
      have h13 : edge5Of j 1 ≠ edge5Of j 3 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
      simp only [u, h02, h03, h12, h13, or_self, ↓reduceIte, true_or, or_true] at hev
      linear_combination hev
    rcases hp_ne with h1 | h2
    · exact h1 hp1
    · exact h2 hp2
  have hpb_ne : ∀ j : Fin 5, pb j ≠ 0 := by
    intro j h0
    have hc := congrArg (fun p : MvPolynomial Edge5 K ↦ p.coeff (Finsupp.single (edge5Of j mB) 1)) h0
    rw [coeff_sum, Finset.sum_eq_single mB] at hc
    · have hbm0 : b mB = 0 := by simpa [coeff_C_mul, coeff_X] using hc
      exact hxB hbm0
    · intro m _ hm
      have hne' : edge5Of j m ≠ edge5Of j mB := fun h ↦ hm (edge5Of_injective_right j h)
      rw [coeff_C_mul, coeff_X]; simp [Finsupp.single_eq_single_iff, hne']
    · intro h; exact absurd (Finset.mem_univ mB) h
  set β₄ := (topB P (x 1) (x 2) (x 3)).coeff (sqExp4 Finset.univ)
  set αL : Fin 6 → K := fun t ↦ w2w3TopDeriv P (x 1) (x 2) (x 3) t
  let linPoly : MvPolynomial Edge5 K :=
    C β₄ * (∑ t : Fin 6, C (αL t) * X (faceW2Edge 0 t) - ∑ t : Fin 6, C (αL t) * X (faceW2Edge 4 t))
  have hlinPoly0 : linPoly = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (∏ j : Fin 5, pa j) * (∏ j : Fin 5, pb j))
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hpa_ne j)
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hpb_ne j)) fun u hu ↦ ?_
    rw [map_mul, map_prod, map_prod] at hu
    have hαu : ∀ j, eval u (pa j) ≠ 0 := fun j ↦
      Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hu) j (Finset.mem_univ j)
    have hβu : ∀ j, eval u (pb j) ≠ 0 := fun j ↦
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hu) j (Finset.mem_univ j)
    simpa only [linPoly, map_mul, eval_C, map_sub, map_sum, eval_X] using
      pole_hlin_at_point hMA hcross hL hA_span x u hαu hβu
  refine kill_six_of_faceW2_diff (fun e ↦ ?_) s
  have hev := congrArg (MvPolynomial.eval (fun e' : Edge5 ↦ if e' = e then (1 : K) else 0)) hlinPoly0
  simp only [linPoly, map_mul, eval_C, map_sub, map_sum, eval_X, map_zero, mul_ite, mul_one, mul_zero] at hev
  exact hev

/-- **All-Degree Pole-Regime Leading-Order Vanishing Dichotomy (`d ≤ 16`)**:
For ANY multiaffine polynomial `P : MvPolynomial (Vertex 4) K` of arbitrary degree `d ≤ 16`
over a characteristic-zero field `K` satisfying `∀ i, crossPoly4 (polyFn P) i 0 = 0` and
`layerPoly P = 0`:
if `topA` has diagonal vanishing order 2 (`diagTaylor1Vec(topA) ≡ 0`, `topA ≢ 0`) while `topB`
has diagonal vanishing order 1 (`diagTaylor1Vec(topB) ≢ 0`, i.e., **Case A2**), THEN at EVERY
`(x₁, x₂, x₃) ∈ K³`:
EITHER `(topB P x₁ x₂ x₃).coeff (sqExp4 Finset.univ) = 0` (the 4-fold weight-3 coefficient vanishes)
OR ALL SIX `(weight-2 × 4-weight-3 × top4V)` couplings `w2w3TopDeriv P x₁ x₂ x₃ s` vanish! -/
theorem pole_deg4_or_w2w3_vanish [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0)
    (hL : layerPoly P = 0)
    (hA1 : ∀ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m = 0)
    (hA_ne : ∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0)
    (hB1_ne : ∃ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m ≠ 0) :
    ∀ (x₁ x₂ x₃ : K),
      (topB P x₁ x₂ x₃).coeff (sqExp4 Finset.univ) = 0 ∨
      ∀ s : Fin 6, w2w3TopDeriv P x₁ x₂ x₃ s = 0 := by
  classical
  obtain ⟨x₀A, x₁A, x₂A, hAne_pt⟩ := hA_ne
  have hA_span (x₀ x₁ x₂ : K) :
      topA P x₀ x₁ x₂ =
        C ((topA P x₀ x₁ x₂).coeff (sqExp4 {0, 2})) * b1Poly +
        C ((topA P x₀ x₁ x₂).coeff (sqExp4 {0, 1})) * b2Poly :=
    eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topA hMA x₀ x₁ x₂)
      (eval_diag_topA_eq_zero hMA hL x₀ x₁ x₂) (hA1 x₀ x₁ x₂)
  have hA_poly_ne : topAB1CoeffPoly P ≠ 0 ∨ topAB2CoeffPoly P ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨h1, h2⟩ := hall
    have hc1 : (topA P x₀A x₁A x₂A).coeff (sqExp4 {0, 2}) = 0 := by
      have := congrArg (MvPolynomial.eval ![x₀A, x₁A, x₂A]) h1
      simpa [eval_topAB1CoeffPoly hMA] using this
    have hc2 : (topA P x₀A x₁A x₂A).coeff (sqExp4 {0, 1}) = 0 := by
      have := congrArg (MvPolynomial.eval ![x₀A, x₁A, x₂A]) h2
      simpa [eval_topAB2CoeffPoly hMA] using this
    apply hAne_pt; rw [hA_span x₀A x₁A x₂A, hc1, hc2]; simp
  obtain ⟨x₀B, x₁B, x₂B, x₃B, mB, hBne_pt⟩ := hB1_ne
  have hB_poly_ne : topBDiagDerivPoly P mB ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval ![x₀B, x₁B, x₂B, x₃B]) h0
    exact hBne_pt (by simpa [eval_topBDiagDerivPoly] using this)
  let guardA : MvPolynomial (Fin 4) K :=
    if topAB1CoeffPoly P ≠ 0 then rename Fin.castSucc (topAB1CoeffPoly P)
    else rename Fin.castSucc (topAB2CoeffPoly P)
  have hguardA_ne : guardA ≠ 0 := by
    dsimp only [guardA]
    split_ifs with h
    · exact fun h0 ↦ h (MvPolynomial.rename_injective Fin.castSucc (Fin.castSucc_injective 3) (by simpa using h0))
    · have h2 := hA_poly_ne.resolve_left h
      exact fun h0 ↦ h2 (MvPolynomial.rename_injective Fin.castSucc (Fin.castSucc_injective 3) (by simpa using h0))
  let guard4 : MvPolynomial (Fin 4) K := guardA * topBDiagDerivPoly P mB
  have hguard4_ne : guard4 ≠ 0 := mul_ne_zero hguardA_ne hB_poly_ne
  have hvan_on (x : Fin 4 → K) (hx : eval x guard4 ≠ 0) (s : Fin 6) :
      (topB P (x 1) (x 2) (x 3)).coeff (sqExp4 Finset.univ) * w2w3TopDeriv P (x 1) (x 2) (x 3) s = 0 := by
    simp only [guard4, map_mul] at hx
    have hxA : eval x guardA ≠ 0 := left_ne_zero_of_mul hx
    have hxB : diagTaylor1Vec (x 3) (topB P (x 0) (x 1) (x 2)) mB ≠ 0 := by
      simpa [eval_topBDiagDerivPoly] using right_ne_zero_of_mul hx
    have hp_ne : (topA P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2}) ≠ 0 ∨
        (topA P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1}) ≠ 0 := by
      have hcomp : (x ∘ (Fin.castSucc : Fin 3 → Fin 4)) = ![x 0, x 1, x 2] := by
        funext j; fin_cases j <;> rfl
      dsimp only [guardA] at hxA
      split_ifs at hxA with h
      · left; simpa [eval_rename, hcomp, eval_topAB1CoeffPoly hMA] using hxA
      · right; simpa [eval_rename, hcomp, eval_topAB2CoeffPoly hMA] using hxA
    exact pole_vanish_at_point hMA hcross hL hA_span x hp_ne hxB s
  let sub3 : Vertex 4 → MvPolynomial (Fin 3) K := fun v ↦
    if Cube.weight v = 0 then X 0
    else if Cube.weight v = 1 then X 1
    else if Cube.weight v = 2 then X 2
    else 0
  have hsub3_ev (x : Fin 3 → K) (v : Vertex 4) : eval x (sub3 v) = topProfile (x 0) (x 1) (x 2) 0 0 v := by
    unfold sub3 topProfile; split_ifs <;> simp
  let β₄Poly : MvPolynomial (Fin 3) K := aeval sub3 (w3AllDeriv P)
  let αLPoly (s : Fin 6) : MvPolynomial (Fin 3) K := aeval sub3 (pderiv (lagW2 s) (w3AllDeriv (pderiv top4V P)))
  have hβ₄_ev (x : Fin 3 → K) : eval x β₄Poly = (topB P (x 0) (x 1) (x 2)).coeff (sqExp4 Finset.univ) := by
    dsimp only [β₄Poly, topB]
    rw [eval_aeval_eq, ← eval_w3AllDeriv_eq_coeff_univ hMA]
    congr 2; funext v; exact hsub3_ev x v
  have hαL_ev (s : Fin 6) (x : Fin 3 → K) : eval x (αLPoly s) = w2w3TopDeriv P (x 0) (x 1) (x 2) s := by
    dsimp only [αLPoly, w2w3TopDeriv]
    rw [eval_aeval_eq]
    congr 2; funext v; exact hsub3_ev x v
  have hprod_zero (s : Fin 6) : β₄Poly * αLPoly s = 0 := by
    have hshift : rename Fin.succ β₄Poly * rename Fin.succ (αLPoly s) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hguard4_ne fun x hx ↦ ?_
      rw [map_mul, eval_rename, eval_rename]
      have hcomp : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = ![x 1, x 2, x 3] := by
        funext j; fin_cases j <;> rfl
      rw [hcomp, hβ₄_ev, hαL_ev]
      exact hvan_on x hx s
    rw [← map_mul] at hshift
    exact MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3) (by simpa using hshift)
  intro x₁ x₂ x₃
  by_cases hβ : (topB P x₁ x₂ x₃).coeff (sqExp4 Finset.univ) = 0
  · exact Or.inl hβ
  · right; intro s
    have hev := congrArg (MvPolynomial.eval ![x₁, x₂, x₃]) (hprod_zero s)
    rw [map_mul, hβ₄_ev, hαL_ev, map_zero] at hev
    exact (mul_eq_zero.mp hev).resolve_left hβ

/-- **Inversion-Dual Zero-Regime Leading-Order Dichotomy (`r_A = 1, r_B = 2`, ALL degrees `d ≤ 16`)**:
For ANY `AllDegCandidate P` with `layerPoly P = 0` in the dual asymmetric regime (`r_A = 1, r_B = 2`),
applying `pole_deg4_or_w2w3_vanish` to `invertPoly P` yields the exact dual leading-order vanishing
dichotomy on `invertPoly P`! -/
theorem zero_regime_dual_vanish [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hL : layerPoly P = 0)
    (hB1 : ∀ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m = 0)
    (hB_ne : ∃ x₀ x₁ x₂ : K, topB P x₀ x₁ x₂ ≠ 0)
    (hA1_ne : ∃ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m ≠ 0) :
    ∀ (x₁ x₂ x₃ : K),
      (topB (invertPoly P) x₁ x₂ x₃).coeff (sqExp4 Finset.univ) = 0 ∨
      ∀ s : Fin 6, w2w3TopDeriv (invertPoly P) x₁ x₂ x₃ s = 0 := by
  have hAi_zero : ∀ (x₀ x₁ x₂ x₃ : K) (m : Fin 4),
      diagTaylor1Vec x₃ (topA (invertPoly P) x₀ x₁ x₂) m = 0 :=
    diagTaylor1_topA_invertPoly_of_topB h.multiAffine hL hB1
  have hAi_ne : ∃ x₀ x₁ x₂ : K, topA (invertPoly P) x₀ x₁ x₂ ≠ 0 := by
    by_contra hall; push Not at hall
    have hB0 := (topA_invertPoly_eq_zero_iff h.multiAffine).mp hall
    obtain ⟨x₀, x₁, x₂, hne⟩ := hB_ne
    exact hne (hB0 x₀ x₁ x₂)
  have hBi_ne : ∃ (x₀ x₁ x₂ x₃ : K) (m : Fin 4),
      diagTaylor1Vec x₃ (topB (invertPoly P) x₀ x₁ x₂) m ≠ 0 := by
    by_contra hall; push Not at hall
    have hA0 := diagTaylor1_topA_invertPoly_of_topB (isMultiAffine_invertPoly P)
      (layerPoly_invertPoly_eq_zero h.multiAffine hL) hall
    rw [invertPoly_involutive h.multiAffine] at hA0
    obtain ⟨x₀, x₁, x₂, x₃, m, hne⟩ := hA1_ne
    exact hne (hA0 x₀ x₁ x₂ x₃ m)
  exact pole_deg4_or_w2w3_vanish (isMultiAffine_invertPoly P)
    (crossPoly4_invertPoly_of_allDegCandidate h)
    (layerPoly_invertPoly_eq_zero h.multiAffine hL) hAi_zero hAi_ne hBi_ne

end PoleExpansion

end IntegrableSystems.BHCC.GlobalO1LevelIdeal
