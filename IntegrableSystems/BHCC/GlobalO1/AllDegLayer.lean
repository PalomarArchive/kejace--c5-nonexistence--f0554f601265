module

public import IntegrableSystems.BHCC.GlobalO1.AllDegDefs

/-!
# Arbitrary-degree Hamming-layer decomposition (`d ≤ 16`)

For **any** multiaffine polynomial `P ∈ K[Vertex 4]` of arbitrary total degree `d ≤ 16`,
its Hamming-layer restriction `layerPoly P = P(x_{|v|}) ∈ K[x₀, x₁, x₂, x₃, x₄]` is still
multiaffine in the two endpoint variables `(x₀, x₄)` because `bot4V` is the unique vertex
of weight `0` and `top4V` is the unique vertex of weight `4`.

Accordingly, we define the polynomial coefficients `allDegAlpha, allDegBeta, allDegGamma,
allDegDelta ∈ K[x₁, x₂, x₃]`, the solving slope `allDegA ∈ K[x₀, x₁, x₂, x₃]`, the
constant term `allDegB ∈ K[x₀, x₁, x₂, x₃]`, and the layer discriminant
`allDegDisc = α δ - β γ ∈ K[x₁, x₂, x₃]`, and prove:

* `degreeOf_layerPoly_zero_le_one`, `degreeOf_layerPoly_four_le_one`: multiaffinity in `x₀, x₄`;
* `layerPoly_eq_allDegDecomp`: exact identity
  `layerPoly P = α x₀ x₄ + β x₀ + γ x₄ + δ` for arbitrary-degree multiaffine `P`;
* `layerPoly_eq_allDegA_B`: exact identity `layerPoly P = A x₄ + B`;
* `eval_pderiv_top4V_layer_allDeg` and `eval_pderiv_bot4V_layer_allDeg`: exact evaluation
  of the top and bottom derivatives on Hamming layers;
* `allDegAlpha_complementPoly`, ..., `allDegDisc_complementPoly`: exact `REV` symmetries.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.AllMinusAllDeg

section AllDegLayer

variable {K : Type*} [Field K]

/-- All-degree layer polynomial `δ(x₁, x₂, x₃) = F(0, x₁, x₂, x₃, 0)`. -/
noncomputable def allDegDelta (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  eval₂ C (embedMid 0 0) (layerPoly P)

/-- All-degree layer polynomial `β(x₁, x₂, x₃) = F(1, x₁, x₂, x₃, 0) - δ`. -/
noncomputable def allDegBeta (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  eval₂ C (embedMid 1 0) (layerPoly P) - allDegDelta P

/-- All-degree layer polynomial `γ(x₁, x₂, x₃) = F(0, x₁, x₂, x₃, 1) - δ`. -/
noncomputable def allDegGamma (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  eval₂ C (embedMid 0 1) (layerPoly P) - allDegDelta P

/-- All-degree layer endpoint coupling polynomial
`α(x₁, x₂, x₃) = F(1, x₁, x₂, x₃, 1) - F(1, x₁, x₂, x₃, 0) - F(0, x₁, x₂, x₃, 1) + δ`. -/
noncomputable def allDegAlpha (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  eval₂ C (embedMid 1 1) (layerPoly P) -
    eval₂ C (embedMid 1 0) (layerPoly P) -
    eval₂ C (embedMid 0 1) (layerPoly P) +
    allDegDelta P

/-- All-degree top solving slope `A(x₀, x₁, x₂, x₃) = α(x₁,x₂,x₃) x₀ + γ(x₁,x₂,x₃)`. -/
noncomputable def allDegA (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  rename Fin.succ (allDegAlpha P) * X 0 + rename Fin.succ (allDegGamma P)

/-- All-degree top constant term `B(x₀, x₁, x₂, x₃) = β(x₁,x₂,x₃) x₀ + δ(x₁,x₂,x₃)`. -/
noncomputable def allDegB (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  rename Fin.succ (allDegBeta P) * X 0 + rename Fin.succ (allDegDelta P)

/-- All-degree layer discriminant `Δ(x₁, x₂, x₃) = α δ - β γ`. -/
noncomputable def allDegDisc (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  allDegAlpha P * allDegDelta P - allDegBeta P * allDegGamma P

/-- All-degree layer gradient `G_v(x₀, x₁, x₂, x₃, x₄) = (∂_v P)(x_{|w|})`. -/
noncomputable def allDegLayerGrad (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    MvPolynomial (Fin 5) K :=
  layerPoly (pderiv v P)

theorem eval_allDegLayerGrad (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) (x : Fin 5 → K) :
    eval x (allDegLayerGrad P v) = eval (fun w ↦ x (weightFin5 w)) (pderiv v P) :=
  eval_layerPoly (pderiv v P) x

theorem eval_allDegDelta (P : MvPolynomial (Vertex 4) K) (m : Fin 3 → K) :
    eval m (allDegDelta P) = eval ![0, m 0, m 1, m 2, 0] (layerPoly P) :=
  eval_layerDelta P m

theorem eval_allDegBeta (P : MvPolynomial (Vertex 4) K) (m : Fin 3 → K) :
    eval m (allDegBeta P) =
      eval ![1, m 0, m 1, m 2, 0] (layerPoly P) - eval ![0, m 0, m 1, m 2, 0] (layerPoly P) :=
  eval_layerBeta P m

theorem eval_allDegGamma (P : MvPolynomial (Vertex 4) K) (m : Fin 3 → K) :
    eval m (allDegGamma P) =
      eval ![0, m 0, m 1, m 2, 1] (layerPoly P) - eval ![0, m 0, m 1, m 2, 0] (layerPoly P) :=
  eval_layerGamma P m

theorem eval_allDegAlpha (P : MvPolynomial (Vertex 4) K) (m : Fin 3 → K) :
    eval m (allDegAlpha P) =
      eval ![1, m 0, m 1, m 2, 1] (layerPoly P) -
      eval ![1, m 0, m 1, m 2, 0] (layerPoly P) -
      eval ![0, m 0, m 1, m 2, 1] (layerPoly P) +
      eval ![0, m 0, m 1, m 2, 0] (layerPoly P) := by
  have hev (a b : K) : eval m (eval₂ C (embedMid a b) (layerPoly P)) =
      eval ![a, m 0, m 1, m 2, b] (layerPoly P) := by
    rw [eval_eval₂]
    have hid : (MvPolynomial.eval m).comp C = RingHom.id K := by ext x; simp
    change eval₂ ((MvPolynomial.eval m).comp C) _ (layerPoly P) =
      eval₂ (RingHom.id K) _ (layerPoly P)
    rw [hid]
    congr 1
    funext i
    fin_cases i <;> simp [embedMid]
  simp only [allDegAlpha, allDegDelta, map_add, map_sub, hev]

/-! ### Multiaffinity of `layerPoly P` in `x₀` and `x₄` (all degrees) -/

theorem degreeOf_layerPoly_zero_le_one {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    (layerPoly P).degreeOf 0 ≤ 1 := by
  classical
  rw [eq_sum_sqExp_of_multiaffine hMA, layerPoly, map_sum]
  refine (degreeOf_sum_le 0 _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  rw [map_mul, rename_C, map_prod]
  simp only [rename_X]
  refine (degreeOf_C_mul_le _ 0 _).trans ?_
  have hprod : ∀ T : Finset (Vertex 4),
      (∏ v ∈ T, (X (weightFin5 v) : MvPolynomial (Fin 5) K)).degreeOf 0 ≤
        if bot4V ∈ T then 1 else 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.prod_insert ha]
      refine (degreeOf_mul_le 0 _ _).trans ?_
      rw [degreeOf_X]
      by_cases hab : a = bot4V
      · subst hab
        have hnot : bot4V ∉ T := ha
        simp only [weightFin5_bot4V, ↓reduceIte, Finset.mem_insert_self] at ih ⊢
        simp only [hnot, ↓reduceIte] at ih
        omega
      · have hne : weightFin5 a ≠ 0 := fun h0 ↦ hab ((weightFin5_eq_zero_iff a).mp h0)
        have hba : bot4V ≠ a := Ne.symm hab
        simp only [hne.symm, ↓reduceIte, Finset.mem_insert, hba, false_or, zero_add]
        exact ih
  refine (hprod S).trans ?_
  split_ifs <;> omega

theorem degreeOf_layerPoly_four_le_one {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    (layerPoly P).degreeOf 4 ≤ 1 := by
  classical
  rw [eq_sum_sqExp_of_multiaffine hMA, layerPoly, map_sum]
  refine (degreeOf_sum_le 4 _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  rw [map_mul, rename_C, map_prod]
  simp only [rename_X]
  refine (degreeOf_C_mul_le _ 4 _).trans ?_
  have hprod : ∀ T : Finset (Vertex 4),
      (∏ v ∈ T, (X (weightFin5 v) : MvPolynomial (Fin 5) K)).degreeOf 4 ≤
        if top4V ∈ T then 1 else 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.prod_insert ha]
      refine (degreeOf_mul_le 4 _ _).trans ?_
      rw [degreeOf_X]
      by_cases hat : a = top4V
      · subst hat
        have hnot : top4V ∉ T := ha
        simp only [weightFin5_top4V, ↓reduceIte, Finset.mem_insert_self] at ih ⊢
        simp only [hnot, ↓reduceIte] at ih
        omega
      · have hne : weightFin5 a ≠ 4 := fun h4 ↦ hat ((weightFin5_eq_four_iff a).mp h4)
        have hta : top4V ≠ a := Ne.symm hat
        simp only [hne.symm, ↓reduceIte, Finset.mem_insert, hta, false_or, zero_add]
        exact ih
  refine (hprod S).trans ?_
  split_ifs <;> omega

/-! ### Exact all-degree decomposition `F = α x₀ x₄ + β x₀ + γ x₄ + δ` -/

private theorem rename_midToFin5_embedMid (a b : K) (F : MvPolynomial (Fin 5) K) :
    rename midToFin5 (eval₂ C (embedMid a b) F) =
      aeval (fun i : Fin 5 ↦ if i = 0 then C a else if i = 4 then C b else X i) F := by
  have h := hom_eval₂ F C (rename midToFin5 (R := K)).toRingHom (embedMid a b)
  change (rename midToFin5 (R := K)).toRingHom (eval₂ C (embedMid a b) F) = _
  rw [h]
  have hc : (rename midToFin5 (R := K)).toRingHom.comp C = algebraMap K (MvPolynomial (Fin 5) K) := by
    ext x; simp
  rw [aeval_def, hc]
  congr 1
  funext i
  fin_cases i <;> simp [embedMid, midToFin5]

private theorem decomp_monomial_fin5 (m : Fin 5 →₀ ℕ) (c : K) (hm0 : m 0 ≤ 1) (hm4 : m 4 ≤ 1) :
    let F : MvPolynomial (Fin 5) K := monomial m c
    let sub := fun (a b : K) ↦
      aeval (fun i : Fin 5 ↦ if i = 0 then C a else if i = 4 then C b else X i) F
    F = (sub 1 1 - sub 1 0 - sub 0 1 + sub 0 0) * X 0 * X 4 +
        (sub 1 0 - sub 0 0) * X 0 +
        (sub 0 1 - sub 0 0) * X 4 +
        sub 0 0 := by
  classical
  dsimp only
  have hprod : (monomial m c : MvPolynomial (Fin 5) K) =
      C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 * X 3 ^ m 3 * X 4 ^ m 4) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_five]
  have hsub (a b : K) :
      aeval (fun i : Fin 5 ↦ if i = 0 then C a else if i = 4 then C b else X i)
        (monomial m c) =
      C c * (C a ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 * X 3 ^ m 3 * C b ^ m 4) := by
    rw [hprod]
    simp only [map_mul, map_pow, aeval_C, algebraMap_eq, aeval_X]
    simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Fin.reduceEq,
      Nat.reduceEqDiff]
  rw [hsub 1 1, hsub 1 0, hsub 0 1, hsub 0 0, hprod]
  have h0cases : m 0 = 0 ∨ m 0 = 1 := by omega
  have h4cases : m 4 = 0 ∨ m 4 = 1 := by omega
  rcases h0cases with h0 | h0 <;> rcases h4cases with h4 | h4 <;>
    simp [h0, h4] <;> ring

/-- **Exact all-degree Hamming-layer decomposition**: for ANY multiaffine polynomial `P`
of arbitrary total degree `d ≤ 16`,
`layerPoly P = α(x₁,x₂,x₃) x₀ x₄ + β(x₁,x₂,x₃) x₀ + γ(x₁,x₂,x₃) x₄ + δ(x₁,x₂,x₃)`. -/
theorem layerPoly_eq_allDegDecomp {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    layerPoly P =
      rename midToFin5 (allDegAlpha P) * X 0 * X 4 +
      rename midToFin5 (allDegBeta P) * X 0 +
      rename midToFin5 (allDegGamma P) * X 4 +
      rename midToFin5 (allDegDelta P) := by
  classical
  have h0 := degreeOf_layerPoly_zero_le_one hMA
  have h4 := degreeOf_layerPoly_four_le_one hMA
  set F := layerPoly P with hFdef
  simp only [allDegAlpha, allDegBeta, allDegGamma, allDegDelta,
    map_add, map_sub, rename_midToFin5_embedMid]
  let sub : K → K → MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 5) K :=
    fun a b ↦ aeval (fun i : Fin 5 ↦ if i = 0 then C a else if i = 4 then C b else X i)
  change F = (sub 1 1 F - sub 1 0 F - sub 0 1 F + sub 0 0 F) * X 0 * X 4 +
      (sub 1 0 F - sub 0 0 F) * X 0 + (sub 0 1 F - sub 0 0 F) * X 4 + sub 0 0 F
  conv_lhs => rw [F.as_sum]
  rw [show sub 1 1 F = ∑ m ∈ F.support, sub 1 1 (monomial m (F.coeff m)) by
      conv_lhs => rw [F.as_sum, map_sum],
    show sub 1 0 F = ∑ m ∈ F.support, sub 1 0 (monomial m (F.coeff m)) by
      conv_lhs => rw [F.as_sum, map_sum],
    show sub 0 1 F = ∑ m ∈ F.support, sub 0 1 (monomial m (F.coeff m)) by
      conv_lhs => rw [F.as_sum, map_sum],
    show sub 0 0 F = ∑ m ∈ F.support, sub 0 0 (monomial m (F.coeff m)) by
      conv_lhs => rw [F.as_sum, map_sum]]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  exact decomp_monomial_fin5 m (F.coeff m)
    ((monomial_le_degreeOf 0 hm).trans h0)
    ((monomial_le_degreeOf 4 hm).trans h4)

/-- **Exact all-degree linear-in-`x₄` layer decomposition**:
`layerPoly P = A(x₀, x₁, x₂, x₃) x₄ + B(x₀, x₁, x₂, x₃)`. -/
theorem layerPoly_eq_allDegA_B {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    layerPoly P = rename Fin.castSucc (allDegA P) * X 4 + rename Fin.castSucc (allDegB P) := by
  rw [layerPoly_eq_allDegDecomp hMA]
  have hcomp : (Fin.castSucc : Fin 4 → Fin 5) ∘ (Fin.succ : Fin 3 → Fin 4) = midToFin5 := rfl
  simp only [allDegA, allDegB, map_add, map_mul, rename_X, rename_rename, hcomp]
  have h0 : (Fin.castSucc (0 : Fin 4) : Fin 5) = 0 := rfl
  rw [h0]
  ring

/-- Evaluating `pderiv top4V P` at any layered profile `x : Fin 5 → K` equals
`eval ![x 0, x 1, x 2, x 3] (allDegA P)` in arbitrary degree `d ≤ 16`. -/
theorem eval_pderiv_top4V_layer_allDeg {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x : Fin 5 → K) :
    eval (fun v ↦ x (weightFin5 v)) (pderiv top4V P) = eval ![x 0, x 1, x 2, x 3] (allDegA P) := by
  have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (fun v ↦ x (weightFin5 v)) 1
  have hdiff : eval (fun v ↦ x (weightFin5 v)) (pderiv top4V P) =
      eval (update (fun v ↦ x (weightFin5 v)) top4V 1) P -
      eval (update (fun v ↦ x (weightFin5 v)) top4V 0) P := by
    linear_combination -h1
  rw [hdiff]
  have hupd (y : K) : update (fun v ↦ x (weightFin5 v)) top4V y =
      fun v ↦ ![x 0, x 1, x 2, x 3, y] (weightFin5 v) := by
    funext v
    by_cases hv : v = top4V
    · subst hv; rfl
    · have hne : weightFin5 v ≠ 4 := fun h4 ↦ hv ((weightFin5_eq_four_iff v).mp h4)
      rw [update_of_ne hv]
      generalize weightFin5 v = k at hne ⊢
      fin_cases k <;> first | rfl | exact absurd rfl hne
  rw [hupd 1, hupd 0, ← eval_layerPoly, ← eval_layerPoly, layerPoly_eq_allDegA_B hMA]
  simp only [map_add, map_mul, eval_rename, eval_X]
  have hfin : ∀ y : K,
      (![x 0, x 1, x 2, x 3, y] ∘ (Fin.castSucc : Fin 4 → Fin 5)) = ![x 0, x 1, x 2, x 3] := by
    intro y; funext i; fin_cases i <;> rfl
  have hval (y : K) : (![x 0, x 1, x 2, x 3, y] : Fin 5 → K) 4 = y := rfl
  rw [hfin 1, hfin 0, hval 1, hval 0]
  ring

/-- Polynomial identity: `allDegLayerGrad P top4V = rename Fin.castSucc (allDegA P)` in
arbitrary degree `d ≤ 16`. -/
theorem allDegLayerGrad_top4V {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    allDegLayerGrad P top4V = rename Fin.castSucc (allDegA P) := by
  -- Both sides equal `pderiv 4 (layerPoly P)` since `top4V` is the unique vertex of weight 4.
  have hp4 : ∀ Q : MvPolynomial (Vertex 4) K,
      pderiv (4 : Fin 5) (layerPoly Q) = allDegLayerGrad Q top4V := by
    intro Q
    rw [allDegLayerGrad, layerPoly, layerPoly]
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p w ih =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add] at ih ⊢
      rw [ih]
      by_cases hw : w = top4V
      · subst hw; simp [weightFin5_top4V]
      · have hne : weightFin5 w ≠ 4 := fun h4 ↦ hw ((weightFin5_eq_four_iff w).mp h4)
        simp [Pi.single_eq_of_ne hw, Pi.single_eq_of_ne hne]
  rw [← hp4 P, layerPoly_eq_allDegA_B hMA]
  have hnot4 (G : MvPolynomial (Fin 4) K) : pderiv (4 : Fin 5) (rename Fin.castSucc G) = 0 := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
      have hne : (Fin.castSucc i : Fin 5) ≠ 4 := Fin.castSucc_lt_last i |>.ne
      simp [Pi.single_eq_of_ne hne]
  simp [Derivation.leibniz, hnot4]

/-- Polynomial identity: `allDegLayerGrad P bot4V = α x₄ + β` in arbitrary degree `d ≤ 16`. -/
theorem allDegLayerGrad_bot4V {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    allDegLayerGrad P bot4V =
      rename midToFin5 (allDegAlpha P) * X 4 + rename midToFin5 (allDegBeta P) := by
  have hp0 : ∀ Q : MvPolynomial (Vertex 4) K,
      pderiv (0 : Fin 5) (layerPoly Q) = allDegLayerGrad Q bot4V := by
    intro Q
    rw [allDegLayerGrad, layerPoly, layerPoly]
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p w ih =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add] at ih ⊢
      rw [ih]
      by_cases hw : w = bot4V
      · subst hw; simp [weightFin5_bot4V]
      · have hne : weightFin5 w ≠ 0 := fun h0 ↦ hw ((weightFin5_eq_zero_iff w).mp h0)
        simp [Pi.single_eq_of_ne hw, Pi.single_eq_of_ne hne]
  rw [← hp0 P, layerPoly_eq_allDegDecomp hMA]
  have hnot0 (G : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 5) (rename midToFin5 G) = 0 := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
      have hne : midToFin5 i ≠ 0 := by fin_cases i <;> decide
      simp [Pi.single_eq_of_ne hne]
  have h4ne0 : (4 : Fin 5) ≠ 0 := by decide
  simp only [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul, hnot0,
    Pi.single_eq_same, Pi.single_eq_of_ne h4ne0]
  ring

/-! ### Exact `REV` (`complementPoly`) symmetries in arbitrary degree -/

private theorem rename_rev_embedMid (a b : K) (P : MvPolynomial (Vertex 4) K) :
    eval₂ C (embedMid a b) (layerPoly (complementPoly P)) =
      rename Fin.rev (eval₂ C (embedMid b a) (layerPoly P)) := by
  rw [layerPoly_complementPoly, eval₂_rename]
  have hr : rename (Fin.rev : Fin 3 → Fin 3) (eval₂ C (embedMid b a) (layerPoly P)) =
      eval₂ ((rename (Fin.rev : Fin 3 → Fin 3) (R := K)).toRingHom.comp C)
        (rename (Fin.rev : Fin 3 → Fin 3) ∘ embedMid b a) (layerPoly P) :=
    hom_eval₂ (layerPoly P) C (rename (Fin.rev : Fin 3 → Fin 3) (R := K)).toRingHom (embedMid b a)
  rw [hr]
  have hc : (rename (Fin.rev : Fin 3 → Fin 3) (R := K)).toRingHom.comp C = C := by ext x; simp
  rw [hc]
  congr 1
  funext i
  fin_cases i <;> simp [embedMid, Fin.rev]

theorem allDegDelta_complementPoly (P : MvPolynomial (Vertex 4) K) :
    allDegDelta (complementPoly P) = rename Fin.rev (allDegDelta P) :=
  rename_rev_embedMid 0 0 P

theorem allDegBeta_complementPoly (P : MvPolynomial (Vertex 4) K) :
    allDegBeta (complementPoly P) = rename Fin.rev (allDegGamma P) := by
  simp only [allDegBeta, allDegGamma, allDegDelta_complementPoly, map_sub, rename_rev_embedMid]

theorem allDegGamma_complementPoly (P : MvPolynomial (Vertex 4) K) :
    allDegGamma (complementPoly P) = rename Fin.rev (allDegBeta P) := by
  simp only [allDegGamma, allDegBeta, allDegDelta_complementPoly, map_sub, rename_rev_embedMid]

theorem allDegAlpha_complementPoly (P : MvPolynomial (Vertex 4) K) :
    allDegAlpha (complementPoly P) = rename Fin.rev (allDegAlpha P) := by
  simp only [allDegAlpha, allDegDelta_complementPoly, map_add, map_sub, rename_rev_embedMid]
  ring

theorem allDegDisc_complementPoly (P : MvPolynomial (Vertex 4) K) :
    allDegDisc (complementPoly P) = rename Fin.rev (allDegDisc P) := by
  simp only [allDegDisc, allDegAlpha_complementPoly, allDegDelta_complementPoly,
    allDegBeta_complementPoly, allDegGamma_complementPoly, map_sub, map_mul, mul_comm]

theorem allDegDisc_eq_zero_of_allDegA_eq_zero {P : MvPolynomial (Vertex 4) K}
    (hA : allDegA P = 0) : allDegDisc P = 0 := by
  have hα : allDegAlpha P = 0 := by
    have h0 := congrArg (pderiv (0 : Fin 4)) hA
    have hnot0 (G : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 4) (rename Fin.succ G) = 0 := by
      induction G using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i ih =>
        simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
        simp
    simp only [allDegA, map_add, Derivation.leibniz, pderiv_X, smul_eq_mul, hnot0,
      Pi.single_eq_same, map_zero, mul_zero, mul_one, add_zero] at h0
    have hinv : rename Fin.succ (allDegAlpha P) = 0 := h0
    exact (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)) (by simpa using hinv)
  have hγ : allDegGamma P = 0 := by
    simp only [allDegA, hα, map_zero, zero_mul, zero_add] at hA
    exact (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)) (by simpa using hA)
  simp [allDegDisc, hα, hγ]

theorem allDegA_ne_zero_of_allDegDisc_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc P ≠ 0) : allDegA P ≠ 0 :=
  fun h0 ↦ hΔ (allDegDisc_eq_zero_of_allDegA_eq_zero h0)

end AllDegLayer

end IntegrableSystems.BHCC.GlobalO1
