module

public import IntegrableSystems.BHCC.GlobalO1LevelIdeal.PoleExclusion

/-!
# Complete All-Degree Exclusion of the Asymmetric Strata `(1, 2)` and `(2, 1)` (`d ≤ 16`)

This module unconditionally excludes BOTH asymmetric diagonal-order strata of Branch II Subcase II.1
(`layerPoly P = 0`) in ALL degrees `d ≤ 16` over any characteristic-zero field `K`:

1. **Zero-regime (`r_A = 1, r_B = 2`)** — `diagTaylor1Vec(topB) ≡ 0`, `topB ≢ 0`,
   `diagTaylor1Vec(topA) ≢ 0`:
   Under the weight-3 perturbation `w3PerturbInit x₀ x₁ x₂ x₃ u ε`, `z_j(ε) = ε r(j) + O(ε²)` is
   **finite** at `ε = 0` with `r(j) = -qb(j) / pa(j)`. Using the compact 10-variable Taylor
   restriction `zeroTopSubst Q x₁ x₂ x₃ : MvPolynomial (Fin 6 ⊕ Fin 4) K` (`64 × 16 = 1024`
   monomials) and cleared univariate polynomial `zeroFacePoly`, we extract the homogeneous
   order-`d` face polynomial `faceG d` and close all four subcases (`Z1`, `Z2`, `Z3a`, `Z3b`)
   for both `pa ∤ qb` and all six linear-cancellation cases `pa ∣ qb` (`deg1..deg6`).
2. **Pole-regime (`r_A = 2, r_B = 1`)** — `diagTaylor1Vec(topA) ≡ 0`, `topA ≢ 0`,
   `diagTaylor1Vec(topB) ≢ 0`:
   Follows directly from the zero-regime exclusion via `invertPoly` duality (`InversionAndMidCollapse`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelIdeal

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg

/-! ## Section 1: 10-variable Taylor restriction `zeroTopSubst` & universal order-`d` expansion -/

section ZeroTopTaylor

variable {K : Type*} [Field K]

/-- Composition of two `MvPolynomial.aeval` maps. -/
theorem aeval_aeval_eq {σ τ ρ : Type*} (g : τ → MvPolynomial ρ K) (f : σ → MvPolynomial τ K)
    (Q : MvPolynomial σ K) :
    aeval g (aeval f Q) = aeval (fun v ↦ aeval g (f v)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih => simp only [map_mul, aeval_X, ih]

/-- Substitution sending `Vertex 4` into `MvPolynomial (Fin 6 ⊕ Fin 4) K` centered at
`(w0=x₁, w1=x₂, w2=x₃ + u₆, w3=y, top4V=0)`. -/
noncomputable def zeroTopSubstVec (x₁ x₂ x₃ : K) (v : Vertex 4) :
    MvPolynomial (Fin 6 ⊕ Fin 4) K :=
  if Cube.weight v = 0 then C x₁
  else if Cube.weight v = 1 then C x₂
  else if Cube.weight v = 2 then C x₃ + X (Sum.inl (lagW2Idx v))
  else if Cube.weight v = 3 then X (Sum.inr (lagW3Idx v))
  else 0

/-- 10-variable Taylor restriction of `Q : MvPolynomial (Vertex 4) K` around
`(w0=x₁, w1=x₂, w2=x₃, w3=0, top4V=0)`. -/
noncomputable def zeroTopSubst (Q : MvPolynomial (Vertex 4) K) (x₁ x₂ x₃ : K) :
    MvPolynomial (Fin 6 ⊕ Fin 4) K :=
  aeval (zeroTopSubstVec x₁ x₂ x₃) Q

/-- Squarefree exponent vector on `Fin 6 ⊕ Fin 4` corresponding to `(W, M)`. -/
noncomputable def zeroTopExp (W : Finset (Fin 6)) (M : Finset (Fin 4)) :
    (Fin 6 ⊕ Fin 4) →₀ ℕ :=
  Finsupp.onFinset (W.disjSum M)
    (fun i ↦ match i with | Sum.inl s => if s ∈ W then 1 else 0 | Sum.inr m => if m ∈ M then 1 else 0)
    (fun i hi ↦ by
      cases i with
      | inl s =>
        dsimp only at hi
        simp only [Finset.mem_disjSum, Sum.inl.injEq, exists_eq_right]
        split_ifs at hi with hs
        · exact Or.inl hs
        · exact absurd rfl hi
      | inr m =>
        dsimp only at hi
        simp only [Finset.mem_disjSum, Sum.inr.injEq, exists_eq_right]
        split_ifs at hi with hm
        · exact Or.inr hm
        · exact absurd rfl hi)

@[simp] theorem zeroTopExp_inl (W : Finset (Fin 6)) (M : Finset (Fin 4)) (s : Fin 6) :
    zeroTopExp W M (Sum.inl s) = if s ∈ W then 1 else 0 := rfl

@[simp] theorem zeroTopExp_inr (W : Finset (Fin 6)) (M : Finset (Fin 4)) (m : Fin 4) :
    zeroTopExp W M (Sum.inr m) = if m ∈ M then 1 else 0 := rfl

/-- The `(W, M)` Taylor coefficient of `Q` around `(x₁, x₂, x₃, 0, 0)`. -/
noncomputable def zeroTopCoeff (Q : MvPolynomial (Vertex 4) K) (x₁ x₂ x₃ : K)
    (W : Finset (Fin 6)) (M : Finset (Fin 4)) : K :=
  (zeroTopSubst Q x₁ x₂ x₃).coeff (zeroTopExp W M)

theorem zeroTopCoeff_sub_smul (Q₁ Q₂ : MvPolynomial (Vertex 4) K) (c x₁ x₂ x₃ : K)
    (W : Finset (Fin 6)) (M : Finset (Fin 4)) :
    zeroTopCoeff (Q₁ - C c * Q₂) x₁ x₂ x₃ W M =
      zeroTopCoeff Q₁ x₁ x₂ x₃ W M - c * zeroTopCoeff Q₂ x₁ x₂ x₃ W M := by
  simp only [zeroTopCoeff, zeroTopSubst, map_sub, map_mul, aeval_C, algebraMap_eq,
    coeff_sub, coeff_C_mul]

theorem eval_zeroTopSubstVec (x₁ x₂ x₃ : K) (u6 : Fin 6 → K) (y : Fin 4 → K) (v : Vertex 4) :
    eval (Sum.elim u6 y) (zeroTopSubstVec x₁ x₂ x₃ v) =
      if Cube.weight v = 0 then x₁
      else if Cube.weight v = 1 then x₂
      else if Cube.weight v = 2 then x₃ + u6 (lagW2Idx v)
      else if Cube.weight v = 3 then y (lagW3Idx v)
      else 0 := by
  unfold zeroTopSubstVec
  split_ifs <;> simp

theorem eval_zeroTopSubst (Q : MvPolynomial (Vertex 4) K) (x₁ x₂ x₃ : K)
    (u6 : Fin 6 → K) (y : Fin 4 → K) :
    eval (Sum.elim u6 y) (zeroTopSubst Q x₁ x₂ x₃) =
      eval (fun v : Vertex 4 ↦
        if Cube.weight v = 0 then x₁
        else if Cube.weight v = 1 then x₂
        else if Cube.weight v = 2 then x₃ + u6 (lagW2Idx v)
        else if Cube.weight v = 3 then y (lagW3Idx v)
        else 0) Q := by
  unfold zeroTopSubst
  rw [eval_aeval_eq]
  congr 2; funext v; exact eval_zeroTopSubstVec x₁ x₂ x₃ u6 y v

/-- `zeroTopSubst Q x₁ x₂ x₃` is multiaffine in all 10 variables `Fin 6 ⊕ Fin 4`. -/
theorem isMultiAffine_zeroTopSubst {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₁ x₂ x₃ : K) (i : Fin 6 ⊕ Fin 4) :
    (zeroTopSubst Q x₁ x₂ x₃).degreeOf i ≤ 1 := by
  classical
  unfold zeroTopSubst
  rw [eq_sum_sqExp_of_multiaffine hMA, map_sum]
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  rw [map_mul, aeval_C, algebraMap_eq, map_prod]
  simp only [aeval_X]
  refine (degreeOf_C_mul_le _ i _).trans ?_
  cases i with
  | inl s =>
    have hprod : ∀ T : Finset (Vertex 4),
        (∏ v ∈ T, zeroTopSubstVec x₁ x₂ x₃ v).degreeOf (Sum.inl s) ≤
          if lagW2 s ∈ T then 1 else 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.prod_insert ha]
        refine (degreeOf_mul_le (Sum.inl s) _ _).trans ?_
        by_cases has : a = lagW2 s
        · subst has
          have hw2 : Cube.weight (lagW2 s) = 2 := weight_lagW2 s
          have hts : zeroTopSubstVec x₁ x₂ x₃ (lagW2 s) = C x₃ + X (Sum.inl s) := by
            simp [zeroTopSubstVec, hw2, lagW2Idx_lagW2]
          have hdeg : (C x₃ + X (Sum.inl s) : MvPolynomial (Fin 6 ⊕ Fin 4) K).degreeOf (Sum.inl s) ≤ 1 :=
            (degreeOf_add_le (Sum.inl s) _ _).trans (by simp)
          rw [hts]
          simp only [Finset.mem_insert_self, ↓reduceIte]
          simp only [ha, ↓reduceIte] at ih
          omega
        · have hdeg0 : (zeroTopSubstVec x₁ x₂ x₃ a).degreeOf (Sum.inl s) = 0 := by
            unfold zeroTopSubstVec
            split_ifs with h0 h1 h2 h3
            · exact degreeOf_C x₁ (Sum.inl s)
            · exact degreeOf_C x₂ (Sum.inl s)
            · have hne : lagW2Idx a ≠ s := fun heq ↦ has (by rw [← heq, lagW2_lagW2Idx h2])
              apply Nat.eq_zero_of_le_zero
              refine (degreeOf_add_le (Sum.inl s) _ _).trans ?_
              simp [degreeOf_X, hne.symm]
            · simp [degreeOf_X]
            · simp
          rw [hdeg0, zero_add]
          simpa [Finset.mem_insert, Ne.symm has] using ih
    exact (hprod S).trans (by split_ifs <;> omega)
  | inr m =>
    have hprod : ∀ T : Finset (Vertex 4),
        (∏ v ∈ T, zeroTopSubstVec x₁ x₂ x₃ v).degreeOf (Sum.inr m) ≤
          if lagW3 m ∈ T then 1 else 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.prod_insert ha]
        refine (degreeOf_mul_le (Sum.inr m) _ _).trans ?_
        by_cases ham : a = lagW3 m
        · subst ham
          have hw3 : Cube.weight (lagW3 m) = 3 := weight_lagW3 m
          have hts : zeroTopSubstVec x₁ x₂ x₃ (lagW3 m) = X (Sum.inr m) := by
            simp [zeroTopSubstVec, hw3, lagW3Idx_lagW3]
          rw [hts, degreeOf_X]
          simp only [Finset.mem_insert_self, ↓reduceIte]
          simp only [ha, ↓reduceIte] at ih
          omega
        · have hdeg0 : (zeroTopSubstVec x₁ x₂ x₃ a).degreeOf (Sum.inr m) = 0 := by
            unfold zeroTopSubstVec
            split_ifs with h0 h1 h2 h3
            · exact degreeOf_C x₁ (Sum.inr m)
            · exact degreeOf_C x₂ (Sum.inr m)
            · apply Nat.eq_zero_of_le_zero
              refine (degreeOf_add_le (Sum.inr m) _ _).trans ?_
              simp [degreeOf_C, degreeOf_X]
            · have hne : lagW3Idx a ≠ m := fun heq ↦ ham (by rw [← heq, lagW3_lagW3Idx h3])
              simp [degreeOf_X, hne.symm]
            · simp
          rw [hdeg0, zero_add]
          simpa [Finset.mem_insert, Ne.symm ham] using ih
    exact (hprod S).trans (by split_ifs <;> omega)

/-- Exact 1024-term squarefree expansion of any multiaffine polynomial on `Fin 6 ⊕ Fin 4`. -/
theorem eq_sum_zeroTopExp_of_multiaffine {F : MvPolynomial (Fin 6 ⊕ Fin 4) K}
    (hMA : ∀ i : Fin 6 ⊕ Fin 4, F.degreeOf i ≤ 1) :
    F = ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
      C (F.coeff (zeroTopExp W M)) * (∏ s ∈ W, X (Sum.inl s)) * (∏ m ∈ M, X (Sum.inr m)) := by
  classical
  have hterm (W : Finset (Fin 6)) (M : Finset (Fin 4)) :
      (C (F.coeff (zeroTopExp W M)) * (∏ s ∈ W, X (Sum.inl s)) *
        (∏ m ∈ M, X (Sum.inr m)) : MvPolynomial (Fin 6 ⊕ Fin 4) K) =
        monomial (zeroTopExp W M) (F.coeff (zeroTopExp W M)) := by
    rw [monomial_eq, mul_assoc]
    congr 1
    symm
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type]
    congr 1
    · rw [← Finset.prod_subset (Finset.subset_univ W)]
      · refine Finset.prod_congr rfl fun s hs ↦ by simp [hs]
      · intro s _ hs; simp [hs]
    · rw [← Finset.prod_subset (Finset.subset_univ M)]
      · refine Finset.prod_congr rfl fun m hm ↦ by simp [hm]
      · intro m _ hm; simp [hm]
  simp_rw [hterm]
  ext d
  rw [coeff_sum]
  simp_rw [coeff_sum, coeff_monomial]
  by_cases hd : ∀ i : Fin 6 ⊕ Fin 4, d i ≤ 1
  · let W₀ : Finset (Fin 6) := Finset.univ.filter fun s ↦ d (Sum.inl s) = 1
    let M₀ : Finset (Fin 4) := Finset.univ.filter fun m ↦ d (Sum.inr m) = 1
    have hsq : zeroTopExp W₀ M₀ = d := by
      ext i
      cases i with
      | inl s =>
        simp only [zeroTopExp_inl, W₀, Finset.mem_filter, Finset.mem_univ, true_and]
        have hle := hd (Sum.inl s)
        split_ifs with h1 <;> omega
      | inr m =>
        simp only [zeroTopExp_inr, M₀, Finset.mem_filter, Finset.mem_univ, true_and]
        have hle := hd (Sum.inr m)
        split_ifs with h1 <;> omega
    rw [Finset.sum_eq_single W₀]
    · rw [Finset.sum_eq_single M₀]
      · simp [hsq]
      · intro M _ hM
        rw [ite_eq_right]
        intro h
        apply hM
        ext m
        have hm := congrFun (congrArg DFunLike.coe (h.trans hsq.symm)) (Sum.inr m)
        simp only [zeroTopExp_inr] at hm
        by_cases h1 : m ∈ M <;> by_cases h2 : m ∈ M₀ <;> simp [h1, h2] at hm ⊢
      · intro h; exact absurd (Finset.mem_univ M₀) h
    · intro W _ hW
      refine Finset.sum_eq_zero fun M _ ↦ ?_
      rw [ite_eq_right]
      intro h
      apply hW
      ext s
      have hs := congrFun (congrArg DFunLike.coe (h.trans hsq.symm)) (Sum.inl s)
      simp only [zeroTopExp_inl] at hs
      by_cases h1 : s ∈ W <;> by_cases h2 : s ∈ W₀ <;> simp [h1, h2] at hs ⊢
    · intro h; exact absurd (Finset.mem_univ W₀) h
  · push Not at hd
    obtain ⟨i, hi⟩ := hd
    have hcoeff0 : F.coeff d = 0 := by
      by_contra hne
      have hle : d i ≤ F.degreeOf i := by
        rw [degreeOf_eq_sup]
        exact Finset.le_sup (f := fun s : (Fin 6 ⊕ Fin 4) →₀ ℕ ↦ s i) (mem_support_iff.mpr hne)
      have := hMA i
      omega
    rw [hcoeff0]
    symm
    refine Finset.sum_eq_zero fun W _ ↦ Finset.sum_eq_zero fun M _ ↦ ?_
    rw [ite_eq_right]
    intro h
    have hi' := congrFun (congrArg DFunLike.coe h) i
    cases i with
    | inl s => simp only [zeroTopExp_inl] at hi'; split_ifs at hi' <;> omega
    | inr m => simp only [zeroTopExp_inr] at hi'; split_ifs at hi' <;> omega

theorem zeroTopSubst_eq_sum {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₁ x₂ x₃ : K) :
    zeroTopSubst Q x₁ x₂ x₃ =
      ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
        C (zeroTopCoeff Q x₁ x₂ x₃ W M) * (∏ s ∈ W, X (Sum.inl s)) * (∏ m ∈ M, X (Sum.inr m)) :=
  eq_sum_zeroTopExp_of_multiaffine (isMultiAffine_zeroTopSubst hMA x₁ x₂ x₃)

/-- Setting the 6 weight-2 perturbation variables to `0` recovers `aeval (topSubstVec x₁ x₂ x₃ 0) Q`. -/
theorem zeroTopCoeff_empty_eq_topSubst {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₁ x₂ x₃ : K) (M : Finset (Fin 4)) :
    zeroTopCoeff Q x₁ x₂ x₃ ∅ M = (aeval (topSubstVec x₁ x₂ x₃ 0) Q).coeff (sqExp4 M) := by
  let sub0 : Fin 6 ⊕ Fin 4 → MvPolynomial (Fin 4) K :=
    fun i ↦ match i with | Sum.inl _ => 0 | Sum.inr m => X m
  have haev : aeval sub0 (zeroTopSubst Q x₁ x₂ x₃) = aeval (topSubstVec x₁ x₂ x₃ 0) Q := by
    unfold zeroTopSubst
    rw [aeval_aeval_eq]
    congr 2; funext v
    unfold zeroTopSubstVec topSubstVec
    split_ifs <;> simp [sub0]
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 4) K ↦ p.coeff (sqExp4 M)) haev
  rw [zeroTopSubst_eq_sum hMA x₁ x₂ x₃, map_sum, coeff_sum] at hcoeff
  rw [Finset.sum_eq_single (∅ : Finset (Fin 6))] at hcoeff
  · simp only [map_sum, map_mul, aeval_C, algebraMap_eq, Finset.prod_empty, mul_one,
      map_prod, aeval_X, sub0, coeff_sum] at hcoeff
    rw [Finset.sum_eq_single M] at hcoeff
    · have h1 : (C (zeroTopCoeff Q x₁ x₂ x₃ ∅ M) * ∏ m ∈ M, (X m : MvPolynomial (Fin 4) K)).coeff (sqExp4 M) =
          zeroTopCoeff Q x₁ x₂ x₃ ∅ M := by
        have hm : (C (zeroTopCoeff Q x₁ x₂ x₃ ∅ M) * ∏ m ∈ M, (X m : MvPolynomial (Fin 4) K)) =
            monomial (sqExp4 M) (zeroTopCoeff Q x₁ x₂ x₃ ∅ M) := by
          rw [monomial_eq]; congr 1; symm
          rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), ← Finset.prod_subset (Finset.subset_univ M)]
          · exact Finset.prod_congr rfl fun m hm ↦ by simp [hm]
          · intro m _ hm; simp [hm]
        rw [hm, coeff_monomial, ite_eq_left rfl]
      rwa [h1] at hcoeff
    · intro M' _ hM'
      have hm : (C (zeroTopCoeff Q x₁ x₂ x₃ ∅ M') * ∏ m ∈ M', (X m : MvPolynomial (Fin 4) K)) =
          monomial (sqExp4 M') (zeroTopCoeff Q x₁ x₂ x₃ ∅ M') := by
        rw [monomial_eq]; congr 1; symm
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), ← Finset.prod_subset (Finset.subset_univ M')]
        · exact Finset.prod_congr rfl fun m hm ↦ by simp [hm]
        · intro m _ hm; simp [hm]
      have hne_sq : sqExp4 M' ≠ sqExp4 M := fun h ↦ by
        apply hM'; ext m
        have hm' := congrFun (congrArg DFunLike.coe h) m
        simp only [sqExp4_apply] at hm'
        by_cases h1 : m ∈ M' <;> by_cases h2 : m ∈ M <;> simp [h1, h2] at hm' ⊢
      rw [hm, coeff_monomial, ite_eq_right hne_sq]
    · intro h; exact absurd (Finset.mem_univ M) h
  · intro W _ hW
    obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hW
    rw [map_sum, coeff_sum]
    refine Finset.sum_eq_zero fun M' _ ↦ ?_
    have hW0 : aeval sub0 (∏ t ∈ W, (X (Sum.inl t) : MvPolynomial (Fin 6 ⊕ Fin 4) K)) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero hs (by simp [sub0])
    rw [map_mul, map_mul, hW0, mul_zero, zero_mul, AddMonoidAlgebra.coeff_zero]; rfl
  · intro h; exact absurd (Finset.mem_univ ∅) h

theorem zeroTopCoeff_empty_topB {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₁ x₂ x₃ : K) (M : Finset (Fin 4)) :
    zeroTopCoeff P x₁ x₂ x₃ ∅ M = (topB P x₁ x₂ x₃).coeff (sqExp4 M) :=
  zeroTopCoeff_empty_eq_topSubst hMA x₁ x₂ x₃ M

theorem zeroTopCoeff_empty_topA {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₁ x₂ x₃ : K) (M : Finset (Fin 4)) :
    zeroTopCoeff (pderiv top4V P) x₁ x₂ x₃ ∅ M = (topA P x₁ x₂ x₃).coeff (sqExp4 M) :=
  zeroTopCoeff_empty_eq_topSubst (fun v ↦ (degreeOf_pderiv_le' top4V v P).trans (hMA v)) x₁ x₂ x₃ M

/-- **Weight-2 row-sum vanishing identity**: if `(aeval (topSubstVec x₁ x₂ t 0) Q).coeff (sqExp4 {m}) = 0`
for all `t : K`, then `∑ s : Fin 6, zeroTopCoeff Q x₁ x₂ x₃ {s} {m} = 0`! -/
theorem zeroTopCoeff_sum_w2_eq_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (x₁ x₂ x₃ : K) (m : Fin 4)
    (h1 : ∀ t : K, (aeval (topSubstVec x₁ x₂ t 0) Q).coeff (sqExp4 {m}) = 0) :
    ∑ s : Fin 6, zeroTopCoeff Q x₁ x₂ x₃ {s} {m} = 0 := by
  classical
  let q : Polynomial K :=
    ∑ W : Finset (Fin 6), Polynomial.C (zeroTopCoeff Q x₁ x₂ x₃ W {m}) * Polynomial.X ^ W.card
  have hq_eval (t : K) : q.eval t = 0 := by
    have hshift : zeroTopSubst Q x₁ x₂ (x₃ + t) =
        aeval (fun i : Fin 6 ⊕ Fin 4 ↦ match i with
          | Sum.inl s => C t + X (Sum.inl s)
          | Sum.inr j => X (Sum.inr j)) (zeroTopSubst Q x₁ x₂ x₃) := by
      unfold zeroTopSubst
      rw [aeval_aeval_eq]
      congr 2; funext v
      unfold zeroTopSubstVec
      split_ifs <;> simp [map_add, add_assoc]
    have hc := h1 (x₃ + t)
    rw [← zeroTopCoeff_empty_eq_topSubst hMA x₁ x₂ (x₃ + t) {m}] at hc
    dsimp only [zeroTopCoeff] at hc
    rw [hshift, zeroTopSubst_eq_sum hMA x₁ x₂ x₃, map_sum, coeff_sum] at hc
    have hq_eq : q.eval t = (∑ W : Finset (Fin 6),
        (aeval (fun i : Fin 6 ⊕ Fin 4 ↦ match i with
          | Sum.inl s => C t + X (Sum.inl s)
          | Sum.inr j => X (Sum.inr j))
          (∑ M : Finset (Fin 4), C (zeroTopCoeff Q x₁ x₂ x₃ W M) *
            (∏ s ∈ W, X (Sum.inl s)) * (∏ j ∈ M, X (Sum.inr j)))).coeff (zeroTopExp ∅ {m})) := by
      simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun W _ ↦ ?_
      rw [map_sum, coeff_sum]
      rw [Finset.sum_eq_single ({m} : Finset (Fin 4))]
      · simp only [map_mul, aeval_C, algebraMap_eq, map_prod, aeval_X, Finset.prod_singleton]
        have hstep : ∀ T : Finset (Fin 6),
            (C (zeroTopCoeff Q x₁ x₂ x₃ W {m}) *
              (∏ s ∈ T, (C t + X (Sum.inl s) : MvPolynomial (Fin 6 ⊕ Fin 4) K)) *
              X (Sum.inr m)).coeff (zeroTopExp ∅ {m}) =
              zeroTopCoeff Q x₁ x₂ x₃ W {m} * t ^ T.card := by
          intro T
          induction T using Finset.induction_on with
          | empty =>
            simp only [Finset.prod_empty, mul_one, Finset.card_empty, pow_zero]
            have hmon : (C (zeroTopCoeff Q x₁ x₂ x₃ W {m}) * X (Sum.inr m) :
                MvPolynomial (Fin 6 ⊕ Fin 4) K) =
                monomial (zeroTopExp ∅ {m}) (zeroTopCoeff Q x₁ x₂ x₃ W {m}) := by
              rw [monomial_eq]; congr 1; symm
              rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type]
              simp only [zeroTopExp_inl, Finset.notMem_empty, ↓reduceIte, pow_zero, Finset.prod_const_one,
                one_mul, zeroTopExp_inr, Finset.mem_singleton]
              rw [Finset.prod_eq_single m]
              · simp
              · intro j _ hj; simp [hj]
              · intro h; exact absurd (Finset.mem_univ m) h
            rw [hmon, coeff_monomial, ite_eq_left rfl]
          | @insert s T hs ih =>
            rw [Finset.prod_insert hs, Finset.card_insert_of_notMem hs, pow_succ]
            have hrew : C (zeroTopCoeff Q x₁ x₂ x₃ W {m}) *
                ((C t + X (Sum.inl s)) * ∏ s' ∈ T, (C t + X (Sum.inl s'))) * X (Sum.inr m) =
                C t * (C (zeroTopCoeff Q x₁ x₂ x₃ W {m}) * (∏ s' ∈ T, (C t + X (Sum.inl s'))) * X (Sum.inr m)) +
                X (Sum.inl s) * (C (zeroTopCoeff Q x₁ x₂ x₃ W {m}) * (∏ s' ∈ T, (C t + X (Sum.inl s'))) * X (Sum.inr m)) := by
              ring
            have hcadd : ∀ p q : MvPolynomial (Fin 6 ⊕ Fin 4) K,
                (p + q).coeff (zeroTopExp ∅ {m}) =
                  p.coeff (zeroTopExp ∅ {m}) + q.coeff (zeroTopExp ∅ {m}) :=
              fun p q ↦ by simp
            rw [hrew, hcadd, coeff_C_mul, ih]
            have hX0 : ∀ p : MvPolynomial (Fin 6 ⊕ Fin 4) K,
                (X (Sum.inl s) * p).coeff (zeroTopExp ∅ {m}) = 0 := fun p ↦ by
              rw [mul_comm, coeff_mul_X']
              simp
            rw [hX0, add_zero]; ring
        exact (hstep W).symm
      · intro M _ hM
        simp only [map_mul, aeval_C, algebraMap_eq, map_prod, aeval_X]
        have hzero : ∀ (p : MvPolynomial (Fin 6 ⊕ Fin 4) K),
            (∀ d ∈ p.support, ∀ j : Fin 4, d (Sum.inr j) = 0) →
            (p * ∏ j ∈ M, X (Sum.inr j)).coeff (zeroTopExp ∅ {m}) = 0 := by
          intro p hp
          rw [coeff_mul]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          rw [Finset.mem_antidiagonal] at hx
          by_cases hxp : x.1 ∈ p.support
          · have hpm : (∏ j ∈ M, (X (Sum.inr j) : MvPolynomial (Fin 6 ⊕ Fin 4) K)) =
                monomial (zeroTopExp ∅ M) 1 := by
              rw [monomial_eq, map_one, one_mul]; symm
              rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type]
              simp only [zeroTopExp_inl, Finset.notMem_empty, ↓reduceIte, pow_zero,
                Finset.prod_const_one, one_mul, zeroTopExp_inr]
              rw [← Finset.prod_subset (Finset.subset_univ M)]
              · exact Finset.prod_congr rfl fun j hj ↦ by simp [hj]
              · intro j _ hj; simp [hj]
            have hne2 : zeroTopExp ∅ M ≠ x.2 := by
              intro h2
              apply hM; ext j
              have hj := congrFun (congrArg DFunLike.coe hx) (Sum.inr j)
              rw [Finsupp.add_apply, hp x.1 hxp j, zero_add, ← h2] at hj
              simp only [zeroTopExp_inr, Finset.mem_singleton] at hj
              by_cases h1 : j ∈ M <;> by_cases h2' : j = m <;> simp_all
            rw [hpm, coeff_monomial, ite_eq_right hne2, mul_zero]
          · rw [notMem_support_iff.mp hxp, zero_mul]
        refine hzero _ fun d hd j ↦ ?_
        have hdeg : (C (zeroTopCoeff Q x₁ x₂ x₃ W M) *
            ∏ s ∈ W, (C t + X (Sum.inl s) : MvPolynomial (Fin 6 ⊕ Fin 4) K)).degreeOf (Sum.inr j) = 0 := by
          apply Nat.eq_zero_of_le_zero
          refine (degreeOf_C_mul_le _ _ _).trans ?_
          have hp0 : ∀ T : Finset (Fin 6),
              (∏ s ∈ T, (C t + X (Sum.inl s) : MvPolynomial (Fin 6 ⊕ Fin 4) K)).degreeOf (Sum.inr j) ≤ 0 := by
            intro T
            induction T using Finset.induction_on with
            | empty => simp
            | @insert s T hs ih =>
              rw [Finset.prod_insert hs]
              refine (degreeOf_mul_le (Sum.inr j) _ _).trans ?_
              have h1 : (C t + X (Sum.inl s) : MvPolynomial (Fin 6 ⊕ Fin 4) K).degreeOf (Sum.inr j) ≤ 0 :=
                (degreeOf_add_le (Sum.inr j) _ _).trans (by simp [degreeOf_C, degreeOf_X])
              omega
          exact hp0 W
        have hle : d (Sum.inr j) ≤ 0 := by
          rw [degreeOf_eq_sup] at hdeg
          exact (Finset.le_sup (f := fun s : (Fin 6 ⊕ Fin 4) →₀ ℕ ↦ s (Sum.inr j)) hd).trans (le_of_eq hdeg)
        omega
      · intro h; exact absurd (Finset.mem_univ {m}) h
    rw [hq_eq, hc]
  have hq0 : q = 0 := by
    by_contra hne
    have hinf : (Set.univ : Set K).Infinite := Set.infinite_univ
    have hsub : (Set.univ : Set K) ⊆ (q.roots.toFinset : Set K) := fun t _ ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hq_eval t
    exact hinf ((q.roots.toFinset.finite_toSet).subset hsub)
  have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hq0
  simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at hc1
  rw [← hc1]
  have hfilt : (Finset.univ.image (fun s : Fin 6 ↦ ({s} : Finset (Fin 6)))) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hfilt]
  · rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp
  · intro W _ hnot
    have hne1 : W.card ≠ 1 := by
      intro h1
      obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp h1
      exact hnot (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)
    simp [Ne.symm hne1]

/-- Cleared univariate polynomial for `Q` on an upper face with `w2 = x₃ + ε u₆`,
`w3 = -qB(ε)/qA(ε)`, `top4V = 0`, clearing `∏ m : Fin 4, qA m`. -/
noncomputable def zeroFacePoly (Q : MvPolynomial (Vertex 4) K) (x₁ x₂ x₃ : K)
    (u6 : Fin 6 → K) (qA qB : Fin 4 → Polynomial K) : Polynomial K :=
  ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
    Polynomial.C (zeroTopCoeff Q x₁ x₂ x₃ W M) *
    (∏ s ∈ W, Polynomial.C (u6 s) * Polynomial.X) *
    (∏ m : Fin 4, if m ∈ M then -qB m else qA m)

/-- Homogeneous order-`d` face polynomial `G_d(C; u₆, r)`. -/
def faceG (d : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K)
    (u6 : Fin 6 → K) (r : Fin 4 → K) : K :=
  ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
    if W.card + M.card = d then C W M * (∏ s ∈ W, u6 s) * (∏ m ∈ M, r m) else 0

theorem faceG_smul (d : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K)
    (u6 : Fin 6 → K) (r : Fin 4 → K) (c : K) :
    faceG d C (fun s ↦ c * u6 s) (fun m ↦ c * r m) = c ^ d * faceG d C u6 r := by
  simp only [faceG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
  split_ifs with h
  · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const, ← h, pow_add]
    ring
  · ring

/-- Exact evaluation of `zeroFacePoly` at any `ε : K` where `∀ m, (qA m).eval ε ≠ 0`. -/
theorem eval_zeroFacePoly {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₁ x₂ x₃ : K) (u6 : Fin 6 → K) (qA qB : Fin 4 → Polynomial K)
    {ε : K} (hqA : ∀ m : Fin 4, (qA m).eval ε ≠ 0) :
    (zeroFacePoly Q x₁ x₂ x₃ u6 qA qB).eval ε =
      (∏ m : Fin 4, (qA m).eval ε) *
        eval (fun v : Vertex 4 ↦
          if Cube.weight v = 0 then x₁
          else if Cube.weight v = 1 then x₂
          else if Cube.weight v = 2 then x₃ + ε * u6 (lagW2Idx v)
          else if Cube.weight v = 3 then -(qB (lagW3Idx v)).eval ε / (qA (lagW3Idx v)).eval ε
          else 0) Q := by
  rw [← eval_zeroTopSubst Q x₁ x₂ x₃ (fun s ↦ ε * u6 s) (fun m ↦ -(qB m).eval ε / (qA m).eval ε)]
  rw [zeroTopSubst_eq_sum hMA x₁ x₂ x₃]
  simp only [zeroFacePoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_X, map_sum, map_mul, eval_C, map_prod, eval_X,
    Sum.elim_inl, Sum.elim_inr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
  have hW : (∏ s ∈ W, u6 s * ε) = ∏ s ∈ W, ε * u6 s :=
    Finset.prod_congr rfl fun s _ ↦ mul_comm _ _
  have hM : (∏ m : Fin 4, (if m ∈ M then -qB m else qA m).eval ε) =
      (∏ m : Fin 4, (qA m).eval ε) * ∏ m ∈ M, (-(qB m).eval ε / (qA m).eval ε) := by
    rw [show (∏ m ∈ M, (-(qB m).eval ε / (qA m).eval ε)) =
        ∏ m : Fin 4, if m ∈ M then -(qB m).eval ε / (qA m).eval ε else 1 by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    split_ifs
    · simp only [Polynomial.eval_neg]
      exact (mul_div_cancel₀ _ (hqA m)).symm
    · simp
  rw [hW, hM]; ring

private theorem poly_eq_X_mul_of_eval_zero (p : Polynomial K) (h0 : p.eval 0 = 0) :
    ∃ p₁ : Polynomial K, p = Polynomial.X * p₁ ∧ p₁.eval 0 = p.coeff 1 := by
  refine ⟨Polynomial.divX p, ?_, ?_⟩
  · have h := Polynomial.X_mul_divX_add p
    rw [Polynomial.coeff_zero_eq_eval_zero, h0, map_zero, add_zero] at h
    exact h.symm
  · rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX]

private theorem zeroFacePoly_coeff_le_core {ι R : Type*} [Fintype ι] [Field R]
    (P_tot : Polynomial R) (c : ι → R) (deg : ι → ℕ) (p Rpol : ι → Polynomial R)
    (hsum : P_tot = ∑ i : ι, Polynomial.C (c i) * p i)
    (hterm : ∀ i : ι, Polynomial.C (c i) * p i = Polynomial.X ^ deg i * Rpol i)
    (hR_zero : ∀ i : ι, c i = 0 → Rpol i = 0)
    (d : ℕ) (hvan : ∀ i : ι, deg i < d → c i = 0) :
    (∀ j < d, P_tot.coeff j = 0) ∧
    P_tot.coeff d = ∑ i : ι, if deg i = d then (Rpol i).eval 0 else 0 := by
  have hcoeff (k : ℕ) : P_tot.coeff k = ∑ i : ι, (Polynomial.X ^ deg i * Rpol i).coeff k := by
    rw [hsum, Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hterm i]
  constructor
  · intro j hj
    rw [hcoeff j]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hlt : deg i < d
    · rw [hR_zero i (hvan i hlt), mul_zero, Polynomial.coeff_zero]
    · rw [Polynomial.coeff_X_pow_mul']
      simp [show ¬ deg i ≤ j by omega]
  · rw [hcoeff d]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases heq : deg i = d
    · rw [ite_eq_left heq, heq, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        Polynomial.coeff_zero_eq_eval_zero]
    · rw [ite_eq_right heq]
      by_cases hlt : deg i < d
      · rw [hR_zero i (hvan i hlt), mul_zero, Polynomial.coeff_zero]
      · rw [Polynomial.coeff_X_pow_mul']
        simp [show ¬ deg i ≤ d by omega]

/-- Universal Taylor-order theorem for `zeroFacePoly`: if all `(W, M)` coefficients of `Q` with
`|W| + |M| < d` vanish, then `(zeroFacePoly Q).coeff j = 0` for all `j < d`, and
`(zeroFacePoly Q).coeff d = (∏ m, α m) * faceG d (zeroTopCoeff Q x₁ x₂ x₃) u6 (fun m ↦ -β m / α m)`. -/
theorem zeroFacePoly_coeff_le {Q : MvPolynomial (Vertex 4) K}
    (x₁ x₂ x₃ : K) (u6 : Fin 6 → K) (qA qB : Fin 4 → Polynomial K)
    (α β : Fin 4 → K) (hα : ∀ m, α m ≠ 0)
    (hqA0 : ∀ m, (qA m).eval 0 = α m)
    (hqB0 : ∀ m, (qB m).eval 0 = 0)
    (hqB1 : ∀ m, (qB m).coeff 1 = β m)
    (d : ℕ) (hvan : ∀ W M, W.card + M.card < d → zeroTopCoeff Q x₁ x₂ x₃ W M = 0) :
    (∀ j < d, (zeroFacePoly Q x₁ x₂ x₃ u6 qA qB).coeff j = 0) ∧
    (zeroFacePoly Q x₁ x₂ x₃ u6 qA qB).coeff d =
      (∏ m : Fin 4, α m) * faceG d (zeroTopCoeff Q x₁ x₂ x₃) u6 (fun m ↦ -β m / α m) := by
  choose qB₁ hqB_eq hqB₁0 using fun m ↦ poly_eq_X_mul_of_eval_zero (qB m) (hqB0 m)
  let c : Finset (Fin 6) × Finset (Fin 4) → K := fun p ↦ zeroTopCoeff Q x₁ x₂ x₃ p.1 p.2
  let deg : Finset (Fin 6) × Finset (Fin 4) → ℕ := fun p ↦ p.1.card + p.2.card
  let p_pol : Finset (Fin 6) × Finset (Fin 4) → Polynomial K := fun p ↦
    (∏ s ∈ p.1, Polynomial.C (u6 s) * Polynomial.X) *
      (∏ m : Fin 4, if m ∈ p.2 then -qB m else qA m)
  let Rpol : Finset (Fin 6) × Finset (Fin 4) → Polynomial K := fun p ↦
    Polynomial.C (c p * ∏ s ∈ p.1, u6 s) * ∏ m : Fin 4, if m ∈ p.2 then -qB₁ m else qA m
  have hsum : zeroFacePoly Q x₁ x₂ x₃ u6 qA qB =
      ∑ p : Finset (Fin 6) × Finset (Fin 4), Polynomial.C (c p) * p_pol p := by
    rw [Fintype.sum_prod_type]
    unfold zeroFacePoly
    refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
    dsimp only [c, p_pol]; rw [mul_assoc]
  have hterm (p : Finset (Fin 6) × Finset (Fin 4)) :
      Polynomial.C (c p) * p_pol p = Polynomial.X ^ deg p * Rpol p := by
    rcases p with ⟨W, M⟩
    dsimp only [p_pol, deg, Rpol]
    have hW : (∏ s ∈ W, (Polynomial.C (u6 s) * Polynomial.X)) =
        Polynomial.C (∏ s ∈ W, u6 s) * Polynomial.X ^ W.card := by
      rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const]
    have hM : (∏ m : Fin 4, if m ∈ M then -qB m else qA m) =
        Polynomial.X ^ M.card * ∏ m : Fin 4, if m ∈ M then -qB₁ m else qA m := by
      have h1 : (∏ m : Fin 4, if m ∈ M then -qB m else qA m) =
          ∏ m : Fin 4, (if m ∈ M then Polynomial.X else 1) * (if m ∈ M then -qB₁ m else qA m) :=
        Finset.prod_congr rfl fun m _ ↦ by
          by_cases hm : m ∈ M
          · simp only [hm, ↓reduceIte, hqB_eq m, mul_neg]
          · simp only [hm, ↓reduceIte, one_mul]
      have hXpow : (∏ m : Fin 4, if m ∈ M then (Polynomial.X : Polynomial K) else 1) =
          Polynomial.X ^ M.card := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Finset.prod_const]
      rw [h1, Finset.prod_mul_distrib, hXpow]
    rw [hW, hM, pow_add, map_mul]
    set a1 : Polynomial K := Polynomial.C (c (W, M))
    set a2 : Polynomial K := Polynomial.C (∏ s ∈ W, u6 s)
    set a3 : Polynomial K := Polynomial.X ^ W.card
    set a4 : Polynomial K := Polynomial.X ^ M.card
    set a5 : Polynomial K := ∏ m : Fin 4, if m ∈ M then -qB₁ m else qA m
    ring
  have hcore := zeroFacePoly_coeff_le_core (zeroFacePoly Q x₁ x₂ x₃ u6 qA qB) c deg p_pol Rpol
    hsum hterm (fun p hp ↦ by simp [Rpol, hp]) d (fun p hp ↦ hvan p.1 p.2 hp)
  refine ⟨hcore.1, ?_⟩
  rw [hcore.2, Fintype.sum_prod_type, faceG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  dsimp only [deg]
  by_cases heq : W.card + M.card = d
  · rw [ite_eq_left heq, ite_eq_left heq]
    dsimp only [Rpol, c]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have hM0 : (∏ m : Fin 4, (if m ∈ M then -qB₁ m else qA m).eval 0) =
        (∏ m : Fin 4, α m) * ∏ m ∈ M, (-β m / α m) := by
      rw [show (∏ m ∈ M, (-β m / α m)) = ∏ m : Fin 4, if m ∈ M then -β m / α m else 1 by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      by_cases hm : m ∈ M
      · simp only [hm, ↓reduceIte, Polynomial.eval_neg, hqB₁0 m, hqB1 m]
        exact (mul_div_cancel₀ _ (hα m)).symm
      · simp only [hm, ↓reduceIte, hqA0 m, mul_one]
    rw [hM0]; ring
  · rw [ite_eq_right heq, ite_eq_right heq, mul_zero]

end ZeroTopTaylor

/-! ## Section 2: `r(j)` active-slot classification, good face `k₀`, and pole face `k_a` -/

section ActiveSlots

variable {K : Type*} [Field K]

/-- Linear lower-face polynomial `pa(j) = ∑ m, a m * X (edge5Of j m)` on `Edge5`. -/
noncomputable def paFace (a : Fin 4 → K) (j : Fin 5) : MvPolynomial Edge5 K :=
  ∑ m : Fin 4, C (a m) * X (edge5Of j m)

/-- Quadratic lower-face polynomial `qb(j) = p₁ b₁(j) + p₂ b₂(j)` on `Edge5`. -/
noncomputable def qbFace (p₁ p₂ : K) (j : Fin 5) : MvPolynomial Edge5 K :=
  C p₁ * b1Face j + C p₂ * b2Face j

/-- The 4-variable linear polynomial `∑ m, a m * X m`. -/
noncomputable def paPoly4 (a : Fin 4 → K) : MvPolynomial (Fin 4) K :=
  ∑ m : Fin 4, C (a m) * X m

/-- The 4-variable quadratic polynomial `p₁ b₁ + p₂ b₂`. -/
noncomputable def qbPoly4 (p₁ p₂ : K) : MvPolynomial (Fin 4) K :=
  C p₁ * b1Poly + C p₂ * b2Poly

theorem paFace_ne_zero {a : Fin 4 → K} (ha : ∃ m : Fin 4, a m ≠ 0) (j : Fin 5) :
    paFace a j ≠ 0 := by
  obtain ⟨m₀, hm₀⟩ := ha
  intro h0
  have hc := congrArg (fun p : MvPolynomial Edge5 K ↦ p.coeff (Finsupp.single (edge5Of j m₀) 1)) h0
  rw [paFace, coeff_sum, Finset.sum_eq_single m₀] at hc
  · exact hm₀ (by simpa [coeff_C_mul, coeff_X] using hc)
  · intro m _ hm
    have hne : edge5Of j m ≠ edge5Of j m₀ := fun h ↦ hm (edge5Of_injective_right j h)
    rw [coeff_C_mul, coeff_X]; simp [Finsupp.single_eq_single_iff, hne]
  · intro h; exact absurd (Finset.mem_univ m₀) h

/-- Slot `q : Fin 4` is **active** for `(a, p₁, p₂)` if `pa * ∂_q qb - qb * ∂_q pa ≠ 0`, i.e.,
the ratio `-qb(y) / pa(y)` is nonconstant in `y_q`. -/
def IsActiveSlot (a : Fin 4 → K) (p₁ p₂ : K) (q : Fin 4) : Prop :=
  paPoly4 a * pderiv q (qbPoly4 p₁ p₂) - qbPoly4 p₁ p₂ * pderiv q (paPoly4 a) ≠ 0

theorem eval_qbPoly4 (p₁ p₂ : K) (y : Fin 4 → K) :
    eval y (qbPoly4 p₁ p₂) = p₁ * (y 0 - y 1) * (y 2 - y 3) + p₂ * (y 0 - y 2) * (y 1 - y 3) := by
  simp only [qbPoly4, map_add, map_mul, eval_C, eval_b1Poly, eval_b2Poly]; ring

theorem eval_paPoly4 (a : Fin 4 → K) (y : Fin 4 → K) :
    eval y (paPoly4 a) = ∑ m : Fin 4, a m * y m := by
  simp only [paPoly4, map_sum, map_mul, eval_C, eval_X]

theorem pderiv_paPoly4 (a : Fin 4 → K) (q : Fin 4) :
    pderiv q (paPoly4 a) = C (a q) := by
  unfold paPoly4
  rw [map_sum, Finset.sum_eq_single q]
  · simp [pderiv_X]
  · intro m _ hm; simp [pderiv_X, Pi.single_eq_of_ne hm]
  · intro h; exact absurd (Finset.mem_univ q) h

private theorem pderiv_X_ne' {q m : Fin 4} (h : m ≠ q) :
    pderiv q (X m : MvPolynomial (Fin 4) K) = 0 := by
  simp [pderiv_X, Pi.single_eq_of_ne h]

theorem pderiv_qbPoly4_zero (p₁ p₂ : K) :
    pderiv (0 : Fin 4) (qbPoly4 p₁ p₂) = C p₁ * (X 2 - X 3) + C p₂ * (X 1 - X 3) := by
  simp only [qbPoly4, b1Poly, b2Poly, map_add, Derivation.leibniz, map_sub,
    smul_eq_mul, pderiv_C, pderiv_X_self,
    pderiv_X_ne' (show (1 : Fin 4) ≠ 0 by decide),
    pderiv_X_ne' (show (2 : Fin 4) ≠ 0 by decide),
    pderiv_X_ne' (show (3 : Fin 4) ≠ 0 by decide)]
  ring

theorem pderiv_qbPoly4_one (p₁ p₂ : K) :
    pderiv (1 : Fin 4) (qbPoly4 p₁ p₂) = -C p₁ * (X 2 - X 3) + C p₂ * (X 0 - X 2) := by
  simp only [qbPoly4, b1Poly, b2Poly, map_add, Derivation.leibniz, map_sub,
    smul_eq_mul, pderiv_C, pderiv_X_self,
    pderiv_X_ne' (show (0 : Fin 4) ≠ 1 by decide),
    pderiv_X_ne' (show (2 : Fin 4) ≠ 1 by decide),
    pderiv_X_ne' (show (3 : Fin 4) ≠ 1 by decide)]
  ring

theorem pderiv_qbPoly4_two (p₁ p₂ : K) :
    pderiv (2 : Fin 4) (qbPoly4 p₁ p₂) = C p₁ * (X 0 - X 1) - C p₂ * (X 1 - X 3) := by
  simp only [qbPoly4, b1Poly, b2Poly, map_add, Derivation.leibniz, map_sub,
    smul_eq_mul, pderiv_C, pderiv_X_self,
    pderiv_X_ne' (show (0 : Fin 4) ≠ 2 by decide),
    pderiv_X_ne' (show (1 : Fin 4) ≠ 2 by decide),
    pderiv_X_ne' (show (3 : Fin 4) ≠ 2 by decide)]
  ring

theorem pderiv_qbPoly4_three (p₁ p₂ : K) :
    pderiv (3 : Fin 4) (qbPoly4 p₁ p₂) = -C p₁ * (X 0 - X 1) - C p₂ * (X 0 - X 2) := by
  simp only [qbPoly4, b1Poly, b2Poly, map_add, Derivation.leibniz, map_sub,
    smul_eq_mul, pderiv_C, pderiv_X_self,
    pderiv_X_ne' (show (0 : Fin 4) ≠ 3 by decide),
    pderiv_X_ne' (show (1 : Fin 4) ≠ 3 by decide),
    pderiv_X_ne' (show (2 : Fin 4) ≠ 3 by decide)]
  ring

/-- **Exact classification of inactive slots (`pa ∣ qb` dichotomy)**:
For any nonzero zero-sum vector `a : Fin 4 → K` and `(p₁, p₂) ≠ (0, 0)`, EITHER:
- All 4 slots `q : Fin 4` are active (`∀ q, IsActiveSlot a p₁ p₂ q`), OR
- `paPoly4 a ∣ qbPoly4 p₁ p₂` in one of the 6 exact linear-factor forms (`deg1..deg6`):
  there exist distinct `q₁ q₂ : Fin 4` and `c : K` (`c ≠ 0`) such that
  `qbPoly4 p₁ p₂ = C (-c) * (X q₁ - X q₂) * paPoly4 a` and `a q₁ = 0 ∧ a q₂ = 0`. -/
theorem activeSlot_or_linear_factor {a : Fin 4 → K} (ha_sum : ∑ m : Fin 4, a m = 0)
    (ha_ne : ∃ m : Fin 4, a m ≠ 0) {p₁ p₂ : K} (hp : p₁ ≠ 0 ∨ p₂ ≠ 0) :
    (∀ q : Fin 4, IsActiveSlot a p₁ p₂ q) ∨
    (∃ (q₁ q₂ : Fin 4) (c : K), q₁ ≠ q₂ ∧ c ≠ 0 ∧
      qbPoly4 p₁ p₂ = C (-c) * (X q₁ - X q₂) * paPoly4 a ∧
      a q₁ = 0 ∧ a q₂ = 0) := by
  by_cases hall : ∀ q : Fin 4, IsActiveSlot a p₁ p₂ q
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨q₀, hq₀⟩ := hall
    dsimp only [IsActiveSlot] at hq₀
    push Not at hq₀
    have hev (y : Fin 4 → K) :
        eval y (paPoly4 a) * eval y (pderiv q₀ (qbPoly4 p₁ p₂)) =
        eval y (qbPoly4 p₁ p₂) * a q₀ := by
      have h := congrArg (MvPolynomial.eval y) hq₀
      rw [map_sub, map_mul, map_mul, pderiv_paPoly4, eval_C, map_zero] at h
      exact sub_eq_zero.mp h
    rw [Fin.sum_univ_four] at ha_sum
    have hCmul (x y : K) (hy : y ≠ 0) :
        (C (x / y) : MvPolynomial (Fin 4) K) * C y = C x := by
      rw [← map_mul, div_mul_cancel₀ _ hy]
    have hq_cases : q₀ = 0 ∨ q₀ = 1 ∨ q₀ = 2 ∨ q₀ = 3 := by fin_cases q₀ <;> simp
    rcases hq_cases with rfl | rfl | rfl | rfl
    · have h1 := hev ![0, 1, 0, 0]
      have h2 := hev ![0, 0, 1, 0]
      have h3 := hev ![0, 0, 0, 1]
      simp only [pderiv_qbPoly4_zero, eval_paPoly4, eval_qbPoly4, Fin.sum_univ_four,
        map_add, map_sub, map_mul, eval_C, eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
        Matrix.head_cons, Matrix.tail_cons] at h1 h2 h3
      have ha1p2 : a 1 * p₂ = 0 := by linear_combination h1
      have ha2p1 : a 2 * p₁ = 0 := by linear_combination h2
      have ha3p12 : a 3 * (p₁ + p₂) = 0 := by linear_combination -h3
      by_cases hp1 : p₁ = 0
      · have hp2 : p₂ ≠ 0 := hp.resolve_left (not_not.mpr hp1)
        have ha1 : a 1 = 0 := (mul_eq_zero.mp ha1p2).resolve_right hp2
        have ha3 : a 3 = 0 := (mul_eq_zero.mp (by rwa [hp1, zero_add] at ha3p12)).resolve_right hp2
        have ha2 : a 2 = -a 0 := by linear_combination ha_sum - ha1 - ha3
        have ha0 : a 0 ≠ 0 := fun h0' ↦ by obtain ⟨m, hm⟩ := ha_ne; fin_cases m <;> simp_all
        refine ⟨1, 3, -(p₂ / a 0), by decide, neg_ne_zero.mpr (div_ne_zero hp2 ha0), ?_, ha1, ha3⟩
        simp only [qbPoly4, paPoly4, b1Poly, b2Poly, Fin.sum_univ_four, hp1, ha1, ha3, ha2,
          map_zero, zero_mul, zero_add, add_zero, map_neg, neg_neg]
        linear_combination (X 0 - X 2) * (X 1 - X 3) * (hCmul p₂ (a 0) ha0).symm
      · by_cases hp2 : p₂ = 0
        · have ha2 : a 2 = 0 := (mul_eq_zero.mp ha2p1).resolve_right hp1
          have ha3 : a 3 = 0 := (mul_eq_zero.mp (by rwa [hp2, add_zero] at ha3p12)).resolve_right hp1
          have ha1 : a 1 = -a 0 := by linear_combination ha_sum - ha2 - ha3
          have ha0 : a 0 ≠ 0 := fun h0' ↦ by obtain ⟨m, hm⟩ := ha_ne; fin_cases m <;> simp_all
          refine ⟨2, 3, -(p₁ / a 0), by decide, neg_ne_zero.mpr (div_ne_zero hp1 ha0), ?_, ha2, ha3⟩
          simp only [qbPoly4, paPoly4, b1Poly, b2Poly, Fin.sum_univ_four, hp2, ha2, ha3, ha1,
            map_zero, zero_mul, add_zero, map_neg, neg_neg]
          linear_combination (X 0 - X 1) * (X 2 - X 3) * (hCmul p₁ (a 0) ha0).symm
        · have ha1 : a 1 = 0 := (mul_eq_zero.mp ha1p2).resolve_right hp2
          have ha2 : a 2 = 0 := (mul_eq_zero.mp ha2p1).resolve_right hp1
          have ha3 : a 3 = -a 0 := by linear_combination ha_sum - ha1 - ha2
          have ha0 : a 0 ≠ 0 := fun h0' ↦ by obtain ⟨m, hm⟩ := ha_ne; fin_cases m <;> simp_all
          have hp12 : p₁ + p₂ = 0 := (mul_eq_zero.mp ha3p12).resolve_left (by rw [ha3]; exact neg_ne_zero.mpr ha0)
          have hp2_eq : p₂ = -p₁ := by linear_combination hp12
          refine ⟨1, 2, p₁ / a 0, by decide, div_ne_zero hp1 ha0, ?_, ha1, ha2⟩
          simp only [qbPoly4, paPoly4, b1Poly, b2Poly, Fin.sum_univ_four, hp2_eq, ha1, ha2, ha3,
            map_zero, zero_mul, add_zero, map_neg]
          linear_combination -(X 0 - X 3) * (X 1 - X 2) * (hCmul p₁ (a 0) ha0).symm
    · have h0 := hev ![1, 0, 0, 0]
      have h2 := hev ![0, 0, 1, 0]
      have h3 := hev ![0, 0, 0, 1]
      simp only [pderiv_qbPoly4_one, eval_paPoly4, eval_qbPoly4, Fin.sum_univ_four,
        map_add, map_sub, map_mul, map_neg, eval_C, eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
        Matrix.head_cons, Matrix.tail_cons] at h0 h2 h3
      have ha0p2 : a 0 * p₂ = 0 := by linear_combination h0
      have ha3p1 : a 3 * p₁ = 0 := by linear_combination h3
      have ha2p12 : a 2 * (p₁ + p₂) = 0 := by linear_combination -h2
      by_cases hp1 : p₁ = 0
      · have hp2 : p₂ ≠ 0 := hp.resolve_left (not_not.mpr hp1)
        have ha0 : a 0 = 0 := (mul_eq_zero.mp ha0p2).resolve_right hp2
        have ha2 : a 2 = 0 := (mul_eq_zero.mp (by rwa [hp1, zero_add] at ha2p12)).resolve_right hp2
        have ha3 : a 3 = -a 1 := by linear_combination ha_sum - ha0 - ha2
        have ha1 : a 1 ≠ 0 := fun h1' ↦ by obtain ⟨m, hm⟩ := ha_ne; fin_cases m <;> simp_all
        refine ⟨0, 2, -(p₂ / a 1), by decide, neg_ne_zero.mpr (div_ne_zero hp2 ha1), ?_, ha0, ha2⟩
        simp only [qbPoly4, paPoly4, b1Poly, b2Poly, Fin.sum_univ_four, hp1, ha0, ha2, ha3,
          map_zero, zero_mul, zero_add, add_zero, map_neg, neg_neg]
        linear_combination (X 0 - X 2) * (X 1 - X 3) * (hCmul p₂ (a 1) ha1).symm
      · by_cases hp2 : p₂ = 0
        · have ha3 : a 3 = 0 := (mul_eq_zero.mp ha3p1).resolve_right hp1
          have ha2 : a 2 = 0 := (mul_eq_zero.mp (by rwa [hp2, add_zero] at ha2p12)).resolve_right hp1
          have ha0 : a 0 = -a 1 := by linear_combination ha_sum - ha2 - ha3
          have ha1 : a 1 ≠ 0 := fun h1' ↦ by obtain ⟨m, hm⟩ := ha_ne; fin_cases m <;> simp_all
          refine ⟨2, 3, p₁ / a 1, by decide, div_ne_zero hp1 ha1, ?_, ha2, ha3⟩
          simp only [qbPoly4, paPoly4, b1Poly, b2Poly, Fin.sum_univ_four, hp2, ha0, ha2, ha3,
            map_zero, zero_mul, add_zero, map_neg]
          linear_combination (X 0 - X 1) * (X 2 - X 3) * (hCmul p₁ (a 1) ha1).symm
        · have ha0 : a 0 = 0 := (mul_eq_zero.mp ha0p2).resolve_right hp2
          have ha3 : a 3 = 0 := (mul_eq_zero.mp ha3p1).resolve_right hp1
          have ha2 : a 2 = -a 1 := by linear_combination ha_sum - ha0 - ha3
          have ha1 : a 1 ≠ 0 := fun h1' ↦ by obtain ⟨m, hm⟩ := ha_ne; fin_cases m <;> simp_all
          have hp12 : p₁ + p₂ = 0 := (mul_eq_zero.mp ha2p12).resolve_left (by rw [ha2]; exact neg_ne_zero.mpr ha1)
          have hp2_eq : p₂ = -p₁ := by linear_combination hp12
          refine ⟨0, 3, p₁ / a 1, by decide, div_ne_zero hp1 ha1, ?_, ha0, ha3⟩
          simp only [qbPoly4, paPoly4, b1Poly, b2Poly, Fin.sum_univ_four, hp2_eq, ha0, ha2, ha3,
            map_zero, zero_mul, zero_add, add_zero, map_neg]
          linear_combination -(X 0 - X 3) * (X 1 - X 2) * (hCmul p₁ (a 1) ha1).symm
    · have h0 := hev ![1, 0, 0, 0]
      have h1 := hev ![0, 1, 0, 0]
      have h3 := hev ![0, 0, 0, 1]
      simp only [pderiv_qbPoly4_two, eval_paPoly4, eval_qbPoly4, Fin.sum_univ_four,
        map_sub, map_mul, eval_C, eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
        Matrix.head_cons, Matrix.tail_cons] at h0 h1 h3
      have ha0p1 : a 0 * p₁ = 0 := by linear_combination h0
      have ha3p2 : a 3 * p₂ = 0 := by linear_combination h3
      have ha1p12 : a 1 * (p₁ + p₂) = 0 := by linear_combination -h1
      by_cases hp1 : p₁ = 0
      · have hp2 : p₂ ≠ 0 := hp.resolve_left (not_not.mpr hp1)
        have ha3 : a 3 = 0 := (mul_eq_zero.mp ha3p2).resolve_right hp2
        have ha1 : a 1 = 0 := (mul_eq_zero.mp (by rwa [hp1, zero_add] at ha1p12)).resolve_right hp2
        have ha0 : a 0 = -a 2 := by linear_combination ha_sum - ha1 - ha3
        have ha2 : a 2 ≠ 0 := fun h2' ↦ by obtain ⟨m, hm⟩ := ha_ne; fin_cases m <;> simp_all
        refine ⟨1, 3, p₂ / a 2, by decide, div_ne_zero hp2 ha2, ?_, ha1, ha3⟩
        simp only [qbPoly4, paPoly4, b1Poly, b2Poly, Fin.sum_univ_four, hp1, ha0, ha1, ha3,
          map_zero, zero_mul, zero_add, add_zero, map_neg]
        linear_combination (X 0 - X 2) * (X 1 - X 3) * (hCmul p₂ (a 2) ha2).symm
      · by_cases hp2 : p₂ = 0
        · have ha0 : a 0 = 0 := (mul_eq_zero.mp ha0p1).resolve_right hp1
          have ha1 : a 1 = 0 := (mul_eq_zero.mp (by rwa [hp2, add_zero] at ha1p12)).resolve_right hp1
          have ha3 : a 3 = -a 2 := by linear_combination ha_sum - ha0 - ha1
          have ha2 : a 2 ≠ 0 := fun h2' ↦ by obtain ⟨m, hm⟩ := ha_ne; fin_cases m <;> simp_all
          refine ⟨0, 1, -(p₁ / a 2), by decide, neg_ne_zero.mpr (div_ne_zero hp1 ha2), ?_, ha0, ha1⟩
          simp only [qbPoly4, paPoly4, b1Poly, b2Poly, Fin.sum_univ_four, hp2, ha0, ha1, ha3,
            map_zero, zero_mul, zero_add, add_zero, map_neg, neg_neg]
          linear_combination (X 0 - X 1) * (X 2 - X 3) * (hCmul p₁ (a 2) ha2).symm
        · have ha0 : a 0 = 0 := (mul_eq_zero.mp ha0p1).resolve_right hp1
          have ha3 : a 3 = 0 := (mul_eq_zero.mp ha3p2).resolve_right hp2
          have ha1 : a 1 = -a 2 := by linear_combination ha_sum - ha0 - ha3
          have ha2 : a 2 ≠ 0 := fun h2' ↦ by obtain ⟨m, hm⟩ := ha_ne; fin_cases m <;> simp_all
          have hp12 : p₁ + p₂ = 0 := (mul_eq_zero.mp ha1p12).resolve_left (by rw [ha1]; exact neg_ne_zero.mpr ha2)
          have hp2_eq : p₂ = -p₁ := by linear_combination hp12
          refine ⟨0, 3, -(p₁ / a 2), by decide, neg_ne_zero.mpr (div_ne_zero hp1 ha2), ?_, ha0, ha3⟩
          simp only [qbPoly4, paPoly4, b1Poly, b2Poly, Fin.sum_univ_four, hp2_eq, ha0, ha1, ha3,
            map_zero, zero_mul, zero_add, add_zero, map_neg, neg_neg]
          linear_combination -(X 0 - X 3) * (X 1 - X 2) * (hCmul p₁ (a 2) ha2).symm
    · have h0 := hev ![1, 0, 0, 0]
      have h1 := hev ![0, 1, 0, 0]
      have h2 := hev ![0, 0, 1, 0]
      simp only [pderiv_qbPoly4_three, eval_paPoly4, eval_qbPoly4, Fin.sum_univ_four,
        map_sub, map_mul, map_neg, eval_C, eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
        Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
      have ha1p1 : a 1 * p₁ = 0 := by linear_combination h1
      have ha2p2 : a 2 * p₂ = 0 := by linear_combination h2
      have ha0p12 : a 0 * (p₁ + p₂) = 0 := by linear_combination -h0
      by_cases hp1 : p₁ = 0
      · have hp2 : p₂ ≠ 0 := hp.resolve_left (not_not.mpr hp1)
        have ha2 : a 2 = 0 := (mul_eq_zero.mp ha2p2).resolve_right hp2
        have ha0 : a 0 = 0 := (mul_eq_zero.mp (by rwa [hp1, zero_add] at ha0p12)).resolve_right hp2
        have ha1 : a 1 = -a 3 := by linear_combination ha_sum - ha0 - ha2
        have ha3 : a 3 ≠ 0 := fun h3' ↦ by obtain ⟨m, hm⟩ := ha_ne; fin_cases m <;> simp_all
        refine ⟨0, 2, p₂ / a 3, by decide, div_ne_zero hp2 ha3, ?_, ha0, ha2⟩
        simp only [qbPoly4, paPoly4, b1Poly, b2Poly, Fin.sum_univ_four, hp1, ha0, ha1, ha2,
          map_zero, zero_mul, zero_add, add_zero, map_neg]
        linear_combination (X 0 - X 2) * (X 1 - X 3) * (hCmul p₂ (a 3) ha3).symm
      · by_cases hp2 : p₂ = 0
        · have ha1 : a 1 = 0 := (mul_eq_zero.mp ha1p1).resolve_right hp1
          have ha0 : a 0 = 0 := (mul_eq_zero.mp (by rwa [hp2, add_zero] at ha0p12)).resolve_right hp1
          have ha2 : a 2 = -a 3 := by linear_combination ha_sum - ha0 - ha1
          have ha3 : a 3 ≠ 0 := fun h3' ↦ by obtain ⟨m, hm⟩ := ha_ne; fin_cases m <;> simp_all
          refine ⟨0, 1, p₁ / a 3, by decide, div_ne_zero hp1 ha3, ?_, ha0, ha1⟩
          simp only [qbPoly4, paPoly4, b1Poly, b2Poly, Fin.sum_univ_four, hp2, ha0, ha1, ha2,
            map_zero, zero_mul, zero_add, add_zero, map_neg]
          linear_combination (X 0 - X 1) * (X 2 - X 3) * (hCmul p₁ (a 3) ha3).symm
        · have ha1 : a 1 = 0 := (mul_eq_zero.mp ha1p1).resolve_right hp1
          have ha2 : a 2 = 0 := (mul_eq_zero.mp ha2p2).resolve_right hp2
          have ha0 : a 0 = -a 3 := by linear_combination ha_sum - ha1 - ha2
          have ha3 : a 3 ≠ 0 := fun h3' ↦ by obtain ⟨m, hm⟩ := ha_ne; fin_cases m <;> simp_all
          have hp12 : p₁ + p₂ = 0 := (mul_eq_zero.mp ha0p12).resolve_left (by rw [ha0]; exact neg_ne_zero.mpr ha3)
          have hp2_eq : p₂ = -p₁ := by linear_combination hp12
          refine ⟨1, 2, -(p₁ / a 3), by decide, neg_ne_zero.mpr (div_ne_zero hp1 ha3), ?_, ha1, ha2⟩
          simp only [qbPoly4, paPoly4, b1Poly, b2Poly, Fin.sum_univ_four, hp2_eq, ha0, ha1, ha2,
            map_zero, zero_mul, add_zero, map_neg, neg_neg]
          linear_combination -(X 0 - X 3) * (X 1 - X 2) * (hCmul p₁ (a 3) ha3).symm

/-- For ANY distinct `q₁, q₂ : Fin 4`, there exists a face `k₀ ∈ {0, 2, 4}` such that
for ALL four `m : Fin 4`, `dIdx (k₀.succAbove m) k₀ ∈ {q₁, q₂}`! -/
theorem exists_good_face_of_pair {q₁ q₂ : Fin 4} (hne : q₁ ≠ q₂) :
    ∃ k₀ : Fin 5, ∀ m : Fin 4, dIdx (k₀.succAbove m) k₀ = q₁ ∨ dIdx (k₀.succAbove m) k₀ = q₂ := by
  by_cases h0 : q₁ = 0 ∨ q₂ = 0
  · refine ⟨0, fun m ↦ ?_⟩
    have hd : dIdx ((0 : Fin 5).succAbove m) 0 = 0 := by revert m; decide
    rw [hd]; rcases h0 with rfl | rfl <;> simp
  · by_cases h3 : q₁ = 3 ∨ q₂ = 3
    · refine ⟨4, fun m ↦ ?_⟩
      have hd : dIdx ((4 : Fin 5).succAbove m) 4 = 3 := by revert m; decide
      rw [hd]; rcases h3 with rfl | rfl <;> simp
    · refine ⟨2, fun m ↦ ?_⟩
      have hd : dIdx ((2 : Fin 5).succAbove m) 2 = 1 ∨ dIdx ((2 : Fin 5).succAbove m) 2 = 2 := by
        revert m; decide
      push Not at h0 h3
      have hpair : (q₁ = 1 ∧ q₂ = 2) ∨ (q₁ = 2 ∧ q₂ = 1) := by
        fin_cases q₁ <;> fin_cases q₂ <;> simp_all
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hd
      · exact hd.symm

/-- For ANY nonzero zero-sum `a : Fin 4 → K`, there exists `k_a ∈ {0, 2, 4}` such that
`a (dIdx (k_a.succAbove m) k_a) ≠ 0` for ALL four `m : Fin 4`! -/
theorem exists_pole_face_of_zeroSum {a : Fin 4 → K} (ha_sum : ∑ m : Fin 4, a m = 0)
    (ha_ne : ∃ m : Fin 4, a m ≠ 0) :
    ∃ k_a : Fin 5, ∀ m : Fin 4, a (dIdx (k_a.succAbove m) k_a) ≠ 0 := by
  by_cases h0 : a 0 ≠ 0
  · refine ⟨0, fun m ↦ ?_⟩
    have hd : dIdx ((0 : Fin 5).succAbove m) 0 = 0 := by revert m; decide
    rwa [hd]
  · by_cases h3 : a 3 ≠ 0
    · refine ⟨4, fun m ↦ ?_⟩
      have hd : dIdx ((4 : Fin 5).succAbove m) 4 = 3 := by revert m; decide
      rwa [hd]
    · push Not at h0 h3
      rw [Fin.sum_univ_four, h0, h3, zero_add, add_zero] at ha_sum
      have h1 : a 1 ≠ 0 := by
        intro h1'; have h2' : a 2 = 0 := by linear_combination ha_sum - h1'
        obtain ⟨m, hm⟩ := ha_ne; fin_cases m <;> simp_all
      have h2 : a 2 ≠ 0 := by
        intro h2'; exact h1 (by linear_combination ha_sum - h2')
      refine ⟨2, fun m ↦ ?_⟩
      have hd : dIdx ((2 : Fin 5).succAbove m) 2 = 1 ∨ dIdx ((2 : Fin 5).succAbove m) 2 = 2 := by
        revert m; decide
      rcases hd with h | h <;> rwa [h]

end ActiveSlots

/-! ## Section 3: Exact 5-cube `zeroFacePoly` cross-equation & order-`d` / next-order extraction -/

section FiveCubeZeroCross

variable {K : Type*} [Field K]

private theorem weight_insertNth_false_top4V_z (j : Fin 5) :
    Cube.weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by revert j; decide

private theorem weight_insertNth_true_top4V_z (k : Fin 5) :
    Cube.weight (Fin.insertNth k true top4V) = 5 := by revert k; decide

private theorem weight_insertNth_true_eq_succ_z (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v) = Cube.weight v + 1 := by revert k v; decide

private theorem missCoord_insertNth_true_lagW3_z (k : Fin 5) (m : Fin 4) :
    missCoord (Fin.insertNth k true (lagW3 m)) = k.succAbove m := by revert k m; decide

theorem zeroFacePoly_sub_smul (Q₁ Q₂ : MvPolynomial (Vertex 4) K) (c x₁ x₂ x₃ : K)
    (u6 : Fin 6 → K) (qA qB : Fin 4 → Polynomial K) :
    zeroFacePoly (Q₁ - C c * Q₂) x₁ x₂ x₃ u6 qA qB =
      zeroFacePoly Q₁ x₁ x₂ x₃ u6 qA qB -
        Polynomial.C c * zeroFacePoly Q₂ x₁ x₂ x₃ u6 qA qB := by
  unfold zeroFacePoly
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [zeroTopCoeff_sub_smul, map_sub, map_mul]
  set p1 := (∏ s ∈ W, Polynomial.C (u6 s) * Polynomial.X)
  set p2 := (∏ m : Fin 4, if m ∈ M then -qB m else qA m)
  ring

private theorem upperN4_top4V' (Q : (Vertex 4 → K) → K) (c : MvPolynomial (InitialVertex 4) K) (k : Fin 5) :
    upperN4 Q c k top4V = c := by
  have hw5 : Cube.weight (Fin.insertNth k true top4V) = 5 := weight_insertNth_true_top4V_z k
  simp [upperN4, hw5]

private theorem upperD4_top4V' (Q : (Vertex 4 → K) → K) (c : MvPolynomial (InitialVertex 4) K) (k : Fin 5) :
    upperD4 Q c k top4V = c := by
  have hw5 : Cube.weight (Fin.insertNth k true top4V) = 5 := weight_insertNth_true_top4V_z k
  simp [upperD4, hw5]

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
    homog4 Q n d = (∏ v ∈ Finset.univ.erase top4V, d v) * slope4 Q f := by
  have h1 := homog4_scaled hQ (n := update n top4V 1) (d := update d top4V 1)
    (f := update f top4V 1) (fun v ↦ by
      by_cases hv : v = top4V
      · subst hv; simp
      · simp [hv, hnd v hv])
  have h0 := homog4_scaled hQ (n := update n top4V 0) (d := update d top4V 1)
    (f := update f top4V 0) (fun v ↦ by
      by_cases hv : v = top4V
      · subst hv; simp
      · simp [hv, hnd v hv])
  have hprod : (∏ v : Vertex 4, update d top4V 1 v) = ∏ v ∈ Finset.univ.erase top4V, d v := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ top4V), update_self, one_mul]
    exact Finset.prod_congr rfl fun v hv ↦ update_of_ne (Finset.mem_erase.mp hv).1 _ _
  have hsub : homog4 Q n d = homog4 Q (update n top4V 1) (update d top4V 1) -
      homog4 Q (update n top4V 0) (update d top4V 1) := by
    unfold homog4
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hT : top4V ∈ S
    · have hTc : top4V ∉ Sᶜ := by simp [hT]
      have hA : (∏ v ∈ S, n v) = ∏ v ∈ S.erase top4V, n v := by
        rw [← Finset.mul_prod_erase S n hT, hnT, one_mul]
      have hA1 : (∏ v ∈ S, update n top4V 1 v) = ∏ v ∈ S.erase top4V, n v := by
        rw [← Finset.mul_prod_erase S _ hT, update_self, one_mul]
        exact Finset.prod_congr rfl fun v hv ↦ update_of_ne (Finset.mem_erase.mp hv).1 _ _
      have hA0 : (∏ v ∈ S, update n top4V 0 v) = 0 :=
        Finset.prod_eq_zero hT (by simp)
      have hB : (∏ v ∈ Sᶜ, (d v - n v)) = ∏ v ∈ Sᶜ, (update d top4V 1 v - update n top4V 1 v) :=
        Finset.prod_congr rfl fun v hv ↦ by
          have hne : v ≠ top4V := fun h ↦ hTc (h ▸ hv)
          simp [hne]
      rw [hA, hA1, hA0, hB]; ring
    · have hTc : top4V ∈ Sᶜ := by simp [hT]
      have hA : (∏ v ∈ S, update n top4V 1 v) = ∏ v ∈ S, n v :=
        Finset.prod_congr rfl fun v hv ↦ update_of_ne (show v ≠ top4V from fun h ↦ hT (h ▸ hv)) _ _
      have hA0 : (∏ v ∈ S, update n top4V 0 v) = ∏ v ∈ S, n v :=
        Finset.prod_congr rfl fun v hv ↦ update_of_ne (show v ≠ top4V from fun h ↦ hT (h ▸ hv)) _ _
      have hB : (∏ v ∈ Sᶜ, (d v - n v)) = -(∏ v ∈ Sᶜ.erase top4V, (d v - n v)) := by
        rw [← Finset.mul_prod_erase Sᶜ _ hTc, hdT, hnT]; ring
      have hB1 : (∏ v ∈ Sᶜ, (update d top4V 1 v - update n top4V 1 v)) = 0 :=
        Finset.prod_eq_zero hTc (by simp)
      have hB0 : (∏ v ∈ Sᶜ, (update d top4V 1 v - update n top4V 0 v)) =
          ∏ v ∈ Sᶜ.erase top4V, (d v - n v) := by
        rw [← Finset.mul_prod_erase Sᶜ _ hTc, update_self, update_self, sub_zero, one_mul]
        exact Finset.prod_congr rfl fun v hv ↦ by
          have hne := (Finset.mem_erase.mp hv).1
          simp [hne]
      rw [hA, hA0, hB, hB1, hB0]; ring
  rw [hsub, h1, h0, hprod, slope4]; ring

theorem crossPoly4_all_of_zero {Q : (Vertex 4 → K) → K}
    (hcross : ∀ i : Fin 5, crossPoly4 Q i 0 = 0) (hA0 : upperA4 Q 0 ≠ 0) (i j : Fin 5) :
    crossPoly4 Q i j = 0 := by
  have h1 : upperA4 Q 0 * crossPoly4 Q i j =
      upperA4 Q j * crossPoly4 Q i 0 - upperA4 Q i * crossPoly4 Q j 0 := by
    simp only [crossPoly4]; ring
  rw [hcross i, hcross j, mul_zero, mul_zero, sub_self] at h1
  exact (mul_eq_zero.mp h1).resolve_left hA0

/-- Universal `zeroFacePoly` cross-equation on the 5-cube in Stratum `(1, 2)`:
for any multiaffine `P` with `∀ i j, crossPoly4 (polyFn P) i j = 0`, `layerPoly P = 0`, and
`topB P x₀ x₁ x₂ = C p₁ * b1Poly + C p₂ * b2Poly`, at any `u : Edge5 → K` with
`∀ j, eval u (paFace a j) ≠ 0`, there exists `qA : Fin 5 → Polynomial K` with
`(qA j).eval 0 = eval u (paFace a j)` and `∀ ε, eval (x₃ + ε u_j) (topA P x₀ x₁ x₂) = ε * (qA j).eval ε`,
such that with `qB j = Polynomial.C (eval u (qbFace p₁ p₂ j)) * Polynomial.X`,
the cleared upper-face polynomials `zeroFacePoly P` and `zeroFacePoly (pderiv top4V P)`
satisfy the exact cross-equation for ALL pairs `(k₁, k₂) : Fin 5 × Fin 5`! -/
theorem crossPoly4_zero_regime_poly [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hL : layerPoly P = 0) (x₀ x₁ x₂ x₃ : K)
    (hB_span : topB P x₀ x₁ x₂ =
      C ((topB P x₀ x₁ x₂).coeff (sqExp4 {0, 2})) * b1Poly +
      C ((topB P x₀ x₁ x₂).coeff (sqExp4 {0, 1})) * b2Poly)
    (u : Edge5 → K)
    (hα : ∀ j : Fin 5, eval u (paFace (diagTaylor1Vec x₃ (topA P x₀ x₁ x₂)) j) ≠ 0) :
    ∃ qA : Fin 5 → Polynomial K,
      (∀ j : Fin 5, (qA j).eval 0 = eval u (paFace (diagTaylor1Vec x₃ (topA P x₀ x₁ x₂)) j)) ∧
      (∀ j : Fin 5, ∀ ε : K,
        eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topA P x₀ x₁ x₂) = ε * (qA j).eval ε) ∧
      (let p₁ := (topB P x₀ x₁ x₂).coeff (sqExp4 {0, 2})
       let p₂ := (topB P x₀ x₁ x₂).coeff (sqExp4 {0, 1})
       let qB : Fin 5 → Polynomial K := fun j ↦ Polynomial.C (eval u (qbFace p₁ p₂ j)) * Polynomial.X
       ∀ k₁ k₂ : Fin 5,
         zeroFacePoly P x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₁ s))
           (fun m ↦ qA (k₁.succAbove m)) (fun m ↦ qB (k₁.succAbove m)) *
         zeroFacePoly (pderiv top4V P) x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₂ s))
           (fun m ↦ qA (k₂.succAbove m)) (fun m ↦ qB (k₂.succAbove m)) =
         zeroFacePoly P x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₂ s))
           (fun m ↦ qA (k₂.succAbove m)) (fun m ↦ qB (k₂.succAbove m)) *
         zeroFacePoly (pderiv top4V P) x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₁ s))
           (fun m ↦ qA (k₁.succAbove m)) (fun m ↦ qB (k₁.succAbove m))) := by
  classical
  set a : Fin 4 → K := diagTaylor1Vec x₃ (topA P x₀ x₁ x₂)
  set p₁ := (topB P x₀ x₁ x₂).coeff (sqExp4 {0, 2})
  set p₂ := (topB P x₀ x₁ x₂).coeff (sqExp4 {0, 1})
  have hexA : ∀ j : Fin 5, ∃ q : Polynomial K,
      q.eval 0 = eval u (paFace a j) ∧
      ∀ ε : K, eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topA P x₀ x₁ x₂) = ε * q.eval ε := by
    intro j
    obtain ⟨c2, c3, c4, hε⟩ := eval_diag_shift_order1 (isMultiAffine_topA hMA x₀ x₁ x₂)
      (eval_diag_topA_eq_zero hMA hL x₀ x₁ x₂) x₃ (fun m ↦ u (edge5Of j m))
    refine ⟨Polynomial.C (eval u (paFace a j)) + Polynomial.C c2 * Polynomial.X +
        Polynomial.C c3 * Polynomial.X ^ 2 + Polynomial.C c4 * Polynomial.X ^ 3,
      by simp, fun ε ↦ ?_⟩
    rw [hε ε]
    have hpa : eval u (paFace a j) = ∑ m : Fin 4, a m * u (edge5Of j m) := by
      simp [paFace]
    rw [hpa]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring
  choose qA hqA0 hqA_ev using hexA
  let qB : Fin 5 → Polynomial K := fun j ↦ Polynomial.C (eval u (qbFace p₁ p₂ j)) * Polynomial.X
  have hqB_ev (j : Fin 5) (ε : K) :
      eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topB P x₀ x₁ x₂) = ε * (qB j).eval ε := by
    rw [hB_span, map_add, map_mul, map_mul, eval_C, eval_C,
      eval_b1Poly_shift, eval_b2Poly_shift, eval_b1Poly_smul, eval_b2Poly_smul]
    dsimp only [qB]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    simp only [qbFace, map_add, map_mul, eval_C, eval_b1Face, eval_b2Face, eval_b1Poly, eval_b2Poly]
    ring
  refine ⟨qA, hqA0, hqA_ev, fun k₁ k₂ ↦ ?_⟩
  let fB (k : Fin 5) : Polynomial K :=
    zeroFacePoly P x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k s))
      (fun m ↦ qA (k.succAbove m)) (fun m ↦ qB (k.succAbove m))
  let fA (k : Fin 5) : Polynomial K :=
    zeroFacePoly (pderiv top4V P) x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k s))
      (fun m ↦ qA (k.succAbove m)) (fun m ↦ qB (k.succAbove m))
  suffices hdiff : fB k₁ * fA k₂ - fB k₂ * fA k₁ = 0 from sub_eq_zero.mp hdiff
  have hqA_ne (j : Fin 5) : qA j ≠ 0 := fun h0 ↦
    hα j (by rw [← hqA0 j, h0, Polynomial.eval_zero])
  let badPoly : Polynomial K := Polynomial.X * ∏ j : Fin 5, qA j
  have hbad_ne : badPoly ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hqA_ne j)
  have hvan_at (ε : K) (hε : ε ≠ 0) (hqAε : ∀ j : Fin 5, (qA j).eval ε ≠ 0) :
      (fB k₁ * fA k₂ - fB k₂ * fA k₁).eval ε = 0 := by
    set Q := polyFn P
    have hQ : MultiAffine4 Q := multiAffine4_polyFn hMA
    set init := w3PerturbInit x₀ x₁ x₂ x₃ u ε
    have hlb (j : Fin 5) : eval init (lowerB4 Q j) = ε * (qB j).eval ε := by
      rw [eval_lowerB4 hQ]
      have hprof : lower4 init j = topProfile x₀ x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) 0 := by
        funext v
        by_cases hv : v = top4V
        · subst hv; simp [lower4, ext0, weight_insertNth_false_top4V_z j, topProfile_top4V]
        · exact lower4_w3PerturbInit_of_ne_top x₀ x₁ x₂ x₃ u ε j hv
      rw [hprof]
      change eval (topProfile x₀ x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) 0) P = _
      rw [← eval_topB, hqB_ev j ε]
    have hla (j : Fin 5) : eval init (lowerA4 Q j) = ε * (qA j).eval ε := by
      rw [eval_lowerA4 hQ, slope4]
      have hprof (c : K) : update (lower4 init j) top4V c =
          topProfile x₀ x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) c := by
        funext v
        by_cases hv : v = top4V
        · subst hv; simp [topProfile_top4V]
        · rw [update_of_ne hv, lower4_w3PerturbInit_of_ne_top x₀ x₁ x₂ x₃ u ε j hv]
          have hle := Cube.CountingCompletion.weight_le v
          have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv ((weight_eq_four_iff v).mp h4)
          unfold topProfile
          have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
          rcases hcases with h | h | h | h <;> simp [h]
      rw [hprof 1, hprof 0]
      change eval (topProfile x₀ x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) 1) P -
        eval (topProfile x₀ x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) 0) P = _
      rw [eval_topProfile_eq hMA, eval_topProfile_eq hMA, one_mul, zero_mul, zero_add, add_sub_cancel_right]
      exact hqA_ev j ε
    let prof (k : Fin 5) (v : Vertex 4) : K :=
      if Cube.weight v = 0 then x₁
      else if Cube.weight v = 1 then x₂
      else if Cube.weight v = 2 then x₃ + ε * u (faceW2Edge k (lagW2Idx v))
      else if Cube.weight v = 3 then -(qB (k.succAbove (lagW3Idx v))).eval ε / (qA (k.succAbove (lagW3Idx v))).eval ε
      else 0
    have hmatch (k : Fin 5) (v : Vertex 4) (hv : v ≠ top4V) :
        eval init (upperN4 Q 0 k v) = eval init (upperD4 Q 1 k v) * prof k v := by
      dsimp only [upperN4, upperD4]
      rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
      · have hws := weight_insertNth_true_eq_succ_z k v
        simp only [hw3, ↓reduceDIte, ↓reduceIte, map_one, one_mul, eval_X, init, w3PerturbInit]
        have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 := by omega
        rcases hcases with h | h | h
        · simp [hws, h, prof]
        · simp [hws, h, prof]
        · simp only [hws, h, show (2 + 1 : ℕ) ≠ 0 by decide, show (2 + 1 : ℕ) ≠ 1 by decide,
            show (2 + 1 : ℕ) ≠ 2 by decide, ↓reduceIte, prof,
            show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
          have hv2 : v = lagW2 (lagW2Idx v) := (lagW2_lagW2Idx h).symm
          congr 2; unfold faceW2Edge; congr 1; apply Subtype.ext; simp [← hv2]
      · have hws := weight_insertNth_true_eq_succ_z k v
        have hv3 : Cube.weight v = 3 := by omega
        have hv_eq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx hv3).symm
        have hmiss : missCoord (Fin.insertNth k true v) = k.succAbove (lagW3Idx v) := by
          conv_lhs => rw [hv_eq]
          exact missCoord_insertNth_true_lagW3_z k (lagW3Idx v)
        simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, map_neg, hlb, hla, hmiss, prof, hv3,
          show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
        have hqne : (qA (k.succAbove (lagW3Idx v))).eval ε ≠ 0 := hqAε _
        field_simp [hqne]
      · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv
    have hprodD_eq (k : Fin 5) :
        (∏ v ∈ Finset.univ.erase top4V, eval init (upperD4 Q 1 k v)) =
          ε ^ 4 * ∏ m : Fin 4, (qA (k.succAbove m)).eval ε := by
      have h1 : (∏ v ∈ Finset.univ.erase top4V, eval init (upperD4 Q 1 k v)) =
          ∏ v : Vertex 4, eval init (upperD4 Q 1 k v) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ top4V)]
        simp [upperD4_top4V']
      rw [h1, prod_vertex4_by_weight]
      have hbot : eval init (upperD4 Q 1 k bot4V) = 1 := by
        have hw : Cube.weight (Fin.insertNth k true bot4V) < 4 := by
          rw [weight_insertNth_true_eq_succ_z]; decide
        simp [upperD4, hw]
      have hw1 : ∏ v ∈ w1Set, eval init (upperD4 Q 1 k v) = 1 :=
        Finset.prod_eq_one fun v hv ↦ by
          have hwv : Cube.weight v = 1 := (Finset.mem_filter.mp hv).2
          have hw : Cube.weight (Fin.insertNth k true v) < 4 := by
            rw [weight_insertNth_true_eq_succ_z, hwv]; omega
          simp [upperD4, hw]
      have hw2 : ∏ s : Fin 6, eval init (upperD4 Q 1 k (lagW2 s)) = 1 :=
        Finset.prod_eq_one fun s _ ↦ by
          have hw : Cube.weight (Fin.insertNth k true (lagW2 s)) < 4 := by
            rw [weight_insertNth_true_eq_succ_z, weight_lagW2 s]; omega
          simp [upperD4, hw]
      have htop : eval init (upperD4 Q 1 k top4V) = 1 := by simp [upperD4_top4V']
      have hw3 : (∏ m : Fin 4, eval init (upperD4 Q 1 k (lagW3 m))) =
          ε ^ 4 * ∏ m : Fin 4, (qA (k.succAbove m)).eval ε := by
        have hstep : (∏ m : Fin 4, eval init (upperD4 Q 1 k (lagW3 m))) =
            ∏ m : Fin 4, (ε * (qA (k.succAbove m)).eval ε) :=
          Finset.prod_congr rfl fun m _ ↦ by
            have hw4 : Cube.weight (Fin.insertNth k true (lagW3 m)) = 4 := by
              rw [weight_insertNth_true_eq_succ_z, weight_lagW3 m]
            simp only [upperD4, hw4, lt_irrefl, ↓reduceIte,
              missCoord_insertNth_true_lagW3_z, hla]
        rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hbot, hw1, hw2, htop, hw3]; ring
    have hub_eq (k : Fin 5) : eval init (upperB4 Q k) = ε ^ 4 * (fB k).eval ε := by
      rw [upperB4, eval_homog4]
      have hsc := homog4_scaled hQ (n := fun v ↦ eval init (upperN4 Q 0 k v))
        (d := fun v ↦ eval init (upperD4 Q 1 k v)) (f := prof k) (fun v ↦ by
          by_cases hv : v = top4V
          · subst hv
            simp only [upperN4_top4V', upperD4_top4V', map_zero, map_one, prof,
              show Cube.weight top4V = 4 by decide, show (4 : ℕ) ≠ 0 by decide,
              show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
              ↓reduceIte, mul_zero]
          · exact hmatch k v hv)
      rw [hsc]
      have hdT : eval init (upperD4 Q 1 k top4V) = 1 := by simp [upperD4_top4V']
      have hpe : (∏ v : Vertex 4, eval init (upperD4 Q 1 k v)) =
          ∏ v ∈ Finset.univ.erase top4V, eval init (upperD4 Q 1 k v) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ top4V), hdT, one_mul]
      rw [hpe, hprodD_eq k]
      dsimp only [fB]
      rw [eval_zeroFacePoly hMA x₁ x₂ x₃ _ _ _ (fun m ↦ hqAε _)]
      change (ε ^ 4 * ∏ m : Fin 4, (qA (k.succAbove m)).eval ε) * eval (prof k) P = _
      ring
    have hua_eq (k : Fin 5) : eval init (upperA4 Q k) = ε ^ 4 * (fA k).eval ε := by
      rw [upperA4, eval_homog4]
      have hsc := homog4_slope4_of_scaled' hQ (n := fun v ↦ eval init (upperN4 Q 1 k v))
        (d := fun v ↦ eval init (upperD4 Q 0 k v)) (f := prof k)
        (by simp [upperN4_top4V']) (by simp [upperD4_top4V'])
        (fun v hv ↦ by
          rw [upperN4_of_ne_top4V' _ 1 0 k hv, upperD4_of_ne_top4V' _ 0 1 k hv]
          exact hmatch k v hv)
      rw [hsc]
      have hpe : (∏ v ∈ Finset.univ.erase top4V, eval init (upperD4 Q 0 k v)) =
          ∏ v ∈ Finset.univ.erase top4V, eval init (upperD4 Q 1 k v) :=
        Finset.prod_congr rfl fun v hv ↦
          congrArg (MvPolynomial.eval init) (upperD4_of_ne_top4V' Q 0 1 k (Finset.mem_erase.mp hv).1)
      rw [hpe, hprodD_eq k]
      have hsl : slope4 Q (prof k) = eval (prof k) (pderiv top4V P) := by
        unfold slope4 Q polyFn
        have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (prof k) 1
        linear_combination h1
      rw [hsl]
      dsimp only [fA]
      rw [eval_zeroFacePoly (fun v ↦ (degreeOf_pderiv_le' top4V v P).trans (hMA v)) x₁ x₂ x₃ _ _ _ (fun m ↦ hqAε _)]
      ring
    have hc0 : eval init (crossPoly4 Q k₁ k₂) = 0 := by rw [hcross k₁ k₂, map_zero]
    simp only [crossPoly4, map_sub, map_mul, hub_eq, hua_eq] at hc0
    have hfac : ε ^ 8 * ((fB k₁).eval ε * (fA k₂).eval ε - (fB k₂).eval ε * (fA k₁).eval ε) = 0 := by
      linear_combination hc0
    have hres := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 8 hε)
    simpa only [Polynomial.eval_sub, Polynomial.eval_mul] using hres
  by_contra hne
  have hinf : (Set.univ : Set K).Infinite := Set.infinite_univ
  have hsub : (Set.univ : Set K) ⊆
      ((badPoly.roots.toFinset ∪ (fB k₁ * fA k₂ - fB k₂ * fA k₁).roots.toFinset) : Finset K) := by
    intro ε _
    rw [Finset.mem_coe, Finset.mem_union]
    by_cases hb : badPoly.eval ε = 0
    · left; rw [Multiset.mem_toFinset, Polynomial.mem_roots hbad_ne, Polynomial.IsRoot.def]; exact hb
    · right
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      simp only [badPoly, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod] at hb
      have hε : ε ≠ 0 := left_ne_zero_of_mul hb
      have hqAε : ∀ j : Fin 5, (qA j).eval ε ≠ 0 := fun j ↦
        Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hb) j (Finset.mem_univ j)
      exact hvan_at ε hε hqAε
  exact hinf ((Finset.finite_toSet _).subset hsub)

/-- Leading-order cross-product extraction: if `F₁, F₂` vanish below `d₁` and `H₁, H₂` vanish
below `d₂` and `F₁ * H₂ = F₂ * H₁`, then `F₁.coeff d₁ * H₂.coeff d₂ = F₂.coeff d₁ * H₁.coeff d₂`. -/
theorem coeff_cross_of_vanish {F₁ F₂ H₁ H₂ : Polynomial K} (d₁ d₂ : ℕ)
    (hF₁ : ∀ j < d₁, F₁.coeff j = 0) (hF₂ : ∀ j < d₁, F₂.coeff j = 0)
    (hH₁ : ∀ j < d₂, H₁.coeff j = 0) (hH₂ : ∀ j < d₂, H₂.coeff j = 0)
    (heq : F₁ * H₂ = F₂ * H₁) :
    F₁.coeff d₁ * H₂.coeff d₂ = F₂.coeff d₁ * H₁.coeff d₂ := by
  have hmul (F H : Polynomial K) (hF : ∀ j < d₁, F.coeff j = 0) (hH : ∀ j < d₂, H.coeff j = 0) :
      (F * H).coeff (d₁ + d₂) = F.coeff d₁ * H.coeff d₂ := by
    rw [Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (d₁, d₂)]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : x.1 < d₁
      · rw [hF x.1 h1, zero_mul]
      · have h2 : x.2 < d₂ := by
          by_contra hge
          apply hne; ext <;> omega
        rw [hH x.2 h2, mul_zero]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : d₁ + d₂ = d₁ + d₂)) h
  have hc := congrArg (fun p : Polynomial K ↦ p.coeff (d₁ + d₂)) heq
  rw [hmul F₁ H₂ hF₁ hH₂, hmul F₂ H₁ hF₂ hH₁] at hc
  exact hc

/-- Next-order cross-product extraction when `F_i.coeff d₁ = c * H_i.coeff d₂`:
`(F₁.coeff (d₁ + 1) - c * H₁.coeff (d₂ + 1)) * H₂.coeff d₂ =`
`(F₂.coeff (d₁ + 1) - c * H₂.coeff (d₂ + 1)) * H₁.coeff d₂`! -/
theorem coeff_cross_next_of_prop {F₁ F₂ H₁ H₂ : Polynomial K} (d₁ d₂ : ℕ) (c : K)
    (hF₁ : ∀ j < d₁, F₁.coeff j = 0) (hF₂ : ∀ j < d₁, F₂.coeff j = 0)
    (hH₁ : ∀ j < d₂, H₁.coeff j = 0) (hH₂ : ∀ j < d₂, H₂.coeff j = 0)
    (hp₁ : F₁.coeff d₁ = c * H₁.coeff d₂) (hp₂ : F₂.coeff d₁ = c * H₂.coeff d₂)
    (heq : F₁ * H₂ = F₂ * H₁) :
    (F₁.coeff (d₁ + 1) - c * H₁.coeff (d₂ + 1)) * H₂.coeff d₂ =
    (F₂.coeff (d₁ + 1) - c * H₂.coeff (d₂ + 1)) * H₁.coeff d₂ := by
  have hmul (F H : Polynomial K) (hF : ∀ j < d₁, F.coeff j = 0) (hH : ∀ j < d₂, H.coeff j = 0) :
      (F * H).coeff (d₁ + d₂ + 1) =
        F.coeff d₁ * H.coeff (d₂ + 1) + F.coeff (d₁ + 1) * H.coeff d₂ := by
    rw [Polynomial.coeff_mul]
    have hsub : ({(d₁, d₂ + 1), (d₁ + 1, d₂)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal (d₁ + d₂ + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_antidiagonal]
      rcases hx with rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega)]
    · intro x hx hnot
      rw [Finset.mem_antidiagonal] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases h1 : x.1 < d₁
      · rw [hF x.1 h1, zero_mul]
      · by_cases h2 : x.2 < d₂
        · rw [hH x.2 h2, mul_zero]
        · exfalso
          have hcases : x.1 = d₁ ∨ x.1 = d₁ + 1 := by omega
          rcases hcases with hx1 | hx1
          · apply hnot.1; ext <;> omega
          · apply hnot.2; ext <;> omega
  have hc := congrArg (fun p : Polynomial K ↦ p.coeff (d₁ + d₂ + 1)) heq
  rw [hmul F₁ H₂ hF₁ hH₂, hmul F₂ H₁ hF₂ hH₁, hp₁, hp₂] at hc
  linear_combination hc

private theorem coeff_one_prod4 (f : Fin 4 → Polynomial K) :
    (∏ m : Fin 4, f m).coeff 1 =
      ∑ m : Fin 4, (f m).coeff 1 * ∏ m' ∈ Finset.univ.erase m, (f m').eval 0 := by
  have h1 : (∏ m : Fin 4, f m) = f 0 * (f 1 * (f 2 * f 3)) := by
    rw [Fin.prod_univ_four]; ring
  rw [h1, Fin.sum_univ_four]
  have e0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
  have e2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
  have e3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
  rw [e0, e1, e2, e3]
  have hmul1 (p q : Polynomial K) : (p * q).coeff 1 = p.eval 0 * q.coeff 1 + p.coeff 1 * q.eval 0 := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero]
  simp only [hmul1, Polynomial.eval_mul, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 3 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
    show (0 : Fin 4) ≠ 1 by decide, or_self, not_false_eq_true]
  ring

private theorem coeff_one_prod4_div (qA : Fin 4 → Polynomial K) (α : Fin 4 → K)
    (hα : ∀ m, α m ≠ 0) (hqA0 : ∀ m, (qA m).eval 0 = α m) :
    (∏ m : Fin 4, qA m).coeff 1 =
      (∏ m : Fin 4, α m) * ∑ m : Fin 4, (qA m).coeff 1 / α m := by
  rw [coeff_one_prod4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpr : (∏ m' : Fin 4, α m') = α m * ∏ m' ∈ Finset.univ.erase m, α m' :=
    (Finset.mul_prod_erase Finset.univ α (Finset.mem_univ m)).symm
  have hev : (∏ m' ∈ Finset.univ.erase m, (qA m').eval 0) = ∏ m' ∈ Finset.univ.erase m, α m' :=
    Finset.prod_congr rfl fun m' _ ↦ hqA0 m'
  rw [hpr, hev]
  field_simp [hα m]

private theorem coeff_two_split_core2 {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [Field R]
    (P_tot : Polynomial R) (deg : ι₁ → ι₂ → ℕ) (Rpol : ι₁ → ι₂ → Polynomial R)
    (hsum : P_tot = ∑ i : ι₁, ∑ j : ι₂, Polynomial.X ^ deg i j * Rpol i j)
    (h0 : ∀ i j, deg i j = 0 → Rpol i j = 0) :
    P_tot.coeff 2 =
      (∑ i : ι₁, ∑ j : ι₂, if deg i j = 2 then (Rpol i j).eval 0 else 0) +
      (∑ i : ι₁, ∑ j : ι₂, if deg i j = 1 then (Rpol i j).coeff 1 else 0) := by
  rw [hsum, Polynomial.finsetSum_coeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.finsetSum_coeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hd0 : deg i j = 0
  · rw [h0 i j hd0, mul_zero, Polynomial.coeff_zero, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  · by_cases hd1 : deg i j = 1
    · rw [ite_eq_right (by omega), ite_eq_left hd1, zero_add, hd1, Polynomial.coeff_X_pow_mul',
        ite_eq_left (by omega)]
    · by_cases hd2 : deg i j = 2
      · rw [ite_eq_left hd2, ite_eq_right (by omega), add_zero, hd2, Polynomial.coeff_X_pow_mul',
          ite_eq_left le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
      · rw [ite_eq_right hd2, ite_eq_right hd1, add_zero, Polynomial.coeff_X_pow_mul',
          ite_eq_right (by omega)]

private theorem coeff_three_split_core2 {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [Field R]
    (P_tot : Polynomial R) (deg : ι₁ → ι₂ → ℕ) (Rpol : ι₁ → ι₂ → Polynomial R)
    (hsum : P_tot = ∑ i : ι₁, ∑ j : ι₂, Polynomial.X ^ deg i j * Rpol i j)
    (h1 : ∀ i j, deg i j ≤ 1 → Rpol i j = 0) :
    P_tot.coeff 3 =
      (∑ i : ι₁, ∑ j : ι₂, if deg i j = 3 then (Rpol i j).eval 0 else 0) +
      (∑ i : ι₁, ∑ j : ι₂, if deg i j = 2 then (Rpol i j).coeff 1 else 0) := by
  rw [hsum, Polynomial.finsetSum_coeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.finsetSum_coeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hle1 : deg i j ≤ 1
  · rw [h1 i j hle1, mul_zero, Polynomial.coeff_zero, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  · by_cases hd2 : deg i j = 2
    · rw [ite_eq_right (by omega), ite_eq_left hd2, zero_add, hd2, Polynomial.coeff_X_pow_mul',
        ite_eq_left (by omega)]
    · by_cases hd3 : deg i j = 3
      · rw [ite_eq_left hd3, ite_eq_right (by omega), add_zero, hd3, Polynomial.coeff_X_pow_mul',
          ite_eq_left le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
      · rw [ite_eq_right hd3, ite_eq_right hd2, add_zero, Polynomial.coeff_X_pow_mul',
          ite_eq_right (by omega)]

private theorem zeroFacePoly_term_factor (c : K) (W : Finset (Fin 6)) (M : Finset (Fin 4))
    (u6 : Fin 6 → K) (qA : Fin 4 → Polynomial K) (β : Fin 4 → K) :
    Polynomial.C c * (∏ s ∈ W, Polynomial.C (u6 s) * Polynomial.X) *
      (∏ m : Fin 4, if m ∈ M then -(Polynomial.C (β m) * Polynomial.X) else qA m) =
    Polynomial.X ^ (W.card + M.card) *
      (Polynomial.C (c * ∏ s ∈ W, u6 s) * ∏ m : Fin 4, if m ∈ M then -Polynomial.C (β m) else qA m) := by
  have hW : (∏ s ∈ W, (Polynomial.C (u6 s) * Polynomial.X)) =
      Polynomial.C (∏ s ∈ W, u6 s) * Polynomial.X ^ W.card := by
    rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const]
  have hM : (∏ m : Fin 4, if m ∈ M then -(Polynomial.C (β m) * Polynomial.X) else qA m) =
      Polynomial.X ^ M.card * ∏ m : Fin 4, if m ∈ M then -Polynomial.C (β m) else qA m := by
    have h1 : (∏ m : Fin 4, if m ∈ M then -(Polynomial.C (β m) * Polynomial.X) else qA m) =
        ∏ m : Fin 4, (if m ∈ M then Polynomial.X else 1) * (if m ∈ M then -Polynomial.C (β m) else qA m) :=
      Finset.prod_congr rfl fun m _ ↦ by
        by_cases hm : m ∈ M
        · simp only [hm, ↓reduceIte]; ring
        · simp only [hm, ↓reduceIte, one_mul]
    have hXpow : (∏ m : Fin 4, if m ∈ M then (Polynomial.X : Polynomial K) else 1) =
        Polynomial.X ^ M.card := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.prod_const]
    rw [h1, Finset.prod_mul_distrib, hXpow]
  rw [hW, hM, pow_add, map_mul]
  set a1 : Polynomial K := Polynomial.C c
  set a2 : Polynomial K := Polynomial.C (∏ s ∈ W, u6 s)
  set a3 : Polynomial K := Polynomial.X ^ W.card
  set a4 : Polynomial K := Polynomial.X ^ M.card
  set a5 : Polynomial K := ∏ m : Fin 4, if m ∈ M then -Polynomial.C (β m) else qA m
  ring

/-- **Exact next-order (`coeff 2`) formula for `zeroFacePoly A` when `A` vanishes at `|W|+|M|=0`
and has `a' = 0` (`A(∅, {m}) = 0`)**:
`(zeroFacePoly A).coeff 2 = (∏ α) * faceG 2 A u6 r + (∑ s, A({s}, ∅) u6 s) * (∏ qA).coeff 1`! -/
theorem zeroFacePoly_coeff_two_of_linear_w2 {A : MvPolynomial (Vertex 4) K}
    (x₁ x₂ x₃ : K) (u6 : Fin 6 → K) (qA : Fin 4 → Polynomial K)
    (α β : Fin 4 → K) (hα : ∀ m, α m ≠ 0) (hqA0 : ∀ m, (qA m).eval 0 = α m)
    (hA0 : zeroTopCoeff A x₁ x₂ x₃ ∅ ∅ = 0)
    (hA1m : ∀ m : Fin 4, zeroTopCoeff A x₁ x₂ x₃ ∅ {m} = 0) :
    let qB : Fin 4 → Polynomial K := fun m ↦ Polynomial.C (β m) * Polynomial.X
    (zeroFacePoly A x₁ x₂ x₃ u6 qA qB).coeff 2 =
      (∏ m : Fin 4, α m) * faceG 2 (zeroTopCoeff A x₁ x₂ x₃) u6 (fun m ↦ -β m / α m) +
      (∑ s : Fin 6, zeroTopCoeff A x₁ x₂ x₃ {s} ∅ * u6 s) * (∏ m : Fin 4, qA m).coeff 1 := by
  dsimp only
  let qB : Fin 4 → Polynomial K := fun m ↦ Polynomial.C (β m) * Polynomial.X
  let deg : Finset (Fin 6) → Finset (Fin 4) → ℕ := fun W M ↦ W.card + M.card
  let Rpol : Finset (Fin 6) → Finset (Fin 4) → Polynomial K := fun W M ↦
    Polynomial.C (zeroTopCoeff A x₁ x₂ x₃ W M * ∏ s ∈ W, u6 s) *
      ∏ m : Fin 4, if m ∈ M then -Polynomial.C (β m) else qA m
  have hsum : zeroFacePoly A x₁ x₂ x₃ u6 qA qB =
      ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4), Polynomial.X ^ deg W M * Rpol W M := by
    unfold zeroFacePoly
    refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦
      zeroFacePoly_term_factor (zeroTopCoeff A x₁ x₂ x₃ W M) W M u6 qA β
  have hsp := coeff_two_split_core2 (zeroFacePoly A x₁ x₂ x₃ u6 qA qB) deg Rpol hsum (fun W M hp ↦ by
    dsimp only [deg] at hp
    have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
    have hM0 : M = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hW0 hM0; simp [Rpol, hA0])
  rw [hsp]
  congr 1
  · rw [faceG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    dsimp only [deg]
    by_cases h2 : W.card + M.card = 2
    · rw [ite_eq_left h2, ite_eq_left h2]
      dsimp only [Rpol]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hM0 : (∏ m : Fin 4, (if m ∈ M then -Polynomial.C (β m) else qA m).eval 0) =
          (∏ m : Fin 4, α m) * ∏ m ∈ M, (-β m / α m) := by
        rw [show (∏ m ∈ M, (-β m / α m)) = ∏ m : Fin 4, if m ∈ M then -β m / α m else 1 by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        by_cases hm : m ∈ M
        · simp only [hm, ↓reduceIte, Polynomial.eval_neg, Polynomial.eval_C]
          exact (mul_div_cancel₀ _ (hα m)).symm
        · simp only [hm, ↓reduceIte, hqA0 m, mul_one]
      rw [hM0]; ring
    · rw [ite_eq_right h2, ite_eq_right h2, mul_zero]
  · rw [Finset.sum_mul]
    have hfilt : (Finset.univ.image (fun s : Fin 6 ↦ ({s} : Finset (Fin 6)))) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hfilt]
    · rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single (∅ : Finset (Fin 4))]
      · dsimp only [deg, Rpol]
        simp only [Finset.card_singleton, Finset.card_empty, add_zero, ↓reduceIte,
          Finset.prod_singleton, Finset.notMem_empty, Polynomial.coeff_C_mul]
      · intro M _ hM
        have hMne : M.card ≠ 0 := fun h0 ↦ hM (Finset.card_eq_zero.mp h0)
        dsimp only [deg]
        rw [ite_eq_right (by simp; omega)]
      · intro h; exact absurd (Finset.mem_univ ∅) h
    · intro W _ hnot
      refine Finset.sum_eq_zero fun M _ ↦ ?_
      dsimp only [deg]
      by_cases h1 : W.card + M.card = 1
      · rw [ite_eq_left h1]
        have hW0 : W.card = 0 := by
          by_contra hne
          have hW1 : W.card = 1 := by omega
          obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hW1
          exact hnot (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)
        have hW_eq : W = ∅ := Finset.card_eq_zero.mp hW0
        have hM1 : M.card = 1 := by omega
        obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM1
        subst hW_eq
        simp [Rpol, hA1m m]
      · rw [ite_eq_right h1]

/-- **Exact next-order (`coeff 3`) formula for `zeroFacePoly Q` when `Q` vanishes for `|W|+|M| ≤ 1`
AND has `Q₃₃ = 0` (`∀ M, M.card = 2 → Q(∅, M) = 0`)**. -/
theorem zeroFacePoly_coeff_three_of_vanish_le1_Q33 {Q : MvPolynomial (Vertex 4) K}
    (x₁ x₂ x₃ : K) (u6 : Fin 6 → K) (qA : Fin 4 → Polynomial K)
    (α β : Fin 4 → K) (hα : ∀ m, α m ≠ 0) (hqA0 : ∀ m, (qA m).eval 0 = α m)
    (hvan1 : ∀ W M, W.card + M.card ≤ 1 → zeroTopCoeff Q x₁ x₂ x₃ W M = 0)
    (hQ33 : ∀ M : Finset (Fin 4), M.card = 2 → zeroTopCoeff Q x₁ x₂ x₃ ∅ M = 0) :
    let qB : Fin 4 → Polynomial K := fun m ↦ Polynomial.C (β m) * Polynomial.X
    let r : Fin 4 → K := fun m ↦ -β m / α m
    (zeroFacePoly Q x₁ x₂ x₃ u6 qA qB).coeff 3 =
      (∏ m : Fin 4, α m) * faceG 3 (zeroTopCoeff Q x₁ x₂ x₃) u6 r +
      faceG 2 (zeroTopCoeff Q x₁ x₂ x₃) u6 r * (∏ m : Fin 4, qA m).coeff 1 -
      (∏ m : Fin 4, α m) * ∑ s : Fin 6, ∑ m : Fin 4,
        zeroTopCoeff Q x₁ x₂ x₃ {s} {m} * u6 s * r m * ((qA m).coeff 1 / α m) := by
  dsimp only
  let qB : Fin 4 → Polynomial K := fun m ↦ Polynomial.C (β m) * Polynomial.X
  let r : Fin 4 → K := fun m ↦ -β m / α m
  let deg : Finset (Fin 6) → Finset (Fin 4) → ℕ := fun W M ↦ W.card + M.card
  let Rpol : Finset (Fin 6) → Finset (Fin 4) → Polynomial K := fun W M ↦
    Polynomial.C (zeroTopCoeff Q x₁ x₂ x₃ W M * ∏ s ∈ W, u6 s) *
      ∏ m : Fin 4, if m ∈ M then -Polynomial.C (β m) else qA m
  have hsum : zeroFacePoly Q x₁ x₂ x₃ u6 qA qB =
      ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4), Polynomial.X ^ deg W M * Rpol W M := by
    unfold zeroFacePoly
    refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦
      zeroFacePoly_term_factor (zeroTopCoeff Q x₁ x₂ x₃ W M) W M u6 qA β
  have hsp := coeff_three_split_core2 (zeroFacePoly Q x₁ x₂ x₃ u6 qA qB) deg Rpol hsum (fun W M hp ↦ by
    dsimp only [deg] at hp
    simp [Rpol, hvan1 W M hp])
  have hpart3 : (∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4), if deg W M = 3 then (Rpol W M).eval 0 else 0) =
      (∏ m : Fin 4, α m) * faceG 3 (zeroTopCoeff Q x₁ x₂ x₃) u6 r := by
    rw [faceG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    dsimp only [deg]
    by_cases h3 : W.card + M.card = 3
    · rw [ite_eq_left h3, ite_eq_left h3]
      dsimp only [Rpol]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hM0 : (∏ m : Fin 4, (if m ∈ M then -Polynomial.C (β m) else qA m).eval 0) =
          (∏ m : Fin 4, α m) * ∏ m ∈ M, r m := by
        rw [show (∏ m ∈ M, r m) = ∏ m : Fin 4, if m ∈ M then r m else 1 by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        by_cases hm : m ∈ M
        · simp only [hm, ↓reduceIte, Polynomial.eval_neg, Polynomial.eval_C, r]
          exact (mul_div_cancel₀ _ (hα m)).symm
        · simp only [hm, ↓reduceIte, hqA0 m, mul_one]
      rw [hM0]; ring
    · rw [ite_eq_right h3, ite_eq_right h3, mul_zero]
  have hpart2 : (∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4), if deg W M = 2 then (Rpol W M).coeff 1 else 0) =
      faceG 2 (zeroTopCoeff Q x₁ x₂ x₃) u6 r * (∏ m : Fin 4, qA m).coeff 1 -
      (∏ m : Fin 4, α m) * ∑ s : Fin 6, ∑ m : Fin 4,
        zeroTopCoeff Q x₁ x₂ x₃ {s} {m} * u6 s * r m * ((qA m).coeff 1 / α m) := by
    have hcoeff_single (m : Fin 4) :
        (∏ j : Fin 4, if j ∈ ({m} : Finset (Fin 4)) then -Polynomial.C (β j) else qA j).coeff 1 =
          r m * (∏ j : Fin 4, qA j).coeff 1 -
            (∏ j : Fin 4, α j) * r m * ((qA m).coeff 1 / α m) := by
      rw [coeff_one_prod4, coeff_one_prod4_div qA α hα hqA0]
      have hterm_m : ∀ j : Fin 4,
          (if j ∈ ({m} : Finset (Fin 4)) then -Polynomial.C (β j) else qA j).coeff 1 *
            (∏ j' ∈ Finset.univ.erase j,
              (if j' ∈ ({m} : Finset (Fin 4)) then -Polynomial.C (β j') else qA j').eval 0) =
          if j = m then 0 else (∏ k : Fin 4, α k) * r m * ((qA j).coeff 1 / α j) := by
        intro j
        by_cases hjm : j = m
        · subst hjm
          simp only [Finset.mem_singleton, ↓reduceIte, Polynomial.coeff_neg, Polynomial.coeff_C,
            show (1 : ℕ) ≠ 0 by decide, neg_zero, zero_mul]
        · simp only [Finset.mem_singleton, hjm, ↓reduceIte]
          have hmem : m ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjm, Finset.mem_univ m⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase j) _ hmem]
          simp only [↓reduceIte, Polynomial.eval_neg, Polynomial.eval_C]
          have hrest : (∏ j' ∈ (Finset.univ.erase j).erase m,
              (if j' = m then -Polynomial.C (β j') else qA j').eval 0) =
              ∏ j' ∈ (Finset.univ.erase j).erase m, α j' :=
            Finset.prod_congr rfl fun j' hj' ↦ by
              have hne : j' ≠ m := (Finset.mem_erase.mp hj').1
              simp [hne, hqA0 j']
          rw [hrest]
          have hprod_all : (∏ k : Fin 4, α k) =
              α j * (α m * ∏ j' ∈ (Finset.univ.erase j).erase m, α j') := by
            rw [← Finset.mul_prod_erase Finset.univ α (Finset.mem_univ j),
              ← Finset.mul_prod_erase (Finset.univ.erase j) α hmem]
          rw [hprod_all]; dsimp only [r]
          field_simp [hα j, hα m]
      simp_rw [hterm_m]
      have hsub_sum : (∑ j : Fin 4, if j = m then (0 : K) else (∏ k : Fin 4, α k) * r m * ((qA j).coeff 1 / α j)) =
          (∑ j : Fin 4, (∏ k : Fin 4, α k) * r m * ((qA j).coeff 1 / α j)) -
            (∏ k : Fin 4, α k) * r m * ((qA m).coeff 1 / α m) := by
        conv_lhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
        conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
        simp only [↓reduceIte, zero_add]
        have hcon : (∑ x ∈ Finset.univ.erase m, if x = m then (0 : K) else (∏ k : Fin 4, α k) * r m * ((qA x).coeff 1 / α x)) =
            ∑ x ∈ Finset.univ.erase m, (∏ k : Fin 4, α k) * r m * ((qA x).coeff 1 / α x) :=
          Finset.sum_congr rfl fun x hx ↦ by rw [ite_eq_right (Finset.mem_erase.mp hx).1]
        rw [hcon]; ring
      rw [hsub_sum, ← Finset.mul_sum]; ring
    have hrhs_eq : faceG 2 (zeroTopCoeff Q x₁ x₂ x₃) u6 r * (∏ m : Fin 4, qA m).coeff 1 -
        (∏ m : Fin 4, α m) * ∑ s : Fin 6, ∑ m : Fin 4,
          zeroTopCoeff Q x₁ x₂ x₃ {s} {m} * u6 s * r m * ((qA m).coeff 1 / α m) =
        ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
          if W.card + M.card = 2 then
            (zeroTopCoeff Q x₁ x₂ x₃ W M * (∏ s ∈ W, u6 s) * (∏ m ∈ M, r m)) * (∏ m : Fin 4, qA m).coeff 1 -
            (if W.card = 1 ∧ M.card = 1 then
              (∏ m : Fin 4, α m) * zeroTopCoeff Q x₁ x₂ x₃ W M * (∏ s ∈ W, u6 s) *
                (∏ m ∈ M, r m * ((qA m).coeff 1 / α m))
             else 0)
          else 0 := by
      have hterm2 : (∏ m : Fin 4, α m) * ∑ s : Fin 6, ∑ m : Fin 4,
          zeroTopCoeff Q x₁ x₂ x₃ {s} {m} * u6 s * r m * ((qA m).coeff 1 / α m) =
          ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
            if W.card + M.card = 2 then
              if W.card = 1 ∧ M.card = 1 then
                (∏ m : Fin 4, α m) * zeroTopCoeff Q x₁ x₂ x₃ W M * (∏ s ∈ W, u6 s) *
                  (∏ m ∈ M, r m * ((qA m).coeff 1 / α m))
              else 0
            else 0 := by
        rw [Finset.mul_sum]
        have hWsub : (Finset.univ.image (fun s : Fin 6 ↦ ({s} : Finset (Fin 6)))) ⊆ Finset.univ :=
          Finset.subset_univ _
        symm
        rw [← Finset.sum_subset hWsub]
        · rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]
          have hMsub : (Finset.univ.image (fun m : Fin 4 ↦ ({m} : Finset (Fin 4)))) ⊆ Finset.univ :=
            Finset.subset_univ _
          rw [← Finset.sum_subset hMsub]
          · rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            simp only [Finset.card_singleton, show (1 : ℕ) + 1 = 2 by decide, ↓reduceIte, and_self,
              Finset.prod_singleton]
            ring
          · intro M _ hnot
            by_cases hM1 : M.card = 1
            · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM1
              exact absurd (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩) hnot
            · simp [hM1]
        · intro W _ hnot
          refine Finset.sum_eq_zero fun M _ ↦ ?_
          by_cases hW1 : W.card = 1
          · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hW1
            exact absurd (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩) hnot
          · simp [hW1]
      rw [hterm2, faceG, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun W _ ↦ ?_
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      by_cases h2 : W.card + M.card = 2
      · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h2, zero_mul, sub_zero]
    rw [hrhs_eq]
    refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
    dsimp only [deg]
    by_cases h2 : W.card + M.card = 2
    · rw [ite_eq_left h2, ite_eq_left h2]
      have hcases : (W.card = 2 ∧ M.card = 0) ∨ (W.card = 1 ∧ M.card = 1) ∨ (W.card = 0 ∧ M.card = 2) := by omega
      rcases hcases with ⟨hW2, hM0⟩ | ⟨hW1, hM1⟩ | ⟨hW0, hM2⟩
      · have hMe : M = ∅ := Finset.card_eq_zero.mp hM0
        subst hMe
        simp only [Rpol, Finset.notMem_empty, ↓reduceIte, Polynomial.coeff_C_mul, Finset.prod_empty,
          mul_one, show ¬(W.card = 1 ∧ (0 : ℕ) = 1) by omega, Finset.card_empty, sub_zero]
      · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hW1
        obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM1
        simp only [Rpol, Polynomial.coeff_C_mul, hcoeff_single m, Finset.card_singleton,
          and_self, ↓reduceIte, Finset.prod_singleton]
        ring
      · have hWe : W = ∅ := Finset.card_eq_zero.mp hW0
        subst hWe
        have hc0 : zeroTopCoeff Q x₁ x₂ x₃ ∅ M = 0 := hQ33 M hM2
        simp [Rpol, hc0]
    · rw [ite_eq_right h2, ite_eq_right h2]
  rw [hsp, hpart3, hpart2]; ring

theorem faceW2Edge_injective (k : Fin 5) : Function.Injective (faceW2Edge k) := by
  intro a b h; revert k a b h; decide

/-- **Non-proportionality of weight-2 linear forms on faces `0` and `4`**:
For ANY nonzero `c : Fin 6 → K`, the two linear polynomials `∑ s, c s * X (faceW2Edge 0 s)` and
`∑ s, c s * X (faceW2Edge 4 s)` in `MvPolynomial Edge5 K` are linearly independent! -/
theorem w2Linear_not_proportional_0_4 {c : Fin 6 → K} (hc : ∃ s : Fin 6, c s ≠ 0) (μ : K) :
    (∑ s : Fin 6, C (c s) * X (faceW2Edge 0 s) : MvPolynomial Edge5 K) ≠
      C μ * (∑ s : Fin 6, C (c s) * X (faceW2Edge 4 s)) := by
  intro heq
  have hcoeff (e : Edge5) :
      (∑ s : Fin 6, if faceW2Edge 0 s = e then c s else 0) =
      μ * (∑ s : Fin 6, if faceW2Edge 4 s = e then c s else 0) := by
    have h := congrArg (MvPolynomial.eval (fun e' : Edge5 ↦ if e' = e then (1 : K) else 0)) heq
    simp only [map_sum, map_mul, eval_C, eval_X, mul_ite, mul_one, mul_zero] at h
    exact h
  have h0_eq_02 : ∀ s : Fin 6, faceW2Edge 0 s = faceW2Edge 0 2 ↔ s = 2 := by decide
  have h4_ne_02 : ∀ s : Fin 6, faceW2Edge 4 s ≠ faceW2Edge 0 2 := by decide
  have h0_eq_04 : ∀ s : Fin 6, faceW2Edge 0 s = faceW2Edge 0 4 ↔ s = 4 := by decide
  have h4_ne_04 : ∀ s : Fin 6, faceW2Edge 4 s ≠ faceW2Edge 0 4 := by decide
  have h0_eq_05 : ∀ s : Fin 6, faceW2Edge 0 s = faceW2Edge 0 5 ↔ s = 5 := by decide
  have h4_ne_05 : ∀ s : Fin 6, faceW2Edge 4 s ≠ faceW2Edge 0 5 := by decide
  have h0_eq_00 : ∀ s : Fin 6, faceW2Edge 0 s = faceW2Edge 0 0 ↔ s = 0 := by decide
  have h4_eq_00 : ∀ s : Fin 6, faceW2Edge 4 s = faceW2Edge 0 0 ↔ s = 3 := by decide
  have h0_eq_01 : ∀ s : Fin 6, faceW2Edge 0 s = faceW2Edge 0 1 ↔ s = 1 := by decide
  have h4_eq_01 : ∀ s : Fin 6, faceW2Edge 4 s = faceW2Edge 0 1 ↔ s = 4 := by decide
  have h0_eq_03 : ∀ s : Fin 6, faceW2Edge 0 s = faceW2Edge 0 3 ↔ s = 3 := by decide
  have h4_eq_03 : ∀ s : Fin 6, faceW2Edge 4 s = faceW2Edge 0 3 ↔ s = 5 := by decide
  have hc2 : c 2 = 0 := by
    have h := hcoeff (faceW2Edge 0 2); simpa [h0_eq_02, h4_ne_02] using h
  have hc4 : c 4 = 0 := by
    have h := hcoeff (faceW2Edge 0 4); simpa [h0_eq_04, h4_ne_04] using h
  have hc5 : c 5 = 0 := by
    have h := hcoeff (faceW2Edge 0 5); simpa [h0_eq_05, h4_ne_05] using h
  have hc3 : c 3 = 0 := by
    have h := hcoeff (faceW2Edge 0 3); simpa [h0_eq_03, h4_eq_03, hc5] using h
  have hc1 : c 1 = 0 := by
    have h := hcoeff (faceW2Edge 0 1); simpa [h0_eq_01, h4_eq_01, hc4] using h
  have hc0 : c 0 = 0 := by
    have h := hcoeff (faceW2Edge 0 0); simpa [h0_eq_00, h4_eq_00, hc3] using h
  obtain ⟨s, hs⟩ := hc
  fin_cases s <;> exact hs (by assumption)

/-- If two weight-2 linear forms satisfy `L₁(u_0) L₂(u_4) = L₁(u_4) L₂(u_0)` with `L₂ ≢ 0`,
then `∃ λ : K, ∀ s : Fin 6, c₁ s = λ * c₂ s`! -/
theorem w2Linear_proportional_of_cross [Infinite K] {c₁ c₂ : Fin 6 → K}
    (hc₂ : ∃ s : Fin 6, c₂ s ≠ 0)
    (hcross :
      (∑ s : Fin 6, C (c₁ s) * X (faceW2Edge 0 s) : MvPolynomial Edge5 K) *
        (∑ s : Fin 6, C (c₂ s) * X (faceW2Edge 4 s)) =
      (∑ s : Fin 6, C (c₁ s) * X (faceW2Edge 4 s)) *
        (∑ s : Fin 6, C (c₂ s) * X (faceW2Edge 0 s))) :
    ∃ lam : K, ∀ s : Fin 6, c₁ s = lam * c₂ s := by
  classical
  let L₁ (k : Fin 5) : MvPolynomial Edge5 K := ∑ s : Fin 6, C (c₁ s) * X (faceW2Edge k s)
  let L₂ (k : Fin 5) : MvPolynomial Edge5 K := ∑ s : Fin 6, C (c₂ s) * X (faceW2Edge k s)
  have hL₂_ne (k : Fin 5) : L₂ k ≠ 0 := by
    obtain ⟨s₀, hs₀⟩ := hc₂
    intro h0
    have h := congrArg (MvPolynomial.eval (fun e : Edge5 ↦ if e = faceW2Edge k s₀ then (1 : K) else 0)) h0
    simp only [L₂, map_sum, map_mul, eval_C, eval_X, map_zero, mul_ite, mul_one, mul_zero] at h
    have hinj : ∀ s : Fin 6, faceW2Edge k s = faceW2Edge k s₀ ↔ s = s₀ := fun s ↦
      ⟨fun he ↦ faceW2Edge_injective k he, fun he ↦ he ▸ rfl⟩
    simp only [hinj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact hs₀ h
  have hex_u : ∃ u : Edge5 → K, eval u (L₂ 0) = 0 ∧ eval u (L₂ 4) ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨s₀, hs₀⟩ := hc₂
    have hc₂' : ∃ s : Fin 6, c₂ s ≠ 0 := ⟨s₀, hs₀⟩
    let e₀ := faceW2Edge 0 s₀
    have he0_val : eval (fun e' ↦ if e' = e₀ then (1 : K) else 0) (L₂ 0) = c₂ s₀ := by
      simp only [L₂, map_sum, map_mul, eval_C, eval_X, mul_ite, mul_one, mul_zero]
      have hinj : ∀ s : Fin 6, faceW2Edge 0 s = e₀ ↔ s = s₀ := fun s ↦
        ⟨fun he ↦ faceW2Edge_injective 0 he, fun he ↦ he ▸ rfl⟩
      simp [hinj]
    let μ : K := eval (fun e' ↦ if e' = e₀ then (1 : K) else 0) (L₂ 4) / c₂ s₀
    have hL4_eq : L₂ 4 = C μ * L₂ 0 := by
      have hdiff_zero (e : Edge5) :
          eval (fun e' ↦ if e' = e then (1 : K) else 0) (L₂ 4) =
          μ * eval (fun e' ↦ if e' = e then (1 : K) else 0) (L₂ 0) := by
        let α := eval (fun e' ↦ if e' = e then (1 : K) else 0) (L₂ 0)
        let u : Edge5 → K := fun e' ↦
          (if e' = e then (1 : K) else 0) - (α / c₂ s₀) * (if e' = e₀ then 1 else 0)
        have hlin (k : Fin 5) : eval u (L₂ k) =
            eval (fun e' ↦ if e' = e then (1 : K) else 0) (L₂ k) -
            (α / c₂ s₀) * eval (fun e' ↦ if e' = e₀ then (1 : K) else 0) (L₂ k) := by
          simp only [L₂, map_sum, map_mul, eval_C, eval_X, u, mul_sub, Finset.sum_sub_distrib,
            Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun s _ ↦ by ring
        have hu0 : eval u (L₂ 0) = 0 := by
          rw [hlin 0, he0_val]; dsimp only [α]; field_simp [hs₀]; ring
        have hu4 : eval u (L₂ 4) = 0 := hall u hu0
        rw [hlin 4] at hu4
        dsimp only [μ, α]
        have h1 : eval (fun e' ↦ if e' = e then (1 : K) else 0) (L₂ 4) =
            (eval (fun e' ↦ if e' = e then (1 : K) else 0) (L₂ 0) / c₂ s₀) *
            eval (fun e' ↦ if e' = e₀ then (1 : K) else 0) (L₂ 4) := sub_eq_zero.mp hu4
        rw [h1]; ring
      have hrepr (k : Fin 5) :
          L₂ k = ∑ e : Edge5, C (eval (fun e' ↦ if e' = e then (1 : K) else 0) (L₂ k)) * X e := by
        have hsub : Finset.univ.image (faceW2Edge k) ⊆ Finset.univ := Finset.subset_univ _
        symm; rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image (fun a _ b _ h ↦ faceW2Edge_injective k h)]
          unfold L₂
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          congr 2
          simp only [map_sum, map_mul, eval_C, eval_X, mul_ite, mul_one, mul_zero]
          have hinj : ∀ t : Fin 6, faceW2Edge k t = faceW2Edge k s ↔ t = s := fun t ↦
            ⟨fun he ↦ faceW2Edge_injective k he, fun he ↦ he ▸ rfl⟩
          simp [hinj]
        · intro e _ hnot
          have h0 : eval (fun e' ↦ if e' = e then (1 : K) else 0) (L₂ k) = 0 := by
            simp only [L₂, map_sum, map_mul, eval_C, eval_X, mul_ite, mul_one, mul_zero]
            refine Finset.sum_eq_zero fun s _ ↦ ?_
            have hne : faceW2Edge k s ≠ e := fun he ↦ hnot (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, he⟩)
            simp [hne]
          rw [h0, map_zero, zero_mul]
      rw [hrepr 4, hrepr 0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hdiff_zero e, map_mul, mul_assoc]
    have hμ_ne : μ ≠ 0 := fun h0 ↦ hL₂_ne 4 (by rw [hL4_eq, h0, map_zero, zero_mul])
    apply w2Linear_not_proportional_0_4 hc₂' μ⁻¹
    change L₂ 0 = C μ⁻¹ * L₂ 4
    rw [hL4_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hμ_ne, map_one, one_mul]
  obtain ⟨u₀, hu₀0, hu₀4⟩ := hex_u
  let lam : K := eval u₀ (L₁ 4) / eval u₀ (L₂ 4)
  have hu₀_L10 : eval u₀ (L₁ 0) = 0 := by
    have hev := congrArg (MvPolynomial.eval u₀) hcross
    simp only [map_mul] at hev
    change eval u₀ (L₁ 0) * eval u₀ (L₂ 4) = eval u₀ (L₁ 4) * eval u₀ (L₂ 0) at hev
    rw [hu₀0, mul_zero] at hev
    exact (mul_eq_zero.mp hev).resolve_right hu₀4
  have hL1_eq (v : Edge5 → K) : eval v (L₁ 0) = lam * eval v (L₂ 0) := by
    let p : Polynomial K :=
      (Polynomial.C (MvPolynomial.eval v (L₁ 0)) * Polynomial.X) *
        (Polynomial.C (MvPolynomial.eval u₀ (L₂ 4)) + Polynomial.C (MvPolynomial.eval v (L₂ 4)) * Polynomial.X) -
      (Polynomial.C (MvPolynomial.eval u₀ (L₁ 4)) + Polynomial.C (MvPolynomial.eval v (L₁ 4)) * Polynomial.X) *
        (Polynomial.C (MvPolynomial.eval v (L₂ 0)) * Polynomial.X)
    have hp_eval (t : K) : p.eval t = 0 := by
      have hev := congrArg (MvPolynomial.eval (fun e ↦ u₀ e + t * v e)) hcross
      simp only [map_mul] at hev
      have hlin (c : Fin 6 → K) (k : Fin 5) :
          eval (fun e ↦ u₀ e + t * v e) (∑ s : Fin 6, C (c s) * X (faceW2Edge k s)) =
            eval u₀ (∑ s : Fin 6, C (c s) * X (faceW2Edge k s)) +
            t * eval v (∑ s : Fin 6, C (c s) * X (faceW2Edge k s)) := by
        simp only [map_sum, map_mul, eval_C, eval_X, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun s _ ↦ by ring
      change eval (fun e ↦ u₀ e + t * v e) (L₁ 0) * eval (fun e ↦ u₀ e + t * v e) (L₂ 4) =
        eval (fun e ↦ u₀ e + t * v e) (L₁ 4) * eval (fun e ↦ u₀ e + t * v e) (L₂ 0) at hev
      rw [hlin c₁ 0, hlin c₂ 4, hlin c₁ 4, hlin c₂ 0, hu₀_L10, hu₀0, zero_add, zero_add] at hev
      simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X]
      linear_combination hev
    have hp0 : p = 0 := by
      by_contra hne
      have hinf : (Set.univ : Set K).Infinite := Set.infinite_univ
      have hsub : (Set.univ : Set K) ⊆ (p.roots.toFinset : Set K) := fun t _ ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        exact hp_eval t
      exact hinf ((p.roots.toFinset.finite_toSet).subset hsub)
    have hc1 := congrArg (fun q : Polynomial K ↦ q.coeff 1) hp0
    have hp_rew : p = Polynomial.C (MvPolynomial.eval v (L₁ 0) * MvPolynomial.eval u₀ (L₂ 4) -
          MvPolynomial.eval u₀ (L₁ 4) * MvPolynomial.eval v (L₂ 0)) * Polynomial.X +
        Polynomial.C (MvPolynomial.eval v (L₁ 0) * MvPolynomial.eval v (L₂ 4) -
          MvPolynomial.eval v (L₁ 4) * MvPolynomial.eval v (L₂ 0)) * Polynomial.X ^ 2 := by
      dsimp only [p]; simp only [map_sub, map_mul]; ring
    rw [hp_rew, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, ite_eq_left (rfl : (1 : ℕ) = 1), ite_eq_right (show (1 : ℕ) ≠ 2 by decide),
      mul_zero, add_zero, Polynomial.coeff_zero] at hc1
    dsimp only [lam]
    have hmul : eval v (L₁ 0) * eval u₀ (L₂ 4) = eval u₀ (L₁ 4) * eval v (L₂ 0) := sub_eq_zero.mp hc1
    field_simp [hu₀4]
    linear_combination hmul
  refine ⟨lam, fun s ↦ ?_⟩
  have h := hL1_eq (fun e ↦ if e = faceW2Edge 0 s then 1 else 0)
  have hev (c : Fin 6 → K) :
      eval (fun e ↦ if e = faceW2Edge 0 s then (1 : K) else 0)
        (∑ t : Fin 6, C (c t) * X (faceW2Edge 0 t)) = c s := by
    simp only [map_sum, map_mul, eval_C, eval_X, mul_ite, mul_one, mul_zero]
    have hinj : ∀ t : Fin 6, faceW2Edge 0 t = faceW2Edge 0 s ↔ t = s := fun t ↦
      ⟨fun he ↦ faceW2Edge_injective 0 he, fun he ↦ he ▸ rfl⟩
    simp [hinj]
  simpa [L₁, L₂, hev] using h

end FiveCubeZeroCross

end IntegrableSystems.BHCC.GlobalO1LevelIdeal
