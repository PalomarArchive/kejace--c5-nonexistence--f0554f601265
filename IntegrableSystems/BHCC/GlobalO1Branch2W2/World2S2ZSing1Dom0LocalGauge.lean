/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1Dom0Bridge

/-! Diagonal changes of coordinates for the local `Sing {1}` problem. -/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1Dom0Local

open MvPolynomial Matrix IntegrableSystems.Cube
open IntegrableSystems.BHCC IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.Quadric IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1LevelInf
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1W01Cancel
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1Dom0Bridge
open IntegrableSystems.BHCC.RegCascade

variable {K : Type*} [Field K]

/-- A diagonal coordinate change with every scale nonzero. -/
def diagonalChange {n : ℕ} (s : Fin n → K) (hs : ∀ i, s i ≠ 0) :
    MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K :=
  AlgEquiv.ofAlgHom
    (aeval fun i ↦ C (s i) * X i)
    (aeval fun i ↦ C ((s i)⁻¹) * X i)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_mul, aeval_C, algebraMap_eq]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hs i), map_one, one_mul])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_mul, aeval_C, algebraMap_eq]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hs i), map_one, one_mul])

theorem diagonalChange_apply {n : ℕ} (s : Fin n → K) (hs : ∀ i, s i ≠ 0)
    (P : MvPolynomial (Fin n) K) :
    diagonalChange s hs P = aeval (fun i ↦ C (s i) * X i) P := rfl

/-- Recenter an upper polynomial and then apply the target diagonal gauge. -/
def centeredChange (u s : Fin 7 → K) (hs : ∀ i, s i ≠ 0) :
    MvPolynomial (Fin 7) K ≃ₐ[K] MvPolynomial (Fin 7) K :=
  (d0Shift u).trans (diagonalChange s hs)

theorem eval_centeredChange (u s v : Fin 7 → K) (hs : ∀ i, s i ≠ 0)
    (P : MvPolynomial (Fin 7) K) :
    eval v (centeredChange u s hs P) = eval (fun i ↦ s i * v i + u i) P := by
  change eval v (aeval (fun i ↦ C (s i) * X i) (d0Shift u P)) = _
  rw [eval_aeval_eq, eval_d0Shift]
  congr 2
  funext i
  simp

theorem centeredChange_eq_aeval (u s : Fin 7 → K) (hs : ∀ i, s i ≠ 0)
    (P : MvPolynomial (Fin 7) K) :
    centeredChange u s hs P = aeval (fun i ↦ C (s i) * X i + C (u i)) P := by
  change aeval (fun i ↦ C (s i) * X i) (aeval (fun i ↦ X i + C (u i)) P) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  apply congrArg (fun f : Fin 7 → MvPolynomial (Fin 7) K ↦ aeval f P)
  funext i
  simp

/-- Separate affine changes cannot increase any individual degree. -/
theorem degreeOf_affine_aeval {n : ℕ} (u s : Fin n → K)
    (P : MvPolynomial (Fin n) K) (i : Fin n) :
    (aeval (fun j ↦ C (s j) * X j + C (u j)) P).degreeOf i ≤ P.degreeOf i := by
  classical
  let f : Fin n → MvPolynomial (Fin n) K := fun j ↦ C (s j) * X j + C (u j)
  have hf (j : Fin n) : (f j).degreeOf i ≤ if i = j then 1 else 0 := by
    refine (degreeOf_add_le i _ _).trans ?_
    refine max_le ?_ ?_
    · exact (degreeOf_C_mul_le _ _ _).trans (le_of_eq (degreeOf_X i j))
    · simp
  have hprod (d : Fin n →₀ ℕ) : (d.prod fun j e ↦ f j ^ e).degreeOf i ≤ d i := by
    rw [Finsupp.prod]
    refine (degreeOf_prod_le i _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ d.support, d j * (if i = j then 1 else 0) :=
        Finset.sum_le_sum fun j _ ↦
          (degreeOf_pow_le i (f j) (d j)).trans (Nat.mul_le_mul_left _ (hf j))
      _ ≤ d i := by
        simp only [mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [Ne.symm hji]
        · intro hi
          simp [Finsupp.notMem_support_iff.mp hi]
  change (aeval f P).degreeOf i ≤ _
  conv_lhs => rw [P.as_sum, map_sum]
  refine (degreeOf_sum_le i P.support _).trans (Finset.sup_le fun d hd ↦ ?_)
  rw [aeval_monomial, algebraMap_eq]
  exact (degreeOf_C_mul_le _ _ _).trans ((hprod d).trans (le_degreeOf_of_mem_support i hd))

theorem multiaffine_centeredChange {A : MvPolynomial (Fin 7) K}
    (hMA : IsMultiaffine A) (u s : Fin 7 → K) (hs : ∀ i, s i ≠ 0) :
    IsMultiaffine (centeredChange u s hs A) := by
  intro i
  rw [centeredChange_eq_aeval]
  exact (degreeOf_affine_aeval u s A i).trans (hMA i)

/-- Pointwise failure of proportionality gives independence of the polynomial pair. -/
theorem independent_of_not_proportional {Q : MvPolynomial (Vertex 4) K}
    {x : Fin 4 → K} (hnot : ¬ ProportionalAt Q x) :
    ∀ a b : K, (a ≠ 0 ∨ b ≠ 0) →
      C a * upA7 Q x + C b * upB7 Q x ≠ 0 := by
  change ¬ (∀ v₁ v₂ : Fin 7 → K, _ = 0) at hnot
  push Not at hnot
  obtain ⟨v₁, v₂, hdet⟩ := hnot
  intro a b hab heq
  have h₁ := congrArg (eval v₁) heq
  have h₂ := congrArg (eval v₂) heq
  simp only [map_add, map_mul, eval_C, map_zero] at h₁ h₂
  apply hdet
  rcases hab with ha | hb
  · apply mul_left_cancel₀ ha
    linear_combination eval v₂ (upB7 Q x) * h₁ - eval v₁ (upB7 Q x) * h₂
  · apply mul_left_cancel₀ hb
    linear_combination eval v₁ (upA7 Q x) * h₂ - eval v₂ (upA7 Q x) * h₁

/-- Independence survives any invertible algebraic change of coordinates. -/
theorem independent_change {A B : MvPolynomial (Fin 7) K}
    (hAB : ∀ a b : K, (a ≠ 0 ∨ b ≠ 0) → C a * A + C b * B ≠ 0)
    (e : MvPolynomial (Fin 7) K ≃ₐ[K] MvPolynomial (Fin 7) K) :
    ∀ a b : K, (a ≠ 0 ∨ b ≠ 0) → C a * e A + C b * e B ≠ 0 := by
  intro a b hab heq
  apply hAB a b hab
  apply e.injective
  simpa only [map_add, map_mul, map_zero, ← algebraMap_eq, e.commutes] using heq

/-- The source substitution acts coefficientwise on formal series. -/
def sourceChange (a b : K) : Ser (Fin 11) K →ₐ[K] Ser (Fin 11) K :=
  PowerSeries.mapAlgHom (aeval fun j : Fin 11 ↦ C (sourceScale a b j) * X j)

/-- Evaluation commutes with the simultaneous source and target gauge. -/
theorem aeval_diagonal_gauge {a b g : K} (ha : a ≠ 0) (hb : b ≠ 0) (hg : g ≠ 0)
    (Ψ : Fin 4 → Fin 7 → Ser (Fin 11) K) (c : Fin 4) (P : MvPolynomial (Fin 7) K) :
    aeval (gaugeFaceSer a b g Ψ c)
        (diagonalChange (targetScale a b g) (targetScale_ne_zero ha hb hg) P) =
      sourceChange a b (aeval (Ψ c) P) := by
  have hcomp : (aeval (gaugeFaceSer a b g Ψ c)).comp
      (diagonalChange (targetScale a b g) (targetScale_ne_zero ha hb hg)).toAlgHom =
      (sourceChange a b).comp (aeval (Ψ c)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, diagonalChange_apply,
      aeval_X, map_mul, aeval_C]
    rw [IsScalarTower.algebraMap_apply K (D0Ring K) (Ser (Fin 11) K),
      PowerSeries.algebraMap_eq, MvPolynomial.algebraMap_eq, gaugeFaceSer]
    rw [← mul_assoc, ← map_mul, ← map_mul,
      mul_inv_cancel₀ (targetScale_ne_zero ha hb hg i), map_one, map_one, one_mul]
    rfl
  exact AlgHom.congr_fun hcomp P

/-- Coprime reduction preserves independence and the separate degree bounds. -/
theorem exists_reduced_pair {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hnot : ¬ ProportionalAt Q x) :
    ∃ d A B : MvPolynomial (Fin 7) K,
      d ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧
      upA7 Q x = d * A ∧ upB7 Q x = d * B ∧ IsRelPrime A B ∧
      IsMultiaffine A ∧ IsMultiaffine B ∧
      (∀ a b : K, (a ≠ 0 ∨ b ≠ 0) → C a * A + C b * B ≠ 0) := by
  have hIndep := independent_of_not_proportional hnot
  have hA : upA7 Q x ≠ 0 := by
    simpa using hIndep 1 0 (Or.inl one_ne_zero)
  have hB : upB7 Q x ≠ 0 := by
    simpa using hIndep 0 1 (Or.inr one_ne_zero)
  obtain ⟨d, A, B, hd, hAne, hAd, hBd, hcop⟩ :=
    exists_coprime_factor (upA7 Q x) (upB7 Q x) hA
  have hBne : B ≠ 0 := fun hz ↦ hB (by rw [hBd, hz, mul_zero])
  refine ⟨d, A, B, hd, hAne, hBne, hAd, hBd, (fun r hrA hrB ↦ hcop r hrA hrB),
    (fun i ↦ ?_), (fun i ↦ ?_), ?_⟩
  · have hle := degreeOf_upA7_le_one hMA x i
    rw [hAd, degreeOf_mul_eq hd hAne] at hle
    omega
  · have hle := degreeOf_upB7_le_one hMA x i
    rw [hBd, degreeOf_mul_eq hd hBne] at hle
    omega
  · intro a b hab heq
    apply hIndep a b hab
    rw [hAd, hBd]
    linear_combination d * heq

/-- The upper-polynomial expansion uses `uUp`, followed by the target gauge. -/
theorem aeval_centered_gauge [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0)
    {a b g : K} (ha : a ≠ 0) (hb : b ≠ 0) (hg : g ≠ 0)
    (c : Fin 4) (P : MvPolynomial (Fin 7) K) :
    aeval (R := K) (gaugeFaceSer a b g (d0FaceSer (Q := Q) (x := x) hMA hΔ hα hA hg1) c)
        (centeredChange (uUp Q x) (targetScale a b g) (targetScale_ne_zero ha hb hg) P) =
      sourceChange a b (d0SrcToSer hMA hΔ hα hA hg1 (d0UpLoc Q x c P)) := by
  rw [centeredChange, AlgEquiv.trans_apply, aeval_diagonal_gauge ha hb hg,
    d0SrcToSer_d0UpLoc]

/-- Shared multipliers for the gauged reduced pair on every non-dead face. -/
theorem exists_gauged_multiplier [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hC : Consistent5 (polyFn Q)) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hg1 : normG Q x 1 ≠ 0)
    {d A B : MvPolynomial (Fin 7) K} (hcop : IsRelPrime A B)
    (hAd : upA7 Q x = d * A) (hBd : upB7 Q x = d * B)
    {a b g : K} (ha : a ≠ 0) (hb : b ≠ 0) (hg : g ≠ 0)
    (c : Fin 4) (hnd : aeval (d0UpCoord Q x c) d ≠ 0)
    (hnd0 : aeval (d0UpCoord Q x 0) d ≠ 0) :
    ∃ U : Ser (Fin 11) K,
      aeval (R := K) (gaugeFaceSer a b g (d0FaceSer (Q := Q) (x := x) hMA hΔ hα hA hg1) c)
          (centeredChange (uUp Q x) (targetScale a b g) (targetScale_ne_zero ha hb hg) A) =
        U * aeval (R := K) (gaugeFaceSer a b g (d0FaceSer (Q := Q) (x := x) hMA hΔ hα hA hg1) 0)
          (centeredChange (uUp Q x) (targetScale a b g) (targetScale_ne_zero ha hb hg) A) ∧
      aeval (R := K) (gaugeFaceSer a b g (d0FaceSer (Q := Q) (x := x) hMA hΔ hα hA hg1) c)
          (centeredChange (uUp Q x) (targetScale a b g) (targetScale_ne_zero ha hb hg) B) =
        U * aeval (R := K) (gaugeFaceSer a b g (d0FaceSer (Q := Q) (x := x) hMA hΔ hα hA hg1) 0)
          (centeredChange (uUp Q x) (targetScale a b g) (targetScale_ne_zero ha hb hg) B) := by
  obtain ⟨u, huA, huB⟩ := d0_factor_of_nondead hMA hC hΔ hα hA hg1
    hcop hAd hBd c hnd hnd0
  refine ⟨sourceChange a b (d0SrcToSer hMA hΔ hα hA hg1 u), ?_, ?_⟩
  · simp only [aeval_centered_gauge hMA hΔ hα hA hg1 ha hb hg]
    rw [huA, map_mul, map_mul]
  · simp only [aeval_centered_gauge hMA hΔ hα hA hg1 ha hb hg]
    rw [huB, map_mul, map_mul]

/-- The induced scales in the seven lower coordinates. -/
def lowerScale (a b : K) (i : Fin 7) : K :=
  if i = 0 then 1 else if i.val < 4 then a else b

theorem sourceScale_lowVarIdx (a b : K) (m : Fin 4) (i : Fin 7) :
    sourceScale a b (lowVarIdx m i) = lowerScale a b i := by
  fin_cases m <;> fin_cases i <;> rfl

/-- The lower Hessian under the source gauge and the lag target scale. -/
def gaugeHessian (a b g : K) (H : Fin 7 → Fin 7 → K) (i j : Fin 7) : K :=
  (g * b)⁻¹ * lowerScale a b i * lowerScale a b j * H i j

theorem gaugeHessian_symm (a b g : K) {H : Fin 7 → Fin 7 → K}
    (hSym : ∀ i j, H i j = H j i) (i j : Fin 7) :
    gaugeHessian a b g H i j = gaugeHessian a b g H j i := by
  unfold gaugeHessian
  rw [hSym i j]
  ring

theorem gaugeHessian_mixed_zero_iff (a : K) {b g : K} (hb : b ≠ 0) (hg : g ≠ 0)
    (H : Fin 7 → Fin 7 → K) :
    (gaugeHessian a b g H 4 5 = 0 ∧ gaugeHessian a b g H 4 6 = 0 ∧
      gaugeHessian a b g H 5 6 = 0) ↔
      (H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0) := by
  simp [gaugeHessian, lowerScale, hb, hg, mul_eq_zero]

/-- Exact transport of the quadratic lower-face forms. -/
theorem lowerQuad_gauge (a b g : K) (H : Fin 7 → Fin 7 → K) (m : Fin 4) :
    C ((g * b)⁻¹) *
      aeval (fun j : Fin 11 ↦ C (sourceScale a b j) * X j) (lowerQuad H m) =
        lowerQuad (gaugeHessian a b g H) m := by
  unfold lowerQuad
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  · simp only [hij, ite_true, map_mul, aeval_C, aeval_X, algebraMap_eq,
      sourceScale_lowVarIdx, gaugeHessian]
    ring
  · by_cases heq : i = j
    · subst j
      simp only [lt_irrefl, ite_false, ite_true, map_mul, map_pow, aeval_C, aeval_X,
        algebraMap_eq, sourceScale_lowVarIdx, gaugeHessian, div_eq_mul_inv]
      ring
    · simp only [hij, heq, ite_false, map_zero, mul_zero]

/-- The transported quadratic form is exactly the upper quadratic jet. -/
theorem coeff_two_gaugeFaceSer (a b g : K)
    {Ψ : Fin 4 → Fin 7 → Ser (Fin 11) K} {H : Fin 7 → Fin 7 → K}
    (h2 : ∀ c i, PowerSeries.coeff 2 (Ψ c i) = upperQuad H c i)
    (c : Fin 4) (i : Fin 7) :
    PowerSeries.coeff 2 (gaugeFaceSer a b g Ψ c i) =
      upperQuad (gaugeHessian a b g H) c i := by
  rw [gaugeFaceSer, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, h2]
  fin_cases i
  · simp [upperQuad]
  · simp [upperQuad]
  · simp [upperQuad]
  · simp [upperQuad]
  · exact lowerQuad_gauge a b g H (upSolveFace c 0)
  · exact lowerQuad_gauge a b g H (upSolveFace c 1)
  · exact lowerQuad_gauge a b g H (upSolveFace c 2)

/-- The first lag coordinate is the same lower solution on faces 2, 3 and 4,
so all of its higher Taylor coefficients agree on those faces. -/
theorem d0FaceSer_lag_one_shared [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) {c d : Fin 4} (hc : c ≠ 0) (hd : d ≠ 0) :
    d0FaceSer hMA hΔ hα hA hg1 c 4 = d0FaceSer hMA hΔ hα hA hg1 d 4 := by
  have hface (e : Fin 4) (he : e ≠ 0) : upSolveFace e 0 = 0 := by
    fin_cases e
    · exact (he rfl).elim
    · rfl
    · rfl
    · rfl
  have hloc : d0UpLoc Q x c (X 4) = d0UpLoc Q x d (X 4) := by
    simp only [d0UpLoc, aeval_X]
    change algebraMap (D0Ring K) (D0SrcLoc Q x)
        (-rename (lowVarIdx (upSolveFace c 0)) (lowB7 Q x)) *
          regularInv (d0Src_lowA7_isUnit Q x (upSolveFace c 0)) =
      algebraMap (D0Ring K) (D0SrcLoc Q x)
        (-rename (lowVarIdx (upSolveFace d 0)) (lowB7 Q x)) *
          regularInv (d0Src_lowA7_isUnit Q x (upSolveFace d 0))
    rw [hface c hc, hface d hd]
  rw [d0FaceSer, d0FaceSer, hloc]

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1Dom0Local
