/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CorePivot

/-!
# Canonical squarefree homogeneous bases in six variables
-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open Matrix MvPolynomial
variable {K : Type*} [Field K]

def rawBits1 : Fin 6 → Fin 6 → Fin 2 :=
  ![![1,0,0,0,0,0],
    ![0,1,0,0,0,0],
    ![0,0,1,0,0,0],
    ![0,0,0,1,0,0],
    ![0,0,0,0,1,0],
    ![0,0,0,0,0,1]]

private theorem rawBits1_injective : Function.Injective rawBits1 := by decide
private theorem rawBits1_covers : ∀ b : Fin 6 → Fin 2,
    (∑ i, (b i).val) = 1 → ∃ k : Fin 6, rawBits1 k = b := by decide

def rawExponent1 (k : Fin 6) : Fin 6 →₀ ℕ :=
  ∑ i : Fin 6, Finsupp.single i (rawBits1 k i).val

private theorem rawExponent1_apply (k : Fin 6) (i : Fin 6) :
    rawExponent1 k i = (rawBits1 k i).val := by
  simp [rawExponent1, Finsupp.single_apply]

private theorem rawExponent1_injective : Function.Injective rawExponent1 := by
  intro k l h
  apply rawBits1_injective
  funext i
  apply Fin.ext
  simpa only [rawExponent1_apply] using congrArg (fun e : Fin 6 →₀ ℕ ↦ e i) h

/-- A squarefree degree-1 support exponent is in the finite canonical list. -/
private theorem exponent1_covers {P : MvPolynomial (Fin 6) K}
    (hP : P.IsHomogeneous 1) (hma : ∀ i, P.degreeOf i ≤ 1)
    {d : Fin 6 →₀ ℕ} (hc : P.coeff d ≠ 0) : ∃ k, d = rawExponent1 k := by
  have hd (i : Fin 6) : d i ≤ 1 :=
    (le_degreeOf_of_mem_support i (mem_support_iff.mpr hc)).trans (hma i)
  let b : Fin 6 → Fin 2 := fun i ↦ ⟨d i, by have := hd i; omega⟩
  have hdeg : d.degree = 1 := by rw [Finsupp.degree_eq_weight_one]; exact hP hc
  have hsum : (∑ i, (b i).val) = 1 := by simpa [b, Finsupp.degree_eq_sum] using hdeg
  obtain ⟨k,hk⟩ := rawBits1_covers b hsum
  refine ⟨k, ?_⟩
  ext i
  rw [rawExponent1_apply]
  simpa [b] using congrArg Fin.val (congrFun hk i).symm

def rawPolynomial1 (a : Fin 6 → K) : MvPolynomial (Fin 6) K :=
  ∑ k, monomial (rawExponent1 k) (a k)

/-- Canonical expansion of every multiaffine homogeneous degree-1 polynomial. -/
theorem rawPolynomial1_expansion {P : MvPolynomial (Fin 6) K}
    (hP : P.IsHomogeneous 1) (hma : ∀ i, P.degreeOf i ≤ 1) :
    P = rawPolynomial1 (fun k ↦ P.coeff (rawExponent1 k)) := by
  classical
  ext d
  by_cases hc : P.coeff d = 0
  · rw [hc]
    simp only [rawPolynomial1, coeff_sum]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : rawExponent1 k = d
    · simp [coeff_monomial, hk, hc]
    · simp [coeff_monomial, hk]
  · obtain ⟨k,rfl⟩ := exponent1_covers hP hma hc
    simp [rawPolynomial1, coeff_sum, coeff_monomial, rawExponent1_injective.eq_iff]

def rawBits2 : Fin 15 → Fin 6 → Fin 2 :=
  ![![1,1,0,0,0,0],
    ![1,0,1,0,0,0],
    ![1,0,0,1,0,0],
    ![1,0,0,0,1,0],
    ![1,0,0,0,0,1],
    ![0,1,1,0,0,0],
    ![0,1,0,1,0,0],
    ![0,1,0,0,1,0],
    ![0,1,0,0,0,1],
    ![0,0,1,1,0,0],
    ![0,0,1,0,1,0],
    ![0,0,1,0,0,1],
    ![0,0,0,1,1,0],
    ![0,0,0,1,0,1],
    ![0,0,0,0,1,1]]

private theorem rawBits2_injective : Function.Injective rawBits2 := by decide
private theorem rawBits2_covers : ∀ b : Fin 6 → Fin 2,
    (∑ i, (b i).val) = 2 → ∃ k : Fin 15, rawBits2 k = b := by decide

def rawExponent2 (k : Fin 15) : Fin 6 →₀ ℕ :=
  ∑ i : Fin 6, Finsupp.single i (rawBits2 k i).val

private theorem rawExponent2_apply (k : Fin 15) (i : Fin 6) :
    rawExponent2 k i = (rawBits2 k i).val := by
  simp [rawExponent2, Finsupp.single_apply]

private theorem rawExponent2_injective : Function.Injective rawExponent2 := by
  intro k l h
  apply rawBits2_injective
  funext i
  apply Fin.ext
  simpa only [rawExponent2_apply] using congrArg (fun e : Fin 6 →₀ ℕ ↦ e i) h

/-- A squarefree degree-2 support exponent is in the finite canonical list. -/
private theorem exponent2_covers {P : MvPolynomial (Fin 6) K}
    (hP : P.IsHomogeneous 2) (hma : ∀ i, P.degreeOf i ≤ 1)
    {d : Fin 6 →₀ ℕ} (hc : P.coeff d ≠ 0) : ∃ k, d = rawExponent2 k := by
  have hd (i : Fin 6) : d i ≤ 1 :=
    (le_degreeOf_of_mem_support i (mem_support_iff.mpr hc)).trans (hma i)
  let b : Fin 6 → Fin 2 := fun i ↦ ⟨d i, by have := hd i; omega⟩
  have hdeg : d.degree = 2 := by rw [Finsupp.degree_eq_weight_one]; exact hP hc
  have hsum : (∑ i, (b i).val) = 2 := by simpa [b, Finsupp.degree_eq_sum] using hdeg
  obtain ⟨k,hk⟩ := rawBits2_covers b hsum
  refine ⟨k, ?_⟩
  ext i
  rw [rawExponent2_apply]
  simpa [b] using congrArg Fin.val (congrFun hk i).symm

def rawPolynomial2 (a : Fin 15 → K) : MvPolynomial (Fin 6) K :=
  ∑ k, monomial (rawExponent2 k) (a k)

/-- Canonical expansion of every multiaffine homogeneous degree-2 polynomial. -/
theorem rawPolynomial2_expansion {P : MvPolynomial (Fin 6) K}
    (hP : P.IsHomogeneous 2) (hma : ∀ i, P.degreeOf i ≤ 1) :
    P = rawPolynomial2 (fun k ↦ P.coeff (rawExponent2 k)) := by
  classical
  ext d
  by_cases hc : P.coeff d = 0
  · rw [hc]
    simp only [rawPolynomial2, coeff_sum]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : rawExponent2 k = d
    · simp [coeff_monomial, hk, hc]
    · simp [coeff_monomial, hk]
  · obtain ⟨k,rfl⟩ := exponent2_covers hP hma hc
    simp [rawPolynomial2, coeff_sum, coeff_monomial, rawExponent2_injective.eq_iff]

def rawBits3 : Fin 20 → Fin 6 → Fin 2 :=
  ![![1,1,1,0,0,0],
    ![1,1,0,1,0,0],
    ![1,1,0,0,1,0],
    ![1,1,0,0,0,1],
    ![1,0,1,1,0,0],
    ![1,0,1,0,1,0],
    ![1,0,1,0,0,1],
    ![1,0,0,1,1,0],
    ![1,0,0,1,0,1],
    ![1,0,0,0,1,1],
    ![0,1,1,1,0,0],
    ![0,1,1,0,1,0],
    ![0,1,1,0,0,1],
    ![0,1,0,1,1,0],
    ![0,1,0,1,0,1],
    ![0,1,0,0,1,1],
    ![0,0,1,1,1,0],
    ![0,0,1,1,0,1],
    ![0,0,1,0,1,1],
    ![0,0,0,1,1,1]]

private theorem rawBits3_injective : Function.Injective rawBits3 := by decide
private theorem rawBits3_covers : ∀ b : Fin 6 → Fin 2,
    (∑ i, (b i).val) = 3 → ∃ k : Fin 20, rawBits3 k = b := by decide

def rawExponent3 (k : Fin 20) : Fin 6 →₀ ℕ :=
  ∑ i : Fin 6, Finsupp.single i (rawBits3 k i).val

private theorem rawExponent3_apply (k : Fin 20) (i : Fin 6) :
    rawExponent3 k i = (rawBits3 k i).val := by
  simp [rawExponent3, Finsupp.single_apply]

private theorem rawExponent3_injective : Function.Injective rawExponent3 := by
  intro k l h
  apply rawBits3_injective
  funext i
  apply Fin.ext
  simpa only [rawExponent3_apply] using congrArg (fun e : Fin 6 →₀ ℕ ↦ e i) h

/-- A squarefree degree-3 support exponent is in the finite canonical list. -/
private theorem exponent3_covers {P : MvPolynomial (Fin 6) K}
    (hP : P.IsHomogeneous 3) (hma : ∀ i, P.degreeOf i ≤ 1)
    {d : Fin 6 →₀ ℕ} (hc : P.coeff d ≠ 0) : ∃ k, d = rawExponent3 k := by
  have hd (i : Fin 6) : d i ≤ 1 :=
    (le_degreeOf_of_mem_support i (mem_support_iff.mpr hc)).trans (hma i)
  let b : Fin 6 → Fin 2 := fun i ↦ ⟨d i, by have := hd i; omega⟩
  have hdeg : d.degree = 3 := by rw [Finsupp.degree_eq_weight_one]; exact hP hc
  have hsum : (∑ i, (b i).val) = 3 := by simpa [b, Finsupp.degree_eq_sum] using hdeg
  obtain ⟨k,hk⟩ := rawBits3_covers b hsum
  refine ⟨k, ?_⟩
  ext i
  rw [rawExponent3_apply]
  simpa [b] using congrArg Fin.val (congrFun hk i).symm

def rawPolynomial3 (a : Fin 20 → K) : MvPolynomial (Fin 6) K :=
  ∑ k, monomial (rawExponent3 k) (a k)

/-- Canonical expansion of every multiaffine homogeneous degree-3 polynomial. -/
theorem rawPolynomial3_expansion {P : MvPolynomial (Fin 6) K}
    (hP : P.IsHomogeneous 3) (hma : ∀ i, P.degreeOf i ≤ 1) :
    P = rawPolynomial3 (fun k ↦ P.coeff (rawExponent3 k)) := by
  classical
  ext d
  by_cases hc : P.coeff d = 0
  · rw [hc]
    simp only [rawPolynomial3, coeff_sum]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : rawExponent3 k = d
    · simp [coeff_monomial, hk, hc]
    · simp [coeff_monomial, hk]
  · obtain ⟨k,rfl⟩ := exponent3_covers hP hma hc
    simp [rawPolynomial3, coeff_sum, coeff_monomial, rawExponent3_injective.eq_iff]

def rawBits4 : Fin 15 → Fin 6 → Fin 2 :=
  ![![1,1,1,1,0,0],
    ![1,1,1,0,1,0],
    ![1,1,1,0,0,1],
    ![1,1,0,1,1,0],
    ![1,1,0,1,0,1],
    ![1,1,0,0,1,1],
    ![1,0,1,1,1,0],
    ![1,0,1,1,0,1],
    ![1,0,1,0,1,1],
    ![1,0,0,1,1,1],
    ![0,1,1,1,1,0],
    ![0,1,1,1,0,1],
    ![0,1,1,0,1,1],
    ![0,1,0,1,1,1],
    ![0,0,1,1,1,1]]

private theorem rawBits4_injective : Function.Injective rawBits4 := by decide
private theorem rawBits4_covers : ∀ b : Fin 6 → Fin 2,
    (∑ i, (b i).val) = 4 → ∃ k : Fin 15, rawBits4 k = b := by decide

def rawExponent4 (k : Fin 15) : Fin 6 →₀ ℕ :=
  ∑ i : Fin 6, Finsupp.single i (rawBits4 k i).val

private theorem rawExponent4_apply (k : Fin 15) (i : Fin 6) :
    rawExponent4 k i = (rawBits4 k i).val := by
  simp [rawExponent4, Finsupp.single_apply]

private theorem rawExponent4_injective : Function.Injective rawExponent4 := by
  intro k l h
  apply rawBits4_injective
  funext i
  apply Fin.ext
  simpa only [rawExponent4_apply] using congrArg (fun e : Fin 6 →₀ ℕ ↦ e i) h

/-- A squarefree degree-4 support exponent is in the finite canonical list. -/
private theorem exponent4_covers {P : MvPolynomial (Fin 6) K}
    (hP : P.IsHomogeneous 4) (hma : ∀ i, P.degreeOf i ≤ 1)
    {d : Fin 6 →₀ ℕ} (hc : P.coeff d ≠ 0) : ∃ k, d = rawExponent4 k := by
  have hd (i : Fin 6) : d i ≤ 1 :=
    (le_degreeOf_of_mem_support i (mem_support_iff.mpr hc)).trans (hma i)
  let b : Fin 6 → Fin 2 := fun i ↦ ⟨d i, by have := hd i; omega⟩
  have hdeg : d.degree = 4 := by rw [Finsupp.degree_eq_weight_one]; exact hP hc
  have hsum : (∑ i, (b i).val) = 4 := by simpa [b, Finsupp.degree_eq_sum] using hdeg
  obtain ⟨k,hk⟩ := rawBits4_covers b hsum
  refine ⟨k, ?_⟩
  ext i
  rw [rawExponent4_apply]
  simpa [b] using congrArg Fin.val (congrFun hk i).symm

def rawPolynomial4 (a : Fin 15 → K) : MvPolynomial (Fin 6) K :=
  ∑ k, monomial (rawExponent4 k) (a k)

/-- Canonical expansion of every multiaffine homogeneous degree-4 polynomial. -/
theorem rawPolynomial4_expansion {P : MvPolynomial (Fin 6) K}
    (hP : P.IsHomogeneous 4) (hma : ∀ i, P.degreeOf i ≤ 1) :
    P = rawPolynomial4 (fun k ↦ P.coeff (rawExponent4 k)) := by
  classical
  ext d
  by_cases hc : P.coeff d = 0
  · rw [hc]
    simp only [rawPolynomial4, coeff_sum]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : rawExponent4 k = d
    · simp [coeff_monomial, hk, hc]
    · simp [coeff_monomial, hk]
  · obtain ⟨k,rfl⟩ := exponent4_covers hP hma hc
    simp [rawPolynomial4, coeff_sum, coeff_monomial, rawExponent4_injective.eq_iff]

def rawBits5 : Fin 6 → Fin 6 → Fin 2 :=
  ![![1,1,1,1,1,0],
    ![1,1,1,1,0,1],
    ![1,1,1,0,1,1],
    ![1,1,0,1,1,1],
    ![1,0,1,1,1,1],
    ![0,1,1,1,1,1]]

private theorem rawBits5_injective : Function.Injective rawBits5 := by decide
private theorem rawBits5_covers : ∀ b : Fin 6 → Fin 2,
    (∑ i, (b i).val) = 5 → ∃ k : Fin 6, rawBits5 k = b := by decide

def rawExponent5 (k : Fin 6) : Fin 6 →₀ ℕ :=
  ∑ i : Fin 6, Finsupp.single i (rawBits5 k i).val

private theorem rawExponent5_apply (k : Fin 6) (i : Fin 6) :
    rawExponent5 k i = (rawBits5 k i).val := by
  simp [rawExponent5, Finsupp.single_apply]

private theorem rawExponent5_injective : Function.Injective rawExponent5 := by
  intro k l h
  apply rawBits5_injective
  funext i
  apply Fin.ext
  simpa only [rawExponent5_apply] using congrArg (fun e : Fin 6 →₀ ℕ ↦ e i) h

/-- A squarefree degree-5 support exponent is in the finite canonical list. -/
private theorem exponent5_covers {P : MvPolynomial (Fin 6) K}
    (hP : P.IsHomogeneous 5) (hma : ∀ i, P.degreeOf i ≤ 1)
    {d : Fin 6 →₀ ℕ} (hc : P.coeff d ≠ 0) : ∃ k, d = rawExponent5 k := by
  have hd (i : Fin 6) : d i ≤ 1 :=
    (le_degreeOf_of_mem_support i (mem_support_iff.mpr hc)).trans (hma i)
  let b : Fin 6 → Fin 2 := fun i ↦ ⟨d i, by have := hd i; omega⟩
  have hdeg : d.degree = 5 := by rw [Finsupp.degree_eq_weight_one]; exact hP hc
  have hsum : (∑ i, (b i).val) = 5 := by simpa [b, Finsupp.degree_eq_sum] using hdeg
  obtain ⟨k,hk⟩ := rawBits5_covers b hsum
  refine ⟨k, ?_⟩
  ext i
  rw [rawExponent5_apply]
  simpa [b] using congrArg Fin.val (congrFun hk i).symm

def rawPolynomial5 (a : Fin 6 → K) : MvPolynomial (Fin 6) K :=
  ∑ k, monomial (rawExponent5 k) (a k)

/-- Canonical expansion of every multiaffine homogeneous degree-5 polynomial. -/
theorem rawPolynomial5_expansion {P : MvPolynomial (Fin 6) K}
    (hP : P.IsHomogeneous 5) (hma : ∀ i, P.degreeOf i ≤ 1) :
    P = rawPolynomial5 (fun k ↦ P.coeff (rawExponent5 k)) := by
  classical
  ext d
  by_cases hc : P.coeff d = 0
  · rw [hc]
    simp only [rawPolynomial5, coeff_sum]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : rawExponent5 k = d
    · simp [coeff_monomial, hk, hc]
    · simp [coeff_monomial, hk]
  · obtain ⟨k,rfl⟩ := exponent5_covers hP hma hc
    simp [rawPolynomial5, coeff_sum, coeff_monomial, rawExponent5_injective.eq_iff]


#print axioms rawPolynomial1_expansion
#print axioms rawPolynomial2_expansion
#print axioms rawPolynomial3_expansion
#print axioms rawPolynomial4_expansion
#print axioms rawPolynomial5_expansion
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
