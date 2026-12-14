module

public import IntegrableSystems.BHCC.FibreEscape
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Bilinear coefficient minors from a common tangent field

The coefficient order is `(xy, x, y, 1)`, matching `FibreEscape.edgeCoeffs`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.BilinearRank

open MvPolynomial Matrix

variable {K : Type*} [Field K]

/-- The polynomial represented by the four edge-section coefficients. -/
noncomputable def bilinearPoly (c : Fin 4 → K) : MvPolynomial (Fin 2) K :=
  C (c 0) * X 0 * X 1 + C (c 1) * X 0 + C (c 2) * X 1 + C (c 3)

@[simp] theorem eval_bilinearPoly (c : Fin 4 → K) (p : Fin 2 → K) :
    eval p (bilinearPoly c) = bil c (p 0) (p 1) := by
  simp [bilinearPoly, bil]

/-- The derivative at the first endpoint of a bilinear section. -/
theorem pderiv_zero_bilinearPoly (c : Fin 4 → K) :
    pderiv 0 (bilinearPoly c) = C (c 0) * X 1 + C (c 1) := by
  simp [bilinearPoly, mul_comm]

/-- The derivative at the second endpoint of a bilinear section. -/
theorem pderiv_one_bilinearPoly (c : Fin 4 → K) :
    pderiv 1 (bilinearPoly c) = C (c 0) * X 0 + C (c 2) := by
  simp [bilinearPoly]

/-- A three-column minor of three bilinear coefficient rows. -/
noncomputable def coefficientMinor (c : Fin 3 → Fin 4 → K) (a b d : Fin 4) : K :=
  det (of fun i ↦ ![c i a, c i b, c i d])

/-- The section value and its two partial derivatives, row by row. -/
noncomputable def sectionJacobian (c : Fin 3 → Fin 4 → K) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) K) :=
  of fun i ↦ ![bilinearPoly (c i), pderiv 0 (bilinearPoly (c i)),
    pderiv 1 (bilinearPoly (c i))]

/-- The four maximal coefficient minors are the four coefficients of this determinant. -/
theorem det_sectionJacobian (c : Fin 3 → Fin 4 → K) :
    det (sectionJacobian c) =
      C (coefficientMinor c 1 2 3) - X 0 * C (coefficientMinor c 0 1 3) +
        X 1 * C (coefficientMinor c 0 2 3) -
        X 0 * X 1 * C (coefficientMinor c 0 1 2) := by
  simp [sectionJacobian, coefficientMinor, det_fin_three, bilinearPoly]
  ring

/-- A zero section determinant forces all four maximal coefficient minors to vanish. -/
theorem coefficientMinors_eq_zero_of_det_eq_zero (c : Fin 3 → Fin 4 → K)
    (h : det (sectionJacobian c) = 0) :
    coefficientMinor c 1 2 3 = 0 ∧ coefficientMinor c 0 1 3 = 0 ∧
      coefficientMinor c 0 2 3 = 0 ∧ coefficientMinor c 0 1 2 = 0 := by
  have hxy (x y : K) : coefficientMinor c 1 2 3 - x * coefficientMinor c 0 1 3 +
      y * coefficientMinor c 0 2 3 - x * y * coefficientMinor c 0 1 2 = 0 := by
    simpa [det_sectionJacobian] using congrArg (eval ![x, y]) h
  have h123 : coefficientMinor c 1 2 3 = 0 := by simpa using hxy 0 0
  have h013 : coefficientMinor c 0 1 3 = 0 := by simpa [h123] using hxy 1 0
  have h023 : coefficientMinor c 0 2 3 = 0 := by simpa [h123] using hxy 0 1
  simpa [h123, h013, h023] using hxy 1 1

/-- A common nonzero polynomial tangent field gives a zero section determinant. -/
theorem det_sectionJacobian_eq_zero_of_tangent (c : Fin 3 → Fin 4 → K)
    (A B H : MvPolynomial (Fin 2) K) (hne : A ≠ 0 ∨ B ≠ 0)
    (ht : ∀ i, A * pderiv 1 (bilinearPoly (c i)) -
      B * pderiv 0 (bilinearPoly (c i)) = bilinearPoly (c i) * H) :
    det (sectionJacobian c) = 0 := by
  have hv : sectionJacobian c *ᵥ ![H, B, -A] = 0 := by
    funext i
    simp [sectionJacobian, mulVec, dotProduct, Fin.sum_univ_succ]
    linear_combination -(ht i)
  by_contra hd
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hd hv
  have hA : A = 0 := by simpa using congrFun hz 2
  have hB : B = 0 := by simpa using congrFun hz 1
  exact hne.elim (fun h ↦ h hA) (fun h ↦ h hB)

/-- A common nonzero tangent field forces all maximal coefficient minors to vanish. -/
theorem coefficientMinors_eq_zero_of_tangent (c : Fin 3 → Fin 4 → K)
    (A B H : MvPolynomial (Fin 2) K) (hne : A ≠ 0 ∨ B ≠ 0)
    (ht : ∀ i, A * pderiv 1 (bilinearPoly (c i)) -
      B * pderiv 0 (bilinearPoly (c i)) = bilinearPoly (c i) * H) :
    coefficientMinor c 1 2 3 = 0 ∧ coefficientMinor c 0 1 3 = 0 ∧
      coefficientMinor c 0 2 3 = 0 ∧ coefficientMinor c 0 1 2 = 0 :=
  coefficientMinors_eq_zero_of_det_eq_zero c
    (det_sectionJacobian_eq_zero_of_tangent c A B H hne ht)

/-- The four maximal minors suffice for every ordered choice of three coefficient columns. -/
theorem coefficientMinor_eq_zero_of_four (c : Fin 3 → Fin 4 → K)
    (h123 : coefficientMinor c 1 2 3 = 0) (h013 : coefficientMinor c 0 1 3 = 0)
    (h023 : coefficientMinor c 0 2 3 = 0) (h012 : coefficientMinor c 0 1 2 = 0)
    (a b d : Fin 4) : coefficientMinor c a b d = 0 := by
  simp only [coefficientMinor, det_fin_three, of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at *
  fin_cases a <;> fin_cases b <;> fin_cases d <;> simp only [Fin.reduceFinMk] <;>
    solve | ring | exact h123 | exact h013 | exact h023 | exact h012 |
      linear_combination h123 | linear_combination -h123 |
      linear_combination h013 | linear_combination -h013 |
      linear_combination h023 | linear_combination -h023 |
      linear_combination h012 | linear_combination -h012

end IntegrableSystems.BHCC.BilinearRank
