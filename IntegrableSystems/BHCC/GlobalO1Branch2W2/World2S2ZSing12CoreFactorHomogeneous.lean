/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreFactor

/-!
# Homogeneity of the nine-variable quotient

Killing the four pair variables in the two image equations turns their product
into the monomial `X_l0 X_l3` and leaves the nine-variable quotient fixed.
The coefficient shift then removes exactly two from the homogeneous degree.
-/

@[expose] public section

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open MvPolynomial
variable {K : Type*} [Field K]

private def stripPairs : MvPolynomial (Fin 15) K →ₐ[K] MvPolynomial (Fin 15) K :=
  aeval fun v ↦ if v ∈ ({5,6,9,10} : Finset (Fin 15)) then 0 else X v

private theorem stripPairs_L1 (rho : K) : stripPairs (L1 rho) = X 11 := by
  simp [stripPairs, L1]

private theorem stripPairs_L3 (rho : K) : stripPairs (L3 rho) = X 14 := by
  simp [stripPairs, L3]

private theorem stripPairs_remaining (Q : MvPolynomial (Fin 9) K) :
    stripPairs (rename remainingSlot Q) = rename remainingSlot Q := by
  have hh : (stripPairs (K := K)).comp (rename remainingSlot) = rename remainingSlot := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [stripPairs, remainingSlot]
  exact DFunLike.congr_fun hh Q

/-- Dividing by the two image equations leaves a homogeneous quotient of degree `r-2`. -/
theorem multiaffine_homogeneous_factor {rho : K} (hr : rho ≠ 0)
    {r : ℕ} {P : MvPolynomial (Fin 15) K} (hP : P ≠ 0)
    (hma : ∀ v, P.degreeOf v ≤ 1) (hh : P.IsHomogeneous r)
    (h1 : L1 rho ∣ P) (h3 : L3 rho ∣ P) :
    ∃ Q : MvPolynomial (Fin 9) K,
      P = L1 rho * L3 rho * rename remainingSlot Q ∧
        (∀ v, Q.degreeOf v ≤ 1) ∧ Q.IsHomogeneous (r-2) := by
  obtain ⟨Q, hQ, hmaQ⟩ := multiaffine_factor hr hP hma h1 h3
  have hs : (stripPairs P).IsHomogeneous r := by
    have hh' := hh.aeval
      (fun v ↦ if v ∈ ({5,6,9,10} : Finset (Fin 15)) then 0 else X v)
      (n := 1) (fun v ↦ by
        split_ifs
        · exact isHomogeneous_zero (Fin 15) K 1
        · exact isHomogeneous_X K v)
    simpa [stripPairs] using hh'
  rw [hQ, map_mul, map_mul, stripPairs_L1, stripPairs_L3, stripPairs_remaining] at hs
  have hrem : (rename remainingSlot Q).IsHomogeneous (r-2) := by
    intro d hd
    have hc : ((X 11 * X 14) * rename remainingSlot Q).coeff
        (Finsupp.single 11 1 + (Finsupp.single 14 1 + d)) ≠ 0 := by
      rw [mul_assoc, coeff_X_mul, coeff_X_mul]
      exact hd
    have he := hs hc
    have he' : (Finsupp.single 11 1 + (Finsupp.single 14 1 + d)).degree = r := by
      rw [Finsupp.degree_eq_weight_one]
      exact he
    have hd' : d.degree = r-2 := by
      simp only [map_add, Finsupp.degree_single] at he'
      omega
    simpa only [Finsupp.degree_apply, Finsupp.weight_apply, Pi.one_apply,
      smul_eq_mul, mul_one, Finsupp.sum] using hd'
  refine ⟨Q, hQ, hmaQ, ?_⟩
  exact (IsHomogeneous.rename_isHomogeneous_iff remainingSlot_injective).mp hrem

#print axioms multiaffine_homogeneous_factor
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
