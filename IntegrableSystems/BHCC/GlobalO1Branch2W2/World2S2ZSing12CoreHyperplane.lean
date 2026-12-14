/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreLinear
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreFactorHomogeneous
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegAlg

/-!
# Vanishing pullbacks give the two actual polynomial divisibilities

The explicit image descriptions turn a zero pullback into vanishing on the
whole image hyperplane. Elementary polynomial substitution then gives its
linear equation as a divisor. No analytic or geometric ideal theorem is used.
-/

@[expose] public section

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open MvPolynomial Matrix
open IntegrableSystems.BHCC.RegCascade
variable {K : Type*} [Field K]

private def replaceVar (v : Fin 15) (H : MvPolynomial (Fin 15) K) :
    MvPolynomial (Fin 15) K →ₐ[K] MvPolynomial (Fin 15) K :=
  aeval fun i ↦ if i = v then H else X i

/-- The usual one-variable remainder identity in a multivariate polynomial ring. -/
private theorem replacement_dvd (v : Fin 15) (H P : MvPolynomial (Fin 15) K) :
    X v - H ∣ P - replaceVar v H P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [replaceVar]
  | add p q hp hq =>
    have hh := dvd_add hp hq
    simpa only [map_add, add_sub_add_comm] using hh
  | mul_X p w hp =>
    have hx : X v - H ∣ X w - replaceVar v H (X w) := by
      by_cases hw : w = v
      · subst w; simp [replaceVar]
      · simp [replaceVar, hw]
    have hh := dvd_add (dvd_mul_of_dvd_left hp (X w))
      (dvd_mul_of_dvd_right hx (replaceVar v H p))
    convert hh using 1 <;> simp only [map_mul] <;> ring

private theorem eval_zero_on_image {P : MvPolynomial (Fin 15) K} {d : Fin 5}
    {rho : K} (hp : RegCascade.pull (J rho d) P = 0) (y : Fin 15 → K)
    (hy : y ∈ LinearMap.range (Matrix.mulVecLin (J rho d))) : eval y P = 0 := by
  obtain ⟨x, hx⟩ := hy
  calc
    eval y P = eval (RegCascade.act (J rho d) x) P := by
      exact congrArg (fun z ↦ eval z P) hx.symm
    _ = eval x (RegCascade.pull (J rho d) P) := (eval_pull (J rho d) x P).symm
    _ = 0 := by rw [hp, map_zero]


/-- The exact image equation `L1` divides every polynomial with zero face-1 pullback. -/
theorem L1_dvd_of_pull_zero [Infinite K] {rho : K} (hr : rho ≠ 0)
    {P : MvPolynomial (Fin 15) K} (hp : RegCascade.pull (J rho 1) P = 0) : L1 rho ∣ P := by
  have hv (y : Fin 15 → K) (hy : ell1 rho y = 0) : eval y P = 0 :=
    eval_zero_on_image hp y ((mem_range_1 hr y).mpr hy)
  have hz : replaceVar 11 (C rho * X 9 + X 10) P = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [replaceVar, eval_aeval_rc]
    apply hv
    simp [ell1]
  have hh := replacement_dvd 11 (C rho * X 9 + X 10) P
  have he : X 11 - (C rho * X 9 + X 10) = L1 rho := by unfold L1; ring
  rwa [he, hz, sub_zero] at hh

/-- The exact image equation `L3` divides every polynomial with zero face-3 pullback. -/
theorem L3_dvd_of_pull_zero [Infinite K] {rho : K} (hr : rho ≠ 0)
    {P : MvPolynomial (Fin 15) K} (hp : RegCascade.pull (J rho 3) P = 0) : L3 rho ∣ P := by
  have hv (y : Fin 15 → K) (hy : ell3 rho y = 0) : eval y P = 0 :=
    eval_zero_on_image hp y ((mem_range_3 hr y).mpr hy)
  have hz : replaceVar 14 (C rho * X 5 + X 6) P = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [replaceVar, eval_aeval_rc]
    apply hv
    simp [ell3]
  have hh := replacement_dvd 14 (C rho * X 5 + X 6) P
  have he : X 14 - (C rho * X 5 + X 6) = L3 rho := by unfold L3; ring
  rwa [he, hz, sub_zero] at hh

/-- The Step 3 factorization from the actual two zero pullback equations. -/
theorem homogeneous_factor_of_zero_pullbacks [Infinite K] {rho : K} (hr : rho ≠ 0)
    {r : ℕ} {P : MvPolynomial (Fin 15) K} (hP : P ≠ 0)
    (hma : ∀ v, P.degreeOf v ≤ 1) (hh : P.IsHomogeneous r)
    (hp1 : RegCascade.pull (J rho 1) P = 0) (hp3 : RegCascade.pull (J rho 3) P = 0) :
    ∃ Q : MvPolynomial (Fin 9) K,
      P = L1 rho * L3 rho * rename remainingSlot Q ∧
        (∀ v, Q.degreeOf v ≤ 1) ∧ Q.IsHomogeneous (r-2) :=
  multiaffine_homogeneous_factor hr hP hma hh
    (L1_dvd_of_pull_zero hr hp1) (L3_dvd_of_pull_zero hr hp3)

#print axioms L1_dvd_of_pull_zero
#print axioms L3_dvd_of_pull_zero
#print axioms homogeneous_factor_of_zero_pullbacks
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
