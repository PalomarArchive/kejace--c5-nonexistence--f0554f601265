/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapNormalPullback

/-!
# The two N12 normal formulas from an actual rational restriction identity

This module differentiates the symmetric restriction and both lower-face readings.
The restriction identity and the common image prime remain explicit hypotheses;
neither is asserted to follow from VAN here.
-/

@[expose] public section

set_option maxHeartbeats 1600000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
open MvPolynomial UnitLinks
variable {K : Type*} [Field K]

/-- The seven surviving coordinates of the Sigma01 restriction. -/
def n12ReducedIndex : Fin 7 → Fin 11 := ![1, 7, 6, 5, 8, 9, 10]

/-- The first reading `(s0,w01,w02,w03,l1,l2,l3)`. -/
def n12ReadA : Fin 7 → Fin 15 := ![1, 10, 9, 8, 12, 13, 14]

/-- The second reading `(s1,w01,w12,w13,l0,l2,l3)`. -/
def n12ReadB : Fin 7 → Fin 15 := ![2, 10, 7, 6, 11, 13, 14]

theorem n12_sigma_readA : ∀ i : Fin 7, sigmaProject 0 (n12ReadA i) = n12ReducedIndex i :=
  by decide

theorem n12_sigma_readB : ∀ i : Fin 7, sigmaProject 0 (n12ReadB i) = n12ReducedIndex i :=
  by decide

/-- All normal information obtained from the seven-coordinate restriction. -/
theorem n12_restriction_gradient (ν : Fin 15 → K) (η : Fin 7 → K)
    (h : ∀ j : Fin 11,
      (∑ r : Fin 15, if sigmaProject 0 r = j then ν r else 0) =
        ∑ i : Fin 7, if n12ReducedIndex i = j then η i else 0) :
    η = ![ν 1 + ν 2, ν 10, ν 7 + ν 9, ν 6 + ν 8, ν 11 + ν 12, ν 13, ν 14] ∧
      ν 0 = 0 ∧ ν 3 = 0 ∧ ν 4 = 0 ∧ ν 5 = 0 := by
  constructor
  · funext i
    have he := (h (n12ReducedIndex i)).symm
    fin_cases i <;>
      simpa [Fin.sum_univ_succ, sigmaProject, n12ReducedIndex] using he
  · exact ⟨by simpa [Fin.sum_univ_succ, sigmaProject, n12ReducedIndex] using h 0,
      by simpa [Fin.sum_univ_succ, sigmaProject, n12ReducedIndex] using h 2,
      by simpa [Fin.sum_univ_succ, sigmaProject, n12ReducedIndex] using h 3,
      by simpa [Fin.sum_univ_succ, sigmaProject, n12ReducedIndex] using h 4⟩

/-- Subtracting the first reading gives Astra's exact first normal, with its signs. -/
theorem n12_readA_normal (ν : Fin 15 → K) (η : Fin 7 → K)
    (hη : η = ![ν 1 + ν 2, ν 10, ν 7 + ν 9, ν 6 + ν 8, ν 11 + ν 12, ν 13, ν 14])
    (h0 : ν 0 = 0) (h3 : ν 3 = 0) (h4 : ν 4 = 0) (h5 : ν 5 = 0) :
    (fun j ↦ ν j - ∑ i : Fin 7, if n12ReadA i = j then η i else 0) =
      n12NormalA (ν 2) (ν 7) (ν 6) (ν 11) := by
  subst η
  funext j
  fin_cases j <;>
    simp [Fin.sum_univ_succ, n12ReadA, n12NormalA, h0, h3, h4, h5] <;> ring

/-- Subtracting the second reading gives the second exact normal. -/
theorem n12_readB_normal (ν : Fin 15 → K) (η : Fin 7 → K)
    (hη : η = ![ν 1 + ν 2, ν 10, ν 7 + ν 9, ν 6 + ν 8, ν 11 + ν 12, ν 13, ν 14])
    (h0 : ν 0 = 0) (h3 : ν 3 = 0) (h4 : ν 4 = 0) (h5 : ν 5 = 0) :
    (fun j ↦ ν j - ∑ i : Fin 7, if n12ReadB i = j then η i else 0) =
      n12NormalB (ν 1) (ν 9) (ν 8) (ν 12) := by
  subst η
  funext j
  fin_cases j <;>
    simp [Fin.sum_univ_succ, n12ReadB, n12NormalB, h0, h3, h4, h5] <;> ring

/-- The concrete chain rule: a seven-coordinate rational restriction identity yields
both lower hypersurface normal formulas at every regular Sigma01 point. -/
theorem n12_chain_normals (N D : MvPolynomial (Fin 15) K)
    (R S : MvPolynomial (Fin 7) K)
    (hcross : rename (sigmaProject 0) N * rename n12ReducedIndex S =
      rename n12ReducedIndex R * rename (sigmaProject 0) D)
    (s : Fin 11 → K) (hD : eval (s ∘ sigmaProject 0) D ≠ 0)
    (hS : eval (s ∘ n12ReducedIndex) S ≠ 0) :
    let x := s ∘ sigmaProject 0
    let ν := rationalNormal N D x
    rationalNormal (N * rename n12ReadA S - rename n12ReadA R * D)
        (D * rename n12ReadA S) x = n12NormalA (ν 2) (ν 7) (ν 6) (ν 11) ∧
      rationalNormal (N * rename n12ReadB S - rename n12ReadB R * D)
        (D * rename n12ReadB S) x = n12NormalB (ν 1) (ν 9) (ν 8) (ν 12) := by
  dsimp only
  let ν := rationalNormal N D (s ∘ sigmaProject 0)
  let η := rationalNormal R S (s ∘ n12ReducedIndex)
  have hnorm := rationalNormal_eq_of_cross
    (rename (sigmaProject 0) N) (rename (sigmaProject 0) D)
    (rename n12ReducedIndex R) (rename n12ReducedIndex S) hcross s
    (by simpa only [eval_rename] using hD) (by simpa only [eval_rename] using hS)
  have hsum (j : Fin 11) :
      (∑ r : Fin 15, if sigmaProject 0 r = j then ν r else 0) =
        ∑ i : Fin 7, if n12ReducedIndex i = j then η i else 0 := by
    have he := congrFun hnorm j
    simpa only [rationalNormal_rename] using he
  obtain ⟨hη, h0, h3, h4, h5⟩ := n12_restriction_gradient ν η hsum
  have hpointA : (s ∘ sigmaProject 0) ∘ n12ReadA = s ∘ n12ReducedIndex := by
    funext i
    exact congrArg s (n12_sigma_readA i)
  have hpointB : (s ∘ sigmaProject 0) ∘ n12ReadB = s ∘ n12ReducedIndex := by
    funext i
    exact congrArg s (n12_sigma_readB i)
  constructor
  · rw [rationalNormal_sub _ _ _ _ _ hD
      (by simpa only [eval_rename, hpointA] using hS)]
    have he := n12_readA_normal ν η hη h0 h3 h4 h5
    funext j
    simpa only [Pi.sub_apply, rationalNormal_rename, hpointA] using congrFun he j
  · rw [rationalNormal_sub _ _ _ _ _ hD
      (by simpa only [eval_rename, hpointB] using hS)]
    have he := n12_readB_normal ν η hη h0 h3 h4 h5
    funext j
    simpa only [Pi.sub_apply, rationalNormal_rename, hpointB] using congrFun he j

/-- Feed the derived normal formulas to the height-one obstruction. The restriction
cross identity and membership in an actual common image prime are the remaining inputs. -/
theorem n12_no_common_prime_of_restriction (N D : MvPolynomial (Fin 15) K)
    (R S : MvPolynomial (Fin 7) K)
    (hcross : rename (sigmaProject 0) N * rename n12ReducedIndex S =
      rename n12ReducedIndex R * rename (sigmaProject 0) D)
    (s : Fin 11 → K) (hD : eval (s ∘ sigmaProject 0) D ≠ 0)
    (hS : eval (s ∘ n12ReducedIndex) S ≠ 0)
    (p : Ideal (MvPolynomial (Fin 15) K)) [p.IsPrime] (hp : p.height = 1)
    (hx : ∀ f ∈ p, eval (s ∘ sigmaProject 0) f = 0)
    (hPa : N * rename n12ReadA S - rename n12ReadA R * D ∈ p)
    (hPb : N * rename n12ReadB S - rename n12ReadB R * D ∈ p)
    (hc1 : rationalNormal N D (s ∘ sigmaProject 0) 2 ≠ 0)
    (hminor : rationalNormal N D (s ∘ sigmaProject 0) 2 *
        rationalNormal N D (s ∘ sigmaProject 0) 12 -
      rationalNormal N D (s ∘ sigmaProject 0) 1 *
        rationalNormal N D (s ∘ sigmaProject 0) 11 ≠ 0) : False := by
  let ν := rationalNormal N D (s ∘ sigmaProject 0)
  obtain ⟨hu, hv⟩ := n12_chain_normals N D R S hcross s hD hS
  have hpointA : (s ∘ sigmaProject 0) ∘ n12ReadA = s ∘ n12ReducedIndex := by
    funext i
    exact congrArg s (n12_sigma_readA i)
  have hpointB : (s ∘ sigmaProject 0) ∘ n12ReadB = s ∘ n12ReducedIndex := by
    funext i
    exact congrArg s (n12_sigma_readB i)
  have hDa : eval (s ∘ sigmaProject 0) (D * rename n12ReadA S) ≠ 0 := by
    rw [map_mul, eval_rename, hpointA]
    exact mul_ne_zero hD hS
  have hDb : eval (s ∘ sigmaProject 0) (D * rename n12ReadB S) ≠ 0 := by
    rw [map_mul, eval_rename, hpointB]
    exact mul_ne_zero hD hS
  exact n12_no_common_height_one_prime p hp (s ∘ sigmaProject 0) hx
    (N * rename n12ReadA S - rename n12ReadA R * D) (D * rename n12ReadA S)
    (N * rename n12ReadB S - rename n12ReadB R * D) (D * rename n12ReadB S)
    hPa hPb hDa hDb (ν 1) (ν 2) (ν 9) (ν 8) (ν 7) (ν 6) (ν 11) (ν 12) hc1 hu hv
    (n12_normals_not_parallel _ _ _ _ _ _ _ _ hminor)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
