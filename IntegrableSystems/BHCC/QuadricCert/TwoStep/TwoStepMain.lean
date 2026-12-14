module

public import IntegrableSystems.BHCC.Quadric.QuadricDefs
public import IntegrableSystems.BHCC.QuadricCert.TwoStep.TwoStepNormalForm
public import IntegrableSystems.BHCC.QuadricCert.TwoStep.TwoStepJetEngine
public import IntegrableSystems.BHCC.QuadricCert.TwoStep.TwoStepCerts

/-!
# Complete `TWO` theorem (`QuadricTwoStepHyp`)

Proves `IntegrableSystems.BHCC.Quadric.QuadricTwoStepHyp K` over any field `K` of characteristic
zero, combining:
1. The ordinary first-jet reduction (`TwoStepNormalForm.lean`), reducing to either a regular
   proportional-gradient layered pair or one of six ordered two-zero masks with nonzero transient
   parameter `k ≠ 0` and realization identity `p * q * ∑_{|v|=2} H_{v, 15} = 1`;
2. The nonconstant second-jet extraction engine (`TwoStepJetEngine.lean`), showing every symbolic
   `twoStepJetRow` vanishes via `exists_jet_tower_at` and 4-point Vandermonde;
3. The six pure-kernel `decide +kernel` realization certificates (`TwoStepCerts.lean`),
   excluding `k ≠ 0` uniformly across all six masks.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert.TwoStep

open MvPolynomial IntegrableSystems.BHCC.Quadric

/-- Complete proof of `QuadricTwoStepHyp K` (`TWO`) for every characteristic-zero field `K`. -/
theorem quadricTwoStepHyp_proved (K : Type*) [Field K] [CharZero K] :
    IntegrableSystems.BHCC.Quadric.QuadricTwoStepHyp K := by
  intro P a b c hQ hcons htwo
  rcases twoStep_normal_form hQ hcons htwo with hpair | ⟨m, p, q, k, hpq, _, _, _, hk, hbg⟩
  · exact hpair
  · exfalso
    have hreal : p * q * (quadHessian P 53 + quadHessian P 74 + quadHessian P 83 +
        quadHessian P 104 + quadHessian P 109 + quadHessian P 116) = 1 := by
      rw [hpq]
      exact twoStep_realization_identity hQ htwo
    have hrows : ∀ face a' b' tdeg,
        linEval (extPQK p q k) (extH (quadHessian P)) (twoStepJetRow m face a' b' tdeg) = 0 :=
      fun face a' b' tdeg ↦ linEval_twoStepJetRow_eq_zero hQ hcons hbg face a' b' tdeg
    exact twoStep_cert_false m hrows hk hreal

end IntegrableSystems.BHCC.QuadricCert.TwoStep
