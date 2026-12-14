module

public import IntegrableSystems.BHCC.GlobalO1.GlobalMain
import IntegrableSystems.BHCC.GlobalO1.AllDegLayerRoot
import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1Main
import IntegrableSystems.BHCC.ZeroGradAllDeg.ZeroGradMain

/-!
# Regular constant-root exclusion from Branch I

At a constant root the layer discriminant is minus the product of the endpoint
partials. The zero-gradient boundary theorem makes both factors nonzero, so
Branch I excludes the polynomial. The global reduction interface is preserved.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllDegConstBg
open IntegrableSystems.BHCC.ZeroGradAllDeg

/-- **Complete All-Degree Regular Constant-Background Exclusion Theorem for O1 (`d ≤ 16`):**
Over ANY algebraically closed field `K` of characteristic zero, NO `IsBHCCPoly P` of ANY
total degree `d ≤ 16` admits a regular constant root (`P(c,…,c) = 0` and `∂_{1111} P(c,…,c) ≠ 0`). -/
theorem not_hasRegularConstantRoot_of_isBHCCPoly {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hbhcc : IsBHCCPoly P) :
    ¬ HasRegularConstantRoot P := by
  classical
  rintro ⟨c, hroot, hreg⟩
  obtain ⟨hma, hsupp, hirr, hcons, _⟩ := isBHCCPoly_iff_without_e3.mp hbhcc
  have hall_ne : ∀ v : Vertex 4, eval (fun _ ↦ c) (pderiv v P) ≠ 0 :=
    all_pderiv_ne_zero_at_regular_constantRoot hma hcons hirr hsupp hroot hreg
  exact GlobalO1Branch1.not_isBHCCPoly_of_allDegDisc_ne_zero hbhcc (fun hz ↦
    neg_ne_zero.mpr (mul_ne_zero (hall_ne bot4V) hreg)
      ((eval_allDegDisc_at_layer_root hma hroot).symm.trans
        ((congrArg (eval (fun _ ↦ c)) hz).trans (map_zero _))))

/-- Unconditional discharge of the `RegConstRootExclusionHyp K` interface in `GlobalO1`. -/
theorem regConstRootExclusionHyp (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    RegConstRootExclusionHyp K :=
  fun _ hbhcc ↦ not_hasRegularConstantRoot_of_isBHCCPoly hbhcc

/-- **Unconditional Global O1 Master Reduction (`d ≤ 16`, ZERO remaining constant-background hypotheses):**
Over any algebraically closed field `K` of characteristic zero, EVERY `IsBHCCPoly P` of arbitrary
degree `d ≤ 16` unconditionally satisfies:
1. Non-regular diagonal stratification (nonzero constant diagonal, OR bi-singular finite root
   translating to `Q(0) = ∂_T Q(0) = ∂_∅ Q(0) = 0`, OR identically bi-singular diagonal);
2. Projective 3-torus 4D `Thm12Norm` dichotomy (`allDegDisc P ≠ 0` with normalized Segre pair
   `(P_lo, P_up)` satisfying `r 3 = 1` and `E1Edge`, OR `allDegDisc P = 0`);
3. Top-degree homogeneous `crossPoly4 = 0` constraint. -/
theorem global_o1_unconditional_reduction {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) :
    ((∃ c : K, c ≠ 0 ∧ diagPoly P = Polynomial.C c) ∨
      (1 ≤ (diagPoly P).natDegree ∧
        ∃ Q : MvPolynomial (Vertex 4) K,
          IsBHCCPoly Q ∧ MvPolynomial.eval 0 Q = 0 ∧
          MvPolynomial.eval 0 (pderiv top4V Q) = 0 ∧
          MvPolynomial.eval 0 (pderiv bot4V Q) = 0 ∧ Q.totalDegree = P.totalDegree) ∨
      (diagPoly P = 0 ∧ diagTopDeriv P = 0 ∧ diagBotDeriv P = 0)) ∧
    ((allDegDisc P ≠ 0 ∧
      ∃ (x lam : Fin 6 → K) (cLo cUp : K) (r : Fin 4 → K),
        (∀ k, lam k ≠ 0) ∧ cLo ≠ 0 ∧ cUp ≠ 0 ∧ (∀ i, r i ≠ 0) ∧ r 3 = 1 ∧
        let scaleLo : Vertex 4 → K := fun v ↦
          lam ⟨weight v, Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)) (by omega)⟩
        let scaleUp : Vertex 4 → K := fun v ↦
          lam ⟨weight v + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v))⟩
        let Plo := C cLo * AffineCubeConjugacy.substitute scaleLo (layerProfileLower x) P
        let Pup := C cUp * AffineCubeConjugacy.substitute scaleUp (layerProfileUpper x) P
        MvPolynomial.eval 0 Plo = 0 ∧ MvPolynomial.eval 0 Pup = 0 ∧
        (∀ v : Vertex 4,
          MvPolynomial.eval 0 (pderiv v Plo) = segreVec r v ∧
          MvPolynomial.eval 0 (pderiv v Pup) = segreVec r v) ∧
        E1Edge (polyFn Plo) ∧ E1Edge (polyFn Pup)) ∨
      allDegDisc P = 0) ∧
    (∀ i : Fin 5, crossPoly4 (polyFn (homogSqPart P.totalDegree P)) i 0 = 0) :=
  global_o1_master_reduction (regConstRootExclusionHyp K) h

end IntegrableSystems.BHCC.GlobalO1
