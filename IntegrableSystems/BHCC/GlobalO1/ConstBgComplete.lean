module

public import IntegrableSystems.BHCC.GlobalO1.GlobalMain
public import IntegrableSystems.BHCC.SignCornersAllDeg.Main
public import IntegrableSystems.BHCC.ConstBgAllDeg.OpenTorusMain
public import IntegrableSystems.BHCC.ZeroGradAllDeg.ZeroGradMain

/-!
# Complete All-Degree Regular Constant-Background Exclusion for O1 (`d ≤ 16`)

This module combines the three complete all-degree constant-background tracks into the
unconditional proof of `RegConstRootExclusionHyp K` over any algebraically closed field `K`
of characteristic zero:

1. **Zero-gradient boundary (`ZeroGradAllDeg` — 15 strata):**
   `all_pderiv_ne_zero_at_regular_constantRoot` proves that every partial derivative at a
   regular constant root of an irreducible, full-support, multiaffine `Consistent5` polynomial
   is nonzero, forcing the normalized Segre gradient `r` into `(Kˣ)⁴`.
2. **All 16 sign corners (`SignCornersAllDeg` — `{±1}⁴`):**
   `not_isBHCCPoly_of_any_signCorner_constantRoot` excludes all 16 sign corners in all
   degrees `d ≤ 16`.
3. **Entire open Segre 4-torus (`ConstBgAllDeg` — `(Kˣ)⁴ \ {±1}⁴`):**
   `not_isBHCCPoly_of_openTorus_constantRoot` excludes every open-torus gradient in all
   degrees `d ≤ 16`.

As an immediate corollary, we discharge the `RegConstRootExclusionHyp K` interface of
`GlobalO1.global_o1_master_reduction`, obtaining the **unconditional** global O1 reduction
`global_o1_unconditional_reduction` for every `IsBHCCPoly P` of arbitrary degree `d ≤ 16`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllDegConstBg
open IntegrableSystems.BHCC.SignCornersAllDeg
open IntegrableSystems.BHCC.ConstBgAllDeg
open IntegrableSystems.BHCC.ZeroGradAllDeg

private lemma segreGrad_eq_signGrad {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {r : Fin 4 → K} (hsign : ∀ i : Fin 4, r i = 1 ∨ r i = -1) :
    let s : Fin 4 → Bool := fun i ↦ decide (r i = -1)
    ∀ v : Vertex 4, segreGrad r (vtxBit v) = signGrad s v := by
  intro s v
  unfold segreGrad signGrad
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [vtx_vtxBit]
  cases hvi : v i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hsign i with hi | hi <;> simp [s, signVal, hi]
  · simp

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
  have hslope : slope4 (polyFn P) (fun _ ↦ c) ≠ 0 := by
    rw [ConstantGradient.slope_eq_gradient (hma top4V) c]
    exact hreg
  let gtop : K := eval (fun _ ↦ c) (pderiv top4V P)
  let r : Fin 4 → K := fun i ↦ eval (fun _ ↦ c) (pderiv (lagW3 i) P) / gtop
  have hgrad : ∀ v : Vertex 4, eval (fun _ ↦ c) (pderiv v P) = gtop * segreGrad r (vtxBit v) := by
    intro v
    simpa only [segreGrad, vtx_vtxBit, ConstantGradient.gradient] using
      ConstantGradient.gradient_segre hma hcons hroot hslope v
  have hr : ∀ i : Fin 4, r i ≠ 0 := fun i ↦ div_ne_zero (hall_ne (lagW3 i)) hreg
  by_cases hopen : ∃ i : Fin 4, r i ≠ 1 ∧ r i ≠ -1
  · exact not_isBHCCPoly_of_openTorus_constantRoot P c gtop hreg hr hopen hbhcc hroot hgrad
  · push Not at hopen
    have hsign : ∀ i : Fin 4, r i = 1 ∨ r i = -1 :=
      fun i ↦ or_iff_not_imp_left.mpr (hopen i)
    let s : Fin 4 → Bool := fun i ↦ decide (r i = -1)
    have hgrad_sign : ∀ v : Vertex 4, eval (fun _ ↦ c) (pderiv v P) = gtop * signGrad s v :=
      fun v ↦ by rw [hgrad v, segreGrad_eq_signGrad hsign v]
    exact not_isBHCCPoly_of_any_signCorner_constantRoot s P c gtop hreg hbhcc hroot hgrad_sign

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
