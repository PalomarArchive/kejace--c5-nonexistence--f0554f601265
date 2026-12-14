module

public import IntegrableSystems.BHCC.GlobalO1.AllDegDefs
public import IntegrableSystems.BHCC.GlobalO1.AllDegConjugacy
public import IntegrableSystems.BHCC.GlobalO1.AllDegLayer
public import IntegrableSystems.BHCC.GlobalO1.AllDegDominantShift
public import IntegrableSystems.BHCC.GlobalO1.AllDegDiagRoot
public import IntegrableSystems.BHCC.GlobalO1.AllDegHomogLimit

/-!
# Global O1 Bridge Assembly (`IntegrableSystems/BHCC/GlobalO1/`)

This top-level module re-exports the complete arbitrary-degree (`d ≤ 16`) global O1
bridge infrastructure and states the unified **Master Global O1 Reduction Theorem**
combining:

1. **All-degree `REV` & E1-edge transport (`AllDegDefs`, `AllDegConjugacy`):**
   - `allDegCandidate_complementPoly`, `isBHCCPoly_complementPoly_iff`;
   - `e1Edge_substitute_iff`, `isBHCCPoly_of_face_affine`, `exists_regularConstantRoot_of_similarity`,
     `regConstRootExclusionHyp_iff_zero`.
2. **All-degree Hamming-layer decomposition (`AllDegLayer`):**
   - `layerPoly_eq_allDegDecomp`: exact `F = α(x₁,x₂,x₃) x₀ x₄ + β x₀ + γ x₄ + δ` for `d ≤ 16`.
3. **All-degree Dominant Layer Shift & 4D `Thm12Norm` (`AllDegDominantShift`, `AllDegHomogLimit`):**
   - `exists_allNonzeroGrad_layered_completion`, `allDegDisc_eq_zero_of_no_allNonzeroGrad`;
   - `exists_segrePair_of_allDegDisc_ne_zero`, `exists_projSegrePair_of_allDegDisc_ne_zero`
     (universal 6-level affine Segre frame normalization with `r 3 = 1` on `allDegDisc P ≠ 0`!).
4. **All-degree Diagonal Root Dichotomy & Common Inversion (`AllDegDiagRoot`):**
   - `diagPoly_dichotomy`, `translate_biSingular_root`, `invertPoly_involutive`,
     `eval_zero_invertPoly`, `eval_zero_pderiv_invertPoly`.
5. **All-degree Highest & Lowest Homogeneous Scaling Limits (`AllDegHomogLimit`):**
   - `crossPoly4_topHomog_eq_zero`, `crossPoly4_lowHomog_eq_zero`,
     `consistent5_topHomog_of_regPoly4_ne_zero`, `consistent5_lowHomog_of_regPoly4_ne_zero`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.AllMinusAllDeg

/-- **Unified All-Degree Global O1 Structural Theorem (`d ≤ 16`)**:
over an algebraically closed characteristic-zero field `K`, conditional on
`RegConstRootExclusionHyp K` (Tracks 3A + 3B: no `IsBHCCPoly` has a regular constant root),
every `IsBHCCPoly P` of arbitrary degree `d ≤ 16` satisfies ALL THREE of:
1. **Non-regular diagonal stratification** (nonzero constant diagonal, OR bi-singular finite
   root translating to an equal-degree `IsBHCCPoly Q` with `Q(0) = ∂_T Q(0) = ∂_∅ Q(0) = 0`,
   OR identically bi-singular diagonal `diagPoly P = diagTopDeriv P = diagBotDeriv P = 0`);
2. **Projective 3-torus 4D `Thm12Norm` dichotomy**: either `allDegDisc P ≠ 0` (yielding a
   6-level affine Segre pair `(P_lo, P_up)` with `P_lo(0) = P_up(0) = 0`, common Segre
   gradient `segreVec r` with `r 3 = 1`, and both `P_lo, P_up` preserving `Irreducible`,
   `FullSupport`, `IsMultiAffine`, `totalDegree`, and `E1Edge`), OR `allDegDisc P = 0`;
3. **Top-degree homogeneous `crossPoly4 = 0` constraint**:
   `∀ i : Fin 5, crossPoly4 (polyFn (homogSqPart P.totalDegree P)) i 0 = 0`. -/
theorem global_o1_master_reduction {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (hReg : RegConstRootExclusionHyp K)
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
    (∀ i : Fin 5, crossPoly4 (polyFn (homogSqPart P.totalDegree P)) i 0 = 0) := by
  obtain ⟨hCand, hE1⟩ := allDegCandidate_of_isBHCCPoly h
  have htransport (scale shift : Vertex 4 → K) (hsc : ∀ v, scale v ≠ 0)
      {c : K} (hc : c ≠ 0) :
      E1Edge (polyFn (C c * AffineCubeConjugacy.substitute scale shift P)) := by
    have hsubIrr := hCand.irreducible.map (affineSubstEquiv scale shift hsc).toMulEquiv
    have hsubMA : IsMultiAffine (AffineCubeConjugacy.substitute scale shift P) :=
      fun v ↦ by rw [degreeOf_substitute_eq_allDeg scale shift hsc]; exact hCand.multiAffine v
    have hsubFS : FullSupport (AffineCubeConjugacy.substitute scale shift P) := fun v ↦ by
      rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_substitute_eq_allDeg scale shift hsc]
      exact mem_vars_iff_degreeOf_ne_zero.mp (hCand.fullSupport v)
    exact (e1Edge_C_mul_iff hc hsubIrr hsubMA hsubFS).mpr
      ((e1Edge_substitute_iff scale shift hsc hCand.irreducible
        hCand.multiAffine hCand.fullSupport).mpr hE1)
  refine ⟨(global_o1_bridge_of_regConstRoot hReg h).1, ?_,
    crossPoly4_topHomog_eq_zero hCand.multiAffine hCand.irreducible hCand.consistent⟩
  by_cases hΔ : allDegDisc P = 0
  · exact Or.inr hΔ
  · left
    obtain ⟨x, lam, cLo, cUp, r, hlam, hcLo, hcUp, hr, hr3, hP0, hQ0, hgrad⟩ :=
      exists_projSegrePair_of_allDegDisc_ne_zero hCand.multiAffine hCand.consistent hΔ
    refine ⟨hΔ, x, lam, cLo, cUp, r, hlam, hcLo, hcUp, hr, hr3, hP0, hQ0, hgrad, ?_, ?_⟩
    · exact htransport _ _ (fun _ ↦ hlam _) hcLo
    · exact htransport _ _ (fun _ ↦ hlam _) hcUp

end IntegrableSystems.BHCC.GlobalO1
