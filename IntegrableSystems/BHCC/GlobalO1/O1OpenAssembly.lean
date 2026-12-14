module

public import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1Main
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2RevPoleAllDeg
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1PoleR2Main
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSameLift
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2VPoleLineClose
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Split
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DegW3Zero
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotW2ZeroClose
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafHLevel
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2SubcaseIIKill
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIDead
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbPart1
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbClose
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertDispatch
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSparsePartialW3N1Close
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcClose
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2PartialW3Cover
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2S14Orb03

/-!
# O1 Top-Level Assembly over the Currently Open Inputs (`O1OpenAssembly`)

Reduces `¬ IsBHCCPoly P` (over any algebraically closed field `K` of characteristic zero) to
exactly **two** open inputs (`not_isBHCCPoly_of_open2`), using only committed theorems.

* **Inputs of `O1NarrowAssembly.not_isBHCCPoly_of_narrow_open` now unconditionally discharged:**
  - Leaf `(β)` `H₁` (`y₀` dead on `S₁`): `LeafBetaCaseBEmpty.gapLeafBeta_of_y0Dead`;
  - Leaf `(β)` `H₂` Class `(A-nc)`: `LeafBetaH2SubcaseIIKill.gapLeafBetaClassAnc`;
  - Leaf `(β)` `H₂` Class `(A-const)` (all branches including Branch `(II'b)` Subcase 2B-2):
    `LeafBetaH2ClassAconstBranchIIbClose.gapLeafBetaClassAconstBranchIIbNarrow_false`
    → `gapLeafBetaClassAconstBranchIIbNarrow` → `gapLeafBetaClassAconst` → **`gapLeafBeta`**
    (100% of Leaf `(β)` and `GlobalO1LevelInf` unconditionally discharged!);
  - S2 `(T)` pole line: `S2T.hypWorldIIS2FifthTopPoleLine_close`, used through
    `S2T.hypWorldIIS2FifthTop_of_sing_direct` (case `(T)` from case `(G)`);
  - S2 `(A)` proportional-bottom `wronskian2 Q = 0`:
    `S2Z.hypWorldIIS2FifthFlatPropBotW2Zero_of_sing` (directly from `HypWorldIIS2FifthSing K`,
    without the cyclic `DoublePoleVanish` route).
* **S2 `(A)`:** `hypWorldIIS2_of_top_sing_w2Zero_doublePoleVanish` (with `RevN1` closed) reduces S2 to
  `(Top, Sing, FlatPropBotW2Zero, DoublePoleVanish)`; `Top` and `FlatPropBotW2Zero` both follow
  directly from `HypWorldIIS2FifthSing K`; `DoublePoleVanish` reduces to its strict partial-`W₃`
  stratum by `exists_both_clearedGradX_lagW3_eq_zero_of_doublePoleVanish` (all-`W₃` exclusion) and
  `hypWorldIIS2DoublePoleVanish_of_allW3_and_partialW3`.

* **The two remaining open inputs (`not_isBHCCPoly_of_open2`):**
  1. `S2Z.HypWorldIIS2FifthSingPerturbed K` — S2 `(G)` carrying `S2ZClosureBlockedPerturbed Q`
     (implies `HypWorldIIS2FifthSing K`);
  2. `S2Z.HypWorldIIS2DoublePoleVanishPartialW3 K` — strict partial-`W₃` stratum of
     `DoublePoleVanish`.

* **The open cells (`not_isBHCCPoly_of_open_cells`):** the two inputs above are replaced by one
  explicit hypothesis per remaining open cell of their committed cover theorems
  (`hypWorldIIS2FifthSingPerturbed_of_open_orbits` with the `singData_*_cert` certificates of
  `World2S2ZCertDispatch`, and `hypWorldIIS2DoublePoleVanishPartialW3_of_ge2_orbits`):
  - Sing: `O1SingCell123`, `O1SingCell03`, `O1SingCell02`, `O1SingCell01`, `O1SingCell12`,
    `O1SingCell0`, `O1SingCell1`, `O1SingCellW3ZeroNonzero`;
  - DPV (`r ≥ 2`): `O1DPVCell03A0`, `O1DPVCell123`, `O1DPVCell02`, `O1DPVCell12`, `O1DPVCell01`,
    `O1DPVCell0`, `O1DPVCell1`.
  Discharged here from committed theorems: Sing `{0,2,3}` (`false_of_sing_w3SuppEq_023` with
  `S2Jc.false_of_s2GZeroNorm`), Sing `G ≡ 0` (`S2Jc.false_of_singData_zeroGrad`), DPV `{0,2,3}`
  (`false_of_w3SuppEq_023_r_ge_2`), and DPV `{0,3}` with some `W₂` gradient of `complementPoly Q`
  nonzero (`false_of_w3SuppEq_03_a_ne_zero_r_ge_2`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1Branch1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1LevelInf
open IntegrableSystems.BHCC.Quadric.OneStep (singV)

/-- **Open input: Leaf `(β)` `H₂` Class `(A-const)`, Branch `(II'b)`, Subcase 2B-2.**
`P` is an `AllDegCandidate` in Stratum 5c (outside Regime `I₁` and `VanishFourS1Blocks`),
`A|_{S₁} ≠ 0`, `B|_{S₁} = 0`, the three `y₁, y₂, y₃` Wronskians vanish on `{y₀ = 0}`,
`A|_{y₀ = 0} ≠ 0`, `B|_{y₀ = 0} = 0` (constant solve `c' = 0`), and
`A₀,₀₀ = B₁,₀₀ = A₁,₀₀ = 0`, where `A₀ = A|_{y₀=0}`, `A₁ = ∂_{y₀} A`, `B₁ = ∂_{y₀} B` and
`(·)₀₀` is restriction to `y₁ = w₂₃ = 0`. -/
def GapLeafBetaClassAconstBranchIIbNarrow (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → LevelInfStratum5c P →
    ¬ InRegimeI1 P → ¬ VanishFourS1Blocks P →
    rename s1Collapse4 (topASub P) ≠ 0 →
    rename s1Collapse4 (topBSub P) = 0 →
    (evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 1)) = 0 ∧
      evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0 ∧
      evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 3)) = 0) →
    evalZeroVar (w3Sub 0) (topASub P) ≠ 0 →
    evalZeroVar (w3Sub 0) (topBSub P) = 0 →
    evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))) = 0 →
    evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))) = 0 →
    evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P))) = 0 →
    False

/-- `GapLeafBetaClassAconst K` from the Branch `(II'b)` Subcase 2B-2 input alone. -/
theorem gapLeafBetaClassAconst_of_branchIIbNarrow {K : Type*} [Field K] [Infinite K]
    (hIIb : GapLeafBetaClassAconstBranchIIbNarrow K) : GapLeafBetaClassAconst K := by
  refine gapLeafBetaClassAconst_of_branchII' fun P h h5c hnI1 hn4 hAs1 hBs1 hW hconst ↦ ?_
  rcases hconst with ⟨hA0ne, c', hB0c⟩ | ⟨hA0, hB0ne⟩
  · by_cases hc' : c' = 0
    · have hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0 := by
        rw [hB0c, hc', map_zero, zero_mul, neg_zero]
      obtain ⟨hA000, hB100⟩ := branchIIb_case2A h hAs1 hBs1 hB0 hA0ne
      by_cases hA100 :
          evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P))) = 0
      · exact hIIb P h h5c hnI1 hn4 hAs1 hBs1 hW hA0ne hB0 hA000 hB100 hA100
      · exact hA100 (branchIIb_A1_00_eq_zero h hB0 hA000
          (branchIIb_y1_dvd_B1 h hB0 hA0ne hA000 hB100 hA100))
    · exact not_branchIIa_const h hAs1 hBs1 (Or.inr ⟨hA0ne, c', hc', hB0c⟩)
  · exact not_branchIIa_const h hAs1 hBs1 (Or.inl ⟨hA0, hB0ne⟩)

/-- **Unconditional discharge of Leaf `(β)` `H₂` Class `(A-const)`, Branch `(II'b)`, Subcase 2B-2.** -/
theorem gapLeafBetaClassAconstBranchIIbNarrow {K : Type*} [Field K] [Infinite K] :
    GapLeafBetaClassAconstBranchIIbNarrow K :=
  fun P h h5c hnI1 hn4 hAs1 hBs1 hW hA0ne hB0 hA000 hB100 hA100 ↦
    gapLeafBetaClassAconstBranchIIbNarrow_false P h h5c hnI1 hn4 hAs1 hBs1 hW hA0ne hB0 hA000 hB100 hA100

/-- **Unconditional discharge of Leaf `(β)` `H₂` Class `(A-const)` (`GapLeafBetaClassAconst K`).** -/
theorem gapLeafBetaClassAconst {K : Type*} [Field K] [Infinite K] : GapLeafBetaClassAconst K :=
  gapLeafBetaClassAconst_of_branchIIbNarrow gapLeafBetaClassAconstBranchIIbNarrow

/-- **Unconditional discharge of 100% of Leaf `(β)` (`GapLeafBeta K`) over every infinite field `K`.** -/
theorem gapLeafBeta {K : Type*} [Field K] [Infinite K] : GapLeafBeta K :=
  gapLeafBeta_of_classAnc_of_classAconst gapLeafBetaClassAnc gapLeafBetaClassAconst

/-- **O1 master reduction to the two remaining open inputs.** For every algebraically closed
field `K` of characteristic zero, the two remaining open inputs (S2 `(G)` `Sing` with
`S2ZClosureBlockedPerturbed`; S2 `DoublePoleVanish` strict partial-`W₃`) imply that no `P` is a
BHCC polynomial. Leaf `(β)` (including Class `(A-const)` Branch `(II'b)` Subcase 2B-2), S2 `(T)`,
and `FlatPropBotW2Zero` are all discharged unconditionally. -/
theorem not_isBHCCPoly_of_open2 {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (hSing : HypWorldIIS2FifthSingPerturbed K)
    (hPartialW3 : HypWorldIIS2DoublePoleVanishPartialW3 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False := by
  have hLevel := not_layerPoly_eq_zero_of_isBHCCPoly_of_gapLeafBeta (gapLeafBeta (K := K))
  have hSing' : HypWorldIIS2FifthSing K := hypWorldIIS2FifthSing_of_perturbed hSing
  have hTop : HypWorldIIS2FifthTop K := hypWorldIIS2FifthTop_of_sing_direct hSing'
  have hW2Zero : HypWorldIIS2FifthFlatPropBotW2Zero K :=
    hypWorldIIS2FifthFlatPropBotW2Zero_of_sing hSing'
  have hDPV : HypWorldIIS2DoublePoleVanish K :=
    hypWorldIIS2DoublePoleVanish_of_allW3_and_partialW3
      (fun _ ↦ exists_both_clearedGradX_lagW3_eq_zero_of_doublePoleVanish)
      hPartialW3
  have hS2 : HypWorldIIS2 K :=
    hypWorldIIS2_of_top_sing_w2Zero_doublePoleVanish hTop hSing' hW2Zero hDPV
  have hΔ := allDegDisc_ne_zero_of_isBHCCPoly_of_level_N11_S2' hLevel hypWorldIIN11 hS2 h
  exact not_isBHCCPoly_of_allDegDisc_ne_zero h hΔ

/-- Backward-compatible three-input wrapper (`GapLeafBetaClassAconstBranchIIbNarrow K` is now
discharged unconditionally by `gapLeafBetaClassAconstBranchIIbNarrow`). -/
theorem not_isBHCCPoly_of_open3 {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (_hAconstIIb : GapLeafBetaClassAconstBranchIIbNarrow K)
    (hSing : HypWorldIIS2FifthSingPerturbed K)
    (hPartialW3 : HypWorldIIS2DoublePoleVanishPartialW3 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open2 hSing hPartialW3 h

/-- Backward-compatible four-input wrapper (the fourth input `hW2Zero` is now discharged
internally from `hSing` by `hypWorldIIS2FifthFlatPropBotW2Zero_of_sing`). -/
theorem not_isBHCCPoly_of_open4 {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (hAconstIIb : GapLeafBetaClassAconstBranchIIbNarrow K)
    (hSing : HypWorldIIS2FifthSingPerturbed K)
    (hPartialW3 : HypWorldIIS2DoublePoleVanishPartialW3 K)
    (_hW2Zero : HypWorldIIS2FifthFlatPropBotW2Zero K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open3 hAconstIIb hSing hPartialW3 h

/-! ### The open-cell frontier

Each remaining open cell of the two covers is a named `Prop`. A Sing cell receives the pointwise
certificate locus that `World2S2ZCertDispatch` already proves for it; a DPV cell receives
`2 ≤ r`, where `r = globalMinOrderBT` of `complementPoly Q` (all `r = 1` cells are closed). -/

section OpenCells

variable (K : Type*) [Field K]

/-- **Open Sing cell `{1,2,3}`** (`h123`): `SingData Q` with `W₃`-gradient support exactly
`{1,2,3}` (up to `revDirPoly`, also `{0,1,2}`), on the `CertHole0Locus` certificate, is impossible. -/
def O1SingCell123 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1, 2, 3} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {1, 2, 3} x →
      CertHole0Locus (normC Q x) (normA Q x) (normG Q x)) → False

/-- **Open Sing cell `{0,1}`** (`h01`): `SingData Q` with `W₃` support `{0,1}` (or `{2,3}`), on the
`CertTwo01Locus` certificate, is impossible. -/
def O1SingCell01 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 1} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 1} x →
      CertTwo01Locus (normC Q x) (normA Q x) (normG Q x)) → False

/-- **Open Sing cell `{0,2}`** (`h02`): `SingData Q` with `W₃` support `{0,2}` (or `{1,3}`), on the
`CertTwo02Locus` certificate, is impossible. -/
def O1SingCell02 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 2} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 2} x →
      CertTwo02Locus (normC Q x) (normA Q x) (normG Q x)) → False

/-- **Open Sing cell `{0,3}`** (`h03`): `SingData Q` with `W₃` support `{0,3}`, on the
`CertTwo03Locus` certificate, is impossible. -/
def O1SingCell03 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 3} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
      CertTwo03Locus (normC Q x) (normA Q x) (normG Q x)) → False

/-- **Open Sing cell `{1,2}`** (`h12`): `SingData Q` with `W₃` support `{1,2}`, on the
`CertTwo12Locus` certificate, is impossible. -/
def O1SingCell12 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1, 2} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      CertTwo12Locus (normC Q x) (normA Q x) (normG Q x)) → False

/-- **Open Sing cell `{0}`** (`h0`): `SingData Q` with `W₃` support `{0}` (or `{3}`), on the
`CertOne0Locus` certificate, is impossible. -/
def O1SingCell0 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0} x →
      CertOne0Locus (normC Q x) (normA Q x) (normG Q x)) → False

/-- **Open Sing cell `{1}`** (`h1`): `SingData Q` with `W₃` support `{1}` (or `{2}`), on the
`CertOne1Locus` certificate, is impossible. -/
def O1SingCell1 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {1} x →
      CertOne1Locus (normC Q x) (normA Q x) (normG Q x)) → False

/-- **Open Sing cell `W₃ = 0`, `G ≠ 0`** (`hW3ZeroNonzero`): `SingData Q` with every `W₃` gradient
zero and either some `W₂` gradient nonzero or (`W₂ = 0` and) a strictly partial `W₁` support, on the
`CertZeroLocus` certificate, is impossible. -/
def O1SingCellW3ZeroNonzero : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q →
    (∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0) →
    ((∃ r : Fin 6, clearedGradX Q (w2V r) ≠ 0) ∨
      ((∀ r : Fin 6, clearedGradX Q (w2V r) = 0) ∧
        (∃ p₁ : Fin 4, clearedGradX Q (singV p₁) ≠ 0) ∧
        (∃ p₀ : Fin 4, clearedGradX Q (singV p₀) = 0))) →
    (∀ x : Fin 4 → K, NondegOnW3 Q ∅ x →
      CertZeroLocus (normC Q x) (normA Q x) (normG Q x)) → False

/-- It suffices to handle the remaining case with some nonzero weight-2 gradient. -/
theorem o1SingCellW3ZeroNonzero_of_w2_nonzero [IsAlgClosed K] [CharZero K]
    (hW2 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q →
      (∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0) →
      (∃ r : Fin 6, clearedGradX Q (w2V r) ≠ 0) →
      (∀ x : Fin 4 → K, NondegOnW3 Q ∅ x →
        CertZeroLocus (normC Q x) (normA Q x) (normG Q x)) → False) :
    O1SingCellW3ZeroNonzero K := by
  intro Q h hW3 hcases hcert
  rcases hcases with hne | ⟨hzero, _, _⟩
  · exact hW2 Q h hW3 hne hcert
  · exact S2Jc.false_of_singData_w2w3Zero Q h hzero hW3

variable [IsAlgClosed K] [CharZero K]

/-- **Open DPV cell `{0,3}`, `r ≥ 2`, `a = 0`** (`h03_r2'`): `DoublePoleVanishData Q` with
`complementPoly Q` of `W₃` support `{0,3}`, `r ≥ 2`, and every `W₂` gradient of `complementPoly Q`
zero, is impossible. (The `a ≠ 0` part is `false_of_w3SuppEq_03_a_ne_zero_r_ge_2`.) -/
def O1DPVCell03A0 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
    W3SuppEq Q {0, 3} → 2 ≤ globalMinOrderBT (dpvCandR h) →
    (∀ k : Fin 6, clearedGradX (complementPoly Q) (w2V k) = 0) → False

/-- **Open DPV cell `{1,2,3}`, `r ≥ 2`** (`h123_r2`; also `{0,1,2}` by `revDirPoly`). -/
def O1DPVCell123 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
    W3SuppEq Q {1, 2, 3} → 2 ≤ globalMinOrderBT (dpvCandR h) → False

/-- **Open DPV cell `{0,2}`, `r ≥ 2`** (`h02_r2`; also `{1,3}`). -/
def O1DPVCell02 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
    W3SuppEq Q {0, 2} → 2 ≤ globalMinOrderBT (dpvCandR h) → False

/-- **Open DPV cell `{1,2}`, `r ≥ 2`** (`h12_r2`). -/
def O1DPVCell12 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
    W3SuppEq Q {1, 2} → 2 ≤ globalMinOrderBT (dpvCandR h) → False

/-- **Open DPV cell `{0,1}`, `r ≥ 2`** (`h01_r2`; also `{2,3}`). -/
def O1DPVCell01 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
    W3SuppEq Q {0, 1} → 2 ≤ globalMinOrderBT (dpvCandR h) → False

/-- **Open DPV cell `{0}`, `r ≥ 2`** (`h0_r2`; also `{3}`). -/
def O1DPVCell0 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
    W3SuppEq Q {0} → 2 ≤ globalMinOrderBT (dpvCandR h) → False

/-- **Open DPV cell `{1}`, `r ≥ 2`** (`h1_r2`; also `{2}`). -/
def O1DPVCell1 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
    W3SuppEq Q {1} → 2 ≤ globalMinOrderBT (dpvCandR h) → False

end OpenCells

/-- The Sing input `HypWorldIIS2FifthSingPerturbed K` from its eight open cells. The cells
`{0,2,3}` and `G ≡ 0` are discharged by committed theorems. -/
theorem hypWorldIIS2FifthSingPerturbed_of_cells {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (h123 : O1SingCell123 K) (h03 : O1SingCell03 K) (h02 : O1SingCell02 K)
    (h01 : O1SingCell01 K) (h12 : O1SingCell12 K) (h0 : O1SingCell0 K) (h1 : O1SingCell1 K)
    (hW3ZeroNonzero : O1SingCellW3ZeroNonzero K) :
    HypWorldIIS2FifthSingPerturbed K :=
  hypWorldIIS2FifthSingPerturbed_of_open_orbits
    (fun Q h hT ↦
      false_of_sing_w3SuppEq_023 (fun _ hN ↦ S2Jc.false_of_s2GZeroNorm hN) h.hQ h.hα h.hΔ h.hW0
        h.hW0R h.hA1 h.hB1 h.hSing
        (by by_contra hne; exact absurd ((hT 1).mp hne) (by decide))
        ((hT 0).mpr (by decide)) ((hT 2).mpr (by decide)) ((hT 3).mpr (by decide)))
    (fun Q h hT ↦ h123 Q h hT (singData_hole0_cert h hT))
    (fun Q h hT ↦ h01 Q h hT (singData_two01_cert h hT))
    (fun Q h hT ↦ h02 Q h hT (singData_two02_cert h hT))
    (fun Q h hT ↦ h03 Q h hT (singData_two03_cert h hT))
    (fun Q h hT ↦ h12 Q h hT (singData_two12_cert h hT))
    (fun Q h hT ↦ h0 Q h hT (singData_one0_cert h hT))
    (fun Q h hT ↦ h1 Q h hT (singData_one1_cert h hT))
    (fun Q h hg0 hnz ↦ hW3ZeroNonzero Q h hg0 hnz (singData_zero_cert h hg0))
    S2Jc.false_of_singData_zeroGrad

/-- The DPV input `HypWorldIIS2DoublePoleVanishPartialW3 K` from its seven open `r ≥ 2` cells.
The cell `{0,2,3}` and the `a ≠ 0` part of `{0,3}` are discharged by committed theorems. -/
theorem hypWorldIIS2DoublePoleVanishPartialW3_of_cells {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K]
    (h03A0 : O1DPVCell03A0 K) (h123 : O1DPVCell123 K) (h02 : O1DPVCell02 K)
    (h12 : O1DPVCell12 K) (h01 : O1DPVCell01 K) (h0 : O1DPVCell0 K) (h1 : O1DPVCell1 K) :
    HypWorldIIS2DoublePoleVanishPartialW3 K :=
  hypWorldIIS2DoublePoleVanishPartialW3_of_ge2_orbits
    (fun _ h hT hr2 ↦ false_of_w3SuppEq_023_r_ge_2 h hT hr2)
    h123
    (fun Q h hT hr2 ↦ by
      by_cases ha : ∃ k₀ : Fin 6, clearedGradX (complementPoly Q) (w2V k₀) ≠ 0
      · exact false_of_w3SuppEq_03_a_ne_zero_r_ge_2 h hr2 ((hT 0).mpr (by decide))
          (by by_contra hne; exact absurd ((hT 1).mp hne) (by decide))
          (by by_contra hne; exact absurd ((hT 2).mp hne) (by decide))
          ((hT 3).mpr (by decide)) ha
      · push Not at ha
        exact h03A0 Q h hT hr2 ha)
    h02 h12 h01 h0 h1

/-- **O1 master reduction to the explicit open cells.** For every algebraically closed field `K`
of characteristic zero, the fifteen open cells (eight Sing cells, seven DPV `r ≥ 2` cells) imply
that no `P` is a BHCC polynomial. Everything else in O1 is kernel-checked. -/
theorem not_isBHCCPoly_of_open_cells {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (h123 : O1SingCell123 K) (h03 : O1SingCell03 K) (h02 : O1SingCell02 K)
    (h01 : O1SingCell01 K) (h12 : O1SingCell12 K) (h0 : O1SingCell0 K) (h1 : O1SingCell1 K)
    (hW3ZeroNonzero : O1SingCellW3ZeroNonzero K)
    (h03_r2' : O1DPVCell03A0 K) (h123_r2 : O1DPVCell123 K) (h02_r2 : O1DPVCell02 K)
    (h12_r2 : O1DPVCell12 K) (h01_r2 : O1DPVCell01 K) (h0_r2 : O1DPVCell0 K)
    (h1_r2 : O1DPVCell1 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open2
    (hypWorldIIS2FifthSingPerturbed_of_cells h123 h03 h02 h01 h12 h0 h1 hW3ZeroNonzero)
    (hypWorldIIS2DoublePoleVanishPartialW3_of_cells h03_r2' h123_r2 h02_r2 h12_r2 h01_r2 h0_r2
      h1_r2)
    h

end IntegrableSystems.BHCC.GlobalO1
