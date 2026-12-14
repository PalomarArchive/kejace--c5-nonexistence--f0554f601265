module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.RegimeI1Close
public import IntegrableSystems.BHCC.GlobalO1LevelProp.LevelPropMain

/-!
# Stratum 5c and the level ideal: conditional closure from named open statements (`LevelInfClose`)

This module does **not** prove that Stratum 5c is empty. It bundles the five open statements
that remain after the kernel-checked work in `GlobalO1LevelInf/` into `LevelInfOpenHyps K`:

* `HypBlock3Wall K`, `HypRegimeI1Branch3B K` (Regime `I₁`, see `RegimeI1Close`);
* `GapLeafAlphaC1Const K`, `GapLeafAlphaC2 K` (Leaf `(α)`, see `LevelInfGaps`);
* `GapLeafBeta K` (Leaf `(β)`, see `LevelInfGaps`).

From them it derives:

* `not_levelInf_stratum5c_of_allDegCandidate_of_hyps`: no `AllDegCandidate` lies in Stratum 5c;
* `not_levelInf_stratum5c_of_isBHCCPoly_of_hyps`: the same for `IsBHCCPoly`;
* `not_layerPoly_eq_zero_of_isBHCCPoly_of_hyps`: with
  `GlobalO1LevelProp.isBHCCPoly_levelIdeal_implies_stratum5c`, no `IsBHCCPoly Q` has
  `layerPoly Q = 0`. This is the shape of the hypothesis `hLevel` used by the final O1 assembly.

Once the five statements are proved, instantiate `LevelInfOpenHyps K` and the three theorems
become unconditional.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section LevelInfClose

variable {K : Type*} [Field K]

/-- The five open statements that remain for Stratum 5c. -/
structure LevelInfOpenHyps (K : Type*) [Field K] : Prop where
  block3Wall : HypBlock3Wall K
  regimeI1Branch3B : HypRegimeI1Branch3B K
  leafAlphaC1Const : GapLeafAlphaC1Const K
  leafAlphaC2 : GapLeafAlphaC2 K
  leafBeta : GapLeafBeta K

/-- **Conditional exclusion of Stratum 5c** for every `AllDegCandidate` over an infinite field. -/
theorem not_levelInf_stratum5c_of_allDegCandidate_of_hyps [Infinite K] (H : LevelInfOpenHyps K)
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) (h5c : LevelInfStratum5c P) : False :=
  allDegCandidate_not_levelInf_of_gaps (gapRegimeI1_of_hyps H.block3Wall H.regimeI1Branch3B)
    H.leafAlphaC1Const H.leafAlphaC2 H.leafBeta h h5c

/-- **Conditional exclusion of Stratum 5c** for every `IsBHCCPoly`. -/
theorem not_levelInf_stratum5c_of_isBHCCPoly_of_hyps [IsAlgClosed K] [CharZero K]
    (H : LevelInfOpenHyps K) :
    ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → LevelInfStratum5c Q → False :=
  fun _ h h5c ↦ not_levelInf_stratum5c_of_allDegCandidate_of_hyps H
    (allDegCandidate_of_isBHCCPoly h).1 h5c

/-- **Conditional level-ideal exclusion** (`hLevel`): no `IsBHCCPoly Q` has `layerPoly Q = 0`,
given the five open statements. Combines `isBHCCPoly_levelIdeal_implies_stratum5c`
(kernel-checked) with `not_levelInf_stratum5c_of_isBHCCPoly_of_hyps`. -/
theorem not_layerPoly_eq_zero_of_isBHCCPoly_of_hyps [IsAlgClosed K] [CharZero K]
    (H : LevelInfOpenHyps K) :
    ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → layerPoly Q = 0 → False := by
  intro Q h hL
  obtain ⟨hA, hB⟩ := GlobalO1LevelProp.isBHCCPoly_levelIdeal_implies_stratum5c h hL
  exact not_levelInf_stratum5c_of_isBHCCPoly_of_hyps H Q h ⟨hL, hA, hB⟩

end LevelInfClose

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
