module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIDeadPart1
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIDeadPart2
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIDeadPart3
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIDeadPart4
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIDeadPart5
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIDeadPart6
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIDeadPart7
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIDeadPart8

/-!
# Leaf `(β)`, Hypothesis `H₂`, Class `(A-const)`: Elimination of Branch `(I-dead)` (`LeafBetaH2ClassAconstBranchIDead`)

Pure-kernel reduction of **Branch `(I-dead)`** inside `GapLeafBetaClassAconstNarrow K` to
**Branch `(II')`** over **every infinite field `K` of arbitrary characteristic**:

* `branchIDead_implies_branchII'`: every `AllDegCandidate P` with normalized `P|_{S₁} = h · x`
  (`rename s1Collapse4 (topASub P) ≠ 0`, `rename s1Collapse4 (topBSub P) = 0`), `Λ₂₃(0)`, and any
  one of the five `(I-dead)` codimension-1 Wronskians vanishing (`W_{y₀}|_{y₁=0}`, `W_{y₂}|_{y₁=0}`,
  `W_{y₀}|_{y₂=0}`, `W_{y₃}|_{y₂=0}`, `W_{y₀}|_{y₃=0}`) satisfies **Branch `(II')`**:
  `W_{y₁}|_{y₀=0} = W_{y₂}|_{y₀=0} = W_{y₃}|_{y₀=0} = 0` and `P|_{y₀ = 0}` has constant solve
  `c' ∈ K ∪ {∞}`.
* `gapLeafBetaClassAconst_of_branchII'`: reduces `GapLeafBetaClassAconst K` solely to Branch `(II')`.
-/
