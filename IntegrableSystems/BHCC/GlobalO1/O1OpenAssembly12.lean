/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly03SingReg

/-!
# O1 open-cell assembly with the Sing cell `{0,3}` discharged (`O1OpenAssembly12`)

The open Sing cell `O1SingCell03` (the hypothesis `h03` of `not_isBHCCPoly_of_open_cells13`) is
closed by `o1SingCell03` (`O1OpenAssembly03SingReg`): the residual types `E1` and `E3` at
`g0 = ±g3` by the regularity cascade (Theorems R and M of
`docs/conjectures/o1-sing03-close.md`, section 14), `E2`, `E5`, `E6` by
`O1OpenAssembly03SingPins`, and the core, `E4`, `E7` by `O1OpenAssembly03SingRes`.

* `not_isBHCCPoly_of_open_cells12`: the O1 master reduction with the other twelve open cells
  (six Sing, six DPV `r ≥ 2`) as hypotheses.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- **O1 master reduction to twelve open cells.** `not_isBHCCPoly_of_open_cells13` with the Sing
cell `{0,3}` discharged by `o1SingCell03`. -/
theorem not_isBHCCPoly_of_open_cells12
    (h02 : O1SingCell02 K)
    (h01 : O1SingCell01 K) (h12 : O1SingCell12 K) (h0 : O1SingCell0 K) (h1 : O1SingCell1 K)
    (hW3ZeroNonzero : O1SingCellW3ZeroNonzero K)
    (h123_r2 : O1DPVCell123 K) (h02_r2 : O1DPVCell02 K)
    (h12_r2 : O1DPVCell12 K) (h01_r2 : O1DPVCell01 K) (h0_r2 : O1DPVCell0 K)
    (h1_r2 : O1DPVCell1 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open_cells13 o1SingCell03 h02 h01 h12 h0 h1 hW3ZeroNonzero h123_r2 h02_r2
    h12_r2 h01_r2 h0_r2 h1_r2 h

end IntegrableSystems.BHCC.GlobalO1
