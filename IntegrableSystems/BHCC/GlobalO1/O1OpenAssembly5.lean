/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly6
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02Z1

/-!
# O1 open-cell assembly with Sing `{0,2}` and all six DPV `r ≥ 2` cells discharged (`O1OpenAssembly5`)

Combines `not_isBHCCPoly_of_open_cells6` (all six DPV `r ≥ 2` cells reduced to Sing cells)
with the unconditional Sing `{0,2}` closure `S2Z.o1SingCell02` (`World2S2ZSing02Z1`, powered by
Engine E2 `World2S2ZUnitLinks*`), leaving **five** open cells:
`O1SingCell01`, `O1SingCell12`, `O1SingCell0`, `O1SingCell1`, `O1SingCellW3ZeroNonzero`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- **O1 master reduction to five open cells.** Discharges `O1SingCell02` unconditionally
via `o1SingCell02` (and hence also `O1DPVCell02`), leaving only five Sing open cells. -/
theorem not_isBHCCPoly_of_open_cells5
    (h01 : O1SingCell01 K) (h12 : O1SingCell12 K) (h0 : O1SingCell0 K)
    (h1 : O1SingCell1 K) (hW3ZeroNonzero : O1SingCellW3ZeroNonzero K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open_cells6 o1SingCell02 h01 h12 h0 h1 hW3ZeroNonzero h

end IntegrableSystems.BHCC.GlobalO1
