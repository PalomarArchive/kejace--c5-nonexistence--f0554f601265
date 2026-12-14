/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly3
public import IntegrableSystems.BHCC.GlobalO1.O1Sing12Uncond

/-!
# O1 open-cell assembly with Sing `{1,2}` discharged (`O1OpenAssembly2`)

Combines `not_isBHCCPoly_of_open_cells3` with the unconditional Sing `{1,2}` exclusion
`o1SingCell12_uncond` (all 15/15 exceptional leaves — core + 14 off-core — plus the
complete `World2S2ZSing12Main` / `B1.1` certificate cover), reducing unrestricted
Problem O1 (`¬ IsBHCCPoly P` over `[Field K] [IsAlgClosed K] [CharZero K]`) to **two**
open cells: `O1SingCell0` and `O1SingCell1`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- **O1 master reduction to two open cells.** Discharges `O1SingCell12` unconditionally
(and hence also `O1DPVCell12`), leaving only two Sing open cells:
`O1SingCell0` and `O1SingCell1`. -/
theorem not_isBHCCPoly_of_open_cells2
    (h0 : O1SingCell0 K) (h1 : O1SingCell1 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open_cells3 (o1SingCell12_uncond K) h0 h1 h

end IntegrableSystems.BHCC.GlobalO1
