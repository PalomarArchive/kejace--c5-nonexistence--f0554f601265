/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly5
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01Geo
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01USBounds

/-!
# O1 open-cell assembly with Sing `{0,1}` discharged (`O1OpenAssembly4`)

Combines `not_isBHCCPoly_of_open_cells5` with the unconditional Sing `{0,1}` closure
`o1SingCell01_of_geometry sing01GeometryAvailable` (discharging both `O1SingCell01`
and `O1DPVCell01`), leaving **four** open cells:
`O1SingCell12`, `O1SingCell0`, `O1SingCell1`, `O1SingCellW3ZeroNonzero`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- Unconditional Sing `{0,1}` exclusion, combining the two-anchor geometry
`sing01GeometryAvailable` with the U+S exceptional linear bounds `o1SingCell01_of_geometry`. -/
theorem o1SingCell01_uncond : O1SingCell01 K :=
  IntegrableSystems.BHCC.GlobalO1.o1SingCell01_of_geometry sing01GeometryAvailable

/-- **O1 master reduction to four open cells.** Discharges `O1SingCell01` unconditionally
(and hence also `O1DPVCell01`), leaving only four Sing open cells:
`O1SingCell12`, `O1SingCell0`, `O1SingCell1`, `O1SingCellW3ZeroNonzero`. -/
theorem not_isBHCCPoly_of_open_cells4
    (h12 : O1SingCell12 K) (h0 : O1SingCell0 K)
    (h1 : O1SingCell1 K) (hW3ZeroNonzero : O1SingCellW3ZeroNonzero K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open_cells5 o1SingCell01_uncond h12 h0 h1 hW3ZeroNonzero h

end IntegrableSystems.BHCC.GlobalO1
