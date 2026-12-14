/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly2
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1Close

/-!
# O1 open-cell assembly with Sing `{1}` discharged (`O1OpenAssembly1`)

Combines `not_isBHCCPoly_of_open_cells2` with the unconditional Sing `{1}` exclusion
`S2Z.o1SingCell1_uncond` (eliminating `Dom ≠ ∅` via `sing1_domEmpty_of_sing1`,
classifying `Dom = ∅` into `{core, w02, w01, cancel}`, eliminating `w01` and `cancel`
via `World2S2ZSing1Dom0W01Cancel`, and eliminating `core` and `w02` via Theorems 3–5,
`World2S2ZSing1Dom0Local`, `World2S2ZSing1HZero`, and `World2S2ZSing1PolarKill`),
reducing unrestricted Problem O1 (`¬ IsBHCCPoly P` over `[Field K] [IsAlgClosed K]
[CharZero K]`) to **one** remaining open cell: `O1SingCell0`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1Branch2W2

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- **O1 master reduction to one open cell.** Discharges `O1SingCell1` unconditionally,
leaving only a single open cell: `O1SingCell0`. -/
theorem not_isBHCCPoly_of_open_cells1
    (h0 : O1SingCell0 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open_cells2 h0 S2Z.o1SingCell1_uncond h

end IntegrableSystems.BHCC.GlobalO1
