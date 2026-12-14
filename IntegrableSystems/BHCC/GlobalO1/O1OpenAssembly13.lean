/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly03A0Nine
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03ExcAlg

/-!
# O1 open-cell assembly with the DPV cell `{0,3}`, `a = 0`, discharged (`O1OpenAssembly13`)

The open DPV cell `O1DPVCell03A0` (the hypothesis `h03_r2'` of `not_isBHCCPoly_of_open_cells14`) is
closed: outside the nine exceptional values of `ρ` by `O1OpenAssembly03A0Nine`, and at the nine
values by the two statements of polynomial algebra in characteristic zero,
`S2Z.cell03ExcR2AlgCZ` and `S2Z.cell03ExcGe3AlgCZ` (`…Cell03ExcAlg`).

* `o1DPVCell03A0_of_excAlgCZ`: `O1DPVCell03A0` from `Cell03ExcR2AlgCZ K`, `Cell03ExcGe3AlgCZ K`.
* `o1DPVCell03A0`: the cell is closed.
* `not_isBHCCPoly_of_open_cells13`: the O1 master reduction with the other thirteen open cells
  (seven Sing, six DPV `r ≥ 2`) as hypotheses.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- **The open cell `O1DPVCell03A0` from the two statements of polynomial algebra in
characteristic zero.** -/
theorem o1DPVCell03A0_of_excAlgCZ (hr2 : Cell03ExcR2AlgCZ K) (hr3 : Cell03ExcGe3AlgCZ K) :
    O1DPVCell03A0 K :=
  o1DPVCell03A0_of_excAlg hr2 hr3

/-- **The open DPV cell `{0,3}`, `a = 0`, `r ≥ 2`, is closed.** -/
theorem o1DPVCell03A0 : O1DPVCell03A0 K :=
  o1DPVCell03A0_of_excAlgCZ cell03ExcR2AlgCZ cell03ExcGe3AlgCZ

/-- **O1 master reduction to thirteen open cells.** `not_isBHCCPoly_of_open_cells14` with the DPV
cell `{0,3}`, `a = 0`, discharged by `o1DPVCell03A0`. -/
theorem not_isBHCCPoly_of_open_cells13
    (h03 : O1SingCell03 K) (h02 : O1SingCell02 K)
    (h01 : O1SingCell01 K) (h12 : O1SingCell12 K) (h0 : O1SingCell0 K) (h1 : O1SingCell1 K)
    (hW3ZeroNonzero : O1SingCellW3ZeroNonzero K)
    (h123_r2 : O1DPVCell123 K) (h02_r2 : O1DPVCell02 K)
    (h12_r2 : O1DPVCell12 K) (h01_r2 : O1DPVCell01 K) (h0_r2 : O1DPVCell0 K)
    (h1_r2 : O1DPVCell1 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open_cells14 h03 h02 h01 h12 h0 h1 hW3ZeroNonzero o1DPVCell03A0
    h123_r2 h02_r2 h12_r2 h01_r2 h0_r2 h1_r2 h

end IntegrableSystems.BHCC.GlobalO1
