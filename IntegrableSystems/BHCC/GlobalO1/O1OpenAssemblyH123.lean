/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSingW3Ge3Close

/-!
# O1 open-cell assembly with the Sing cell `{1,2,3}` discharged (`O1OpenAssemblyH123`)

`O1SingCell123` (the hypothesis `h123` of `not_isBHCCPoly_of_open_cells`) follows from
`S2Z.false_of_sing_w3SuppEq_123` (`World2S2ZSingW3Ge3Close`), which needs neither the
`CertHole0Locus` certificate nor Lane `J_c`. The corollary `not_isBHCCPoly_of_open_cells14`
leaves the other fourteen open cells (seven Sing, seven DPV `r ≥ 2`) as hypotheses.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

/-- The open Sing cell `{1,2,3}` is closed. -/
theorem o1SingCell123 {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] : O1SingCell123 K :=
  fun _ h hT _ ↦ false_of_sing_w3SuppEq_123 h hT

/-- **O1 master reduction to fourteen open cells.** `not_isBHCCPoly_of_open_cells` with `h123`
discharged by `o1SingCell123`. -/
theorem not_isBHCCPoly_of_open_cells14 {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (h03 : O1SingCell03 K) (h02 : O1SingCell02 K)
    (h01 : O1SingCell01 K) (h12 : O1SingCell12 K) (h0 : O1SingCell0 K) (h1 : O1SingCell1 K)
    (hW3ZeroNonzero : O1SingCellW3ZeroNonzero K)
    (h03_r2' : O1DPVCell03A0 K) (h123_r2 : O1DPVCell123 K) (h02_r2 : O1DPVCell02 K)
    (h12_r2 : O1DPVCell12 K) (h01_r2 : O1DPVCell01 K) (h0_r2 : O1DPVCell0 K)
    (h1_r2 : O1DPVCell1 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open_cells o1SingCell123 h03 h02 h01 h12 h0 h1 hW3ZeroNonzero
    h03_r2' h123_r2 h02_r2 h12_r2 h01_r2 h0_r2 h1_r2 h

end IntegrableSystems.BHCC.GlobalO1
