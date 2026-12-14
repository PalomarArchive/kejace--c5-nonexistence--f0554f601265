/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly03A0LO04
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03LO04Cubic

/-!
# The open DPV cell `{0,3}`, `a = 0`: empty unless `ρ` is one of nine roots of unity

`O1DPVCell03A0` is **not** closed. This file proves the theorem of section 8 of
`docs/conjectures/o1-dpv-cell03-inf04.md` in Lean, for every `r ≥ 2`: a DPV polynomial of the cell
whose ratio `ρ = g3 / g0` is not identically one of the nine exceptional roots of unity
(`ρ = 1`, `ρ² + ρ + 1 = 0`, `ρ² - ρ + 1 = 0`, `ρ⁴ - ρ³ + ρ² - ρ + 1 = 0`) does not exist.

* `o1Cell03LO04`: Theorem LO-04 on the ten slots for every non-exceptional `ρ` (no hypothesis):
  `Cell03LO04.noHighSemiInv` (no multiaffine semi-invariant of degree `≥ 3`),
  `Cell03LO04.lo04Fin10_of_noHigh` (degrees one and two, coprime pairs).
* `false_of_dpv_cell03A0_of_cell03ExcPoly_ne`: the cell is empty when `cell03ExcPoly Q ≠ 0`.
* `o1DPVCell03A0_of_excResidual`: `O1DPVCell03A0` from the two exceptional residuals
  `O1DPVCell03A0ExcR2`, `O1DPVCell03A0ExcGe3`.
* `o1DPVCell03A0_of_excAlg`: `O1DPVCell03A0` from the two statements of polynomial algebra
  `Cell03ExcR2Alg K`, `Cell03ExcGe3Alg K`.
* `not_isBHCCPoly_of_open_cells14_03A0_nine`: the O1 master reduction, with the cell `{0,3}`,
  `a = 0`, replaced by its two exceptional residuals. The number of open cells is unchanged
  (fourteen); the cell `{0,3}`, `a = 0` is restricted to the nine exceptional values of `ρ`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

omit [IsAlgClosed K] in
/-- **Theorem LO-04 on the ten slots, for every non-exceptional `ρ`.** -/
theorem o1Cell03LO04 : O1Cell03LO04 K :=
  o1Cell03LO04_of_noHigh fun _ h0 h1 hm1 ↦ Cell03LO04.noHighSemiInv h0 h1 hm1

/-- **The cell is empty unless `ρ` is exceptional (note, section 8), every `r ≥ 2`.** A DPV
polynomial `Q` of the cell `{0,3}`, `a = 0`, with `r ≥ 2` and `cell03ExcPoly Q ≠ 0` does not
exist. -/
theorem false_of_dpv_cell03A0_of_cell03ExcPoly_ne {Q : MvPolynomial (IntegrableSystems.Cube.Vertex 4) K}
    (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {0, 3})
    (hr : 2 ≤ globalMinOrderBT (dpvCandR h))
    (ha : ∀ k : Fin 6, clearedGradX (complementPoly Q) (w2V k) = 0)
    (hexc : cell03ExcPoly Q ≠ 0) : False :=
  false_of_dpv_cell03A0_of_excPoly_ne h hT hr ha hexc (cell03LO04At_of_fin10 o1Cell03LO04)

/-- **The open cell `O1DPVCell03A0` from its two exceptional residuals.** -/
theorem o1DPVCell03A0_of_excResidual (hr2 : O1DPVCell03A0ExcR2 K)
    (hr3 : O1DPVCell03A0ExcGe3 K) : O1DPVCell03A0 K :=
  o1DPVCell03A0_of_exc o1Cell03LO04 hr2 hr3

/-- **The open cell `O1DPVCell03A0` from two statements of polynomial algebra.** -/
theorem o1DPVCell03A0_of_excAlg (hr2 : Cell03ExcR2Alg K) (hr3 : Cell03ExcGe3Alg K) :
    O1DPVCell03A0 K :=
  o1DPVCell03A0_of_excResidual (o1DPVCell03A0ExcR2_of_alg hr2) (o1DPVCell03A0ExcGe3_of_alg hr3)

/-- **O1 master reduction with the cell `{0,3}`, `a = 0`, restricted to the nine exceptional
values of `ρ`.** `not_isBHCCPoly_of_open_cells14` with `O1DPVCell03A0` replaced by
`O1DPVCell03A0ExcR2` and `O1DPVCell03A0ExcGe3`. -/
theorem not_isBHCCPoly_of_open_cells14_03A0_nine
    (h03 : O1SingCell03 K) (h02 : O1SingCell02 K)
    (h01 : O1SingCell01 K) (h12 : O1SingCell12 K) (h0 : O1SingCell0 K) (h1 : O1SingCell1 K)
    (hW3ZeroNonzero : O1SingCellW3ZeroNonzero K)
    (h03A0_exc_r2 : O1DPVCell03A0ExcR2 K) (h03A0_exc_ge3 : O1DPVCell03A0ExcGe3 K)
    (h123_r2 : O1DPVCell123 K) (h02_r2 : O1DPVCell02 K)
    (h12_r2 : O1DPVCell12 K) (h01_r2 : O1DPVCell01 K) (h0_r2 : O1DPVCell0 K)
    (h1_r2 : O1DPVCell1 K)
    {P : MvPolynomial (IntegrableSystems.Cube.Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open_cells14_03A0_exc h03 h02 h01 h12 h0 h1 hW3ZeroNonzero o1Cell03LO04
    h03A0_exc_r2 h03A0_exc_ge3 h123_r2 h02_r2 h12_r2 h01_r2 h0_r2 h1_r2 h

end IntegrableSystems.BHCC.GlobalO1
