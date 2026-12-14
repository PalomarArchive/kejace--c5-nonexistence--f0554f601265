/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssemblyH123
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03Inf

/-!
# The open DPV cell `{0,3}`, `a = 0`, reduced to two residual Props (`O1OpenAssembly03A0`)

`O1DPVCell03A0` is **not** closed. This file replaces it, in the O1 master reduction, by its two
residual parts, each carrying every kernel-checked restriction of the cell as a hypothesis
(`S2Z.dpvCell03A0_of_residual`, `World2S2FlatBotRevS2Ge3Cell03Inf`):

* `O1DPVCell03A0R2`, the part `r = 2`: the lower top `-c10/c11` of `R = complementPoly Q` depends
  on `X_{singV 0}` and on `X_{singV 3}`; `PairDerivations R 0 4` fails; and at Zariski-dense `x`
  the tangent-cone data of `R`, and of `complementPoly (revDirPoly Q)`, lie on `gUniv = 0` outside
  the survivor families.
* `O1DPVCell03A0Ge3`, the part `r ≥ 3`: the same two Wronskians are nonzero, `PairDerivations R 0 4`
  fails, and the cleared gradient of `Q` vanishes at every middle vertex `u` with `u 0 = false` or
  `u 3 = false`, so its support lies in `{w2V 3, lagW3 1, lagW3 2}` (the six residual support
  patterns of `scripts/cas/o1-r3-dpv/results/residuals.txt`).

`o1DPVCell03A0_of_residual` and `not_isBHCCPoly_of_open_cells14_03A0_residual` are the reductions.
The number of open cells is unchanged (fourteen); the cell `{0,3}` is split in two sharper parts.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV revDirPoly)
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

section Residual

variable (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]

/-- **Residual of the open DPV cell `{0,3}`, `a = 0`, at `r = 2`.** -/
def O1DPVCell03A0R2 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
    W3SuppEq Q {0, 3} → globalMinOrderBT (dpvCandR h) = 2 →
    (∀ k : Fin 6, clearedGradX (complementPoly Q) (w2V k) = 0) →
    ttWr (complementPoly Q) (singV 0) ≠ 0 → ttWr (complementPoly Q) (singV 3) ≠ 0 →
    ¬ PairDerivations (complementPoly Q) 0 4 →
    (∀ F : MvPolynomial (Fin 4) K, F ≠ 0 → ∃ x : Fin 4 → K, eval x F ≠ 0 ∧
      (thetaDataOf (complementPoly Q) x).gUniv = 0 ∧
      ¬ (thetaDataOf (complementPoly Q) x).Survivor) →
    (∀ F : MvPolynomial (Fin 4) K, F ≠ 0 → ∃ x : Fin 4 → K, eval x F ≠ 0 ∧
      (thetaDataOf (complementPoly (revDirPoly Q)) x).gUniv = 0 ∧
      ¬ (thetaDataOf (complementPoly (revDirPoly Q)) x).Survivor) → False

/-- **Residual of the open DPV cell `{0,3}`, `a = 0`, at `r ≥ 3`.** -/
def O1DPVCell03A0Ge3 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
    W3SuppEq Q {0, 3} → 3 ≤ globalMinOrderBT (dpvCandR h) →
    (∀ k : Fin 6, clearedGradX (complementPoly Q) (w2V k) = 0) →
    ttWr (complementPoly Q) (singV 0) ≠ 0 → ttWr (complementPoly Q) (singV 3) ≠ 0 →
    ¬ PairDerivations (complementPoly Q) 0 4 →
    (∀ u : Vertex 4, u ≠ bot4V → u ≠ top4V → u 0 = false ∨ u 3 = false →
      clearedGradX Q u = 0) → False

end Residual

/-- **The open cell `O1DPVCell03A0` from its two residual parts.** -/
theorem o1DPVCell03A0_of_residual {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (hr2 : O1DPVCell03A0R2 K) (hr3 : O1DPVCell03A0Ge3 K) : O1DPVCell03A0 K :=
  dpvCell03A0_of_residual hr2 hr3

/-- **O1 master reduction with the cell `{0,3}` split in its two residual parts.**
`not_isBHCCPoly_of_open_cells14` with `O1DPVCell03A0` replaced by `O1DPVCell03A0R2` and
`O1DPVCell03A0Ge3`. -/
theorem not_isBHCCPoly_of_open_cells14_03A0_residual {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K]
    (h03 : O1SingCell03 K) (h02 : O1SingCell02 K)
    (h01 : O1SingCell01 K) (h12 : O1SingCell12 K) (h0 : O1SingCell0 K) (h1 : O1SingCell1 K)
    (hW3ZeroNonzero : O1SingCellW3ZeroNonzero K)
    (h03A0_r2 : O1DPVCell03A0R2 K) (h03A0_ge3 : O1DPVCell03A0Ge3 K)
    (h123_r2 : O1DPVCell123 K) (h02_r2 : O1DPVCell02 K)
    (h12_r2 : O1DPVCell12 K) (h01_r2 : O1DPVCell01 K) (h0_r2 : O1DPVCell0 K)
    (h1_r2 : O1DPVCell1 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open_cells14 h03 h02 h01 h12 h0 h1 hW3ZeroNonzero
    (o1DPVCell03A0_of_residual h03A0_r2 h03A0_ge3) h123_r2 h02_r2 h12_r2 h01_r2 h0_r2 h1_r2 h

end IntegrableSystems.BHCC.GlobalO1
