/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly03A0
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03ExcR2
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03LO04Bridge

/-!
# The open DPV cell `{0,3}`, `a = 0`, reduced to the nine exceptional values of `ρ`

`O1DPVCell03A0` is **not** closed here. This file reduces it, relative to Theorem LO-04 on the ten
slots (`O1Cell03LO04`, a statement of polynomial algebra), to the case where `ρ = g3 / g0` is
identically one of the nine exceptional roots of unity (`cell03ExcPoly Q = 0`), and reduces that
case further to two statements of polynomial algebra.

* `O1Cell03LO04 K`: `LO04Fin10 ρ` for every `ρ ≠ 0` with `ρ⁶ ≠ 1` and `ρ⁵ ≠ -1`.
* `cell03LO04At_of_fin10`: `O1Cell03LO04 K` gives Theorem LO-04 on the 4-cube (`Cell03LO04At g0 g3`)
  whenever `g3⁶ ≠ g0⁶`, `g3⁵ ≠ -g0⁵` (through `lo04_vertex4`).
* `O1DPVCell03A0ExcR2`, `O1DPVCell03A0ExcGe3`: the residual Props `O1DPVCell03A0R2`,
  `O1DPVCell03A0Ge3` with the extra hypothesis `cell03ExcPoly Q = 0`.
* `o1DPVCell03A0R2_of_exc`, `o1DPVCell03A0Ge3_of_exc`, `o1DPVCell03A0_of_exc`: the reductions,
  relative to `O1Cell03LO04 K`.
* `o1DPVCell03A0ExcR2_of_alg`, `o1DPVCell03A0ExcGe3_of_alg`: the exceptional residuals follow from
  the polynomial-algebra Props `Cell03ExcR2Alg K`, `Cell03ExcGe3Alg K`.
* `not_isBHCCPoly_of_open_cells14_03A0_exc`: the O1 master reduction with the cell `{0,3}`, `a = 0`
  replaced by `O1Cell03LO04`, `O1DPVCell03A0ExcR2` and `O1DPVCell03A0ExcGe3`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV revDirPoly)
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

section Residual

variable (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]

/-- **Theorem LO-04 on the ten slots, for every non-exceptional `ρ`** (polynomial algebra). -/
def O1Cell03LO04 : Prop :=
  ∀ ρ : K, ρ ≠ 0 → ρ ^ 6 ≠ 1 → ρ ^ 5 ≠ -1 → Cell03LO04.LO04Fin10 ρ

/-- **Residual of the open DPV cell `{0,3}`, `a = 0`, at `r = 2`: exceptional `ρ`.** The Prop
`O1DPVCell03A0R2` with the extra hypothesis `cell03ExcPoly Q = 0`: the ratio `ρ = g3 / g0` of the
off-pole gradients of `complementPoly Q` at `lagW3 3`, `lagW3 0` is, at every `x`, a root of
`(ρ - 1)(ρ² + ρ + 1)(ρ² - ρ + 1)(ρ⁴ - ρ³ + ρ² - ρ + 1)`. -/
def O1DPVCell03A0ExcR2 : Prop :=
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
      ¬ (thetaDataOf (complementPoly (revDirPoly Q)) x).Survivor) →
    cell03ExcPoly Q = 0 → False

/-- **Residual of the open DPV cell `{0,3}`, `a = 0`, at `r ≥ 3`: exceptional `ρ`.** The Prop
`O1DPVCell03A0Ge3` with the extra hypothesis `cell03ExcPoly Q = 0`. -/
def O1DPVCell03A0ExcGe3 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
    W3SuppEq Q {0, 3} → 3 ≤ globalMinOrderBT (dpvCandR h) →
    (∀ k : Fin 6, clearedGradX (complementPoly Q) (w2V k) = 0) →
    ttWr (complementPoly Q) (singV 0) ≠ 0 → ttWr (complementPoly Q) (singV 3) ≠ 0 →
    ¬ PairDerivations (complementPoly Q) 0 4 →
    (∀ u : Vertex 4, u ≠ bot4V → u ≠ top4V → u 0 = false ∨ u 3 = false →
      clearedGradX Q u = 0) →
    cell03ExcPoly Q = 0 → False

end Residual

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

omit [IsAlgClosed K] in
/-- **Theorem LO-04 on the 4-cube from Theorem LO-04 on the ten slots.** -/
theorem cell03LO04At_of_fin10 (hLO : O1Cell03LO04 K) (g0 g3 : K) (hg0 : g0 ≠ 0) (hg3 : g3 ≠ 0)
    (h6 : g3 ^ 6 ≠ g0 ^ 6) (h5 : g3 ^ 5 ≠ -g0 ^ 5) : Cell03LO04At g0 g3 := by
  have hρ0 : g3 / g0 ≠ 0 := div_ne_zero hg3 hg0
  have hρ6 : (g3 / g0) ^ 6 ≠ 1 := by
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ hg0)]
    exact h6
  have hρ5 : (g3 / g0) ^ 5 ≠ -1 := by
    rw [div_pow, Ne, div_eq_iff (pow_ne_zero _ hg0)]
    intro h
    exact h5 (by rw [h]; ring)
  intro H L k a hH hL hH0 hL0 hHMA hLMA hHtop hLtop hid
  exact Cell03LO04.lo04_vertex4 hg0 hg3 (hLO _ hρ0 hρ6 hρ5) hH hL hH0 hL0 hHMA hLMA hHtop hLtop hid

/-- **The residual at `r = 2` from its exceptional part**, relative to LO-04 on the ten slots. -/
theorem o1DPVCell03A0R2_of_exc (hLO : O1Cell03LO04 K) (hexc : O1DPVCell03A0ExcR2 K) :
    O1DPVCell03A0R2 K := by
  intro Q h hT hr2 ha hW0 hW3 hPD hg hg'
  by_cases hE : cell03ExcPoly Q = 0
  · exact hexc Q h hT hr2 ha hW0 hW3 hPD hg hg' hE
  · exact false_of_dpv_cell03A0_of_excPoly_ne h hT hr2.ge ha hE (cell03LO04At_of_fin10 hLO)

/-- **The residual at `r ≥ 3` from its exceptional part**, relative to LO-04 on the ten slots. -/
theorem o1DPVCell03A0Ge3_of_exc (hLO : O1Cell03LO04 K) (hexc : O1DPVCell03A0ExcGe3 K) :
    O1DPVCell03A0Ge3 K := by
  intro Q h hT hr3 ha hW0 hW3 hPD hsupp
  by_cases hE : cell03ExcPoly Q = 0
  · exact hexc Q h hT hr3 ha hW0 hW3 hPD hsupp hE
  · exact false_of_dpv_cell03A0_of_excPoly_ne h hT (by omega) ha hE (cell03LO04At_of_fin10 hLO)

/-- The exceptional residual at `r = 2` follows from the polynomial-algebra Prop
`Cell03ExcR2Alg K`. -/
theorem o1DPVCell03A0ExcR2_of_alg (hAlg : Cell03ExcR2Alg K) : O1DPVCell03A0ExcR2 K :=
  fun _ h hT hr2 ha _ _ _ _ _ hE ↦ false_of_dpv_cell03A0_r2_of_excAlg hAlg h hT hr2 ha hE

/-- The exceptional residual at `r ≥ 3` follows from the polynomial-algebra Prop
`Cell03ExcGe3Alg K`. -/
theorem o1DPVCell03A0ExcGe3_of_alg (hAlg : Cell03ExcGe3Alg K) : O1DPVCell03A0ExcGe3 K :=
  fun _ h hT hr3 ha _ _ _ _ hE ↦ false_of_dpv_cell03A0_ge3_of_excAlg hAlg h hT hr3 ha hE

/-- **The open cell `O1DPVCell03A0` from LO-04 on the ten slots and the two exceptional
residuals.** -/
theorem o1DPVCell03A0_of_exc (hLO : O1Cell03LO04 K) (hr2 : O1DPVCell03A0ExcR2 K)
    (hr3 : O1DPVCell03A0ExcGe3 K) : O1DPVCell03A0 K :=
  o1DPVCell03A0_of_residual (o1DPVCell03A0R2_of_exc hLO hr2) (o1DPVCell03A0Ge3_of_exc hLO hr3)

/-- **O1 master reduction with the cell `{0,3}`, `a = 0`, reduced to exceptional `ρ`.**
`not_isBHCCPoly_of_open_cells14` with `O1DPVCell03A0` replaced by Theorem LO-04 on the ten slots
(`O1Cell03LO04`) and the two exceptional residuals. -/
theorem not_isBHCCPoly_of_open_cells14_03A0_exc
    (h03 : O1SingCell03 K) (h02 : O1SingCell02 K)
    (h01 : O1SingCell01 K) (h12 : O1SingCell12 K) (h0 : O1SingCell0 K) (h1 : O1SingCell1 K)
    (hW3ZeroNonzero : O1SingCellW3ZeroNonzero K)
    (hLO04 : O1Cell03LO04 K)
    (h03A0_exc_r2 : O1DPVCell03A0ExcR2 K) (h03A0_exc_ge3 : O1DPVCell03A0ExcGe3 K)
    (h123_r2 : O1DPVCell123 K) (h02_r2 : O1DPVCell02 K)
    (h12_r2 : O1DPVCell12 K) (h01_r2 : O1DPVCell01 K) (h0_r2 : O1DPVCell0 K)
    (h1_r2 : O1DPVCell1 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open_cells14 h03 h02 h01 h12 h0 h1 hW3ZeroNonzero
    (o1DPVCell03A0_of_exc hLO04 h03A0_exc_r2 h03A0_exc_ge3) h123_r2 h02_r2 h12_r2 h01_r2 h0_r2
    h1_r2 h

end IntegrableSystems.BHCC.GlobalO1
