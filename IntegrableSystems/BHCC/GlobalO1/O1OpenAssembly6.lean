/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly12
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DegW3OneTwoDualDr
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1PoleR2Main

/-!
# O1 open-cell assembly reducing all six DPV `r ≥ 2` cells to the Sing cells (`O1OpenAssembly6`)

For any `DoublePoleVanishData Q` with `2 ≤ globalMinOrderBT (dpvCandR h)`,
`layeredGradG_eq_zero_of_r2` supplies `hSing` for `complementPoly Q`, giving
`SingData (complementPoly Q)` directly (`singData_complementPoly_of_dpv_r2`).

As a consequence:
* `O1DPVCell123` is closed unconditionally via the already-committed `false_of_sing_w3SuppEq_123`;
* Each of the remaining five DPV `r ≥ 2` cells (`{0,2}`, `{1,2}`, `{0,1}`, `{0}`, `{1}`) follows
  directly from the corresponding Sing cell (`O1SingCell02`, `O1SingCell12`, `O1SingCell01`,
  `O1SingCell0`, `O1SingCell1`) via `singData_*_cert`;
* `not_isBHCCPoly_of_open_cells6` reduces `¬ IsBHCCPoly P` to the **six Sing open cells alone**.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- Every `DoublePoleVanishData Q` with `r ≥ 2` yields `SingData (complementPoly Q)`. -/
theorem singData_complementPoly_of_dpv_r2
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr : 2 ≤ globalMinOrderBT (dpvCandR h)) :
    SingData (complementPoly Q) :=
  have hR := doublePoleVanishData_complementPoly h
  { hQ := hR.hQ
    hα := hR.hα
    hΔ := hR.hΔ
    hW0 := h.hW0R
    hW0R := by rw [complementPoly_involutive]; exact h.hW0
    hα1 := h.hα1R
    hA1 := h.hA1R
    hB1 := h.hB1R
    hSing := fun x₀ x₁ x₂ x₃ hg v₂ _ ↦
      layeredGradG_eq_zero_of_r2 (dpvCandR h) hR.hΔ
        (by rw [complementPoly_involutive]; exact h.hW0) hr x₀ x₁ x₂ x₃ hg v₂
    hS2Z := h.hS2ZR }

/-- The open DPV cell `{1,2,3}` (`r ≥ 2`) is closed unconditionally via
`false_of_sing_w3SuppEq_123`. -/
theorem o1DPVCell123 : O1DPVCell123 K := fun _ h hT hr ↦
  false_of_sing_w3SuppEq_123 (singData_complementPoly_of_dpv_r2 h hr) hT

/-- `O1DPVCell02` follows from `O1SingCell02`. -/
theorem o1DPVCell02_of_singCell02 (h02 : O1SingCell02 K) : O1DPVCell02 K := fun _ h hT hr ↦
  have hS := singData_complementPoly_of_dpv_r2 h hr
  h02 _ hS hT (singData_two02_cert hS hT)

/-- `O1DPVCell12` follows from `O1SingCell12`. -/
theorem o1DPVCell12_of_singCell12 (h12 : O1SingCell12 K) : O1DPVCell12 K := fun _ h hT hr ↦
  have hS := singData_complementPoly_of_dpv_r2 h hr
  h12 _ hS hT (singData_two12_cert hS hT)

/-- `O1DPVCell01` follows from `O1SingCell01`. -/
theorem o1DPVCell01_of_singCell01 (h01 : O1SingCell01 K) : O1DPVCell01 K := fun _ h hT hr ↦
  have hS := singData_complementPoly_of_dpv_r2 h hr
  h01 _ hS hT (singData_two01_cert hS hT)

/-- `O1DPVCell0` follows from `O1SingCell0`. -/
theorem o1DPVCell0_of_singCell0 (h0 : O1SingCell0 K) : O1DPVCell0 K := fun _ h hT hr ↦
  have hS := singData_complementPoly_of_dpv_r2 h hr
  h0 _ hS hT (singData_one0_cert hS hT)

/-- `O1DPVCell1` follows from `O1SingCell1`. -/
theorem o1DPVCell1_of_singCell1 (h1 : O1SingCell1 K) : O1DPVCell1 K := fun _ h hT hr ↦
  have hS := singData_complementPoly_of_dpv_r2 h hr
  h1 _ hS hT (singData_one1_cert hS hT)

/-- **O1 master reduction to six open cells.** Discharges `O1DPVCell123` unconditionally and
reduces the remaining five DPV `r ≥ 2` cells to the corresponding Sing cells, leaving only the
six Sing open cells (`{0,2}`, `{0,1}`, `{1,2}`, `{0}`, `{1}`, `W₃ = 0`). -/
theorem not_isBHCCPoly_of_open_cells6
    (h02 : O1SingCell02 K) (h01 : O1SingCell01 K) (h12 : O1SingCell12 K)
    (h0 : O1SingCell0 K) (h1 : O1SingCell1 K) (hW3ZeroNonzero : O1SingCellW3ZeroNonzero K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open_cells12 h02 h01 h12 h0 h1 hW3ZeroNonzero
    o1DPVCell123
    (o1DPVCell02_of_singCell02 h02)
    (o1DPVCell12_of_singCell12 h12)
    (o1DPVCell01_of_singCell01 h01)
    (o1DPVCell0_of_singCell0 h0)
    (o1DPVCell1_of_singCell1 h1)
    h

end IntegrableSystems.BHCC.GlobalO1
