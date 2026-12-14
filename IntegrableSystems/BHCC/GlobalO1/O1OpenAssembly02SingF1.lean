/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly02SingF3
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02F1Main

/-!
# O1 Sing cell `{0,2}`: `F1` reduced to `Z1` by the sheet theorem (`O1OpenAssembly02SingF1`)

The sheet theorem (`RegCascade.sheet_theorem_of_order`, `World2S2ZSheet`, Theorem G of
`docs/conjectures/o1-sing02-close.md`, sections 19-20) with Theorem R on face `3` excludes every
nondegenerate point of the leaf `F1` at which the `W₂` parameter `a0` is nonzero
(`S2Z.rl02_F1_pt`). What is left of `F1` is the stratum `Z1 ∪ core`: `c = 0`, `a = a1 e_{w13}`
(`a1 = 0` allowed) at **every** nondegenerate point. That stratum is **open**: there the faces
`0`, `1` share every slot of `Σ₀` and `λ` but no third face is known to be usable, so no pair
method applies (section 13 of the note).

* `O1Sing02Z1`: the residual statement (`F1` with `a0 = 0` at every nondegenerate point).
* `o1Sing02F1_of_Z1`: `O1Sing02Z1` implies `O1Sing02F1`.
* `o1SingCell02_of_Z1`: the Sing cell `{0,2}` from `O1Sing02Z1` alone.
* `not_isBHCCPoly_of_open_cells12_sing02Z1`: the O1 master reduction with `h02` replaced by
  `O1Sing02Z1`. The count of open cells stays twelve: the cell `{0,2}` is replaced by the
  smaller statement `O1Sing02Z1`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable (K : Type*) [Field K]

/-- **Residual stratum `Z1 ∪ core` of `F1`**: `c = 0`, `a = a1 e_{w13}` at every nondegenerate
`x`. -/
def O1Sing02Z1 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 2} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 2} x →
      S02F1 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 2) (normA Q x 3)
        (normA Q x 4) (normA Q x 5) ∧ normA Q x 0 = 0) → False

variable {K}
variable [IsAlgClosed K] [CharZero K]

/-- **`F1` from `Z1`** (the sheet theorem with Theorem R on `F1` with `a0 ≠ 0`). -/
theorem o1Sing02F1_of_Z1 (hZ1 : O1Sing02Z1 K) : O1Sing02F1 K := by
  intro Q h hT hall
  by_cases hex : ∃ x, NondegOnW3 Q {0, 2} x ∧ normA Q x 0 ≠ 0
  · obtain ⟨x, hx, ha⟩ := hex
    exact rl02_F1_pt h hT hx (hall x hx) ha
  · push Not at hex
    exact hZ1 Q h hT fun x hx ↦ ⟨hall x hx, hex x hx⟩

/-- **The Sing cell `{0,2}` from `Z1`**. -/
theorem o1SingCell02_of_Z1 (hZ1 : O1Sing02Z1 K) : O1SingCell02 K :=
  o1SingCell02_of_F1 (o1Sing02F1_of_Z1 hZ1)

omit [IsAlgClosed K] [CharZero K] in
/-- The reduction loses nothing: `O1Sing02Z1` follows from `O1Sing02F1`. -/
theorem o1Sing02Z1_of_F1 (hF1 : O1Sing02F1 K) : O1Sing02Z1 K :=
  fun Q h hT hall ↦ hF1 Q h hT fun x hx ↦ (hall x hx).1

/-- **O1 master reduction with the Sing cell `{0,2}` replaced by `Z1`.**
`not_isBHCCPoly_of_open_cells12` with `h02` discharged by `o1SingCell02_of_Z1`. -/
theorem not_isBHCCPoly_of_open_cells12_sing02Z1
    (hZ1 : O1Sing02Z1 K)
    (h01 : O1SingCell01 K) (h12 : O1SingCell12 K) (h0 : O1SingCell0 K) (h1 : O1SingCell1 K)
    (hW3ZeroNonzero : O1SingCellW3ZeroNonzero K)
    (h123_r2 : O1DPVCell123 K) (h02_r2 : O1DPVCell02 K)
    (h12_r2 : O1DPVCell12 K) (h01_r2 : O1DPVCell01 K) (h0_r2 : O1DPVCell0 K)
    (h1_r2 : O1DPVCell1 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open_cells12 (o1SingCell02_of_Z1 hZ1) h01 h12 h0 h1 hW3ZeroNonzero h123_r2
    h02_r2 h12_r2 h01_r2 h0_r2 h1_r2 h

end IntegrableSystems.BHCC.GlobalO1
