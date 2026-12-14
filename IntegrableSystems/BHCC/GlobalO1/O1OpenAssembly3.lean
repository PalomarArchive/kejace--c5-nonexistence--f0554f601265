/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly4
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroKleinNZ
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroKlein0Final

/-!
# O1 open-cell assembly with `W₃ = 0` discharged (`O1OpenAssembly3`)

Combines `not_isBHCCPoly_of_open_cells4` with the unconditional `W₃ = 0` exclusion:
- Theorem B (`World2S2ZW3ZeroKleinNZ.kleinZero_of_singData_w3Zero`): every `SingData Q`
  with `∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0` satisfies `KleinZero Q`.
- Theorem C + R1/R2/R3 (`World2S2ZW3ZeroKlein0Final.false_of_singData_w3Zero_aNe0_kleinZero`):
  no `SingData Q` with `W₃ = 0` and `KleinZero Q` exists.

This discharges `O1SingCellW3ZeroNonzero` unconditionally, reducing unrestricted Problem O1
(`¬ IsBHCCPoly P` over `[Field K] [IsAlgClosed K] [CharZero K]`) to **three** open cells:
`O1SingCell12`, `O1SingCell0`, `O1SingCell1`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- **Unconditional `W₃ = 0` exclusion:** no `SingData Q` with every weight-3 cleared gradient
zero exists over an algebraically closed field of characteristic zero. -/
theorem false_of_singData_w3Zero {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) (hW3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0) : False :=
  W3Zero.false_of_singData_w3Zero_aNe0_kleinZero h hW3
    (W3Zero.kleinZero_of_singData_w3Zero h hW3)

/-- Unconditional discharge of `O1SingCellW3ZeroNonzero`. -/
theorem o1SingCellW3ZeroNonzero_uncond : O1SingCellW3ZeroNonzero K :=
  fun _ h hW3 _ _ ↦ false_of_singData_w3Zero h hW3

/-- **O1 master reduction to three open cells.** Discharges `O1SingCellW3ZeroNonzero`
unconditionally, leaving only three Sing open cells:
`O1SingCell12`, `O1SingCell0`, `O1SingCell1`. -/
theorem not_isBHCCPoly_of_open_cells3
    (h12 : O1SingCell12 K) (h0 : O1SingCell0 K) (h1 : O1SingCell1 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open_cells4 h12 h0 h1 o1SingCellW3ZeroNonzero_uncond h

end IntegrableSystems.BHCC.GlobalO1
