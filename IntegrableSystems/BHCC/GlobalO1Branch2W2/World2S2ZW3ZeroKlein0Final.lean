/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroMoves
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroR2Close
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroR1Close

/-!
# Final Unconditional Exclusion of `W₃ = 0, a ≠ 0, Klein = 0` (`O1SingCellW3ZeroNonzero`)

Combines:
1. `global_trichotomy_of_w3Zero_kleinZero` (`World2S2ZW3ZeroMoves.lean`):
   every `SingData Q` with `W₃ = 0` and `KleinZero Q` falls globally into
   `IsGlobalR1 Q ∨ IsGlobalR2 Q ∨ IsGlobalR3 Q`.
2. `false_of_isGlobalR1` (`World2S2ZW3ZeroR1Close.lean`): unconditional R1 exclusion.
3. `false_of_isGlobalR2` (`World2S2ZW3ZeroR2Close.lean`): unconditional R2 exclusion.
4. `false_of_isGlobalR3` (`World2S2ZW3ZeroMoves.lean`, wiring `World2S2ZW3ZeroR3.false_of_w3Zero_R3`):
   unconditional R3 exclusion.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero

open MvPolynomial _root_.IntegrableSystems.Cube
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelInf
open IntegrableSystems.BHCC.GlobalO1Branch2W2

variable {K : Type*} [Field K]

/-- **Unconditional Global Exclusion of `W₃ = 0, a ≠ 0, Klein = 0` (`O1SingCellW3ZeroNonzero`):**
No `SingData Q` with `W₃ = 0` (`∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0`) and `KleinZero Q`
exists over an algebraically closed field of characteristic zero. -/
theorem false_of_singData_w3Zero_aNe0_kleinZero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hw3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0)
    (hK : KleinZero Q) : False := by
  rcases global_trichotomy_of_w3Zero_kleinZero h hw3 hK with hR1 | hR2 | hR3
  · exact false_of_isGlobalR1 h hw3 hK hR1
  · exact false_of_isGlobalR2 h hw3 hR2
  · exact false_of_isGlobalR3 h hw3 hR3

#print axioms false_of_singData_w3Zero_aNe0_kleinZero

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero
