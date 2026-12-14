/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.Spec
import IntegrableSystems.BHCC.GlobalO1.O1OpenAssemblyH123
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2TwoLagSingBridge
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2TwoLagSing12Z4c
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing0Close
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1Close
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroKleinNZ
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroKlein0Final

/-! Unconditional O1 assembly from the eight direct singular-cell closures. -/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1Branch2W2

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- **Unconditional resolution of Problem O1.** Over any algebraically closed field `K` of
characteristic zero, no multiaffine 4D polynomial satisfies the black-box higher-dimensional
cube-consistency condition `IsBHCCPoly P`. -/
theorem not_isBHCCPoly
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_sing_cells o1SingCell123
    TwoLagSingBridge.o1SingCell03_direct TwoLagSingBridge.o1SingCell02_direct
    TwoLagSingBridge.o1SingCell01_direct
    (TwoLagSingBridge.o1SingCell12_of_Z4c S2Z.TwoLagSing12Z4c.sing12_Z4c_false)
    S2Z.Sing0Close.o1SingCell0_uncond S2Z.o1SingCell1_uncond
    (fun _ hs hW3 _ _ ↦ S2Z.W3Zero.false_of_singData_w3Zero_aNe0_kleinZero hs hW3
      (S2Z.W3Zero.kleinZero_of_singData_w3Zero hs hW3)) h

/-- Equivalent negation form of the unconditional Problem O1 theorem. -/
theorem no_bhcc_poly (P : MvPolynomial (Vertex 4) K) : ¬ IsBHCCPoly P :=
  not_isBHCCPoly

end IntegrableSystems.BHCC.GlobalO1
