/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing0Close

/-!
# Unconditional Resolution of Problem O1 (`O1Main`)

Combines the master O1 assembly `not_isBHCCPoly_of_open_cells1` (which discharges every orbit
except `O1SingCell0`, including the unconditional closure of `O1SingCell1` via
`S2Z.o1SingCell1_uncond`) with the unconditional closure of the final open cell `O1SingCell0`
(`S2Z.Sing0Close.o1SingCell0_uncond`, combining Theorem N01 `Sing0N01.not_van01` and the
universal 14-column `Sing {0}` closure `Sing0OffCore.sing0_all_false_of_not_van01`).

This proves the **unconditional non-existence of multiaffine 4D BHCC polynomials** over any
algebraically closed field of characteristic zero:

> **Theorem (`not_isBHCCPoly`).** For any algebraically closed field `K` of characteristic zero,
> there is no multiaffine polynomial `P : MvPolynomial (Vertex 4) K` satisfying `IsBHCCPoly P`.
-/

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
  not_isBHCCPoly_of_open_cells1 S2Z.Sing0Close.o1SingCell0_uncond h

/-- Equivalent negation form of the unconditional Problem O1 theorem. -/
theorem no_bhcc_poly (P : MvPolynomial (Vertex 4) K) : ¬ IsBHCCPoly P :=
  not_isBHCCPoly

end IntegrableSystems.BHCC.GlobalO1
