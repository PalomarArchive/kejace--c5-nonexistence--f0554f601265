/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly12Sing
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12Close

/-!
# Unconditional Closure of the O1 Sing Cell `{1,2}` (`O1SingCell12`)

Combines:
* `O1OpenAssembly12Sing` / `World2S2ZSing12Main.singData_two12_exc` (every `SingData Q` with
  `W₃` support `{1,2}` has normalized gradient inside the 15-leaf exceptional locus `E12` at every
  nondegenerate point), and
* `World2S2ZSing12Close.sing12_exc_false` (unconditional elimination of all 15 leaves of `E12`,
  including the unconditional core elimination `false_of_sing12_core` and all 14 off-core leaves),

to prove `o1SingCell12_uncond : O1SingCell12 K` with zero residual hypotheses.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12OffCore

/-- **Unconditional closure of the O1 Sing cell `{1,2}` (`O1SingCell12`).** -/
theorem o1SingCell12_uncond (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    O1SingCell12 K :=
  fun _ h hT _ ↦ sing12_exc_false h hT (fun x hx ↦ singData_two12_exc h hT x hx)

#print axioms o1SingCell12_uncond

end IntegrableSystems.BHCC.GlobalO1
