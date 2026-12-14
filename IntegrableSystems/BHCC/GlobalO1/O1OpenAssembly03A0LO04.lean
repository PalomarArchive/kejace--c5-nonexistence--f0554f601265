/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly03A0Exc
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03LO04Main

/-!
# Theorem LO-04 on the ten slots, relative to the semi-invariants of degree `≥ 3`

`o1Cell03LO04_of_noHigh`: if no nonzero multiaffine semi-invariant of `M` of degree `≥ 3` exists for
`ρ ∉ {0, 1, -1}` (`Cell03LO04.NoHighSemiInv`, the spaces `W_d = 0`, `d ≥ 3`, of
`docs/conjectures/o1-dpv-cell03-inf04.md`, section 3), then Theorem LO-04 on the ten slots holds
for every non-exceptional `ρ` (`O1Cell03LO04 K`), by `Cell03LO04.lo04Fin10_of_noHigh`.

With `o1DPVCell03A0_of_exc` this reduces the open cell `O1DPVCell03A0` to `NoHighSemiInv` and the
two exceptional residuals (`o1DPVCell03A0_of_noHigh_of_exc`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1Branch2W2

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

omit [IsAlgClosed K] in
/-- **LO-04 on the ten slots from the vanishing of the semi-invariants of degree `≥ 3`.** -/
theorem o1Cell03LO04_of_noHigh
    (hhigh : ∀ ρ : K, ρ ≠ 0 → ρ ≠ 1 → ρ ≠ -1 → Cell03LO04.NoHighSemiInv ρ) : O1Cell03LO04 K := by
  intro ρ hρ0 h6 h5
  refine Cell03LO04.lo04Fin10_of_noHigh hρ0 h6 h5 (hhigh ρ hρ0 ?_ ?_)
  · rintro rfl
    exact h6 (by ring)
  · rintro rfl
    exact h6 (by ring)

/-- **The open cell `O1DPVCell03A0` from `NoHighSemiInv` and the two exceptional residuals.** -/
theorem o1DPVCell03A0_of_noHigh_of_exc
    (hhigh : ∀ ρ : K, ρ ≠ 0 → ρ ≠ 1 → ρ ≠ -1 → Cell03LO04.NoHighSemiInv ρ)
    (hr2 : O1DPVCell03A0ExcR2 K) (hr3 : O1DPVCell03A0ExcGe3 K) : O1DPVCell03A0 K :=
  o1DPVCell03A0_of_exc (o1Cell03LO04_of_noHigh hhigh) hr2 hr3

end IntegrableSystems.BHCC.GlobalO1
