/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly02SingRL
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02RLF3Leaf

/-!
# O1 Sing cell `{0,2}`: the residual type `F3` from `F1` (`O1OpenAssembly02SingF3`)

Theorem RL with the three shared slots `w01, l2, l3` and Lemma U (`S2Z.rl02_F3_pt`,
`World2S2ZSing02RLF3Leaf`) excludes every nondegenerate point of the leaf `F3` at which the `W₁`
parameter `a1` is nonzero. If `a1` vanishes at every nondegenerate point, the gradient lies on `F1`
there (`c = 0`, `a = 0`). So `O1Sing02F3` follows from `O1Sing02F1`, and with
`o1SingCell02_of_F1_F3` the Sing cell `{0,2}` follows from `O1Sing02F1` alone. `F1` stays open.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- **`F3` from `F1`** (Theorem RL with three shared slots and Lemma U on `F3` with `a1 ≠ 0`). -/
theorem o1Sing02F3_of_F1 (hF1 : O1Sing02F1 K) : O1Sing02F3 K := by
  intro Q h hT hall
  by_cases hex : ∃ x, NondegOnW3 Q {0, 2} x ∧ normA Q x 1 ≠ 0
  · obtain ⟨x, hx, ha⟩ := hex
    exact rl02_F3_pt h hT hx (hall x hx) ha
  · push Not at hex
    refine hF1 Q h hT fun x hx ↦ ?_
    obtain ⟨-, e2, e3, e4, e5, -, e7, e8, e9, e10⟩ := hall x hx
    have ha := hex x hx
    exact ⟨e2, e3, e4, e5, e7, by linear_combination e10 - ha, e8, e9⟩

/-- **The Sing cell `{0,2}` from `F1`**: the residual types `F2` … `F7` are discharged by Theorem RL
(with Lemma P, and on `F3` with three shared slots and Lemma U). -/
theorem o1SingCell02_of_F1 (hF1 : O1Sing02F1 K) : O1SingCell02 K :=
  o1SingCell02_of_F1_F3 hF1 (o1Sing02F3_of_F1 hF1)

end IntegrableSystems.BHCC.GlobalO1
