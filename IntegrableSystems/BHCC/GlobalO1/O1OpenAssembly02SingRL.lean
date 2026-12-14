/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly02Sing
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02RLLeaf

/-!
# O1 Sing cell `{0,2}`: the residual types `F2`, `F4`, `F5`, `F6`, `F7` from `F1`
(`O1OpenAssembly02SingRL`)

Theorem RL with Lemma P (`S2Z.sing_false_of_rl_split`, `World2S2ZSing02RLLeaf`) excludes every
nondegenerate point of the leaves `F2`, `F4`, `F5`, `F6`, `F7` at which the `W₁` parameter (`c1`;
`c2` or `a1`; `c0`; `c2`; `c0`) is nonzero. If the parameter vanishes at every nondegenerate point,
the gradient lies on `F1` there. So each of these five residual statements follows from
`O1Sing02F1`, and the Sing cell `{0,2}` follows from `O1Sing02F1` and `O1Sing02F3`
(`o1SingCell02_of_F1_F3`). `F1` and `F3` stay open.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- **`F2` from `F1`** (Theorem RL on `F2` with `c1 ≠ 0`). -/
theorem o1Sing02F2_of_F1 (hF1 : O1Sing02F1 K) : O1Sing02F2 K := by
  intro Q h hT hall
  refine hF1 Q h hT fun x hx ↦ ?_
  have hc : normC Q x 1 = 0 := by
    by_contra hc
    exact rl02_F2_pt h hT hx (hall x hx) hc
  obtain ⟨e1, e2, e3, -, e5, e6, e7, e8⟩ := hall x hx
  exact ⟨e1, hc, e2, by linear_combination e3 - hc, e5, e6, e7, e8⟩

/-- **`F4` from `F1`** (Theorem RL on `F4` with `c2 ≠ 0` or `a1 ≠ 0`). -/
theorem o1Sing02F4_of_F1 (hF1 : O1Sing02F1 K) : O1Sing02F4 K := by
  intro Q h hT hall
  refine hF1 Q h hT fun x hx ↦ ?_
  have hn : ¬ (normC Q x 2 ≠ 0 ∨ normA Q x 1 ≠ 0) :=
    fun hc ↦ rl02_F4_pt h hT hx (hall x hx) hc
  push Not at hn
  obtain ⟨hc, ha⟩ := hn
  obtain ⟨-, e2, e3, e4, -, e6, e7, e8, e9⟩ := hall x hx
  exact ⟨e2, e3, hc, by linear_combination e4 - hc, by linear_combination e9 - ha, e6, e7, e8⟩

/-- **`F5` from `F1`** (Theorem RL on `F5` with `c0 ≠ 0`). -/
theorem o1Sing02F5_of_F1 (hF1 : O1Sing02F1 K) : O1Sing02F5 K := by
  intro Q h hT hall
  refine hF1 Q h hT fun x hx ↦ ?_
  have hc : normC Q x 0 = 0 := by
    by_contra hc
    exact rl02_F5_pt h hT hx (hall x hx) hc
  obtain ⟨-, e2, e3, e4, -, -, e7, e8, e9, e10⟩ := hall x hx
  exact ⟨hc, by linear_combination e2 - hc, e3, e4, e7, e8, e9, e10⟩

/-- **`F6` from `F1`** (Theorem RL on `F6` with `c2 ≠ 0`). -/
theorem o1Sing02F6_of_F1 (hF1 : O1Sing02F1 K) : O1Sing02F6 K := by
  intro Q h hT hall
  refine hF1 Q h hT fun x hx ↦ ?_
  have hc : normC Q x 2 = 0 := by
    by_contra hc
    exact rl02_F6_pt h hT hx (hall x hx) hc
  obtain ⟨-, e2, e3, e4, -, -, e7, e8, e9, e10⟩ := hall x hx
  exact ⟨e2, e3, hc, by linear_combination e4 - hc, e7, e8, e9, e10⟩

/-- **`F7` from `F1`** (Theorem RL on `F7` with `c0 ≠ 0`). -/
theorem o1Sing02F7_of_F1 (hF1 : O1Sing02F1 K) : O1Sing02F7 K := by
  intro Q h hT hall
  refine hF1 Q h hT fun x hx ↦ ?_
  have hc : normC Q x 0 = 0 := by
    by_contra hc
    exact rl02_F7_pt h hT hx (hall x hx) hc
  obtain ⟨-, e2, e3, e4, -, -, e7, e8, e9, e10⟩ := hall x hx
  exact ⟨hc, by linear_combination (e3 - e2 + 2 * hc) / 2, by linear_combination e2 - 2 * hc,
    e4, e7, e8, e9, e10⟩

/-- **The Sing cell `{0,2}` from `F1` and `F3`**: the residual types `F2`, `F4`, `F5`, `F6`, `F7`
are discharged by Theorem RL with Lemma P. -/
theorem o1SingCell02_of_F1_F3 (hF1 : O1Sing02F1 K) (hF3 : O1Sing02F3 K) : O1SingCell02 K :=
  o1SingCell02_of_residual hF1 (o1Sing02F2_of_F1 hF1) hF3 (o1Sing02F4_of_F1 hF1)
    (o1Sing02F5_of_F1 hF1) (o1Sing02F6_of_F1 hF1) (o1Sing02F7_of_F1 hF1)

end IntegrableSystems.BHCC.GlobalO1
