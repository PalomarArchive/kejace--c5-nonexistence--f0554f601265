/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02Base
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02RLMain
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02RLCertF2
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02RLCertF4
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02RLCertF5
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02RLCertF6
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02RLCertF7

/-!
# Sing cell `{0,2}`: the leaves `F2`, `F4`, `F5`, `F6`, `F7` by Theorem RL (`World2S2ZSing02RLLeaf`)

Objective 6 of `docs/conjectures/o1-sing02-close.md`, section 15. At a nondegenerate point of a Sing
polynomial with `W₃` support `{0,2}` whose normalized gradient lies on one of the leaves `F2`, `F4`,
`F5`, `F6`, `F7` with its `W₁` parameter nonzero, `sing_false_of_rl_split` applies with the
generated certificates of `World2S2ZSing02RLCert*`: the point does not exist.

* `rl02_F2_pt`: `F2` with `c1 ≠ 0`.
* `rl02_F4_pt`: `F4` with `c2 ≠ 0` or `a1 ≠ 0`.
* `rl02_F5_pt`: `F5` with `c0 ≠ 0`.
* `rl02_F6_pt`: `F6` with `c2 ≠ 0`.
* `rl02_F7_pt`: `F7` with `c0 ≠ 0`.

When the parameter vanishes the gradient lies on `F1` (`c = 0`, `a = a0 e_{w23} + a1 e_{w13}`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function IntegrableSystems.Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

section Core

variable {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
  (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hAx : eval x (allDegA Q) ≠ 0)
  {c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 : K}
  (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
    tauMat (fun _ ↦ rl02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2) i *ᵥ restrictV5 η)
include h hαx hAx hG

theorem rl02_F2_core (hF : S02F2 c0 c1 c2 c3 a0 a2 a3 a4 a5) (hc1 : c1 ≠ 0) (hg0 : g0 ≠ 0)
    (hg2 : g2 ≠ 0) : False := by
  obtain ⟨rfl, rfl, e3, rfl, rfl, rfl, rfl, rfl⟩ := hF
  have h_c3 : c3 = -c1 := by linear_combination e3
  subst c3
  refine sing_false_of_rl_split h hαx hAx hG {0, 3} {0, 3, 4} (by decide)
    (fun i hi ↦ ?_) (by decide) _ (rlF2_closR c1 a1 g0 g2 hc1 hg0 hg2) _ (rlF2Lam_14 g0 g2)
    (rlF2_closRL c1 a1 g0 g2 hc1 hg0 hg2) (rlF2_c1 c1 a1 g0 g2 hc1 hg0 hg2) _ _
    (rlF2_c2 c1 a1 g0 g2 hc1 hg0 hg2) _ (rlF2_Sp c1 a1 g0 g2 hc1 hg0 hg2)
    (rlF2_c3 c1 a1 g0 g2 hc1 hg0 hg2)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  exacts [rlF2_onto0 c1 a1 g0 g2 hc1 hg0 hg2, rlF2_onto3 c1 a1 g0 g2 hc1 hg0 hg2]

theorem rl02_F4_core (hF : S02F4 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2)
    (hnz : c2 ≠ 0 ∨ a1 ≠ 0) (hg0 : g0 ≠ 0) : False := by
  obtain ⟨e1, rfl, rfl, e4, rfl, rfl, rfl, rfl, e9⟩ := hF
  have h_g2 : g2 = -g0 := by linear_combination e1
  subst g2
  have h_c3 : c3 = -c2 := by linear_combination e4
  subst c3
  have h_a2 : a2 = -a1 := by linear_combination e9
  subst a2
  refine sing_false_of_rl_split h hαx hAx hG {0, 3} {0, 3, 4} (by decide)
    (fun i hi ↦ ?_) (by decide) _ (rlF4_closR c2 a1 g0 hg0 hnz) _ (rlF4Lam_14 g0)
    (rlF4_closRL c2 a1 g0 hg0 hnz) (rlF4_c1 c2 a1 g0 hg0 hnz) _ _
    (rlF4_c2 c2 a1 g0 hg0 hnz) _ (rlF4_Sp c2 a1 g0 hg0) (rlF4_c3 c2 a1 g0 hg0 hnz)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  exacts [rlF4_onto0 c2 a1 g0 hg0 hnz, rlF4_onto3 c2 a1 g0 hg0 hnz]

theorem rl02_F5_core (hF : S02F5 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2) (hc0 : c0 ≠ 0)
    (hg0 : g0 ≠ 0) : False := by
  obtain ⟨e1, e2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hF
  have h_g2 : g2 = -g0 := by linear_combination e1
  subst g2
  have h_c1 : c1 = -c0 := by linear_combination e2
  subst c1
  refine sing_false_of_rl_split h hαx hAx hG {0, 2, 3} {0, 2, 3, 4} (by decide)
    (fun i hi ↦ ?_) (by decide) _ (rlF5_closR c0 g0 hc0 hg0) _ (rlF5Lam_14 g0)
    (rlF5_closRL c0 g0 hc0 hg0) (rlF5_c1 c0 g0 hc0 hg0) _ _ (rlF5_c2 c0 g0 hc0 hg0) _
    (rlF5_Sp c0 g0 hc0 hg0) (rlF5_c3 c0 g0 hc0 hg0)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  exacts [rlF5_onto0 c0 g0 hc0 hg0, rlF5_onto2 c0 g0 hc0 hg0, rlF5_onto3 c0 g0 hc0 hg0]

theorem rl02_F6_core (hF : S02F6 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2) (hc2 : c2 ≠ 0)
    (hg0 : g0 ≠ 0) : False := by
  obtain ⟨e1, rfl, rfl, e4, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hF
  have h_g2 : g2 = g0 := by linear_combination -e1
  subst g2
  have h_c3 : c3 = -c2 := by linear_combination e4
  subst c3
  refine sing_false_of_rl_split h hαx hAx hG {0, 3} {0, 3, 4} (by decide)
    (fun i hi ↦ ?_) (by decide) _ (rlF6_closR c2 g0 hc2 hg0) _ (rlF6Lam_14 g0)
    (rlF6_closRL c2 g0 hc2 hg0) (rlF6_c1 c2 g0 hc2 hg0) _ _ (rlF6_c2 c2 g0 hc2 hg0) _
    (rlF6_Sp c2 g0 hc2 hg0) (rlF6_c3 c2 g0 hc2 hg0)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  exacts [rlF6_onto0 c2 g0 hc2 hg0, rlF6_onto3 c2 g0 hc2 hg0]

theorem rl02_F7_core (hF : S02F7 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2) (hc0 : c0 ≠ 0)
    (hg0 : g0 ≠ 0) : False := by
  obtain ⟨e1, e2, e3, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hF
  have h_g2 : g2 = -g0 := by linear_combination e1
  subst g2
  have h_c2 : c2 = -2 * c0 := by linear_combination e2
  subst c2
  have h_c1 : c1 = c0 := by linear_combination (e3 - e2) / 2
  subst c1
  refine sing_false_of_rl_split h hαx hAx hG {0, 2, 3} {0, 2, 3, 4} (by decide)
    (fun i hi ↦ ?_) (by decide) _ (rlF7_closR c0 g0 hc0 hg0) _ (rlF7Lam_14 c0 g0)
    (rlF7_closRL c0 g0 hc0 hg0) (rlF7_c1 c0 g0 hc0 hg0) _ _ (rlF7_c2 c0 g0 hc0 hg0) _
    (rlF7_Sp c0 g0 hc0 hg0) (rlF7_c3 c0 g0 hc0 hg0)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  exacts [rlF7_onto0 c0 g0 hc0 hg0, rlF7_onto2 c0 g0 hc0 hg0, rlF7_onto3 c0 g0 hc0 hg0]

end Core

/-! ### The leaves at a nondegenerate point -/

section Pt

variable {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {0, 2})
  {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 2} x)
include h hT hx

/-- **Leaf `F2` by Theorem RL**: `F2` with `c1 ≠ 0` has no nondegenerate point. -/
theorem rl02_F2_pt
    (hF : S02F2 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0)
      (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5))
    (hc1 : normC Q x 1 ≠ 0) : False :=
  let ⟨hG, hg0, hg2⟩ := rl02_hG h hT hx
  rl02_F2_core h hx.1 hx.2.1 hG hF hc1 hg0 hg2

/-- **Leaf `F4` by Theorem RL**: `F4` with `c2 ≠ 0` or `a1 ≠ 0` has no nondegenerate point. -/
theorem rl02_F4_pt
    (hF : S02F4 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0)
      (normG Q x 2))
    (hnz : normC Q x 2 ≠ 0 ∨ normA Q x 1 ≠ 0) : False :=
  let ⟨hG, hg0, _⟩ := rl02_hG h hT hx
  rl02_F4_core h hx.1 hx.2.1 hG hF hnz hg0

/-- **Leaf `F5` by Theorem RL**: `F5` with `c0 ≠ 0` has no nondegenerate point. -/
theorem rl02_F5_pt
    (hF : S02F5 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0)
      (normG Q x 2))
    (hc0 : normC Q x 0 ≠ 0) : False :=
  let ⟨hG, hg0, _⟩ := rl02_hG h hT hx
  rl02_F5_core h hx.1 hx.2.1 hG hF hc0 hg0

/-- **Leaf `F6` by Theorem RL**: `F6` with `c2 ≠ 0` has no nondegenerate point. -/
theorem rl02_F6_pt
    (hF : S02F6 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0)
      (normG Q x 2))
    (hc2 : normC Q x 2 ≠ 0) : False :=
  let ⟨hG, hg0, _⟩ := rl02_hG h hT hx
  rl02_F6_core h hx.1 hx.2.1 hG hF hc2 hg0

/-- **Leaf `F7` by Theorem RL**: `F7` with `c0 ≠ 0` has no nondegenerate point. -/
theorem rl02_F7_pt
    (hF : S02F7 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0)
      (normG Q x 2))
    (hc0 : normC Q x 0 ≠ 0) : False :=
  let ⟨hG, hg0, _⟩ := rl02_hG h hT hx
  rl02_F7_core h hx.1 hx.2.1 hG hF hc0 hg0

end Pt

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
