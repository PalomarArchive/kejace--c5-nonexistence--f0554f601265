/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02Base
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02RLF3Main
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02RLF3Cert

/-!
# Sing cell `{0,2}`: the leaf `F3` by Theorem RL with three shared slots and Lemma U
(`World2S2ZSing02RLF3Leaf`)

At a nondegenerate point of a Sing polynomial with `W₃` support `{0,2}` whose normalized gradient
lies on the leaf `F3` (`g2 = -g0`, `c = 0`, `a = a1 (e_{w13} - e_{w03})`) with `a1 ≠ 0`,
`sing_false_of_rl_F3` applies with the generated certificates of `World2S2ZSing02RLF3Cert`: the
point does not exist. When `a1 = 0` the gradient lies on `F1` (`c = 0`, `a = 0`).

* `rl02_F3_core`: the leaf for the explicit gradient `rl02Nu 0 0 0 0 0 a1 0 (-a1) 0 0 g0 (-g0)`.
* `rl02_F3_pt`: `F3` with `a1 ≠ 0` has no nondegenerate point.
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

/-- **Leaf `F3`** for the explicit gradient: Theorem RL with the shared slots `w01, l2, l3` and
Lemma U (`λ = l0 - g0 w03`, `λ ∘ J₂ = λ ∘ J₀ - e*_l2 ∘ J₀`). -/
theorem rl02_F3_core {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hAx : eval x (allDegA Q) ≠ 0)
    {c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 : K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ rl02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2) i *ᵥ restrictV5 η)
    (hF : S02F3 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2) (ha1 : a1 ≠ 0) (hg0 : g0 ≠ 0) : False := by
  obtain ⟨e1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, e10⟩ := hF
  have h_g2 : g2 = -g0 := by linear_combination e1
  subst g2
  have h_a3 : a3 = -a1 := by linear_combination e10
  subst a3
  exact sing_false_of_rl_F3 h hαx hAx hG (rlF3_onto0 a1 g0 ha1 hg0) (rlF3_onto2 a1 g0 ha1 hg0) _
    (rlF3_closR3 a1 g0 ha1 hg0) _ (rlF3_closR4 a1 g0 ha1 hg0) (rlF3_closS1 a1 g0 ha1 hg0) _
    (rlF3_closS0 a1 g0 ha1 hg0) (rlF3Lam_Sig g0) (v0 := 11) (by rw [rlF3Lam_11]; exact one_ne_zero)
    (κ := -1) (by norm_num) (rlF3_un a1 g0) rlF3SpC (by decide) (rlF3_cII a1 g0 ha1 hg0)

/-- **Leaf `F3` by Theorem RL with three shared slots and Lemma U**: `F3` with `a1 ≠ 0` has no
nondegenerate point. -/
theorem rl02_F3_pt {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 2}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 2} x)
    (hF : S02F3 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0)
      (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0)
      (normG Q x 2))
    (ha1 : normA Q x 1 ≠ 0) : False :=
  let ⟨hG, hg0, _⟩ := rl02_hG h hT hx
  rl02_F3_core h hx.1 hx.2.1 hG hF ha1 hg0

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
