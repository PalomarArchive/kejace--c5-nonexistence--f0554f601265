module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LevelInfHypPairTypes
public import IntegrableSystems.BHCC.GlobalO1Branch2.FacetExcludeAllDeg

/-!
# Pair-locus Wronskian nonvanishing under direction reversal (`LevelInfHypRevTypes`)

`Block3Nonvanish` and `LevelInfHypPairTypes` prove, for every `AllDegCandidate P`, that the
Wronskian `W_{lagW3 d}(P)` does not vanish identically on a self-pair hyperplane
`{w_{a b} = w_{a c}}` with missing index `d`, for the four types in which the shared index `a` is the
smallest of `a, b, c`. The propagation lemma `wronskian_zero_propagate_pair` keeps the relative
order of `a, b, c`, so it cannot reach the other types.

Direction reversal `revDirPoly` (`k ↦ 3 - k`) preserves `AllDegCandidate`
(`allDegCandidate_revDirPoly`) and turns the shared index into the largest one. This module
transports `WronskianZeroOnPair` along `revDirPoly` and obtains the four types in which the shared
index is the largest:

* `not_wronskianZeroOnPair_w23_w13`: `W_{lagW3 0}(P) ≢ 0` on `{w₂₃ = w₁₃}`;
* `not_wronskianZeroOnPair_w12_w02`: `W_{lagW3 3}(P) ≢ 0` on `{w₁₂ = w₀₂}`;
* `not_wronskianZeroOnPair_w13_w03`: `W_{lagW3 2}(P) ≢ 0` on `{w₁₃ = w₀₃}`;
* `not_wronskianZeroOnPair_w23_w03`: `W_{lagW3 1}(P) ≢ 0` on `{w₂₃ = w₀₃}`.

It also records that `WronskianZeroOnPair` does not depend on the order of the pair
(`wronskianZeroOnPair_comm`). The four types with the shared index in the middle are not covered.

Nothing is assumed beyond `AllDegCandidate P` over an infinite field.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section LevelInfHypRevTypes

variable {K : Type*} [Field K]

theorem revVertex_ne_top4V {v : Vertex 4} (hv : v ≠ top4V) : OneStep.revVertex v ≠ top4V := by
  intro h; apply hv
  rw [← OneStep.revVertex_involutive v, h]; decide

/-- Direction reversal on the 15 non-top vertices. -/
def revNonTop4 (v : NonTop4) : NonTop4 := ⟨OneStep.revVertex v.1, revVertex_ne_top4V v.2⟩

@[simp] theorem revNonTop4_involutive (v : NonTop4) : revNonTop4 (revNonTop4 v) = v :=
  Subtype.ext (OneStep.revVertex_involutive v.1)

theorem revNonTop4_injective : Function.Injective revNonTop4 := fun u v h ↦ by
  rw [← revNonTop4_involutive u, h, revNonTop4_involutive]

theorem restrictNonTop_rename_revVertex (Q : MvPolynomial (Vertex 4) K) :
    restrictNonTop (rename OneStep.revVertex Q) = rename revNonTop4 (restrictNonTop Q) := by
  unfold restrictNonTop
  rw [aeval_rename, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine congrArg (aeval · Q) (funext fun v ↦ ?_)
  simp only [Function.comp_apply]
  by_cases hv : v = top4V
  · subst hv
    have : OneStep.revVertex top4V = top4V := by decide
    simp [this]
  · rw [dif_neg (revVertex_ne_top4V hv), dif_neg hv, rename_X]; rfl

theorem topASub_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    topASub (OneStep.revDirPoly P) = rename revNonTop4 (topASub P) := by
  have htop : OneStep.revVertex top4V = top4V := by decide
  rw [topASub, OneStep.pderiv_revDirPoly, htop, OneStep.revDirPoly, restrictNonTop_rename_revVertex, topASub]

theorem topBSub_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    topBSub (OneStep.revDirPoly P) = rename revNonTop4 (topBSub P) := by
  rw [topBSub, OneStep.revDirPoly, restrictNonTop_rename_revVertex, topBSub]

theorem wronskianSub_revDirPoly (P : MvPolynomial (Vertex 4) K) (v : NonTop4) :
    wronskianSub (OneStep.revDirPoly P) v = rename revNonTop4 (wronskianSub P (revNonTop4 v)) := by
  have hd : ∀ F : MvPolynomial NonTop4 K,
      pderiv v (rename revNonTop4 F) = rename revNonTop4 (pderiv (revNonTop4 v) F) := by
    intro F
    have := pderiv_rename (R := K) revNonTop4_injective (revNonTop4 v) F
    rwa [revNonTop4_involutive] at this
  rw [wronskianSub, wronskianSub, topASub_revDirPoly, topBSub_revDirPoly, hd, hd]
  simp only [map_sub, map_mul]

private theorem pairCollapse4_comp_revNonTop4 (u₁ u₂ : NonTop4) :
    pairCollapse4 u₁ u₂ ∘ revNonTop4 =
      revNonTop4 ∘ pairCollapse4 (revNonTop4 u₁) (revNonTop4 u₂) := by
  funext v
  simp only [Function.comp_apply, pairCollapse4]
  by_cases hv : revNonTop4 v = u₂
  · have hv' : v = revNonTop4 u₂ := by rw [← hv, revNonTop4_involutive]
    rw [if_pos hv, if_pos hv', revNonTop4_involutive]
  · have hv' : v ≠ revNonTop4 u₂ := fun h ↦ hv (by rw [h, revNonTop4_involutive])
    rw [if_neg hv, if_neg hv']

/-- `WronskianZeroOnPair` transported along direction reversal. -/
theorem wronskianZeroOnPair_revDirPoly_iff (P : MvPolynomial (Vertex 4) K) (u₁ u₂ v : NonTop4) :
    WronskianZeroOnPair (OneStep.revDirPoly P) u₁ u₂ v ↔
      WronskianZeroOnPair P (revNonTop4 u₁) (revNonTop4 u₂) (revNonTop4 v) := by
  unfold WronskianZeroOnPair
  rw [wronskianSub_revDirPoly, rename_rename, pairCollapse4_comp_revNonTop4, ← rename_rename]
  constructor
  · intro h
    exact rename_injective _ revNonTop4_injective (by rw [h, map_zero])
  · intro h; rw [h, map_zero]

/-- `WronskianZeroOnPair` does not depend on the order of the pair. -/
theorem wronskianZeroOnPair_comm (P : MvPolynomial (Vertex 4) K) {u₁ u₂ : NonTop4}
    (hne : u₁ ≠ u₂) (v : NonTop4) :
    WronskianZeroOnPair P u₁ u₂ v ↔ WronskianZeroOnPair P u₂ u₁ v := by
  classical
  have key : ∀ a b : NonTop4, a ≠ b →
      pairCollapse4 b a = Equiv.swap a b ∘ pairCollapse4 a b := by
    intro a b hab
    funext w
    simp only [Function.comp_apply, pairCollapse4]
    by_cases hwb : w = b
    · subst hwb
      rw [if_neg hab.symm, if_pos rfl, Equiv.swap_apply_left]
    · by_cases hwa : w = a
      · subst hwa; rw [if_pos rfl, if_neg hwb, Equiv.swap_apply_left]
      · rw [if_neg hwa, if_neg hwb, Equiv.swap_apply_of_ne_of_ne hwa hwb]
  have dir : ∀ a b : NonTop4, a ≠ b →
      WronskianZeroOnPair P a b v → WronskianZeroOnPair P b a v := by
    intro a b hab h
    unfold WronskianZeroOnPair at h ⊢
    rw [key a b hab, ← rename_rename, h, map_zero]
  exact ⟨dir u₁ u₂ hne, dir u₂ u₁ hne.symm⟩

/-- `W_{lagW3 0}(P)` does not vanish identically on `{w₂₃ = w₁₃}`. -/
theorem not_wronskianZeroOnPair_w23_w13 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) :
    ¬ WronskianZeroOnPair P (w2Sub 2 3 (by decide)) (w2Sub 1 3 (by decide))
      ⟨lagW3 0, Quadric.lagW3_ne_top4V 0⟩ := by
  intro hW
  have e1 : revNonTop4 (w2Sub 0 1 (by decide)) = w2Sub 2 3 (by decide) := Subtype.ext (by decide)
  have e2 : revNonTop4 (w2Sub 0 2 (by decide)) = w2Sub 1 3 (by decide) := Subtype.ext (by decide)
  have e3 : revNonTop4 ⟨lagW3 3, Quadric.lagW3_ne_top4V 3⟩ = ⟨lagW3 0, Quadric.lagW3_ne_top4V 0⟩ :=
    Subtype.ext (by decide)
  refine not_wronskianZeroOnPair_N3 (allDegCandidate_revDirPoly h)
    ((wronskianZeroOnPair_revDirPoly_iff P _ _ _).mpr ?_)
  rw [e1, e2, e3]
  exact hW

/-- `W_{lagW3 3}(P)` does not vanish identically on `{w₁₂ = w₀₂}`. -/
theorem not_wronskianZeroOnPair_w12_w02 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) :
    ¬ WronskianZeroOnPair P (w2Sub 1 2 (by decide)) (w2Sub 0 2 (by decide))
      ⟨lagW3 3, Quadric.lagW3_ne_top4V 3⟩ := by
  intro hW
  have e1 : revNonTop4 (w2Sub 1 2 (by decide)) = w2Sub 1 2 (by decide) := Subtype.ext (by decide)
  have e2 : revNonTop4 (w2Sub 1 3 (by decide)) = w2Sub 0 2 (by decide) := Subtype.ext (by decide)
  have e3 : revNonTop4 ⟨lagW3 0, Quadric.lagW3_ne_top4V 0⟩ = ⟨lagW3 3, Quadric.lagW3_ne_top4V 3⟩ :=
    Subtype.ext (by decide)
  refine not_wronskianZeroOnPair_w12_w13 (allDegCandidate_revDirPoly h)
    ((wronskianZeroOnPair_revDirPoly_iff P _ _ _).mpr ?_)
  rw [e1, e2, e3]
  exact hW

/-- `W_{lagW3 2}(P)` does not vanish identically on `{w₁₃ = w₀₃}`. -/
theorem not_wronskianZeroOnPair_w13_w03 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) :
    ¬ WronskianZeroOnPair P (w2Sub 1 3 (by decide)) (w2Sub 0 3 (by decide))
      ⟨lagW3 2, Quadric.lagW3_ne_top4V 2⟩ := by
  intro hW
  have e1 : revNonTop4 (w2Sub 0 2 (by decide)) = w2Sub 1 3 (by decide) := Subtype.ext (by decide)
  have e2 : revNonTop4 (w2Sub 0 3 (by decide)) = w2Sub 0 3 (by decide) := Subtype.ext (by decide)
  have e3 : revNonTop4 ⟨lagW3 1, Quadric.lagW3_ne_top4V 1⟩ = ⟨lagW3 2, Quadric.lagW3_ne_top4V 2⟩ :=
    Subtype.ext (by decide)
  refine not_wronskianZeroOnPair_w02_w03 (allDegCandidate_revDirPoly h)
    ((wronskianZeroOnPair_revDirPoly_iff P _ _ _).mpr ?_)
  rw [e1, e2, e3]
  exact hW

/-- `W_{lagW3 1}(P)` does not vanish identically on `{w₂₃ = w₀₃}`. -/
theorem not_wronskianZeroOnPair_w23_w03 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) :
    ¬ WronskianZeroOnPair P (w2Sub 2 3 (by decide)) (w2Sub 0 3 (by decide))
      ⟨lagW3 1, Quadric.lagW3_ne_top4V 1⟩ := by
  intro hW
  have e1 : revNonTop4 (w2Sub 0 1 (by decide)) = w2Sub 2 3 (by decide) := Subtype.ext (by decide)
  have e2 : revNonTop4 (w2Sub 0 3 (by decide)) = w2Sub 0 3 (by decide) := Subtype.ext (by decide)
  have e3 : revNonTop4 ⟨lagW3 2, Quadric.lagW3_ne_top4V 2⟩ = ⟨lagW3 1, Quadric.lagW3_ne_top4V 1⟩ :=
    Subtype.ext (by decide)
  refine not_wronskianZeroOnPair_w01_w03 (allDegCandidate_revDirPoly h)
    ((wronskianZeroOnPair_revDirPoly_iff P _ _ _).mpr ?_)
  rw [e1, e2, e3]
  exact hW

end LevelInfHypRevTypes

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
