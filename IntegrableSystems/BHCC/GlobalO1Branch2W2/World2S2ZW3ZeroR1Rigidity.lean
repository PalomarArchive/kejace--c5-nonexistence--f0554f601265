/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegAlg
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroR1Cert

/-!
# Rational rigidity from face cross identities

All rational identities are expressed as polynomial cross identities with a nonzero denominator.
No evaluation or cancellation at a common zero of the upper pair is used.
-/

@[expose] public section

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero

open MvPolynomial
open IntegrableSystems.BHCC.RegCascade

variable {σ τ K : Type*} [Fintype σ] [Fintype τ] [Field K] [Infinite K]

/-- Translation invariance of a polynomial ratio, in cleared form. -/
def RatioInv (U V : MvPolynomial σ K) (e : σ → K) : Prop :=
  shift e U * V = U * shift e V

theorem ratioInv_zero (U V : MvPolynomial σ K) : RatioInv U V 0 := by
  simp [RatioInv, shift_zero]

theorem ratioInv_add {U V : MvPolynomial σ K} (hV : V ≠ 0)
    {a b : σ → K} (ha : RatioInv U V a) (hb : RatioInv U V b) :
    RatioInv U V (a + b) := by
  change shift a U * V = U * shift a V at ha
  change shift b U * V = U * shift b V at hb
  have hb' := congrArg (shift a) hb
  simp only [map_mul, shift_add] at hb'
  change shift (a + b) U * V = U * shift (a + b) V
  apply mul_left_cancel₀ (shift_ne_zero a hV)
  linear_combination V * hb' + shift (a + b) V * ha

/-- Pullback transport of exact rational invariance. -/
theorem ratioInv_step {U V : MvPolynomial σ K} {Mi Mj : σ → τ → K}
    {N : τ → σ → K} (hN : ∀ w : σ → K, RegCascade.act Mi (RegCascade.act N w) = w)
    (hVj : RegCascade.pull Mj V ≠ 0)
    (hcross : RegCascade.pull Mi U * RegCascade.pull Mj V = RegCascade.pull Mj U * RegCascade.pull Mi V)
    {n : τ → K} (hn : RatioInv U V (RegCascade.act Mj n)) : RatioInv U V (RegCascade.act Mi n) := by
  have h3 := congrArg (RegCascade.pull Mj) hn
  simp only [map_mul, ← shift_pull] at h3
  have h2 := congrArg (shift n) hcross
  simp only [map_mul] at h2
  have hcancel : shift n (RegCascade.pull Mi U) * RegCascade.pull Mi V =
      RegCascade.pull Mi U * shift n (RegCascade.pull Mi V) := by
    apply mul_left_cancel₀ (mul_ne_zero hVj (shift_ne_zero n hVj))
    linear_combination (RegCascade.pull Mi V * RegCascade.pull Mj V) * h2 -
      (shift n (RegCascade.pull Mi V) * shift n (RegCascade.pull Mj V)) * hcross +
      (RegCascade.pull Mi V * shift n (RegCascade.pull Mi V)) * h3
  have h4 := congrArg (RegCascade.pull N) hcancel
  simpa only [RatioInv, shift_pull, map_mul, pull_pull_rightInv hN] using h4

/-- A ratio invariant under every translation is constant. -/
theorem proportional_of_translation_invariant {U V : MvPolynomial σ K} (hV : V ≠ 0)
    (hinv : ∀ e : σ → K, RatioInv U V e) : ∃ c : K, U = C c * V := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : σ → K, eval w V ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hV (MvPolynomial.funext fun w ↦ by rw [hn w, map_zero])
  refine ⟨eval w U / eval w V, MvPolynomial.funext fun z ↦ ?_⟩
  have he := congrArg (eval w) (hinv (z - w))
  rw [map_mul, map_mul, eval_shift, eval_shift,
    show w + (z - w) = z by abel] at he
  rw [map_mul, eval_C]
  field_simp [hw]
  linear_combination he

/-- The abstract rational-rigidity lemma used on the fourteen-dimensional common image.
Only the onto targets and the explicitly usable sources enter the closure. -/
theorem proportional_of_face_cross [DecidableEq σ] {ι : Type*}
    (M : ι → σ → τ → K) (Dom Src : Set ι) {U V : MvPolynomial σ K} (hV : V ≠ 0)
    (honto : ∀ i ∈ Dom, Function.Surjective (RegCascade.act (M i)))
    (huse : ∀ j ∈ Src, RegCascade.pull (M j) V ≠ 0)
    (hcross : ∀ i ∈ Dom, ∀ j ∈ Src,
      RegCascade.pull (M i) U * RegCascade.pull (M j) V = RegCascade.pull (M j) U * RegCascade.pull (M i) V)
    (hclosure : ∀ T : Submodule K (σ → K),
      (∀ i ∈ Dom, ∀ j ∈ Src, ∀ n : τ → K,
        RegCascade.act (M j) n ∈ T → RegCascade.act (M i) n ∈ T) → ∀ e : σ → K, e ∈ T) :
    ∃ c : K, U = C c * V := by
  let T : Submodule K (σ → K) :=
    { carrier := {e | ∀ c : K, RatioInv U V (c • e)}
      zero_mem' := fun c ↦ by rw [smul_zero]; exact ratioInv_zero U V
      add_mem' := fun {a b} ha hb c ↦ by
        rw [smul_add]
        exact ratioInv_add hV (ha c) (hb c)
      smul_mem' := fun c a ha c' ↦ by rw [smul_smul]; exact ha _ }
  have hclosed : ∀ i ∈ Dom, ∀ j ∈ Src, ∀ n : τ → K,
      RegCascade.act (M j) n ∈ T → RegCascade.act (M i) n ∈ T := by
    intro i hi j hj n hn c
    obtain ⟨N, hN⟩ := exists_rightInv (M i) (honto i hi)
    have h1 := hn c
    rw [← act_smul] at h1 ⊢
    exact ratioInv_step hN (huse j hj) (hcross i hi j hj) h1
  apply proportional_of_translation_invariant hV
  intro e
  have he := hclosure T hclosed e
  have h1 := he 1
  simpa only [one_smul] using h1

/-- Lemma 1 on the actual R1 common-image coordinates, using the target-zero certificate. -/
theorem r1_rational_rigidity [CharZero K] (P : K) (hP : P ≠ 0)
    {U V : MvPolynomial (Fin 14) K} (hV : V ≠ 0)
    (hcross : ∀ i j : Fin 5,
      RegCascade.pull (r1Mat P i) U * RegCascade.pull (r1Mat P j) V =
        RegCascade.pull (r1Mat P j) U * RegCascade.pull (r1Mat P i) V) :
    ∃ c : K, U = C c * V := by
  apply proportional_of_face_cross (r1Mat P) ({0} : Set (Fin 5)) Set.univ hV
  · intro i _
    exact r1_onto P hP i
  · intro j _
    exact pull_ne_zero (r1_onto P hP j) hV
  · intro i _ j _
    exact hcross i j
  · intro T hT e
    apply r1_full_closure P hP T _ e
    intro j n hn
    exact hT 0 (by simp) j (Set.mem_univ _) n hn

/-- Homogeneous restrictions of different degrees cannot have a nonzero rigid ratio. -/
theorem homogeneous_zero_of_rigid_ratio {U V : MvPolynomial σ K} {du dv : ℕ}
    (hU : U.IsHomogeneous du) (hV : V.IsHomogeneous dv) (hVne : V ≠ 0)
    (hdeg : du ≠ dv) (hprop : ∃ c : K, U = C c * V) : U = 0 := by
  obtain ⟨c, hc⟩ := hprop
  by_cases h0 : c = 0
  · simp [hc, h0]
  have hUne : U ≠ 0 := by rw [hc]; exact mul_ne_zero (by simpa using h0) hVne
  have hUd : U.IsHomogeneous dv := by rw [hc]; exact hV.C_mul c
  exact False.elim (hdeg (hU.inj_right hUd hUne))

#print axioms r1_rational_rigidity
#print axioms homogeneous_zero_of_rigid_ratio

#print axioms ratioInv_zero
#print axioms ratioInv_add
#print axioms ratioInv_step
#print axioms proportional_of_translation_invariant
#print axioms proportional_of_face_cross

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero
