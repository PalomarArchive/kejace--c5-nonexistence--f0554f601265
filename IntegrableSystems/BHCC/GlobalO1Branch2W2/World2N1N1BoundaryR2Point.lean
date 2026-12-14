module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2Tau

/-!
# World II, stratum `(1,1)`: the data at one generic pole point for `r = 2` (lane N11H)

`R2Point P x₀ x₁ x₂ x₃ c s v₁ v₂` bundles what `layeredGradA_R1_shape_of_degHyp` provides at one
generic pole point: a layered zero of the top pair, `G ≡ 0`, `α = DA bot ≠ 0`, the order-2 part
`c (X v₁ − X v₂)²` of `botTopDisc` with `c ≠ 0`, and the shape (R1) of `DA`
(`DA` vanishes off `bot, s, v₁, v₂`, `DA v₁ + DA v₂ = 0`).

* `R2Point.slope_eq`: the first-order slope of a lower face of a direction `σ = f ∘ val` is
  `f(bot) α + f(s) a + (f(v₁) − f(v₂)) β`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section R2Point

variable {K : Type*} [Field K]

/-- The data at one generic pole point (see the module docstring). -/
structure R2Point (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ c : K) (s v₁ v₂ : Vertex 4) :
    Prop where
  hMA : IsMultiAffine P
  hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0
  hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0
  hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0
  hG : ∀ v, layeredGradG P x₀ x₁ x₂ x₃ v = 0
  hα : layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0
  hc : c ≠ 0
  hD2 : homogPartBT 2 (shiftPolyBT (midProf ![x₁, x₂, x₃]) (botTopDisc P)) =
    C c * (X v₁ - X v₂) ^ 2
  hsh : ∀ w, w ≠ bot4V → w ≠ s → w ≠ v₁ → w ≠ v₂ → layeredGradA P x₀ x₁ x₂ x₃ w = 0
  h12 : layeredGradA P x₀ x₁ x₂ x₃ v₁ + layeredGradA P x₀ x₁ x₂ x₃ v₂ = 0
  hbs : bot4V ≠ s
  hb1 : bot4V ≠ v₁
  hb2 : bot4V ≠ v₂
  hs1 : s ≠ v₁
  hs2 : s ≠ v₂
  hv12 : v₁ ≠ v₂
  hst : s ≠ top4V
  h1t : v₁ ≠ top4V
  h2t : v₂ ≠ top4V

private theorem bot_ne_top_p : (bot4V : Vertex 4) ≠ top4V := by decide

/-- The first-order slope of a direction `f ∘ val` along lower face `j`. -/
theorem R2Point.slope_eq {P : MvPolynomial (Vertex 4) K} {x₀ x₁ x₂ x₃ c : K} {s v₁ v₂ : Vertex 4}
    (h : R2Point P x₀ x₁ x₂ x₃ c s v₁ v₂) (f : Vertex 5 → K) (j : Fin 5) :
    layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ f x.val) j =
      f (Fin.insertNth j false bot4V) * layeredGradA P x₀ x₁ x₂ x₃ bot4V +
        f (Fin.insertNth j false s) * layeredGradA P x₀ x₁ x₂ x₃ s +
        (f (Fin.insertNth j false v₁) - f (Fin.insertNth j false v₂)) *
          layeredGradA P x₀ x₁ x₂ x₃ v₁ := by
  unfold layeredSlopeForm
  rw [sum_shape (D := fun v ↦ lower4 (fun x : InitialVertex 4 ↦ f x.val) j v *
      layeredGradA P x₀ x₁ x₂ x₃ v) h.hbs h.hb1 h.hb2 h.hs1 h.hs2 h.hv12
    (fun w hb hs h1 h2 ↦ by rw [h.hsh w hb hs h1 h2, mul_zero])]
  rw [lower4_fun_val f j bot_ne_top_p, lower4_fun_val f j h.hst, lower4_fun_val f j h.h1t,
    lower4_fun_val f j h.h2t]
  have h2 : layeredGradA P x₀ x₁ x₂ x₃ v₂ = -layeredGradA P x₀ x₁ x₂ x₃ v₁ := by
    linear_combination h.h12
  rw [h2]; ring

/-- The weight-2 difference of a direction `f ∘ val` along lower face `j`. -/
theorem R2Point.N_eq {P : MvPolynomial (Vertex 4) K} {x₀ x₁ x₂ x₃ c : K} {s v₁ v₂ : Vertex 4}
    (h : R2Point P x₀ x₁ x₂ x₃ c s v₁ v₂) (f : Vertex 5 → K) (j : Fin 5) :
    lower4 (fun x : InitialVertex 4 ↦ f x.val) j v₁ - lower4 (fun x : InitialVertex 4 ↦ f x.val) j v₂ =
      f (Fin.insertNth j false v₁) - f (Fin.insertNth j false v₂) := by
  rw [lower4_fun_val f j h.h1t, lower4_fun_val f j h.h2t]

/-- The slope of a coordinate direction `e_w` along lower face `j`, under the shape (R1). -/
theorem R2Point.slope_col_eq {P : MvPolynomial (Vertex 4) K} {x₀ x₁ x₂ x₃ c : K}
    {s v₁ v₂ : Vertex 4} (h : R2Point P x₀ x₁ x₂ x₃ c s v₁ v₂) (w : InitialVertex 4) (j : Fin 5) :
    layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = w then (1 : K) else 0) j =
      layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ (fun y : Vertex 5 ↦ if y = w.val then (1 : K) else 0)
        x.val) j := by
  congr 1
  funext x
  by_cases hx : x = w
  · subst hx; simp
  · simp only; rw [if_neg hx, if_neg (fun h' ↦ hx (Subtype.ext h'))]

end R2Point

end IntegrableSystems.BHCC.GlobalO1Branch2W2
