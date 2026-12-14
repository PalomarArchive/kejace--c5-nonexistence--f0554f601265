module

public import IntegrableSystems.BHCC.PolynomialSeriesCompletion
public import IntegrableSystems.Algebra.PolynomialJetTower

/-!
# The all-order O1 jet tower follows from original consistency

At any regular background solving the six causal faces, every initial series has
a completion whose new coefficients solve the affine linear face equations at
every positive order. The matrix uses the ten actual face gradients; at a constant
root these agree. The forcing is computed from the
strict lower-order prefix. This justifies the order-by-order algebraic method,
without asserting that any selected finite packets suffice for consistency.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Cube MvPolynomial PolynomialJetTower ConstantGradient PolynomialSource

variable {K : Type*} [Field K]

/-- Known forcing on a face, obtained by evaluating the strict lower-order prefix. -/
noncomputable def faceJetForcing (P : MvPolynomial (Vertex 4) K) (N : ℕ)
    (x : Vertex 5 → PowerSeries K) (i : Fin 5) (b : Bool) : K :=
  PowerSeries.coeff N (eval₂ PowerSeries.C
    (jetPrefix N (fun v ↦ x (Fin.insertNth i b v))) P)

/-- The next-jet equation at a nonconstant background uses that face's own gradient. -/
theorem face_jet_recurrence_at {P : MvPolynomial (Vertex 4) K}
    {background : Vertex 5 → K} {x : Vertex 5 → PowerSeries K}
    (hx : ∀ v, PowerSeries.constantCoeff (x v) = background v)
    (i : Fin 5) (b : Bool)
    (hf : eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) P = 0)
    (N : ℕ) (hN : 0 < N) :
    faceJetForcing P N x i b +
      ∑ v, eval (fun w ↦ background (Fin.insertNth i b w)) (pderiv v P) *
        PowerSeries.coeff N (x (Fin.insertNth i b v)) = 0 := by
  have h := coeff_eval_eq_prefix_add P N hN (fun v ↦ x (Fin.insertNth i b v))
  have hc : (PowerSeries.constantCoeff ∘ (fun v ↦ x (Fin.insertNth i b v))) =
      (fun v ↦ background (Fin.insertNth i b v)) := funext fun v ↦ hx _
  rw [hf, map_zero, hc] at h
  exact h.symm

/-- Original consistency supplies every jet order around any regular background solving
the six causal faces. No constant-root hypothesis is imposed. -/
theorem exists_jet_tower_at [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (background : Vertex 5 → K)
    (hr : ForwardRegular4 (polyFn P) (fun v : InitialVertex 4 ↦ background v.val))
    (hl : ∀ i : Fin 5, polyFn P (fun v ↦ background (Fin.insertNth i false v)) = 0)
    (hu : polyFn P (fun v ↦ background (Fin.insertNth 0 true v)) = 0)
    (a : InitialData 4 (PowerSeries K))
    (ha : ∀ v, PowerSeries.constantCoeff (a v) = background v.val) :
    ∃ x : Vertex 5 → PowerSeries K,
      (∀ v : InitialVertex 4, x v.val = a v) ∧
      (∀ v, PowerSeries.constantCoeff (x v) = background v) ∧
      ∀ N, 0 < N → ∀ (i : Fin 5) (b : Bool),
        faceJetForcing P N x i b +
          ∑ v, eval (fun w ↦ background (Fin.insertNth i b w)) (pderiv v P) *
            PowerSeries.coeff N (x (Fin.insertNth i b v)) = 0 := by
  obtain ⟨x, hi, ht, hf⟩ := exists_series_completion_at hP hc background hr hl hu a ha
  exact ⟨x, hi, ht, fun N hN i b ↦ face_jet_recurrence_at ht i b (hf i b) N hN⟩

/-- Every actual original polynomial face satisfies the affine next-jet equation. -/
theorem face_jet_recurrence {P : MvPolynomial (Vertex 4) K} {t : K}
    {x : Vertex 5 → PowerSeries K} (hx : ∀ v, PowerSeries.constantCoeff (x v) = t)
    (i : Fin 5) (b : Bool)
    (hf : eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) P = 0)
    (N : ℕ) (hN : 0 < N) :
    faceJetForcing P N x i b +
      ∑ v, gradient P t v * PowerSeries.coeff N (x (Fin.insertNth i b v)) = 0 := by
  have h := coeff_eval_eq_prefix_add P N hN (fun v ↦ x (Fin.insertNth i b v))
  have hc : (PowerSeries.constantCoeff ∘ (fun v ↦ x (Fin.insertNth i b v))) =
      (fun _ ↦ t) := funext fun v ↦ hx _
  rw [hf, map_zero, hc] at h
  exact h.symm

/-- Original consistency supplies solutions to the entire affine jet tower for arbitrary
initial series at the stated regular constant root. This retains every face and order. -/
theorem exists_jet_tower [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P)) {t : K}
    (hroot : polyFn P (fun _ ↦ t) = 0) (hreg : slope4 (polyFn P) (fun _ ↦ t) ≠ 0)
    (a : InitialData 4 (PowerSeries K))
    (ha : ∀ v, PowerSeries.constantCoeff (a v) = t) :
    ∃ x : Vertex 5 → PowerSeries K,
      (∀ v : InitialVertex 4, x v.val = a v) ∧
      (∀ v, PowerSeries.constantCoeff (x v) = t) ∧
      ∀ N, 0 < N → ∀ (i : Fin 5) (b : Bool),
        faceJetForcing P N x i b +
          ∑ v, gradient P t v * PowerSeries.coeff N (x (Fin.insertNth i b v)) = 0 := by
  obtain ⟨x, hi, ht, hf⟩ := exists_series_completion hP hc hroot hreg a ha
  exact ⟨x, hi, ht, fun N hN i b ↦ face_jet_recurrence ht i b (hf i b) N hN⟩

end IntegrableSystems.BHCC
