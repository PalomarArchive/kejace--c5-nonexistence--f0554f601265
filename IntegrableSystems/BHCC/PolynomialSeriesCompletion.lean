module

public import IntegrableSystems.BHCC.ConstantGradient

/-!
# Formal series completions from original polynomial consistency

At any regular background solving the six causal faces, arbitrary initial series
with the prescribed constant terms extend to all thirty-two sites and solve all
ten original polynomial face equations. This supplies the actual higher-jet
equations used by the O1 searches;
it does not assume consistency over the power-series fraction field separately.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.PolynomialSource

open Cube MvPolynomial PowerSeries

variable {K : Type*} [Field K] [Infinite K]

/-- Original consistency gives formal completions around any regular background solving
the six causal faces. This includes nonconstant backgrounds with a singular diagonal. -/
theorem exists_series_completion_at {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (b : Vertex 5 → K)
    (hr : ForwardRegular4 (polyFn P) (fun v : InitialVertex 4 ↦ b v.val))
    (hl : ∀ i : Fin 5, polyFn P (fun v ↦ b (Fin.insertNth i false v)) = 0)
    (hu : polyFn P (fun v ↦ b (Fin.insertNth 0 true v)) = 0)
    (a : InitialData 4 (PowerSeries K))
    (ha : ∀ v, constantCoeff (a v) = b v.val) :
    ∃ x : Vertex 5 → PowerSeries K,
      (∀ v : InitialVertex 4, x v.val = a v) ∧
      (∀ v, constantCoeff (x v) = b v) ∧
      ∀ (i : Fin 5) (c : Bool),
        eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i c v)) P = 0 := by
  classical
  let z : Vertex 5 → PowerSeries K := fun v ↦
    if h : weight v < 4 then a ⟨v, h⟩ else PowerSeries.C (b v)
  have hz : ∀ v, constantCoeff (z v) = b v := by
    intro v
    dsimp [z]
    split_ifs with h
    · exact ha ⟨v, h⟩
    · simp
  have hzi : (fun v : InitialVertex 4 ↦ z v.val) = a := by
    funext v
    simp [z, v.property]
  have hx : ForwardRegular4
      (AffineSource.equation (denominator P) (numerator P) (RingHom.id K))
      (fun v : InitialVertex 4 ↦ constantCoeff (z v.val)) := by
    rw [equation_id (hP top4V)]
    simpa only [hz] using hr
  have hxa : ForwardRegular4
      (AffineSource.equation (denominator P) (numerator P) (RingHom.id K))
      (PowerSeries.constantCoeff ∘ a) := by
    change ForwardRegular4 _ (PowerSeries.constantCoeff ∘
      (fun v : InitialVertex 4 ↦ z v.val)) at hx
    rwa [hzi] at hx
  have hf (i : Fin 5) (c : Bool)
      (hb : polyFn P (fun v ↦ b (Fin.insertNth i c v)) = 0)
      (k : ℕ) (hk : k < 1) :
      coeff k (AffineSource.equation (denominator P) (numerator P)
        (PowerSeries.C.comp (RingHom.id K)) (fun v ↦ z (Fin.insertNth i c v))) = 0 := by
    have hk0 : k = 0 := by omega
    subst k
    rw [coeff_zero_eq_constantCoeff, AffineSource.constant_equation]
    simp only [Function.comp_def, hz]
    rw [equation_id (hP top4V)]
    exact hb
  have hp := AffineSource.completed_prefix (denominator P) (numerator P)
    (RingHom.id K) 1 z hx (fun i ↦ hf i false (hl i)) (hf 0 true hu)
  rw [hzi] at hp
  refine ⟨AffineSource.completed (denominator P) (numerator P) (RingHom.id K) a,
    AffineSource.completed_initial _ _ _ a, ?_, ?_⟩
  · intro v
    have h := (hp v 0 (by decide)).symm
    simpa only [coeff_zero_eq_constantCoeff, hz] using h
  · intro i c
    have h := AffineSource.completion (denominator P) (numerator P) (RingHom.id K)
      (forwardConsistent hP hc) a hxa i c
    rw [equation_eq (hP top4V)] at h
    simpa only [RingHom.comp_id] using h

/-- Original consistency gives a formal completion of every initial series at a regular
constant solution, retaining the constant term at every site. -/
theorem exists_series_completion {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P)) {t : K}
    (hroot : polyFn P (fun _ ↦ t) = 0) (hreg : slope4 (polyFn P) (fun _ ↦ t) ≠ 0)
    (a : InitialData 4 (PowerSeries K)) (ha : ∀ v, constantCoeff (a v) = t) :
    ∃ x : Vertex 5 → PowerSeries K,
      (∀ v : InitialVertex 4, x v.val = a v) ∧
      (∀ v, constantCoeff (x v) = t) ∧
      ∀ (i : Fin 5) (b : Bool),
        eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) P = 0 := by
  exact exists_series_completion_at hP hc (fun _ ↦ t)
    (ConstantLayer.forwardRegular4_const (multiAffine4_polyFn hP) hroot hreg)
    (fun _ ↦ hroot) hroot a ha

end IntegrableSystems.BHCC.PolynomialSource
