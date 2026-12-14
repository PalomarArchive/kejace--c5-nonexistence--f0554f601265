module

public import IntegrableSystems.BHCC.PolynomialJetTower

/-!
# Finite six-face certificates force every O1 face jet

A proposed finite series packet need only satisfy the five lower faces and one
upper face through the requested order. Original consistency then forces the
same coefficient to vanish on every remaining face. This is the replay bridge
for explicit CAS-generated truncated completions, with the original polynomial
and regular-background assumptions retained.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Cube MvPolynomial PolynomialSource PolynomialJetTower

variable {K : Type*} [Field K] [Infinite K]

/-- A truncated solution of the six solving faces forces every other face jet.
The background can be nonconstant; only its actual forward pivots are required. -/
theorem face_coeff_eq_zero_of_six_at {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (N : ℕ) (hN : 0 < N) (y : Vertex 5 → PowerSeries K)
    (hregular : ForwardRegular4 (polyFn P)
      (fun v : InitialVertex 4 ↦ PowerSeries.constantCoeff (y v.val)))
    (hl : ∀ (i : Fin 5) k, k ≤ N → PowerSeries.coeff k
      (eval₂ PowerSeries.C (fun v ↦ y (Fin.insertNth i false v)) P) = 0)
    (hu : ∀ k, k ≤ N → PowerSeries.coeff k
      (eval₂ PowerSeries.C (fun v ↦ y (Fin.insertNth 0 true v)) P) = 0)
    (i : Fin 5) (b : Bool) :
    PowerSeries.coeff N
      (eval₂ PowerSeries.C (fun v ↦ y (Fin.insertNth i b v)) P) = 0 := by
  let a : InitialData 4 (PowerSeries K) := fun v ↦ y v.val
  let x := AffineSource.completed (denominator P) (numerator P) (RingHom.id K) a
  have hr : ForwardRegular4
      (AffineSource.equation (denominator P) (numerator P) (RingHom.id K))
      (fun v : InitialVertex 4 ↦ PowerSeries.constantCoeff (y v.val)) := by
    rw [equation_id (hP top4V)]
    exact hregular
  have he (j : Fin 5) (c : Bool) :
      AffineSource.equation (denominator P) (numerator P)
        (PowerSeries.C.comp (RingHom.id K)) (fun v ↦ y (Fin.insertNth j c v)) =
      eval₂ PowerSeries.C (fun v ↦ y (Fin.insertNth j c v)) P := by
    rw [equation_eq (hP top4V), RingHom.comp_id]
  have hp := AffineSource.completed_prefix (denominator P) (numerator P)
    (RingHom.id K) (N + 1) y hr
    (fun j k hk ↦ by rw [he]; exact hl j k (by omega))
    (fun k hk ↦ by rw [he]; exact hu k (by omega))
  have hf := AffineSource.completion (denominator P) (numerator P) (RingHom.id K)
    (forwardConsistent hP hc) a hr i b
  rw [equation_eq (hP top4V), RingHom.comp_id] at hf
  have hxy := coeff_eval_eq_of_coeff_eq P N hN
    (fun v ↦ y (Fin.insertNth i b v)) (fun v ↦ x (Fin.insertNth i b v))
    (fun v k hk ↦ hp _ k (by omega))
  rw [hxy]
  exact (congrArg (PowerSeries.coeff N) hf).trans (map_zero _)

/-- Constant-root specialization of the finite six-face certificate bridge. -/
theorem face_coeff_eq_zero_of_six {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P)) {t : K}
    (hroot : polyFn P (fun _ ↦ t) = 0) (hreg : slope4 (polyFn P) (fun _ ↦ t) ≠ 0)
    (N : ℕ) (hN : 0 < N) (y : Vertex 5 → PowerSeries K)
    (hy : ∀ v, PowerSeries.constantCoeff (y v) = t)
    (hl : ∀ (i : Fin 5) k, k ≤ N → PowerSeries.coeff k
      (eval₂ PowerSeries.C (fun v ↦ y (Fin.insertNth i false v)) P) = 0)
    (hu : ∀ k, k ≤ N → PowerSeries.coeff k
      (eval₂ PowerSeries.C (fun v ↦ y (Fin.insertNth 0 true v)) P) = 0)
    (i : Fin 5) (b : Bool) :
    PowerSeries.coeff N
      (eval₂ PowerSeries.C (fun v ↦ y (Fin.insertNth i b v)) P) = 0 := by
  apply face_coeff_eq_zero_of_six_at hP hc N hN y ?_ hl hu i b
  simp only [hy]
  exact ConstantLayer.forwardRegular4_const (multiAffine4_polyFn hP) hroot hreg

end IntegrableSystems.BHCC
