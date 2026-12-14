module

public import IntegrableSystems.BHCC.AffineSourceCompletion
public import IntegrableSystems.Algebra.FormalCoefficientComparison

/-!
# Defects inherited from the ten actual five-cube faces

A polynomial consequence of the ten source equations with zero background gradient
has zero next defect on a regular approximate five-cube. All 32 sites are retained.
Only five lower and one upper residual must vanish at lower orders. The argument
uses actual forward agreement and coefficient-preserving source completion.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.AffineSource

open MvPolynomial PowerSeries

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable (d n : MvPolynomial Input R)

/-- Original forward agreement over a field, including coefficient specialization. -/
def ForwardConsistent (K : Type*) [Field K] : Prop :=
  ∀ (f : R →+* K) (a : Cube.InitialData 4 K),
    ForwardRegular4 (equation d n f) a → Agree4 (equation d n f) a

/-- The sixteen-site polynomial equation commutes with coefficient specialization. -/
theorem map_equation (f : R →+* S) (g : S →+* T) (a : Cube.Vertex 4 → S) :
    g (equation d n f a) = equation d n (g.comp f) (g ∘ a) :=
  (rule d n).map_residual f g (fun v ↦ a v.val) (a top4V)

/-- The ten actual face equations as polynomials in all 32 five-cube sites. -/
def facePolynomial (f : R →+* S) (j : Fin 5 × Bool) : MvPolynomial (Cube.Vertex 5) S :=
  equation d n (MvPolynomial.C.comp f) (fun v ↦ MvPolynomial.X (Fin.insertNth j.1 j.2 v))

/-- Evaluating a source-face polynomial gives the original face residual. -/
theorem eval_facePolynomial (f : R →+* S) (g : S →+* T) (x : Cube.Vertex 5 → T)
    (j : Fin 5 × Bool) : eval₂ g x (facePolynomial d n f j) =
      equation d n (g.comp f) (fun v ↦ x (Fin.insertNth j.1 j.2 v)) := by
  simpa only [facePolynomial, ← RingHom.comp_assoc, eval₂Hom_comp_C, Function.comp_def,
    coe_eval₂Hom, eval₂_X] using map_equation d n (MvPolynomial.C.comp f)
      (eval₂Hom g x) (fun v ↦ MvPolynomial.X (Fin.insertNth j.1 j.2 v))

section Field

variable {K : Type*} [Field K] (f : R →+* K)

/-- Every actual face polynomial vanishes on the completion from forward consistency. -/
theorem face_completed (hc : ForwardConsistent d n (FractionRing (PowerSeries K)))
    (x : Cube.Vertex 5 → PowerSeries K)
    (hx : ForwardRegular4 (equation d n f)
      (fun v : Cube.InitialVertex 4 ↦ PowerSeries.constantCoeff (x v.val)))
    (j : Fin 5 × Bool) : eval₂ PowerSeries.C
      (completed d n f (fun v : Cube.InitialVertex 4 ↦ x v.val)) (facePolynomial d n f j) = 0 := by
  rw [eval_facePolynomial]
  exact completion d n f hc _ hx j.1 j.2

/-- Every polynomial in the ten-face ideal vanishes on the actual exact completion. -/
theorem ideal_completed (hc : ForwardConsistent d n (FractionRing (PowerSeries K)))
    (x : Cube.Vertex 5 → PowerSeries K)
    (hx : ForwardRegular4 (equation d n f)
      (fun v : Cube.InitialVertex 4 ↦ PowerSeries.constantCoeff (x v.val)))
    (p : MvPolynomial (Cube.Vertex 5) K)
    (hp : p ∈ Ideal.span (Set.range (facePolynomial d n f))) :
    eval₂ PowerSeries.C (completed d n f (fun v : Cube.InitialVertex 4 ↦ x v.val)) p = 0 := by
  have hI : Ideal.span (Set.range (facePolynomial d n f)) ≤
      RingHom.ker (eval₂Hom PowerSeries.C
        (completed d n f (fun v : Cube.InitialVertex 4 ↦ x v.val))) := by
    apply Ideal.span_le.mpr
    rintro q ⟨j, rfl⟩
    exact face_completed d n f hc x hx j
  exact hI hp

/-- A consequence of the ten face equations with zero background differential has zero
next defect. All 32 variables and all ten original chart pivots remain explicit. -/
theorem defect_of_mem_span (hc : ForwardConsistent d n (FractionRing (PowerSeries K)))
    (N : ℕ) (hN : 0 < N) (x : Cube.Vertex 5 → PowerSeries K)
    (hx : ForwardRegular4 (equation d n f)
      (fun v : Cube.InitialVertex 4 ↦ PowerSeries.constantCoeff (x v.val)))
    (hl : ∀ i k, k < N → coeff k (equation d n (PowerSeries.C.comp f)
      (fun v ↦ x (Fin.insertNth i false v))) = 0)
    (hu : ∀ k, k < N → coeff k (equation d n (PowerSeries.C.comp f)
      (fun v ↦ x (Fin.insertNth 0 true v))) = 0)
    (p : MvPolynomial (Cube.Vertex 5) K)
    (hp : p ∈ Ideal.span (Set.range (facePolynomial d n f)))
    (hd : ∀ i, eval (PowerSeries.constantCoeff ∘ x) (pderiv i p) = 0) :
    coeff N (eval₂ PowerSeries.C x p) = 0 := by
  have hxy := completed_prefix d n f N x hx hl hu
  have hb : PowerSeries.constantCoeff ∘ completed d n f
      (fun v : Cube.InitialVertex 4 ↦ x v.val) = PowerSeries.constantCoeff ∘ x := by
    funext i
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff, Function.comp_def]
      using (hxy i 0 hN).symm
  have he := FormalCoefficientComparison.coeff_eval_eq_of_gradient_zero_finite p N hN x
    (completed d n f (fun v : Cube.InitialVertex 4 ↦ x v.val)) hxy
    (by simpa only [hb] using hd)
  simpa only [ideal_completed d n f hc x hx p hp, map_zero] using he

/-- A weighted row of the ten literal source equations. -/
def weightedFaces (w : Fin 5 × Bool → K) : MvPolynomial (Cube.Vertex 5) K :=
  ∑ j, MvPolynomial.C (w j) * facePolynomial d n f j

/-- Every weighted face row belongs to the original ten-face ideal. -/
theorem weightedFaces_mem (w : Fin 5 × Bool → K) :
    weightedFaces d n f w ∈ Ideal.span (Set.range (facePolynomial d n f)) := by
  exact Ideal.sum_mem _ (fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))

/-- The gradient of a weighted row is the actual weighted source Jacobian. -/
theorem weightedFaces_gradient (w : Fin 5 × Bool → K) (a : Cube.Vertex 5 → K)
    (i : Cube.Vertex 5) :
    eval a (pderiv i (weightedFaces d n f w)) =
      ∑ j, w j * eval a (pderiv i (facePolynomial d n f j)) := by
  simp [weightedFaces]

/-- The next coefficient of a weighted row is the weighted vector of actual face defects. -/
theorem coeff_weightedFaces (w : Fin 5 × Bool → K) (x : Cube.Vertex 5 → PowerSeries K)
    (N : ℕ) : coeff N (eval₂ PowerSeries.C x (weightedFaces d n f w)) =
      ∑ j, w j * coeff N (equation d n (PowerSeries.C.comp f)
        (fun v ↦ x (Fin.insertNth j.1 j.2 v))) := by
  simp [weightedFaces, eval_facePolynomial, PowerSeries.coeff_C_mul]

/-- Every actual left-kernel row of the 10-by-32 background Jacobian annihilates the
next source defect, as a consequence of forward consistency and six lower-order faces. -/
theorem weighted_defect (hc : ForwardConsistent d n (FractionRing (PowerSeries K)))
    (N : ℕ) (hN : 0 < N) (x : Cube.Vertex 5 → PowerSeries K)
    (hx : ForwardRegular4 (equation d n f)
      (fun v : Cube.InitialVertex 4 ↦ PowerSeries.constantCoeff (x v.val)))
    (hl : ∀ i k, k < N → coeff k (equation d n (PowerSeries.C.comp f)
      (fun v ↦ x (Fin.insertNth i false v))) = 0)
    (hu : ∀ k, k < N → coeff k (equation d n (PowerSeries.C.comp f)
      (fun v ↦ x (Fin.insertNth 0 true v))) = 0)
    (w : Fin 5 × Bool → K)
    (hJ : ∀ v, ∑ j, w j * eval (PowerSeries.constantCoeff ∘ x)
      (pderiv v (facePolynomial d n f j)) = 0) :
    ∑ j, w j * coeff N (equation d n (PowerSeries.C.comp f)
      (fun v ↦ x (Fin.insertNth j.1 j.2 v))) = 0 := by
  have h := defect_of_mem_span d n f hc N hN x hx hl hu (weightedFaces d n f w)
    (weightedFaces_mem d n f w) (by simpa only [weightedFaces_gradient] using hJ)
  simpa only [coeff_weightedFaces] using h

/-- The zero-gradient hypothesis cannot be dropped: even a regular consistent source
can have a nonzero next defect after all six required lower-order equations hold. -/
theorem nonzero_defect_control :
    ForwardConsistent (1 : MvPolynomial Input R) 0 (FractionRing (PowerSeries K)) ∧
    ∃ x : Cube.Vertex 5 → PowerSeries K,
      ForwardRegular4 (equation (1 : MvPolynomial Input R) 0 f)
        (fun v : Cube.InitialVertex 4 ↦ PowerSeries.constantCoeff (x v.val)) ∧
      (∀ i k, k < 1 → coeff k (equation (1 : MvPolynomial Input R) 0
        (PowerSeries.C.comp f) (fun v ↦ x (Fin.insertNth i false v))) = 0) ∧
      (∀ k, k < 1 → coeff k (equation (1 : MvPolynomial Input R) 0
        (PowerSeries.C.comp f) (fun v ↦ x (Fin.insertNth 0 true v))) = 0) ∧
      coeff 1 (eval₂ PowerSeries.C x
        (facePolynomial (1 : MvPolynomial Input R) 0 f (0, true))) = 1 := by
  have ht : Fin.cons true top4V = top5V := by decide
  refine ⟨fun g a _ ↦ (single_site_control g a).2, ?_⟩
  refine ⟨fun v ↦ if v = top5V then PowerSeries.X else 0,
    (single_site_control f _).1, ?_, ?_, ?_⟩
  · intro i k _
    simp [equation, IntegrableSystems.AffineSource.Rule.residual,
      IntegrableSystems.AffineSource.Rule.den, IntegrableSystems.AffineSource.Rule.num,
      rule, insertNth_eq_top5_iff]
  · intro k hk
    have hk' : k = 0 := by omega
    subst k
    simp [equation, IntegrableSystems.AffineSource.Rule.residual,
      IntegrableSystems.AffineSource.Rule.den, IntegrableSystems.AffineSource.Rule.num,
      rule, ht]
  · rw [eval_facePolynomial]
    simp [equation, IntegrableSystems.AffineSource.Rule.residual,
      IntegrableSystems.AffineSource.Rule.den, IntegrableSystems.AffineSource.Rule.num,
      rule, ht]

end Field

end IntegrableSystems.BHCC.AffineSource
