module

public import IntegrableSystems.Algebra.AffineSourceCompletion
public import IntegrableSystems.BHCC.Top4

/-!
# Formal completion on the actual BHCC five-cube

A sixteen-point face polynomial affine in its top is specified by two polynomials in
its other fifteen vertices. Its five-cube stencil has the actual 26 initial sites,
five lower corners and one top. All ten original solving pivots are retained.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.AffineSource

open MvPolynomial PowerSeries

/-- The fifteen unsolved sites of a four-dimensional face. -/
abbrev Input := {v : Cube.Vertex 4 // v ≠ top4V}

/-- The literal two-stage five-cube stencil for the given affine face polynomial. -/
def rule {R : Type*} [CommRing R] (d n : MvPolynomial Input R) :
    IntegrableSystems.AffineSource.Rule (Cube.InitialVertex 4) (Fin 5) Input R where
  base := 0
  lowerIndex i a := ⟨Fin.insertNth i false a.val, lower4_of_ne_top i a.property⟩
  upperIndex i a :=
    if h : Cube.weight (Fin.insertNth i true a.val) < 4 then
      Sum.inl ⟨_, h⟩ else Sum.inr (missCoord (Fin.insertNth i true a.val))
  denominator := d
  numerator := n

variable {R S : Type*} [CommRing R] [CommRing S]
variable (d n : MvPolynomial Input R)

/-- Insert the solved top into a fifteen-input face. -/
def face (a : Input → S) (z : S) (v : Cube.Vertex 4) : S :=
  if h : v = top4V then z else a ⟨v, h⟩

/-- Assemble all 32 vertices from their three weight layers. -/
def assemble (a : Cube.InitialData 4 S) (y : Fin 5 → S) (z : S)
    (v : Cube.Vertex 5) : S :=
  if h : Cube.weight v < 4 then a ⟨v, h⟩
  else if Cube.weight v = 4 then y (missCoord v) else z

/-- The polynomial equation on all sixteen actual face sites. -/
def equation (f : R →+* S) (a : Cube.Vertex 4 → S) : S :=
  (rule d n).residual f (fun v ↦ a v.val) (a top4V)

omit [CommRing S] in
/-- Assembling a lower face gives the literal lower incidence stencil. -/
theorem assemble_lower (a : Cube.InitialData 4 S) (y : Fin 5 → S) (z : S) (i : Fin 5) :
    (fun v ↦ assemble a y z (Fin.insertNth i false v)) =
      face ((rule d n).lower a i) (y i) := by
  funext v
  by_cases h : v = top4V
  · subst v
    simp [assemble, face, weight_insertNth_false_top, missCoord_insertNth_false_top]
  · simp [assemble, face, h, lower4_of_ne_top i h,
      IntegrableSystems.AffineSource.Rule.lower, rule]

/-- Every non-top vertex of an upper face is initial or has weight four. -/
theorem upper_weight (i : Fin 5) (a : Input) :
    Cube.weight (Fin.insertNth i true a.val) < 4 ∨
      Cube.weight (Fin.insertNth i true a.val) = 4 := by
  exact (or_assoc.mpr (weight_cases _)).resolve_right
    (fun h ↦ a.property ((insertNth_eq_top5_iff i true a.val).mp h).2)

omit [CommRing S] in
/-- Assembling an upper face gives the literal upper incidence stencil. -/
theorem assemble_upper (a : Cube.InitialData 4 S) (y : Fin 5 → S) (z : S) (i : Fin 5) :
    (fun v ↦ assemble a y z (Fin.insertNth i true v)) =
      face ((rule d n).upper a y i) z := by
  funext v
  by_cases h : v = top4V
  · subst v
    simp [assemble, face, (insertNth_eq_top5_iff i true top4V).mpr ⟨rfl, rfl⟩,
      weight_top5]
  · rcases upper_weight i ⟨v, h⟩ with hw | hw
    · simp [assemble, face, h, hw, IntegrableSystems.AffineSource.Rule.upper, rule]
    · simp [assemble, face, h, hw, IntegrableSystems.AffineSource.Rule.upper, rule]

omit [CommRing R] [CommRing S] in
/-- The three weight layers reconstruct every field on the five-cube. -/
theorem assemble_restrict (x : Cube.Vertex 5 → S) :
    assemble (fun v : Cube.InitialVertex 4 ↦ x v.val)
      (fun i ↦ x (Fin.insertNth i false top4V)) (x top5V) = x := by
  funext v
  rcases weight_cases v with h | h | rfl
  · simp [assemble, h]
  · simpa [assemble, h] using congrArg x (eq_insertNth_missCoord v h).symm
  · simp [assemble, weight_top5]

/-- The face equation is precisely the affine residual after insertion of its top. -/
theorem equation_face (f : R →+* S) (a : Input → S) (z : S) :
    equation d n f (face a z) = (rule d n).residual f a z := by
  simp [equation, face, fun v : Input ↦ v.property]

omit [CommRing R] [CommRing S] in
/-- Changing the top does not change any of the other fifteen arguments. -/
theorem restrict_update (a : Cube.Vertex 4 → S) (z : S) :
    (fun v : Input ↦ Function.update a top4V z v.val) = (fun v ↦ a v.val) :=
  funext fun v ↦ Function.update_of_ne v.property z a

section Field

variable {K : Type*} [Field K] (f : R →+* K)

/-- The BHCC solving slope is exactly the declared denominator. -/
theorem slope_eq (a : Cube.Vertex 4 → K) :
    slope4 (equation d n f) a = (rule d n).den f (fun v ↦ a v.val) := by
  simp [slope4, equation, IntegrableSystems.AffineSource.Rule.residual, restrict_update]

/-- The generic corner is the original BHCC forward solve. -/
theorem fieldCorner_eq (a : Cube.Vertex 4 → K) :
    (rule d n).fieldCorner f (fun v ↦ a v.val) = solve4 (equation d n f) a := by
  simp [solve4, slope_eq, equation, IntegrableSystems.AffineSource.Rule.residual,
    restrict_update, IntegrableSystems.AffineSource.Rule.fieldCorner]

/-- The lower stencil uses exactly the fifteen non-top arguments of the BHCC face. -/
theorem lower_eq (a : Cube.InitialData 4 K) (i : Fin 5) :
    (rule d n).lower a i = (fun v : Input ↦ lower4 a i v.val) := by
  funext v
  simp [IntegrableSystems.AffineSource.Rule.lower, rule, lower4, ext0,
    lower4_of_ne_top i v.property]

/-- The five generic lower corners coincide with the BHCC forward values. -/
theorem fieldLower_eq (a : Cube.InitialData 4 K) :
    (rule d n).fieldLower f a = lowerVal4 (equation d n f) a := by
  funext i
  exact (congrArg ((rule d n).fieldCorner f) (lower_eq d n a i)).trans
    (fieldCorner_eq d n f (lower4 a i))

/-- The upper stencil uses exactly the fifteen non-top arguments of the BHCC upper face. -/
theorem upper_eq (a : Cube.InitialData 4 K) (i : Fin 5) :
    (rule d n).upper a ((rule d n).fieldLower f a) i =
      (fun v : Input ↦ upper4 (equation d n f) a i v.val) := by
  rw [fieldLower_eq]
  funext v
  rcases upper_weight i v with hw | hw
  · simp [IntegrableSystems.AffineSource.Rule.upper, rule, upper4, ext1, hw]
  · simp [IntegrableSystems.AffineSource.Rule.upper, rule, upper4, ext1, hw]

/-- Every generic rational top is the corresponding BHCC top. -/
theorem fieldUpper_eq (a : Cube.InitialData 4 K) (i : Fin 5) :
    (rule d n).fieldUpper f a i = top4 (equation d n f) a i :=
  (congrArg ((rule d n).fieldCorner f) (upper_eq d n f a i)).trans
    (fieldCorner_eq d n f (upper4 (equation d n f) a i))

/-- Generic regularity is exactly the original ten-pivot BHCC chart. -/
theorem fieldRegular_iff (a : Cube.InitialData 4 K) :
    (rule d n).FieldRegular f a ↔ ForwardRegular4 (equation d n f) a := by
  simp only [IntegrableSystems.AffineSource.Rule.FieldRegular, ForwardRegular4,
    lower_eq, upper_eq, slope_eq]

/-- Original BHCC forward agreement supplies the generic consistency premise. -/
theorem consistent
    (hc : ∀ (g : R →+* K) (a : Cube.InitialData 4 K),
      ForwardRegular4 (equation d n g) a → Agree4 (equation d n g) a) :
    (rule d n).ConsistentIn K := by
  intro g a ha i
  exact (fieldUpper_eq d n g a 0).trans
    (((hc g a ((fieldRegular_iff d n g a).mp ha)) i).symm.trans
      (fieldUpper_eq d n g a i).symm)

/-- Formal regularity requires exactly the ten original pivots at the constant data. -/
theorem regular_iff (a : Cube.InitialData 4 (PowerSeries K)) :
    (rule d n).Regular f a ↔
      ForwardRegular4 (equation d n f) (PowerSeries.constantCoeff ∘ a) :=
  ((rule d n).regular_iff f a).trans (fieldRegular_iff d n f _)

/-- Complete all 32 actual sites from the 26 initial series. -/
def completed (a : Cube.InitialData 4 (PowerSeries K)) : Cube.Vertex 5 → PowerSeries K :=
  assemble a ((rule d n).lowerCorners f a) ((rule d n).upperCorners f a 0)

/-- Completion keeps the original initial series exactly. -/
theorem completed_initial (a : Cube.InitialData 4 (PowerSeries K))
    (v : Cube.InitialVertex 4) : completed d n f a v.val = a v := by
  simp [completed, assemble, v.property]

/-- Original rational forward agreement gives exact satisfaction of all ten source faces. -/
theorem completion
    (hc : ∀ (g : R →+* FractionRing (PowerSeries K))
      (a : Cube.InitialData 4 (FractionRing (PowerSeries K))),
      ForwardRegular4 (equation d n g) a → Agree4 (equation d n g) a)
    (a : Cube.InitialData 4 (PowerSeries K))
    (ha : ForwardRegular4 (equation d n f) (PowerSeries.constantCoeff ∘ a)) :
    ∀ (i : Fin 5) (b : Bool), equation d n (PowerSeries.C.comp f)
      (fun v ↦ completed d n f a (Fin.insertNth i b v)) = 0 := by
  have h := (rule d n).completion f (consistent d n hc) a ((regular_iff d n f a).mpr ha)
  have hb : (rule d n).base = 0 := rfl
  simp only [hb] at h
  intro i b
  cases b
  · simpa only [completed, assemble_lower d n, equation_face] using h.1 i
  · simpa only [completed, assemble_upper d n, equation_face] using h.2 i

/-- Six lower-order face equations suffice to retain every prescribed coefficient. -/
theorem completed_prefix (N : ℕ) (x : Cube.Vertex 5 → PowerSeries K)
    (hx : ForwardRegular4 (equation d n f)
      (fun v : Cube.InitialVertex 4 ↦ PowerSeries.constantCoeff (x v.val)))
    (hl : ∀ i k, k < N → coeff k (equation d n (PowerSeries.C.comp f)
      (fun v ↦ x (Fin.insertNth i false v))) = 0)
    (hu : ∀ k, k < N → coeff k (equation d n (PowerSeries.C.comp f)
      (fun v ↦ x (Fin.insertNth 0 true v))) = 0) :
    ∀ v k, k < N → coeff k (x v) =
      coeff k (completed d n f (fun w : Cube.InitialVertex 4 ↦ x w.val) v) := by
  let a : Cube.InitialData 4 (PowerSeries K) := fun v ↦ x v.val
  let y : Fin 5 → PowerSeries K := fun i ↦ x (Fin.insertNth i false top4V)
  have he : assemble a y (x top5V) = x := assemble_restrict x
  have hl' : ∀ i k, k < N → coeff k
      ((rule d n).residual (PowerSeries.C.comp f) ((rule d n).lower a i) (y i)) = 0 := by
    intro i k hk
    have hs := hl i k hk
    rw [← he, assemble_lower d n, equation_face] at hs
    exact hs
  have hu' : ∀ k, k < N → coeff k
      ((rule d n).residual (PowerSeries.C.comp f) ((rule d n).upper a y 0) (x top5V)) = 0 := by
    intro k hk
    have hs := hu k hk
    rw [← he, assemble_upper d n, equation_face] at hs
    exact hs
  obtain ⟨hy, hz⟩ := (rule d n).completion_preserves_coefficients f N a
    ((regular_iff d n f a).mpr hx) y (x top5V) hl' hu'
  have hb : (rule d n).base = 0 := rfl
  simp only [hb] at hz
  intro v k hk
  rcases weight_cases v with hv | hv | rfl
  · simp [completed, assemble, hv]
  · rw [eq_insertNth_missCoord v hv]
    simpa [completed, assemble, weight_insertNth_false_top, missCoord_insertNth_false_top,
      y] using hy (missCoord v) k hk
  · simpa [completed, assemble, weight_top5] using hz k hk

/-- Actual five-cube consistency completes every regular finite-order approximate source
solution without changing its initial series or any already valid vertex coefficient. -/
theorem exists_preserving_completion
    (hc : ∀ (g : R →+* FractionRing (PowerSeries K))
      (a : Cube.InitialData 4 (FractionRing (PowerSeries K))),
      ForwardRegular4 (equation d n g) a → Agree4 (equation d n g) a)
    (N : ℕ) (x : Cube.Vertex 5 → PowerSeries K)
    (hx : ForwardRegular4 (equation d n f)
      (fun v : Cube.InitialVertex 4 ↦ PowerSeries.constantCoeff (x v.val)))
    (hl : ∀ i k, k < N → coeff k (equation d n (PowerSeries.C.comp f)
      (fun v ↦ x (Fin.insertNth i false v))) = 0)
    (hu : ∀ k, k < N → coeff k (equation d n (PowerSeries.C.comp f)
      (fun v ↦ x (Fin.insertNth 0 true v))) = 0) :
    ∃ y : Cube.Vertex 5 → PowerSeries K,
      (∀ v : Cube.InitialVertex 4, y v.val = x v.val) ∧
      (∀ (i : Fin 5) (b : Bool), equation d n (PowerSeries.C.comp f)
        (fun v ↦ y (Fin.insertNth i b v)) = 0) ∧
      (∀ v k, k < N → coeff k (x v) = coeff k (y v)) :=
  ⟨completed d n f (fun v : Cube.InitialVertex 4 ↦ x v.val),
    completed_initial d n f _, completion d n f hc _ hx,
    completed_prefix d n f N x hx hl hu⟩

/-- A single-site control has a nonempty full ten-pivot chart and actual forward agreement.
This control supplies no BHCC nondegeneracy or classification claim. -/
theorem single_site_control (a : Cube.InitialData 4 K) :
    ForwardRegular4 (equation (1 : MvPolynomial Input R) 0 f) a ∧
      Agree4 (equation (1 : MvPolynomial Input R) 0 f) a := by
  simp [ForwardRegular4, Agree4, slope_eq, top4, solve4, equation,
    IntegrableSystems.AffineSource.Rule.residual,
    IntegrableSystems.AffineSource.Rule.den, IntegrableSystems.AffineSource.Rule.num, rule]

end Field

end IntegrableSystems.BHCC.AffineSource
