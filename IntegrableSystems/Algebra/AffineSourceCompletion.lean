module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Tactic

/-!
# Formal completion for an affine source stencil

Initial sites, local face inputs and the family of competing corners are arbitrary types.
The two-stage incidence maps are explicit. Rational agreement over the fraction field gives
formal agreement on precisely the original pivot chart, and completion preserves solutions
modulo any ideal, hence every already valid coefficient. No cube dimension is fixed here.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.AffineSource

open MvPolynomial PowerSeries

variable {I J A R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- A two-stage incidence stencil and a polynomial rule affine in its solved value. -/
structure Rule (I J A R : Type*) [CommRing R] where
  base : J
  lowerIndex : J → A → I
  upperIndex : J → A → I ⊕ J
  denominator : MvPolynomial A R
  numerator : MvPolynomial A R

namespace Rule

variable (r : Rule I J A R)

/-- A lower face reads only the initial values. -/
def lower (v : I → S) (i : J) : A → S := v ∘ r.lowerIndex i

/-- An upper face reads initial values and the lower computed corners. -/
def upper (v : I → S) (y : J → S) (i : J) : A → S :=
  Sum.elim v y ∘ r.upperIndex i

omit [CommRing S] [CommRing T] in
/-- Lower incidence commutes with arbitrary maps. -/
@[simp] theorem map_lower (g : S → T) (v : I → S) (i : J) (j : A) :
    r.lower (g ∘ v) i j = g (r.lower v i j) := rfl

omit [CommRing S] [CommRing T] in
/-- Upper incidence commutes with arbitrary maps. -/
@[simp] theorem map_upper (g : S → T) (v : I → S) (y : J → S) (i : J) (j : A) :
    r.upper (g ∘ v) (g ∘ y) i j = g (r.upper v y i j) := by
  cases h : r.upperIndex i j <;> simp [upper, h]

/-- The specialized solving pivot. -/
def den (f : R →+* S) (a : A → S) : S := eval₂ f a r.denominator

/-- The specialized solved numerator. -/
def num (f : R →+* S) (a : A → S) : S := eval₂ f a r.numerator

/-- The literal polynomial face equation, before division. -/
def residual (f : R →+* S) (a : A → S) (z : S) : S := r.den f a * z - r.num f a

/-- Pivots commute with coefficient specialization. -/
theorem map_den (f : R →+* S) (g : S →+* T) (a : A → S) :
    g (r.den f a) = r.den (g.comp f) (g ∘ a) :=
  eval₂_comp_left g f a r.denominator

/-- Numerators commute with coefficient specialization. -/
theorem map_num (f : R →+* S) (g : S →+* T) (a : A → S) :
    g (r.num f a) = r.num (g.comp f) (g ∘ a) :=
  eval₂_comp_left g f a r.numerator

/-- Face equations commute with coefficient specialization. -/
theorem map_residual (f : R →+* S) (g : S →+* T) (a : A → S) (z : S) :
    g (r.residual f a z) = r.residual (g.comp f) (g ∘ a) (g z) := by
  simp only [residual, map_sub, map_mul, r.map_den, r.map_num]

/-- Lower pivots commute with coefficient specialization and face selection. -/
theorem map_den_lower (f : R →+* S) (g : S →+* T) (v : I → S) (i : J) :
    g (r.den f (r.lower v i)) = r.den (g.comp f) (r.lower (g ∘ v) i) :=
  (r.map_den f g _).trans (congrArg (r.den (g.comp f)) (funext (r.map_lower g v i)).symm)

/-- Upper pivots commute with coefficient specialization and face selection. -/
theorem map_den_upper (f : R →+* S) (g : S →+* T) (v : I → S) (y : J → S)
    (i : J) : g (r.den f (r.upper v y i)) =
      r.den (g.comp f) (r.upper (g ∘ v) (g ∘ y) i) :=
  (r.map_den f g _).trans (congrArg (r.den (g.comp f)) (funext (r.map_upper g v y i)).symm)

section Field

variable {K : Type*} [Field K] (f : R →+* K)

/-- Rational solution of one face. -/
def fieldCorner (a : A → K) : K := r.num f a / r.den f a

/-- The rational lower updates. -/
def fieldLower (v : I → K) (i : J) : K := r.fieldCorner f (r.lower v i)

/-- The competing rational top values. -/
def fieldUpper (v : I → K) (i : J) : K :=
  r.fieldCorner f (r.upper v (r.fieldLower f v) i)

/-- The exact full pivot chart for rational cube consistency. -/
def FieldRegular (v : I → K) : Prop :=
  (∀ i, r.den f (r.lower v i) ≠ 0) ∧
    (∀ i, r.den f (r.upper v (r.fieldLower f v) i) ≠ 0)

/-- Discrete consistency over a field, including every specialization of the coefficients. -/
def ConsistentIn (K : Type*) [Field K] : Prop :=
  ∀ (f : R →+* K) (v : I → K), r.FieldRegular f v →
    ∀ i, r.fieldUpper f v r.base = r.fieldUpper f v i

/-- Formal solution of one face on its unit-pivot chart. -/
def corner (a : A → PowerSeries K) : PowerSeries K :=
  r.num (PowerSeries.C.comp f) a * (r.den (PowerSeries.C.comp f) a)⁻¹

/-- The formal lower updates. -/
def lowerCorners (v : I → PowerSeries K) (i : J) : PowerSeries K :=
  r.corner f (r.lower v i)

/-- The competing formal top values. -/
def upperCorners (v : I → PowerSeries K) (i : J) : PowerSeries K :=
  r.corner f (r.upper v (r.lowerCorners f v) i)

/-- All source actual pivots must be units in the power-series ring. -/
def Regular (v : I → PowerSeries K) : Prop :=
  (∀ i, constantCoeff (r.den (PowerSeries.C.comp f) (r.lower v i)) ≠ 0) ∧
    (∀ i, constantCoeff (r.den (PowerSeries.C.comp f)
      (r.upper v (r.lowerCorners f v) i)) ≠ 0)

/-- Formal division solves the affine equation. -/
theorem corner_mul (a : A → PowerSeries K)
    (h : constantCoeff (r.den (PowerSeries.C.comp f) a) ≠ 0) :
    r.corner f a * r.den (PowerSeries.C.comp f) a = r.num (PowerSeries.C.comp f) a := by
  simp only [corner, mul_assoc, PowerSeries.inv_mul_cancel _ h, mul_one]

/-- The stated constant-coefficient guard makes the pivot a unit. -/
theorem den_unit (a : A → PowerSeries K)
    (h : constantCoeff (r.den (PowerSeries.C.comp f) a) ≠ 0) :
    IsUnit (r.den (PowerSeries.C.comp f) a) :=
  isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

/-- The formal update satisfies the original polynomial face equation. -/
theorem corner_residual (a : A → PowerSeries K)
    (h : constantCoeff (r.den (PowerSeries.C.comp f) a) ≠ 0) :
    r.residual (PowerSeries.C.comp f) a (r.corner f a) = 0 := by
  simpa only [residual, sub_eq_zero, mul_comm] using r.corner_mul f a h

/-- Mapping a regular formal corner to a field gives the rational update there. -/
theorem map_corner {F : Type*} [Field F] (g : PowerSeries K →+* F)
    (a : A → PowerSeries K) (h : constantCoeff (r.den (PowerSeries.C.comp f) a) ≠ 0) :
    g (r.corner f a) = r.fieldCorner (g.comp (PowerSeries.C.comp f)) (g ∘ a) := by
  exact (eq_div_iff (by
    simpa only [r.map_den] using ((r.den_unit f a h).map g).ne_zero)).mpr
    (by simpa only [map_mul, r.map_den, r.map_num] using congrArg g (r.corner_mul f a h))

/-- The lower formal updates commute with passage to a field. -/
theorem map_lowerCorners {F : Type*} [Field F] (g : PowerSeries K →+* F)
    (v : I → PowerSeries K)
    (hl : ∀ i, constantCoeff (r.den (PowerSeries.C.comp f) (r.lower v i)) ≠ 0) :
    g ∘ r.lowerCorners f v = r.fieldLower (g.comp (PowerSeries.C.comp f)) (g ∘ v) :=
  funext fun i ↦ (r.map_corner f g (r.lower v i) (hl i)).trans
    (congrArg (r.fieldCorner (g.comp (PowerSeries.C.comp f)))
      (funext (r.map_lower g v i)).symm)

/-- Upper input stencils commute with passage to a field. -/
theorem map_upper_data {F : Type*} [Field F] (g : PowerSeries K →+* F)
    (v : I → PowerSeries K)
    (hl : ∀ i, constantCoeff (r.den (PowerSeries.C.comp f) (r.lower v i)) ≠ 0) (i : J) :
    r.upper (g ∘ v) (r.fieldLower (g.comp (PowerSeries.C.comp f)) (g ∘ v)) i =
      g ∘ r.upper v (r.lowerCorners f v) i :=
  (congrArg (fun y ↦ r.upper (g ∘ v) y i) (r.map_lowerCorners f g v hl).symm).trans
    (funext (r.map_upper g v (r.lowerCorners f v) i))

/-- Every upper formal update commutes with passage to a field. -/
theorem map_upperCorners {F : Type*} [Field F] (g : PowerSeries K →+* F)
    (v : I → PowerSeries K) (hv : r.Regular f v) (i : J) :
    g (r.upperCorners f v i) = r.fieldUpper (g.comp (PowerSeries.C.comp f)) (g ∘ v) i :=
  (r.map_corner f g _ (hv.2 i)).trans
    (congrArg (r.fieldCorner (g.comp (PowerSeries.C.comp f)))
      (r.map_upper_data f g v hv.1 i).symm)

/-- All source unit guards survive passage to a field. -/
theorem map_regular {F : Type*} [Field F] (g : PowerSeries K →+* F)
    (v : I → PowerSeries K) (hv : r.Regular f v) :
    r.FieldRegular (g.comp (PowerSeries.C.comp f)) (g ∘ v) := by
  constructor
  · intro i
    have h := ((r.den_unit f (r.lower v i) (hv.1 i)).map g).ne_zero
    exact fun hz ↦ h ((r.map_den _ g _).trans
      ((congrArg (r.den (g.comp (PowerSeries.C.comp f)))
        (funext (r.map_lower g v i))).symm.trans hz))
  · intro i
    have h := ((r.den_unit f (r.upper v (r.lowerCorners f v) i) (hv.2 i)).map g).ne_zero
    simpa only [r.map_den, ← r.map_upper_data f g v hv.1 i] using h

/-- Discrete consistency over the fraction field gives agreement of the formal top values. -/
theorem formal_agree (hc : r.ConsistentIn (FractionRing (PowerSeries K)))
    (v : I → PowerSeries K) (hv : r.Regular f v) (i : J) :
    r.upperCorners f v r.base = r.upperCorners f v i :=
  IsFractionRing.injective (PowerSeries K) (FractionRing (PowerSeries K))
    ((r.map_upperCorners f (algebraMap _ _) v hv r.base).trans
      ((hc _ _ (r.map_regular f (algebraMap _ _) v hv) i).trans
        (r.map_upperCorners f (algebraMap _ _) v hv i).symm))

/-- The lower corners and the common top solve all source original face equations. -/
theorem completion (hc : r.ConsistentIn (FractionRing (PowerSeries K)))
    (v : I → PowerSeries K) (hv : r.Regular f v) :
    (∀ i, r.residual (PowerSeries.C.comp f) (r.lower v i) (r.lowerCorners f v i) = 0) ∧
      (∀ i, r.residual (PowerSeries.C.comp f)
        (r.upper v (r.lowerCorners f v) i) (r.upperCorners f v r.base) = 0) :=
  ⟨fun i ↦ r.corner_residual f _ (hv.1 i), fun i ↦
    (congrArg (r.residual (PowerSeries.C.comp f) (r.upper v (r.lowerCorners f v) i))
      (r.formal_agree f hc v hv i)).trans (r.corner_residual f _ (hv.2 i))⟩

/-- A regular formal corner remains unique after any ring-homomorphism specialization. -/
theorem corner_unique_map (g : PowerSeries K →+* S) (a : A → PowerSeries K)
    (h : constantCoeff (r.den (PowerSeries.C.comp f) a) ≠ 0) (z : PowerSeries K)
    (hz : g (r.residual (PowerSeries.C.comp f) a z) = 0) : g z = g (r.corner f a) := by
  apply ((r.den_unit f a h).map g).mul_left_cancel
  have h₁ : g (r.den (PowerSeries.C.comp f) a) * g z =
      g (r.num (PowerSeries.C.comp f) a) := by
    simpa only [residual, map_sub, map_mul, sub_eq_zero] using hz
  have h₂ : g (r.den (PowerSeries.C.comp f) a) * g (r.corner f a) =
      g (r.num (PowerSeries.C.comp f) a) := by
    simpa only [map_mul, mul_comm] using congrArg g (r.corner_mul f a h)
  exact h₁.trans h₂.symm

/-- Formal regularity is precisely the original rational chart at the constant data. -/
theorem regular_iff (v : I → PowerSeries K) :
    r.Regular f v ↔ r.FieldRegular f (PowerSeries.constantCoeff ∘ v) := by
  have hf : PowerSeries.constantCoeff.comp (PowerSeries.C.comp f) = f := by
    rw [← RingHom.comp_assoc, PowerSeries.constantCoeff_comp_C, RingHom.id_comp]
  constructor
  · intro hv
    simpa only [hf] using r.map_regular f PowerSeries.constantCoeff v hv
  · rintro ⟨hl, hu⟩
    have hl' : ∀ i, constantCoeff (r.den (PowerSeries.C.comp f) (r.lower v i)) ≠ 0 := by
      intro i
      simpa only [r.map_den_lower, hf] using hl i
    refine ⟨hl', fun i ↦ ?_⟩
    simpa only [r.map_den_upper, r.map_lowerCorners f PowerSeries.constantCoeff v hl', hf]
      using hu i

/-- The lower and chosen upper equations determine the completed values after specialization. -/
theorem completion_map (g : PowerSeries K →+* S) (v : I → PowerSeries K)
    (hv : r.Regular f v) (y : J → PowerSeries K) (z : PowerSeries K)
    (hl : ∀ i, g (r.residual (PowerSeries.C.comp f) (r.lower v i) (y i)) = 0)
    (hu : g (r.residual (PowerSeries.C.comp f) (r.upper v y r.base) z) = 0) :
    (∀ i, g (y i) = g (r.lowerCorners f v i)) ∧ g z = g (r.upperCorners f v r.base) := by
  have hy : ∀ i, g (y i) = g (r.lowerCorners f v i) :=
    fun i ↦ r.corner_unique_map f g _ (hv.1 i) _ (hl i)
  have ha : g ∘ r.upper v y r.base = g ∘ r.upper v (r.lowerCorners f v) r.base :=
    (funext (r.map_upper g v y r.base)).symm.trans
      ((congrArg (fun w ↦ r.upper (g ∘ v) w r.base) (funext hy)).trans
        (funext (r.map_upper g v (r.lowerCorners f v) r.base)))
  have hz : g (r.residual (PowerSeries.C.comp f)
      (r.upper v (r.lowerCorners f v) r.base) z) = 0 := by
    rw [r.map_residual, ← ha, ← r.map_residual]
    exact hu
  exact ⟨hy, r.corner_unique_map f g _ (hv.2 r.base) z hz⟩

/-- Completion preserves approximate solutions modulo every ideal of the series ring. -/
theorem completion_mod (𝔞 : Ideal (PowerSeries K)) (v : I → PowerSeries K)
    (hv : r.Regular f v) (y : J → PowerSeries K) (z : PowerSeries K)
    (hl : ∀ i, r.residual (PowerSeries.C.comp f) (r.lower v i) (y i) ∈ 𝔞)
    (hu : r.residual (PowerSeries.C.comp f) (r.upper v y r.base) z ∈ 𝔞) :
    (∀ i, y i - r.lowerCorners f v i ∈ 𝔞) ∧ z - r.upperCorners f v r.base ∈ 𝔞 := by
  obtain ⟨hy, hz⟩ := r.completion_map f (Ideal.Quotient.mk 𝔞) v hv y z
    (fun i ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hl i))
    (Ideal.Quotient.eq_zero_iff_mem.mpr hu)
  exact ⟨fun i ↦ Ideal.Quotient.eq.mp (hy i), Ideal.Quotient.eq.mp hz⟩

/-- Lower and chosen upper face residuals vanishing below an order force completion to
retain every lower coefficient. Consistency supplies the other exact upper equations. -/
theorem completion_preserves_coefficients (N : ℕ) (v : I → PowerSeries K)
    (hv : r.Regular f v) (y : J → PowerSeries K) (z : PowerSeries K)
    (hl : ∀ i k, k < N → coeff k (r.residual (PowerSeries.C.comp f) (r.lower v i) (y i)) = 0)
    (hu : ∀ k, k < N → coeff k (r.residual (PowerSeries.C.comp f) (r.upper v y r.base) z) = 0) :
    (∀ i k, k < N → coeff k (y i) = coeff k (r.lowerCorners f v i)) ∧
      (∀ k, k < N → coeff k z = coeff k (r.upperCorners f v r.base)) := by
  have mem_iff (a : PowerSeries K) :
      a ∈ Ideal.span ({PowerSeries.X ^ N} : Set (PowerSeries K)) ↔
        ∀ k, k < N → coeff k a = 0 := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  obtain ⟨hy, hz⟩ := r.completion_mod f (Ideal.span {PowerSeries.X ^ N}) v hv y z
    (fun i ↦ (mem_iff _).mpr (hl i)) ((mem_iff _).mpr hu)
  exact ⟨fun i k hk ↦ sub_eq_zero.mp (by
    simpa only [map_sub] using (mem_iff _).mp (hy i) k hk), fun k hk ↦ sub_eq_zero.mp (by
    simpa only [map_sub] using (mem_iff _).mp hz k hk)⟩

end Field

end Rule

end IntegrableSystems.AffineSource
