module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Tactic

/-!
# Universal denominator clearing for polynomial evaluation on fractions

Independent numerator and denominator variables give a universal localization.
Every polynomial expression there has a representative whose denominator is
a power of the product of the original input denominators. Specialization
requires only that those denominators become units.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.PolynomialFractionClearing

open MvPolynomial
open scoped BigOperators

variable (I R : Type*) [Fintype I] [CommRing R]

/-- Independent numerator (true) and denominator (false) variables. -/
abbrev PairPolynomial := MvPolynomial (I × Bool) R

/-- The product of precisely the original denominator variables. -/
def denominatorProduct : PairPolynomial I R := ∏ i, X (i, false)

/-- The universal ring in which all input denominators are invertible. -/
abbrev FractionInputs := Localization.Away (denominatorProduct I R)

/-- Inverting the denominator product makes each original input denominator a unit. -/
theorem denominator_unit (i : I) :
    IsUnit (algebraMap (PairPolynomial I R) (FractionInputs I R) (X (i, false))) := by
  have h := IsLocalization.Away.algebraMap_isUnit
    (S := FractionInputs I R) (denominatorProduct I R)
  simp only [denominatorProduct, map_prod] at h
  exact IsUnit.prod_iff.mp h i (Finset.mem_univ i)

/-- The universal fraction represented by one independent numerator/denominator pair. -/
def fractionValue (i : I) : FractionInputs I R :=
  algebraMap (PairPolynomial I R) _ (X (i, true)) * ↑(denominator_unit I R i).unit⁻¹

/-- Each universal fraction solves its original denominator equation. -/
theorem denominator_mul_fractionValue (i : I) :
    algebraMap (PairPolynomial I R) (FractionInputs I R) (X (i, false)) *
      fractionValue I R i = algebraMap (PairPolynomial I R) _ (X (i, true)) := by
  dsimp [fractionValue]
  rw [mul_left_comm, (denominator_unit I R i).mul_val_inv, mul_one]

/-- Coefficients enter the universal fraction-input ring through the polynomial ring. -/
def coefficientMap : R →+* FractionInputs I R :=
  (algebraMap (PairPolynomial I R) _).comp C

/-- Evaluate a source polynomial at the independent universal fractions. -/
def universalValue (p : MvPolynomial I R) : FractionInputs I R :=
  eval₂ (coefficientMap I R) (fractionValue I R) p

/-- A numerator and exponent clearing only the original denominator product. -/
def clearingPair (p : MvPolynomial I R) : PairPolynomial I R × ℕ :=
  IsLocalization.Away.sec (denominatorProduct I R) (universalValue I R p)

/-- The universal clearing pair is an exact identity in the original localization. -/
theorem clearingPair_spec (p : MvPolynomial I R) :
    universalValue I R p * algebraMap (PairPolynomial I R) (FractionInputs I R)
      (denominatorProduct I R ^ (clearingPair I R p).2) =
        algebraMap (PairPolynomial I R) _ (clearingPair I R p).1 :=
  IsLocalization.Away.sec_spec (denominatorProduct I R) (universalValue I R p)

variable {I R} {B : Type*} [CommRing B]

/-- Substitute prescribed numerators and denominators into the universal polynomial ring. -/
def pairEval (f : R →+* B) (num den : I → B) : PairPolynomial I R →+* B :=
  eval₂Hom f (fun x ↦ if x.2 then num x.1 else den x.1)

/-- The universal denominator product specializes to precisely the prescribed product. -/
theorem denominatorProduct_eval (f : R →+* B) (num den : I → B) :
    pairEval f num den (denominatorProduct I R) = ∏ i, den i := by
  simp [denominatorProduct, pairEval]

/-- Unit input denominators extend pair substitution to the universal localization. -/
def specialization (f : R →+* B) (num den : I → B) (h : ∀ i, IsUnit (den i)) :
    FractionInputs I R →+* B :=
  IsLocalization.Away.lift (denominatorProduct I R) (g := pairEval f num den)
    (by rw [denominatorProduct_eval]; exact IsUnit.prod_univ_iff.mpr h)

/-- Localization specialization retains the original polynomial substitution. -/
theorem specialization_algebraMap (f : R →+* B) (num den : I → B)
    (h : ∀ i, IsUnit (den i)) (p : PairPolynomial I R) :
    specialization f num den h (algebraMap (PairPolynomial I R) (FractionInputs I R) p) =
      pairEval f num den p := by
  simp only [specialization, IsLocalization.Away.lift_eq]

/-- Any values solving the original denominator equations specialize the universal fractions. -/
theorem specialization_fractionValue (f : R →+* B) (num den val : I → B)
    (h : ∀ i, IsUnit (den i)) (hv : ∀ i, num i = den i * val i) (i : I) :
    specialization f num den h (fractionValue I R i) = val i := by
  apply (h i).mul_left_cancel
  calc
    den i * specialization f num den h (fractionValue I R i) = num i := by
      simpa [specialization_algebraMap, pairEval] using
        congrArg (specialization f num den h) (denominator_mul_fractionValue I R i)
    _ = den i * val i := hv i

/-- Specialization retains the declared coefficient homomorphism. -/
theorem specialization_coefficientMap (f : R →+* B) (num den : I → B)
    (h : ∀ i, IsUnit (den i)) :
    (specialization f num den h).comp (coefficientMap I R) = f := by
  ext r
  simp [coefficientMap, specialization_algebraMap, pairEval]

/-- Polynomial evaluation on fractions commutes with every unit-denominator specialization. -/
theorem specialization_universalValue (p : MvPolynomial I R) (f : R →+* B)
    (num den val : I → B) (h : ∀ i, IsUnit (den i))
    (hv : ∀ i, num i = den i * val i) :
    specialization f num den h (universalValue I R p) = eval₂ f val p := by
  simp only [universalValue, eval₂_comp_left, specialization_coefficientMap,
    Function.comp_def, specialization_fractionValue f num den val h hv]

/-- One universal polynomial numerator works in every commutative target ring;
the denominator is a power of the product of only the original input denominators. -/
theorem clearingPair_eval (p : MvPolynomial I R) (f : R →+* B)
    (num den val : I → B) (h : ∀ i, IsUnit (den i))
    (hv : ∀ i, num i = den i * val i) :
    pairEval f num den (clearingPair I R p).1 =
      (∏ i, den i) ^ (clearingPair I R p).2 * eval₂ f val p := by
  simpa only [map_mul, specialization_algebraMap, map_pow, denominatorProduct_eval,
    specialization_universalValue p f num den val h hv, mul_comm] using
      (congrArg (specialization f num den h) (clearingPair_spec I R p)).symm

/-- Substitute coefficient-ring-valued input pairs into the universal clearing pair. -/
def evaluatedPair (p : MvPolynomial I R) (f : R →+* B) (num den : I → B) : B × B :=
  (pairEval f num den (clearingPair I R p).1, (∏ i, den i) ^ (clearingPair I R p).2)

variable {T : Type*} [CommRing T]

omit [Fintype I] in
/-- Polynomial pair substitution commutes with arbitrary coefficient specialization. -/
theorem map_pairEval (f : R →+* B) (g : B →+* T) (num den : I → B)
    (p : PairPolynomial I R) :
    g (pairEval f num den p) = pairEval (g.comp f) (g ∘ num) (g ∘ den) p := by
  simp only [pairEval, coe_eval₂Hom, eval₂_comp_left, Function.comp_def, apply_ite]

/-- The substituted pair represents the polynomial value on exactly the input unit chart. -/
theorem evaluatedPair_spec (p : MvPolynomial I R) (f : R →+* B) (g : B →+* T)
    (num den : I → B) (val : I → T) (h : ∀ i, IsUnit (g (den i)))
    (hv : ∀ i, g (num i) = g (den i) * val i) :
    IsUnit (g (evaluatedPair p f num den).2) ∧
      g (evaluatedPair p f num den).1 =
        g (evaluatedPair p f num den).2 * eval₂ (g.comp f) val p := by
  constructor
  · simpa only [evaluatedPair, map_pow, map_prod] using
      (IsUnit.prod_univ_iff.mpr h).pow (clearingPair I R p).2
  · simpa only [evaluatedPair, map_pairEval, map_pow, map_prod, Function.comp_apply] using
      clearingPair_eval p (g.comp f) (g ∘ num) (g ∘ den) val h hv

end IntegrableSystems.PolynomialFractionClearing
