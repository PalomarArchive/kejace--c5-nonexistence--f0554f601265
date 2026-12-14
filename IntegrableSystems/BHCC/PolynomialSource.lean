module

public import IntegrableSystems.BHCC.Certificates4BaseChange
public import IntegrableSystems.BHCC.AffineSourceJacobian

/-!
# Every multiaffine O1 polynomial has the checked affine source presentation

The denominator and numerator use exactly the fifteen non-top inputs. The
presentation identity holds also over formal power series. Base change then
derives the source's forward consistency from original `Consistent5` over the
base field, instead of assuming consistency over a series fraction field.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.PolynomialSource

open Cube MvPolynomial Function

variable {K S : Type*} [Field K] [CommRing S]

/-- Polynomial substitution of a fixed top value into the other fifteen inputs. -/
noncomputable def atTop (P : MvPolynomial (Vertex 4) K) (z : K) :
    MvPolynomial AffineSource.Input K :=
  eval₂ C (fun v ↦ if h : v = top4V then C z else X ⟨v, h⟩) P

/-- Original solving slope as a polynomial in exactly the fifteen inputs. -/
noncomputable def denominator (P : MvPolynomial (Vertex 4) K) :
    MvPolynomial AffineSource.Input K := atTop P 1 - atTop P 0

/-- Original solving numerator, including its sign. -/
noncomputable def numerator (P : MvPolynomial (Vertex 4) K) :
    MvPolynomial AffineSource.Input K := -atTop P 0

/-- The input substitution has exactly the original top-update semantics. -/
theorem eval_atTop (P : MvPolynomial (Vertex 4) K) (f : K →+* S)
    (a : Vertex 4 → S) (z : K) :
    eval₂ f (fun v : AffineSource.Input ↦ a v.val) (atTop P z) =
      eval₂ f (update a top4V (f z)) P := by
  rw [atTop, ← eval₂_assoc]
  congr 1
  funext v
  by_cases hv : v = top4V
  · subst v
    simp
  · simp [hv]

/-- Coefficient specialization cannot increase any partial degree. -/
theorem degreeOf_map_le (P : MvPolynomial (Vertex 4) K) (f : K →+* S) (v : Vertex 4) :
    (map f P).degreeOf v ≤ P.degreeOf v := by
  classical
  rw [degreeOf_def, degreeOf_def]
  exact Multiset.count_le_of_le v (degrees_map_le (p := P) (f := f))

/-- The constructed affine source is the original polynomial, over every commutative ring. -/
theorem equation_eq {P : MvPolynomial (Vertex 4) K} (hP : P.degreeOf top4V ≤ 1)
    (f : K →+* S) (a : Vertex 4 → S) :
    AffineSource.equation (denominator P) (numerator P) f a = eval₂ f a P := by
  classical
  have hd : (map f P).degreeOf top4V ≤ 1 := (degreeOf_map_le P f top4V).trans hP
  have h0 := eval_update_of_degreeOf_le_one hd a (a top4V)
  have h1 := eval_update_of_degreeOf_le_one hd a 1
  rw [update_eq_self] at h0
  simp only [AffineSource.equation, IntegrableSystems.AffineSource.Rule.residual,
    IntegrableSystems.AffineSource.Rule.den, IntegrableSystems.AffineSource.Rule.num,
    AffineSource.rule, denominator, numerator, eval₂_sub, eval₂_neg]
  rw [eval_atTop, eval_atTop]
  simp only [map_one, map_zero, eval₂_eq_eval_map]
  linear_combination -h0 + a top4V * h1

/-- Over the base field the source is exactly the original polynomial function. -/
theorem equation_id {P : MvPolynomial (Vertex 4) K} (hP : P.degreeOf top4V ≤ 1) :
    AffineSource.equation (denominator P) (numerator P) (RingHom.id K) = polyFn P := by
  funext a
  simpa only [eval₂_id, polyFn] using equation_eq hP (RingHom.id K) a

variable {L : Type*} [Field L]

/-- The source presentation is multiaffine after every field embedding. -/
theorem multiAffine_equation {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (f : K →+* L) :
    MultiAffine4 (AffineSource.equation (denominator P) (numerator P) f) := by
  have he : AffineSource.equation (denominator P) (numerator P) f = polyFn (map f P) := by
    funext a
    simpa only [eval₂_eq_eval_map, polyFn] using equation_eq (hP top4V) f a
  rw [he]
  exact multiAffine4_polyFn (fun v ↦ (degreeOf_map_le P f v).trans (hP v))

/-- Actual O1 consistency supplies the source-consistency premise over every extension field. -/
theorem forwardConsistent [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P)) :
    AffineSource.ForwardConsistent (denominator P) (numerator P) L := by
  intro f a ha
  apply BaseChange4.agree4_of_consistent5 f (multiAffine4_polyFn hP)
    (multiAffine_equation hP f) _ hc a ha
  intro T
  rw [equation_eq (hP top4V), ← eval_map]
  exact BaseChange4.polyFn_map_boolVec f P T

end IntegrableSystems.BHCC.PolynomialSource
