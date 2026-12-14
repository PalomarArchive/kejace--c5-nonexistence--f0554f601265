module

public import IntegrableSystems.Simplex.TrackT.LinearTetrahedron
public import IntegrableSystems.Simplex.TrackT.SergeevAlpha
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Polynomial tetrahedron identities lift to their full tangent maps

An identity of polynomial maps over an infinite field is an identity of the
six-variable polynomial paths. It therefore remains true after evaluation in
the dual numbers. Dual-number evaluation is exactly the existing tangent map,
with its moving background and evaluated formal Jacobian.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.PolynomialDifferentialTetrahedron

open RefactorizationPrinciple GroupTetrahedronMaps LinearTetrahedron MvPolynomial

/-- Coefficient evaluation of a polynomial triple map in another commutative ring. -/
def evalMap {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A)
    (P : Fin 3 → MvPolynomial (Fin 3) R) (q : Triple A) : Triple A :=
  let v := fun i ↦ eval₂ φ ![q.1, q.2.1, q.2.2] (P i)
  (v 0, v 1, v 2)

/-- Applying a coefficient homomorphism commutes with each actual supported polynomial update. -/
theorem onTriple_evalMap {R A B ι : Type*} [CommRing R] [CommRing A] [CommRing B]
    [DecidableEq ι] (φ : R →+* A) (ψ : A →+* B)
    (P : Fin 3 → MvPolynomial (Fin 3) R) (i j k : ι) (x : ι → A) :
    ψ ∘ onTriple (evalMap φ P) i j k x =
      onTriple (evalMap (ψ.comp φ) P) i j k (ψ ∘ x) := by
  simp only [onTriple, evalMap, readTriple, Function.comp_update, eval₂_comp_left,
    Function.comp_apply]
  simp only [Matrix.vecCons, Fin.comp_cons,
    Subsingleton.elim (ψ ∘ (Matrix.vecEmpty : Fin 0 → A)) (Matrix.vecEmpty : Fin 0 → B)]

/-- Both four-step paths commute with coefficient evaluation in their actual order. -/
theorem paths_evalMap {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    (φ : R →+* A) (ψ : A →+* B) (P : Fin 3 → MvPolynomial (Fin 3) R)
    (x : State A) :
    ψ ∘ leftPath (evalMap φ P) x = leftPath (evalMap (ψ.comp φ) P) (ψ ∘ x) ∧
      ψ ∘ rightPath (evalMap φ P) x = rightPath (evalMap (ψ.comp φ) P) (ψ ∘ x) := by
  constructor <;> simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    onTriple_evalMap]

/-- Evaluating the universal six-variable paths gives the actual paths in the target ring. -/
theorem paths_substitution {R A : Type*} [CommRing R] [CommRing A]
    (φ : R →+* A) (P : Fin 3 → MvPolynomial (Fin 3) R) (x : State A) :
    (eval₂Hom φ x) ∘ leftPath (evalMap C P) X = leftPath (evalMap φ P) x ∧
      (eval₂Hom φ x) ∘ rightPath (evalMap C P) X = rightPath (evalMap φ P) x := by
  simpa only [eval₂Hom_comp_C, Function.comp_def, eval₂Hom_X'] using
    paths_evalMap C (eval₂Hom φ x) P X

/-- A polynomial tetrahedron identity over an infinite field survives coefficient evaluation
in any commutative ring, including a ring with nilpotents. -/
theorem isTetrahedron_evalMap {F A : Type*} [Field F] [Infinite F] [CommRing A]
    (φ : F →+* A) (P : Fin 3 → MvPolynomial (Fin 3) F)
    (hP : IsTetrahedronMap (polynomialMap P)) : IsTetrahedronMap (evalMap φ P) := by
  have hformal : leftPath (evalMap C P) (X : Fin 6 → MvPolynomial (Fin 6) F) =
      rightPath (evalMap C P) X := by
    funext i
    apply MvPolynomial.funext
    intro x
    have hs := paths_substitution (RingHom.id F) P x
    exact (congrFun hs.1 i).trans ((congrFun (hP x) i).trans (congrFun hs.2 i).symm)
  intro x
  have hs := paths_substitution φ P x
  rw [hformal] at hs
  exact hs.1.symm.trans hs.2

/-- Evaluating a polynomial in dual numbers computes its value and formal differential. -/
theorem eval_dual {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (p : MvPolynomial σ R) (x dx : σ → R) :
    eval₂ (TrivSqZeroExt.inlHom R R)
        (fun i ↦ TrivSqZeroExt.inl (x i) + TrivSqZeroExt.inr (dx i)) p =
      TrivSqZeroExt.inl (eval x p) + TrivSqZeroExt.inr (∑ i, eval x (pderiv i p) * dx i) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
      simp only [eval₂_C, eval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero,
        TrivSqZeroExt.inr_zero, add_zero]
      rfl
  | add p q hp hq =>
      rw [eval₂_add, hp, hq]
      apply TrivSqZeroExt.ext <;>
        simp [add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
      rw [eval₂_mul, hp, eval₂_X]
      apply TrivSqZeroExt.ext
      · simp
      · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
          TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, add_zero, zero_add, pderiv_mul, map_add, map_mul, eval_X]
        simp only [add_mul, Finset.sum_add_distrib]
        simp [pderiv_X, Pi.single_apply, mul_comm, mul_left_comm, Finset.mul_sum,
          add_comm]

/-- Dual-number evaluation is the full tangent update, including the changing base point. -/
theorem evalMap_dual_eq_tangent {R : Type*} [CommRing R]
    (P : Fin 3 → MvPolynomial (Fin 3) R) :
    evalMap (TrivSqZeroExt.inlHom R R) P = tangentMap P := by
  have heval (p : MvPolynomial (Fin 3) R) (q : Fin 3 → DualNumber R) :
      eval₂ (TrivSqZeroExt.inlHom R R) q p =
        TrivSqZeroExt.inl (eval (TrivSqZeroExt.fst ∘ q) p) +
          TrivSqZeroExt.inr (∑ i, eval (TrivSqZeroExt.fst ∘ q) (pderiv i p) *
            TrivSqZeroExt.snd (q i)) := by
    simpa only [Function.comp_apply, TrivSqZeroExt.inl_fst_add_inr_snd_eq] using
      eval_dual p (TrivSqZeroExt.fst ∘ q) (TrivSqZeroExt.snd ∘ q)
  funext q
  simp only [evalMap, heval]
  have hfst : TrivSqZeroExt.fst ∘ ![q.1, q.2.1, q.2.2] =
      ![q.1.1, q.2.1.1, q.2.2.1] := by
    funext i
    fin_cases i <;> rfl
  rw [hfst]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply TrivSqZeroExt.ext <;>
    simp only [tangentMap, polynomialMap, linearMap, jacobian, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk, add_zero, zero_add]
  all_goals simp [TrivSqZeroExt.snd]

/-- The original polynomial differential tetrahedron obligation holds with exactly its
field and infinitude hypotheses. -/
theorem polynomialDifferentialTetrahedronObligation (F : Type*) [Field F] [Infinite F] :
    PolynomialDifferentialTetrahedronObligation F :=
  fun P hP ↦ (evalMap_dual_eq_tangent P) ▸
    isTetrahedron_evalMap (TrivSqZeroExt.inlHom F F) P hP

/-- A nonlinear polynomial control from the Sergeev alpha family. -/
def nonlinearPolynomials : Fin 3 → MvPolynomial (Fin 3) ℚ :=
  ![X 0, C 2 * X 1 + X 0 * X 2, X 2]

theorem polynomialMap_nonlinear :
    polynomialMap nonlinearPolynomials = SergeevAlpha.map 2 := by
  funext q
  simp [polynomialMap, nonlinearPolynomials, SergeevAlpha.map]

/-- The full tangent map of the nonlinear control satisfies the tetrahedron equation. -/
theorem nonlinear_tangent_tetrahedron : IsTetrahedronMap (tangentMap nonlinearPolynomials) := by
  apply polynomialDifferentialTetrahedronObligation ℚ
  rw [polynomialMap_nonlinear]
  exact SergeevAlpha.isTetrahedronMap 2

/-- The nonlinear control transports a changing background and a nonzero variation. -/
theorem nonlinear_moving_control :
    tangentMap nonlinearPolynomials ((1, 4), (2, 5), (3, 6)) =
      ((1, 4), (7, 28), (3, 6)) ∧
    polynomialMap nonlinearPolynomials (1, 2, 3) ≠ (1, 2, 3) := by
  constructor
  · norm_num [tangentMap, nonlinearPolynomials, polynomialMap, jacobian, linearMap,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, pderiv_mul]
  · rw [polynomialMap_nonlinear]
    norm_num [SergeevAlpha.map]

end IntegrableSystems.Simplex.TrackT.PolynomialDifferentialTetrahedron
