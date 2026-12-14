module

public import IntegrableSystems.BHCC.Consistent5Cross
public import IntegrableSystems.BHCC.CoefficientNormalForm

/-!
# Base change of original five-cube consistency

The coefficient identities and the original all-lower/some-upper pivot condition
commute with field embeddings. This permits formal-series extensions without
assuming consistency over the extension field as an additional hypothesis.
The argument adapts the eight-vertex base-change interface in `CubeTypeFiniteField`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.BaseChange4

open Cube MvPolynomial Function

variable {K L : Type*} [Field K] [Field L]

/-- Boolean values suffice to transport the certificate homogenization. -/
theorem homog_map_of_bool (σ : K →+* L)
    {Q : (Vertex 4 → K) → K} {Q' : (Vertex 4 → L) → L}
    (hQ : ∀ S, Q' (boolVec4 S) = σ (Q (boolVec4 S))) {τ : Type*}
    (n d : Vertex 4 → MvPolynomial τ K) :
    map σ (homog4 Q n d) = homog4 Q' (fun v ↦ map σ (n v)) (fun v ↦ map σ (d v)) := by
  simp only [homog4, map_sum, map_mul, map_prod, map_sub, algebraMap_eq, map_C, hQ]

/-- Evaluating a mapped polynomial at Boolean coordinates maps its original value. -/
theorem polyFn_map_boolVec (σ : K →+* L) (P : MvPolynomial (Vertex 4) K)
    (S : Finset (Vertex 4)) :
    polyFn (map σ P) (boolVec4 S) = σ (polyFn P (boolVec4 S)) := by
  have hb : (boolVec4 S : Vertex 4 → L) = fun v ↦ σ (boolVec4 S v) := by
    ext v
    simp only [boolVec4]
    split_ifs <;> simp
  rw [polyFn, polyFn, hb, eval_map, ← eval₂_id, eval₂_comp_left, RingHom.comp_id]
  rfl

variable (σ : K →+* L) {Q : (Vertex 4 → K) → K} {Q' : (Vertex 4 → L) → L}

private theorem map_lowerVec (c : MvPolynomial (InitialVertex 4) K) (i : Fin 5) :
    (fun v ↦ map σ (lowerVec4 c i v)) = lowerVec4 (map σ c) i := by
  funext v
  simp only [lowerVec4]
  split_ifs <;> simp

/-- The lower constant polynomial commutes with coefficient embeddings. -/
theorem map_lowerB_of_bool (hQ : ∀ S, Q' (boolVec4 S) = σ (Q (boolVec4 S))) (i : Fin 5) :
    map σ (lowerB4 Q i) = lowerB4 Q' i := by
  rw [lowerB4, lowerB4, homog_map_of_bool σ hQ, map_lowerVec, map_zero]
  simp only [Pi.one_apply, map_one]
  rfl

/-- The lower slope polynomial commutes with coefficient embeddings. -/
theorem map_lowerA_of_bool (hQ : ∀ S, Q' (boolVec4 S) = σ (Q (boolVec4 S))) (i : Fin 5) :
    map σ (lowerA4 Q i) = lowerA4 Q' i := by
  have hn : (fun v ↦ map σ (lowerVec4 (1 : MvPolynomial (InitialVertex 4) K) i v)) =
      lowerVec4 (1 : MvPolynomial (InitialVertex 4) L) i := by
    funext v
    simp only [lowerVec4]
    split_ifs <;> simp
  have hd : (fun v : Vertex 4 ↦ map σ ((1 : Vertex 4 → MvPolynomial (InitialVertex 4) K) v)) = 1 := by
    funext v
    exact map_one _
  have hm := homog_map_of_bool σ hQ (lowerVec4 1 i) 1
  rw [hn, hd] at hm
  exact (map_sub (map σ) _ _).trans (congrArg₂ (fun a b ↦ a - b) hm (map_lowerB_of_bool σ hQ i))

private theorem map_upperN (hQ : ∀ S, Q' (boolVec4 S) = σ (Q (boolVec4 S)))
    (c : MvPolynomial (InitialVertex 4) K) (i : Fin 5) :
    (fun v ↦ map σ (upperN4 Q c i v)) = upperN4 Q' (map σ c) i := by
  funext v
  simp only [upperN4]
  split_ifs <;> simp [map_lowerB_of_bool σ hQ]

private theorem map_upperD (hQ : ∀ S, Q' (boolVec4 S) = σ (Q (boolVec4 S)))
    (c : MvPolynomial (InitialVertex 4) K) (i : Fin 5) :
    (fun v ↦ map σ (upperD4 Q c i v)) = upperD4 Q' (map σ c) i := by
  funext v
  simp only [upperD4]
  split_ifs <;> simp [map_lowerA_of_bool σ hQ]

/-- The cleared upper constant polynomial commutes with coefficient embeddings. -/
theorem map_upperB_of_bool (hQ : ∀ S, Q' (boolVec4 S) = σ (Q (boolVec4 S))) (i : Fin 5) :
    map σ (upperB4 Q i) = upperB4 Q' i := by
  rw [upperB4, upperB4, homog_map_of_bool σ hQ, map_upperN σ hQ, map_upperD σ hQ,
    map_zero, map_one]

/-- The cleared upper slope polynomial commutes with coefficient embeddings. -/
theorem map_upperA_of_bool (hQ : ∀ S, Q' (boolVec4 S) = σ (Q (boolVec4 S))) (i : Fin 5) :
    map σ (upperA4 Q i) = upperA4 Q' i := by
  rw [upperA4, upperA4, homog_map_of_bool σ hQ, map_upperN σ hQ, map_upperD σ hQ,
    map_zero, map_one]

/-- Every cleared cross commutes with coefficient embeddings. -/
theorem map_crossPoly_of_bool (hQ : ∀ S, Q' (boolVec4 S) = σ (Q (boolVec4 S))) (i j : Fin 5) :
    map σ (crossPoly4 Q i j) = crossPoly4 Q' i j := by
  simp only [crossPoly4, map_sub, map_mul, map_upperA_of_bool σ hQ,
    map_upperB_of_bool σ hQ]

/-- Original consistency is invariant under field embeddings between infinite fields.
The same Boolean coefficient vector is required, and every original pivot is retained. -/
theorem consistent5_iff_of_bool [Infinite K] [Infinite L]
    (hQ : MultiAffine4 Q) (hQ' : MultiAffine4 Q')
    (hb : ∀ S, Q' (boolVec4 S) = σ (Q (boolVec4 S))) :
    Consistent5 Q' ↔ Consistent5 Q := by
  have hinj : Injective (map σ : MvPolynomial (InitialVertex 4) K →
      MvPolynomial (InitialVertex 4) L) := map_injective σ σ.injective
  have hz (p : MvPolynomial (InitialVertex 4) K) : map σ p = 0 ↔ p = 0 :=
    ⟨fun h ↦ hinj (by rw [h, map_zero]), fun h ↦ by rw [h, map_zero]⟩
  rw [consistent5_iff_lower_and_pivot hQ', consistent5_iff_lower_and_pivot hQ]
  simp only [← map_lowerA_of_bool σ hb, ← map_upperA_of_bool σ hb,
    ← map_crossPoly_of_bool σ hb, hz, ne_eq]

/-- Actual consistency over the base field forces agreement at every regular extension datum.
There is no diagonal-root assumption and no additional consistency premise over the extension. -/
theorem agree4_of_consistent5 [Infinite K]
    (hQ : MultiAffine4 Q) (hQ' : MultiAffine4 Q')
    (hb : ∀ S, Q' (boolVec4 S) = σ (Q (boolVec4 S))) (hc : Consistent5 Q)
    (a : InitialData 4 L) (ha : ForwardRegular4 Q' a) : Agree4 Q' a := by
  apply (agree4_iff_cross_eval hQ' ((eval_regPoly4_ne_zero_iff hQ' a).mpr ha)).mpr
  intro i
  rw [← map_crossPoly_of_bool σ hb, crossPoly4_eq_zero_of_consistent5 hQ hc, map_zero,
    map_zero]

/-- Polynomial multiaffinity is preserved by field embeddings. -/
theorem degreeOf_map_le_one {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) : ∀ v, (map σ P).degreeOf v ≤ 1 := by
  classical
  intro v
  rw [degreeOf_def, degrees_map_of_injective P σ.injective, ← degreeOf_def]
  exact hP v

/-- Original consistency of a multiaffine polynomial is invariant under base change. -/
theorem consistent5_map_iff [Infinite K] [Infinite L] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) :
    Consistent5 (polyFn (map σ P)) ↔ Consistent5 (polyFn P) :=
  consistent5_iff_of_bool σ (multiAffine4_polyFn hP)
    (multiAffine4_polyFn (degreeOf_map_le_one σ hP)) (polyFn_map_boolVec σ P)

end IntegrableSystems.BHCC.BaseChange4
