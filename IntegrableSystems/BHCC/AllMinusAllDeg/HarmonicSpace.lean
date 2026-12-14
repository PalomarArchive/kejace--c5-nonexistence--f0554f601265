module

public import IntegrableSystems.BHCC.AllMinusAllDeg.Defs
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Harmonic multilinear spaces on the 4-cube

Develops the homogeneous squarefree polynomial spaces `V d K = SqSet d → K` on `Cube.Vertex 4`:
- the linear isomorphism `toMvPoly` / `ofMvPoly` with degree-`d` squarefree polynomials;
- the lowering operator `deltaStep` (`δ = ∑_v ∂_v`) and raising operator `raiseStep` (`U`);
- the `sl₂`-commutator `δ U - U δ = (16 - 2d) I`, adjointness over `ℚ`, and matrix transfer to
  every characteristic-zero field `K` (`deltaStep_injective_of_ge_eight`,
  `deltaStep_surjective_of_lt_eight`, `finrank_ker_deltaStep`);
- the commuting involutions `rev4`, `anti4` on `Vertex 4` and their induced `C₂ × C₂` action
  `actRev4`, `actAnti4`;
- pair-product harmonic elements `pairProdPoly`;
- the four-block `C₂ × C₂` dimension-counting criterion `ker_delta_eq_zero_of_four_blocks`;
- the degree-4 non-harmonic generator `F0_deg4` and its four-block criterion
  `deg4_eq_zero_of_four_blocks`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusAllDeg

open Cube MvPolynomial
open scoped Matrix

/-! ## Squarefree sets and the space `V d K` -/

/-- `d`-element subsets of the 4-cube vertices. -/
abbrev SqSet (d : ℕ) := {S : Finset (Cube.Vertex 4) // S.card = d}

/-- The vector space of homogeneous degree-`d` squarefree polynomials on `Vertex 4`. -/
abbrev V (d : ℕ) (K : Type*) := SqSet d → K

theorem card_vertex4 : Fintype.card (Cube.Vertex 4) = 16 := by decide

theorem card_sqSet (d : ℕ) : Fintype.card (SqSet d) = Nat.choose 16 d := by
  classical
  let e : SqSet d ≃ (Finset.univ : Finset (Cube.Vertex 4)).powersetCard d :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    card_vertex4]

/-- Embed `V d K` as homogeneous degree-`d` squarefree multivariate polynomials. -/
noncomputable def toMvPoly {K : Type*} [CommSemiring K] (d : ℕ) :
    V d K →ₗ[K] MvPolynomial (Cube.Vertex 4) K where
  toFun f := ∑ S : SqSet d, C (f S) * ∏ v ∈ S.1, X v
  map_add' f g := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_C_mul,
      Finset.mul_sum, mul_assoc]

/-- Extract the homogeneous degree-`d` squarefree coefficients of a multivariate polynomial. -/
noncomputable def ofMvPoly {K : Type*} [CommSemiring K] (d : ℕ) :
    MvPolynomial (Cube.Vertex 4) K →ₗ[K] V d K where
  toFun P S := P.coeff (sqExp S.1)
  map_add' P Q := by ext S; simp
  map_smul' c P := by ext S; simp

theorem ofMvPoly_toMvPoly {K : Type*} [CommSemiring K] (d : ℕ) (f : V d K) :
    ofMvPoly d (toMvPoly d f) = f := by
  classical
  ext S
  simp only [ofMvPoly, toMvPoly, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_C_mul,
    ← monomial_sqExp, coeff_monomial]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hTS
    have hne : sqExp T.1 ≠ sqExp S.1 := fun h ↦ hTS (Subtype.ext (sqExp_injective h))
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ S) h

theorem toMvPoly_ofMvPoly {K : Type*} [CommSemiring K] (d : ℕ)
    (P : MvPolynomial (Cube.Vertex 4) K) :
    toMvPoly d (ofMvPoly d P) = homogSqPart d P := by
  classical
  simp only [toMvPoly, ofMvPoly, homogSqPart, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_bij (fun S _ ↦ S.1) ?_ ?_ ?_ ?_
  · intro S _
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩
  · intro S₁ _ S₂ _ h
    exact Subtype.ext h
  · intro S hS
    exact ⟨⟨S, (Finset.mem_powersetCard.mp hS).2⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

theorem toMvPoly_injective {K : Type*} [CommSemiring K] (d : ℕ) :
    Function.Injective (toMvPoly (K := K) d) :=
  Function.LeftInverse.injective (ofMvPoly_toMvPoly d)

/-! ## Lowering (`deltaStep` / `deltaOp`) and raising (`raiseStep` / `raiseOp`) operators -/

/-- Step lowering operator `δ : V (d + 1) R → V d R` (avoids `d - 1 + 1` casts). -/
def deltaStep {R : Type*} [CommSemiring R] (d : ℕ) : V (d + 1) R →ₗ[R] V d R where
  toFun f T := ∑ v : Cube.Vertex 4,
    if h : v ∈ T.1 then 0 else f ⟨insert v T.1, by rw [Finset.card_insert_of_notMem h, T.2]⟩
  map_add' f g := by
    ext T
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp
  map_smul' c f := by
    ext T
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp

/-- Lowering operator `δ : V d R → V (d - 1) R` (zero on `d = 0`, `deltaStep` on `d + 1`). -/
def deltaOp {R : Type*} [CommSemiring R] : (d : ℕ) → V d R →ₗ[R] V (d - 1) R
  | 0 => 0
  | d + 1 => deltaStep d

/-- Step raising operator `U : V d R → V (d + 1) R`. -/
def raiseStep {R : Type*} [CommSemiring R] (d : ℕ) : V d R →ₗ[R] V (d + 1) R where
  toFun f S := ∑ v : Cube.Vertex 4,
    if h : v ∈ S.1 then f ⟨S.1.erase v, by rw [Finset.card_erase_of_mem h, S.2]; omega⟩ else 0
  map_add' f g := by
    ext S
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp
  map_smul' c f := by
    ext S
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp

/-- Raising operator `U : V d R → V (d + 1) R`. -/
abbrev raiseOp {R : Type*} [CommSemiring R] (d : ℕ) : V d R →ₗ[R] V (d + 1) R :=
  raiseStep d

private theorem pderiv_prod_X {R : Type*} [CommRing R] (S : Finset (Cube.Vertex 4))
    (v : Cube.Vertex 4) :
    MvPolynomial.pderiv v (∏ u ∈ S, (X u : MvPolynomial (Cube.Vertex 4) R)) =
      if v ∈ S then ∏ u ∈ S.erase v, X u else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih]
    by_cases hva : v = a
    · subst hva
      simp only [Finset.mem_insert_self, ite_true, Finset.erase_insert ha, pderiv_X_self,
        ite_eq_right ha, smul_eq_mul, mul_zero, zero_add, mul_one]
    · have hne : a ≠ v := Ne.symm hva
      simp only [Finset.mem_insert, hva, false_or, pderiv_X_of_ne hne, smul_eq_mul,
        mul_zero, add_zero]
      by_cases hvS : v ∈ S
      · rw [ite_eq_left hvS, ite_eq_left hvS, Finset.erase_insert_of_ne hne,
          Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
      · simp [hvS]

theorem toMvPoly_deltaStep {R : Type*} [CommRing R] (d : ℕ) (f : V (d + 1) R) :
    toMvPoly d (deltaStep d f) =
      ∑ v : Cube.Vertex 4, MvPolynomial.pderiv v (toMvPoly (d + 1) f) := by
  classical
  simp only [toMvPoly, deltaStep, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
    Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero, pderiv_prod_X]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hL : (∑ T : SqSet d,
      C (if h : v ∈ T.1 then 0 else f ⟨insert v T.1, by rw [Finset.card_insert_of_notMem h, T.2]⟩) *
        ∏ u ∈ T.1, X u) =
      ∑ T ∈ (Finset.univ : Finset (SqSet d)).filter (fun T ↦ v ∉ T.1),
        (if h : v ∈ T.1 then 0 else C (f ⟨insert v T.1, by rw [Finset.card_insert_of_notMem h, T.2]⟩)) *
          ∏ u ∈ T.1, X u := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases h : v ∈ T.1 <;> simp [h]
  have hR : (∑ S : SqSet (d + 1), C (f S) * (if v ∈ S.1 then ∏ u ∈ S.1.erase v, X u else 0)) =
      ∑ S ∈ (Finset.univ : Finset (SqSet (d + 1))).filter (fun S ↦ v ∈ S.1),
        C (f S) * ∏ u ∈ S.1.erase v, X u := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases h : v ∈ S.1 <;> simp [h]
  rw [hL, hR]
  refine Finset.sum_bij (fun T hT ↦
      ⟨insert v T.1, by
        rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hT).2, T.2]⟩) ?_ ?_ ?_ ?_
  · intro T _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self v T.1⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 := (Finset.mem_filter.mp hT₁).2
    have h2 := (Finset.mem_filter.mp hT₂).2
    have hset : insert v T₁.1 = insert v T₂.1 := congrArg Subtype.val heq
    have := congrArg (fun s ↦ s.erase v) hset
    rw [Finset.erase_insert h1, Finset.erase_insert h2] at this
    exact Subtype.ext this
  · intro S hS
    have hvS : v ∈ S.1 := (Finset.mem_filter.mp hS).2
    refine ⟨⟨S.1.erase v, by rw [Finset.card_erase_of_mem hvS, S.2]; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase v S.1⟩, ?_⟩
    exact Subtype.ext (Finset.insert_erase hvS)
  · intro T hT
    have hvT : v ∉ T.1 := (Finset.mem_filter.mp hT).2
    rw [dite_eq_right hvT, Finset.erase_insert hvT]

theorem toMvPoly_deltaOp {R : Type*} [CommRing R] (d : ℕ) (hd : 1 ≤ d) (f : V d R) :
    toMvPoly (d - 1) (deltaOp d f) =
      ∑ v : Cube.Vertex 4, MvPolynomial.pderiv v (toMvPoly d f) := by
  cases d with
  | zero => omega
  | succ d => exact toMvPoly_deltaStep d f

/-! ## `sl₂` commutator `δ U - U δ = (16 - 2d) I` -/

theorem deltaStep_raiseStep_zero {R : Type*} [CommRing R] (f : V 0 R) :
    deltaStep 0 (raiseStep 0 f) = (16 : R) • f := by
  classical
  ext T
  have hT : T.1 = ∅ := Finset.card_eq_zero.mp T.2
  simp only [deltaStep, raiseStep, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ v : Cube.Vertex 4,
      (if h : v ∈ T.1 then (0 : R) else
        ∑ u : Cube.Vertex 4,
          if hu : u ∈ insert v T.1 then
            f ⟨(insert v T.1).erase u, by
              rw [Finset.card_erase_of_mem hu, Finset.card_insert_of_notMem h, T.2]⟩
          else 0) = f T := by
    intro v
    have hv : v ∉ T.1 := by rw [hT]; simp
    rw [dite_eq_right hv]
    rw [Finset.sum_eq_single v]
    · have hv' : v ∈ insert v T.1 := Finset.mem_insert_self v T.1
      rw [dite_eq_left hv']
      congr 1
      exact Subtype.ext (Finset.erase_insert hv)
    · intro u _ huv
      have hu : u ∉ insert v T.1 := by rw [hT]; simp [huv]
      rw [dite_eq_right hu]
    · intro h; exact absurd (Finset.mem_univ v) h
  rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_const, Finset.card_univ, card_vertex4,
    nsmul_eq_mul]
  norm_num

theorem delta_raise_comm {R : Type*} [CommRing R] (d : ℕ) (f : V (d + 1) R) :
    deltaStep (d + 1) (raiseStep (d + 1) f) - raiseStep d (deltaStep d f) =
      ((16 - 2 * ((d + 1 : ℕ) : ℤ) : ℤ) : R) • f := by
  classical
  ext S
  simp only [Pi.sub_apply, deltaStep, raiseStep, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.smul_apply, smul_eq_mul]
  have h1 : (∑ v : Cube.Vertex 4,
      if hv : v ∈ S.1 then (0 : R)
      else ∑ u : Cube.Vertex 4,
        if hu : u ∈ insert v S.1 then
          f ⟨(insert v S.1).erase u, by
            rw [Finset.card_erase_of_mem hu, Finset.card_insert_of_notMem hv, S.2]; omega⟩
        else 0) =
      ((16 - (d + 1) : ℕ) : R) * f S +
        ∑ v : Cube.Vertex 4, ∑ u : Cube.Vertex 4,
          if h : v ∉ S.1 ∧ u ∈ S.1 then
            f ⟨insert v (S.1.erase u), by
              rw [Finset.card_insert_of_notMem (fun hm ↦ h.1 (Finset.mem_of_mem_erase hm)),
                Finset.card_erase_of_mem h.2, S.2]; omega⟩
          else 0 := by
    have hsplit : ∀ v : Cube.Vertex 4,
        (if hv : v ∈ S.1 then (0 : R)
         else ∑ u : Cube.Vertex 4,
           if hu : u ∈ insert v S.1 then
             f ⟨(insert v S.1).erase u, by
               rw [Finset.card_erase_of_mem hu, Finset.card_insert_of_notMem hv, S.2]; omega⟩
           else 0) =
        (if v ∉ S.1 then f S else 0) +
          ∑ u : Cube.Vertex 4,
            if h : v ∉ S.1 ∧ u ∈ S.1 then
              f ⟨insert v (S.1.erase u), by
                rw [Finset.card_insert_of_notMem (fun hm ↦ h.1 (Finset.mem_of_mem_erase hm)),
                  Finset.card_erase_of_mem h.2, S.2]; omega⟩
            else 0 := by
      intro v
      by_cases hv : v ∈ S.1
      · simp [hv]
      · rw [dite_eq_right hv, ite_eq_left hv]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        congr 1
        · rw [dite_eq_left (Finset.mem_insert_self v S.1)]
          congr 1
          exact Subtype.ext (Finset.erase_insert hv)
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
          rw [dite_eq_right (fun h : v ∉ S.1 ∧ v ∈ S.1 ↦ h.1 h.2), zero_add]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have huv : u ≠ v := Finset.ne_of_mem_erase hu
          by_cases huS : u ∈ S.1
          · have hmem : u ∈ insert v S.1 := Finset.mem_insert_of_mem huS
            rw [dite_eq_left hmem, dite_eq_left ⟨hv, huS⟩]
            congr 1
            exact Subtype.ext (Finset.erase_insert_of_ne huv.symm)
          · have hnot : u ∉ insert v S.1 := by simp [huv, huS]
            rw [dite_eq_right hnot, dite_eq_right (fun h : v ∉ S.1 ∧ u ∈ S.1 ↦ huS h.2)]
    rw [Finset.sum_congr rfl fun v _ ↦ hsplit v, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hc : (Finset.univ.filter fun v : Cube.Vertex 4 ↦ v ∉ S.1).card = 16 - (d + 1) := by
      have hcompl : Finset.univ.filter (fun v : Cube.Vertex 4 ↦ v ∉ S.1) = S.1ᶜ := by
        ext v; simp
      rw [hcompl, Finset.card_compl, card_vertex4, S.2]
    rw [hc]
  have h2 : (∑ u : Cube.Vertex 4,
      if hu : u ∈ S.1 then
        ∑ v : Cube.Vertex 4,
          if hv : v ∈ S.1.erase u then (0 : R)
          else f ⟨insert v (S.1.erase u), by
            rw [Finset.card_insert_of_notMem hv, Finset.card_erase_of_mem hu, S.2]; omega⟩
      else 0) =
      ((d + 1 : ℕ) : R) * f S +
        ∑ u : Cube.Vertex 4, ∑ v : Cube.Vertex 4,
          if h : v ∉ S.1 ∧ u ∈ S.1 then
            f ⟨insert v (S.1.erase u), by
              rw [Finset.card_insert_of_notMem (fun hm ↦ h.1 (Finset.mem_of_mem_erase hm)),
                Finset.card_erase_of_mem h.2, S.2]; omega⟩
          else 0 := by
    have hsplit : ∀ u : Cube.Vertex 4,
        (if hu : u ∈ S.1 then
          ∑ v : Cube.Vertex 4,
            if hv : v ∈ S.1.erase u then (0 : R)
            else f ⟨insert v (S.1.erase u), by
              rw [Finset.card_insert_of_notMem hv, Finset.card_erase_of_mem hu, S.2]; omega⟩
        else 0) =
        (if u ∈ S.1 then f S else 0) +
          ∑ v : Cube.Vertex 4,
            if h : v ∉ S.1 ∧ u ∈ S.1 then
              f ⟨insert v (S.1.erase u), by
                rw [Finset.card_insert_of_notMem (fun hm ↦ h.1 (Finset.mem_of_mem_erase hm)),
                  Finset.card_erase_of_mem h.2, S.2]; omega⟩
            else 0 := by
      intro u
      by_cases hu : u ∈ S.1
      · rw [dite_eq_left hu, ite_eq_left hu]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        congr 1
        · rw [dite_eq_right (Finset.notMem_erase u S.1)]
          congr 1
          exact Subtype.ext (Finset.insert_erase hu)
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
          rw [dite_eq_right (fun h : u ∉ S.1 ∧ u ∈ S.1 ↦ h.1 h.2), zero_add]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hvu : v ≠ u := Finset.ne_of_mem_erase hv
          by_cases hvS : v ∈ S.1
          · have hmem : v ∈ S.1.erase u := Finset.mem_erase.mpr ⟨hvu, hvS⟩
            rw [dite_eq_left hmem, dite_eq_right (fun h : v ∉ S.1 ∧ u ∈ S.1 ↦ h.1 hvS)]
          · have hnot : v ∉ S.1.erase u := fun h ↦ hvS (Finset.mem_of_mem_erase h)
            rw [dite_eq_right hnot, dite_eq_left ⟨hvS, hu⟩]
      · simp [hu]
    rw [Finset.sum_congr rfl fun u _ ↦ hsplit u, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hc : (Finset.univ.filter fun u : Cube.Vertex 4 ↦ u ∈ S.1).card = d + 1 := by
      have : Finset.univ.filter (fun u : Cube.Vertex 4 ↦ u ∈ S.1) = S.1 := by ext u; simp
      rw [this, S.2]
    rw [hc]
  rw [h1, h2]
  have hcomm : (∑ v : Cube.Vertex 4, ∑ u : Cube.Vertex 4,
      if h : v ∉ S.1 ∧ u ∈ S.1 then
        f ⟨insert v (S.1.erase u), by
          rw [Finset.card_insert_of_notMem (fun hm ↦ h.1 (Finset.mem_of_mem_erase hm)),
            Finset.card_erase_of_mem h.2, S.2]; omega⟩
      else 0) =
      ∑ u : Cube.Vertex 4, ∑ v : Cube.Vertex 4,
        if h : v ∉ S.1 ∧ u ∈ S.1 then
          f ⟨insert v (S.1.erase u), by
            rw [Finset.card_insert_of_notMem (fun hm ↦ h.1 (Finset.mem_of_mem_erase hm)),
              Finset.card_erase_of_mem h.2, S.2]; omega⟩
        else 0 := Finset.sum_comm
  rw [hcomm, add_sub_add_right_eq_sub, ← sub_mul]
  congr 1
  have hdle : d + 1 ≤ 16 := by
    calc d + 1 = S.1.card := S.2.symm
      _ ≤ Fintype.card (Cube.Vertex 4) := Finset.card_le_univ S.1
      _ = 16 := card_vertex4
  have hZ : ((16 - (d + 1) : ℕ) : ℤ) - ((d + 1 : ℕ) : ℤ) = 16 - 2 * ((d + 1 : ℕ) : ℤ) := by
    omega
  have hR := congrArg (Int.cast : ℤ → R) hZ
  simpa using hR

/-! ## Inner product, adjointness, and matrix transfer from `ℚ` to `CharZero K` -/

/-- Standard monomial dot product on `V d R`. -/
def dotV {R : Type*} [CommSemiring R] {d : ℕ} (f g : V d R) : R :=
  ∑ S : SqSet d, f S * g S

theorem dotV_deltaStep_eq_dotV_raiseStep {R : Type*} [CommSemiring R] (d : ℕ)
    (f : V (d + 1) R) (g : V d R) :
    dotV (deltaStep d f) g = dotV f (raiseStep d g) := by
  classical
  simp only [dotV, deltaStep, raiseStep, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hL : (∑ T : SqSet d,
      (if h : v ∈ T.1 then 0 else f ⟨insert v T.1, by rw [Finset.card_insert_of_notMem h, T.2]⟩) *
        g T) =
      ∑ T ∈ (Finset.univ : Finset (SqSet d)).filter (fun T ↦ v ∉ T.1),
        (if h : v ∈ T.1 then 0 else f ⟨insert v T.1, by rw [Finset.card_insert_of_notMem h, T.2]⟩) *
          g T := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases h : v ∈ T.1 <;> simp [h]
  have hR : (∑ S : SqSet (d + 1),
      f S * (if h : v ∈ S.1 then
        g ⟨S.1.erase v, by rw [Finset.card_erase_of_mem h, S.2]; omega⟩ else 0)) =
      ∑ S ∈ (Finset.univ : Finset (SqSet (d + 1))).filter (fun S ↦ v ∈ S.1),
        f S * (if h : v ∈ S.1 then
          g ⟨S.1.erase v, by rw [Finset.card_erase_of_mem h, S.2]; omega⟩ else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases h : v ∈ S.1 <;> simp [h]
  rw [hL, hR]
  refine Finset.sum_bij (fun T hT ↦
      ⟨insert v T.1, by rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hT).2, T.2]⟩)
    ?_ ?_ ?_ ?_
  · intro T _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self v T.1⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    have hset : insert v T₁.1 = insert v T₂.1 := congrArg Subtype.val heq
    have := congrArg (fun s ↦ s.erase v) hset
    rw [Finset.erase_insert (Finset.mem_filter.mp hT₁).2,
      Finset.erase_insert (Finset.mem_filter.mp hT₂).2] at this
    exact Subtype.ext this
  · intro S hS
    have hvS : v ∈ S.1 := (Finset.mem_filter.mp hS).2
    refine ⟨⟨S.1.erase v, by rw [Finset.card_erase_of_mem hvS, S.2]; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase v S.1⟩,
      Subtype.ext (Finset.insert_erase hvS)⟩
  · intro T hT
    have hvT : v ∉ T.1 := (Finset.mem_filter.mp hT).2
    have hvins : v ∈ insert v T.1 := Finset.mem_insert_self v T.1
    rw [dite_eq_right hvT, dite_eq_left hvins]
    congr 2
    exact Subtype.ext (Finset.erase_insert hvT).symm

private theorem dotV_nonneg_rat {d : ℕ} (f : V d ℚ) : 0 ≤ dotV f f :=
  Finset.sum_nonneg fun S _ ↦ mul_self_nonneg (f S)

private theorem eq_zero_of_dotV_self_eq_zero_rat {d : ℕ} {f : V d ℚ} (h : dotV f f = 0) :
    f = 0 := by
  ext S
  have hsum : ∀ T ∈ (Finset.univ : Finset (SqSet d)), f T * f T = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun T _ ↦ mul_self_nonneg (f T)).mp h
  exact mul_self_eq_zero.mp (hsum S (Finset.mem_univ S))

private theorem deltaStep_injective_rat {d : ℕ} (hd : 8 ≤ d) :
    Function.Injective (deltaStep d (R := ℚ)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hcomm := delta_raise_comm (R := ℚ) d f
  rw [hf, map_zero, sub_zero] at hcomm
  have hdot := congrArg (fun u ↦ dotV u f) hcomm
  rw [dotV_deltaStep_eq_dotV_raiseStep] at hdot
  have hrhs : dotV (((16 - 2 * ((d + 1 : ℕ) : ℤ) : ℤ) : ℚ) • f) f =
      ((16 - 2 * ((d + 1 : ℕ) : ℤ) : ℤ) : ℚ) * dotV f f := by
    simp [dotV, Finset.mul_sum, mul_assoc]
  rw [hrhs] at hdot
  have hneg : ((16 - 2 * ((d + 1 : ℕ) : ℤ) : ℤ) : ℚ) < 0 := by
    have : (16 - 2 * ((d + 1 : ℕ) : ℤ) : ℤ) < 0 := by omega
    exact_mod_cast this
  have hnn1 : 0 ≤ dotV (raiseStep (d + 1) f) (raiseStep (d + 1) f) := dotV_nonneg_rat _
  have hnn2 : 0 ≤ dotV f f := dotV_nonneg_rat f
  have hff : dotV f f = 0 := by
    by_contra hne
    have hpos : 0 < dotV f f := lt_of_le_of_ne hnn2 (Ne.symm hne)
    have : ((16 - 2 * ((d + 1 : ℕ) : ℤ) : ℤ) : ℚ) * dotV f f < 0 := mul_neg_of_neg_of_pos hneg hpos
    linarith
  exact eq_zero_of_dotV_self_eq_zero_rat hff

private theorem raiseStep_injective_rat {d : ℕ} (hd : d < 8) :
    Function.Injective (raiseStep d (R := ℚ)) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  cases d with
  | zero =>
    have hcomm := deltaStep_raiseStep_zero (R := ℚ) g
    rw [hg, map_zero] at hcomm
    have h16 : (16 : ℚ) ≠ 0 := by norm_num
    exact (smul_eq_zero.mp hcomm.symm).resolve_left h16
  | succ k =>
    have hcomm := delta_raise_comm (R := ℚ) k g
    rw [hg, map_zero, zero_sub] at hcomm
    have hdot := congrArg (fun u ↦ dotV u g) hcomm
    have hlhs : dotV (-raiseStep k (deltaStep k g)) g = -dotV (deltaStep k g) (deltaStep k g) := by
      have : dotV (raiseStep k (deltaStep k g)) g = dotV (deltaStep k g) (deltaStep k g) := by
        have h := dotV_deltaStep_eq_dotV_raiseStep k g (deltaStep k g)
        simpa [dotV, mul_comm] using h.symm
      simp only [dotV, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at this ⊢
      exact congrArg Neg.neg this
    have hrhs : dotV (((16 - 2 * ((k + 1 : ℕ) : ℤ) : ℤ) : ℚ) • g) g =
        ((16 - 2 * ((k + 1 : ℕ) : ℤ) : ℤ) : ℚ) * dotV g g := by
      simp [dotV, Finset.mul_sum, mul_assoc]
    rw [hlhs, hrhs] at hdot
    have hpos_c : (0 : ℚ) < ((16 - 2 * ((k + 1 : ℕ) : ℤ) : ℤ) : ℚ) := by
      have : (0 : ℤ) < 16 - 2 * ((k + 1 : ℕ) : ℤ) := by omega
      exact_mod_cast this
    have hnn1 : 0 ≤ dotV (deltaStep k g) (deltaStep k g) := dotV_nonneg_rat _
    have hnn2 : 0 ≤ dotV g g := dotV_nonneg_rat g
    have hgg : dotV g g = 0 := by
      by_contra hne
      have hpos : 0 < dotV g g := lt_of_le_of_ne hnn2 (Ne.symm hne)
      have : 0 < ((16 - 2 * ((k + 1 : ℕ) : ℤ) : ℤ) : ℚ) * dotV g g := mul_pos hpos_c hpos
      linarith
    exact eq_zero_of_dotV_self_eq_zero_rat hgg

/-- Explicit incidence matrix of `deltaStep d`: `M T S = 1` iff `T ⊆ S`. -/
def deltaMat (d : ℕ) (R : Type*) [CommSemiring R] : Matrix (SqSet d) (SqSet (d + 1)) R :=
  fun T S ↦ if T.1 ⊆ S.1 then 1 else 0

theorem deltaStep_eq_mulVec {R : Type*} [CommSemiring R] (d : ℕ) (f : V (d + 1) R) :
    deltaStep d f = deltaMat d R *ᵥ f := by
  classical
  ext T
  simp only [deltaStep, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, deltaMat]
  have hL : (∑ v : Cube.Vertex 4,
      if h : v ∈ T.1 then 0 else f ⟨insert v T.1, by rw [Finset.card_insert_of_notMem h, T.2]⟩) =
      ∑ v ∈ (Finset.univ : Finset (Cube.Vertex 4)).filter (fun v ↦ v ∉ T.1),
        if h : v ∈ T.1 then 0 else f ⟨insert v T.1, by rw [Finset.card_insert_of_notMem h, T.2]⟩ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : v ∈ T.1 <;> simp [h]
  have hR : (∑ S : SqSet (d + 1), (if T.1 ⊆ S.1 then (1 : R) else 0) * f S) =
      ∑ S ∈ (Finset.univ : Finset (SqSet (d + 1))).filter (fun S ↦ T.1 ⊆ S.1), f S := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases h : T.1 ⊆ S.1 <;> simp [h]
  rw [hL, hR]
  refine Finset.sum_bij (fun v hv ↦
      ⟨insert v T.1, by rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hv).2, T.2]⟩)
    ?_ ?_ ?_ ?_
  · intro v _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_insert v T.1⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    have h1 := (Finset.mem_filter.mp hv₁).2
    have hset : insert v₁ T.1 = insert v₂ T.1 := congrArg Subtype.val heq
    have hmem : v₁ ∈ insert v₂ T.1 := hset ▸ Finset.mem_insert_self v₁ T.1
    exact (Finset.mem_insert.mp hmem).resolve_right h1
  · intro S hS
    have hTS : T.1 ⊆ S.1 := (Finset.mem_filter.mp hS).2
    have hcard : (S.1 \ T.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset hTS, S.2, T.2]; omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
    have hvmem : v ∈ S.1 \ T.1 := by rw [hv]; exact Finset.mem_singleton_self v
    have hvS : v ∈ S.1 := (Finset.mem_sdiff.mp hvmem).1
    have hvT : v ∉ T.1 := (Finset.mem_sdiff.mp hvmem).2
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvT⟩, Subtype.ext ?_⟩
    ext u
    simp only [Finset.mem_insert]
    constructor
    · rintro (rfl | hu)
      · exact hvS
      · exact hTS hu
    · intro huS
      by_cases huT : u ∈ T.1
      · exact Or.inr huT
      · have : u ∈ S.1 \ T.1 := Finset.mem_sdiff.mpr ⟨huS, huT⟩
        rw [hv, Finset.mem_singleton] at this
        exact Or.inl this
  · intro v hv
    rw [dite_eq_right (Finset.mem_filter.mp hv).2]

theorem raiseStep_eq_transpose_mulVec {R : Type*} [CommSemiring R] (d : ℕ) (g : V d R) :
    raiseStep d g = (deltaMat d R)ᵀ *ᵥ g := by
  classical
  ext S
  simp only [raiseStep, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, deltaMat]
  have hL : (∑ v : Cube.Vertex 4,
      if h : v ∈ S.1 then g ⟨S.1.erase v, by rw [Finset.card_erase_of_mem h, S.2]; omega⟩ else 0) =
      ∑ v ∈ (Finset.univ : Finset (Cube.Vertex 4)).filter (fun v ↦ v ∈ S.1),
        if h : v ∈ S.1 then g ⟨S.1.erase v, by rw [Finset.card_erase_of_mem h, S.2]; omega⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : v ∈ S.1 <;> simp [h]
  have hR : (∑ T : SqSet d, (if T.1 ⊆ S.1 then (1 : R) else 0) * g T) =
      ∑ T ∈ (Finset.univ : Finset (SqSet d)).filter (fun T ↦ T.1 ⊆ S.1), g T := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases h : T.1 ⊆ S.1 <;> simp [h]
  rw [hL, hR]
  refine Finset.sum_bij (fun v hv ↦
      ⟨S.1.erase v, by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hv).2, S.2]; omega⟩)
    ?_ ?_ ?_ ?_
  · intro v _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.erase_subset v S.1⟩
  · intro v₁ hv₁ v₂ _ heq
    have h1 := (Finset.mem_filter.mp hv₁).2
    have hset : S.1.erase v₁ = S.1.erase v₂ := congrArg Subtype.val heq
    by_contra hne
    have hmem : v₁ ∈ S.1.erase v₂ := Finset.mem_erase.mpr ⟨hne, h1⟩
    rw [← hset] at hmem
    exact Finset.notMem_erase v₁ S.1 hmem
  · intro T hT
    have hTS : T.1 ⊆ S.1 := (Finset.mem_filter.mp hT).2
    have hcard : (S.1 \ T.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset hTS, S.2, T.2]; omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
    have hvmem : v ∈ S.1 \ T.1 := by rw [hv]; exact Finset.mem_singleton_self v
    have hvS : v ∈ S.1 := (Finset.mem_sdiff.mp hvmem).1
    have hvT : v ∉ T.1 := (Finset.mem_sdiff.mp hvmem).2
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS⟩, Subtype.ext ?_⟩
    ext u
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨huv, huS⟩
      by_contra huT
      have : u ∈ S.1 \ T.1 := Finset.mem_sdiff.mpr ⟨huS, huT⟩
      rw [hv, Finset.mem_singleton] at this
      exact huv this
    · intro huT
      exact ⟨fun h ↦ hvT (h ▸ huT), hTS huT⟩
  · intro v hv
    rw [dite_eq_left (Finset.mem_filter.mp hv).2]

private theorem exists_left_inv_matrix_of_injective_rat {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {M : Matrix ι κ ℚ}
    (hinj : Function.Injective (Matrix.mulVecLin M)) :
    ∃ B : Matrix κ ι ℚ, B * M = 1 := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.mulVecLin M)
    (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨LinearMap.toMatrix' L, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
  exact hL

private theorem map_deltaMat {K : Type*} [Field K] [CharZero K] (d : ℕ) :
    (deltaMat d ℚ).map (Rat.castHom K) = deltaMat d K := by
  ext T S
  simp only [Matrix.map_apply, deltaMat]
  split_ifs <;> simp

theorem deltaStep_injective_of_ge_eight {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (hd : 8 ≤ d) (_hd15 : d ≤ 15) :
    Function.Injective (deltaStep d (R := K)) := by
  classical
  have hinjQ : Function.Injective (Matrix.mulVecLin (deltaMat d ℚ)) := by
    intro f₁ f₂ h
    apply deltaStep_injective_rat hd
    simpa only [deltaStep_eq_mulVec, Matrix.mulVecLin_apply] using h
  obtain ⟨B, hB⟩ := exists_left_inv_matrix_of_injective_rat hinjQ
  have hBK : B.map (Rat.castHom K) * deltaMat d K = 1 := by
    have hmul : (B * deltaMat d ℚ).map (Rat.castHom K) =
        B.map (Rat.castHom K) * (deltaMat d ℚ).map (Rat.castHom K) := Matrix.map_mul
    rw [← map_deltaMat d, ← hmul, hB, Matrix.map_one _ (map_zero _) (map_one _)]
  intro f₁ f₂ h
  have hm : deltaMat d K *ᵥ f₁ = deltaMat d K *ᵥ f₂ := by
    simpa only [deltaStep_eq_mulVec] using h
  have := congrArg (B.map (Rat.castHom K) *ᵥ ·) hm
  simpa only [Matrix.mulVec_mulVec, hBK, Matrix.one_mulVec] using this

theorem deltaStep_surjective_of_lt_eight {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (hd : d < 8) :
    Function.Surjective (deltaStep d (R := K)) := by
  classical
  have hinjQ : Function.Injective (Matrix.mulVecLin (deltaMat d ℚ)ᵀ) := by
    intro g₁ g₂ h
    apply raiseStep_injective_rat hd
    simpa only [raiseStep_eq_transpose_mulVec, Matrix.mulVecLin_apply] using h
  obtain ⟨C, hC⟩ := exists_left_inv_matrix_of_injective_rat hinjQ
  have hCT : deltaMat d ℚ * Cᵀ = 1 := by
    have := congrArg Matrix.transpose hC
    simpa [Matrix.transpose_mul, Matrix.transpose_one] using this
  have hCK : deltaMat d K * (Cᵀ.map (Rat.castHom K)) = 1 := by
    have hmul : (deltaMat d ℚ * Cᵀ).map (Rat.castHom K) =
        (deltaMat d ℚ).map (Rat.castHom K) * Cᵀ.map (Rat.castHom K) := Matrix.map_mul
    rw [← map_deltaMat d, ← hmul, hCT, Matrix.map_one _ (map_zero _) (map_one _)]
  intro g
  refine ⟨Cᵀ.map (Rat.castHom K) *ᵥ g, ?_⟩
  rw [deltaStep_eq_mulVec, Matrix.mulVec_mulVec, hCK, Matrix.one_mulVec]

theorem finrank_ker_deltaStep {K : Type*} [Field K] [CharZero K] {d : ℕ} (hd : d < 8) :
    Module.finrank K (LinearMap.ker (deltaStep d (R := K))) =
      Nat.choose 16 (d + 1) - Nat.choose 16 d := by
  have hsurj : LinearMap.range (deltaStep d (R := K)) = ⊤ :=
    LinearMap.range_eq_top.mpr (deltaStep_surjective_of_lt_eight hd)
  have hrank := LinearMap.finrank_range_add_finrank_ker (deltaStep d (R := K))
  rw [hsurj, finrank_top] at hrank
  have hV : ∀ k, Module.finrank K (V k K) = Nat.choose 16 k := fun k ↦ by
    rw [Module.finrank_pi, card_sqSet]
  rw [hV d, hV (d + 1)] at hrank
  omega

/-! ## The commuting `C₂ × C₂` symmetries `rev4` and `anti4` -/

/-- Coordinate reversal on `Vertex 4`. -/
def rev4 : Cube.Vertex 4 ≃ Cube.Vertex 4 where
  toFun v j := v ⟨3 - j.val, by omega⟩
  invFun v j := v ⟨3 - j.val, by omega⟩
  left_inv v := by
    funext j
    have hj : 3 - (3 - j.val) = j.val := by omega
    simp [hj]
  right_inv v := by
    funext j
    have hj : 3 - (3 - j.val) = j.val := by omega
    simp [hj]

/-- Bitwise complement (antipode) on `Vertex 4`. -/
def anti4 : Cube.Vertex 4 ≃ Cube.Vertex 4 where
  toFun v j := !(v j)
  invFun v j := !(v j)
  left_inv v := by funext j; simp
  right_inv v := by funext j; simp

theorem rev4_rev4 (v : Cube.Vertex 4) : rev4 (rev4 v) = v := rev4.left_inv v

theorem anti4_anti4 (v : Cube.Vertex 4) : anti4 (anti4 v) = v := anti4.left_inv v

theorem rev4_anti4 (v : Cube.Vertex 4) : rev4 (anti4 v) = anti4 (rev4 v) := rfl

@[simp] theorem rev4_symm : rev4.symm = rev4 := rfl
@[simp] theorem anti4_symm : anti4.symm = anti4 := rfl

/-- Induced linear action of a vertex permutation `σ` on `V d R`. -/
def actPerm {R : Type*} [CommSemiring R] (σ : Cube.Vertex 4 ≃ Cube.Vertex 4) (d : ℕ) :
    V d R →ₗ[R] V d R where
  toFun f T := f ⟨T.1.map σ.symm.toEmbedding, by rw [Finset.card_map, T.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Induced involution of `rev4` on `V d R`. -/
def actRev4 {R : Type*} [CommSemiring R] (d : ℕ) : V d R →ₗ[R] V d R := actPerm rev4 d

/-- Induced involution of `anti4` on `V d R`. -/
def actAnti4 {R : Type*} [CommSemiring R] (d : ℕ) : V d R →ₗ[R] V d R := actPerm anti4 d

theorem toMvPoly_actPerm {R : Type*} [CommSemiring R] (σ : Cube.Vertex 4 ≃ Cube.Vertex 4)
    (d : ℕ) (f : V d R) :
    toMvPoly d (actPerm σ d f) = MvPolynomial.rename σ (toMvPoly d f) := by
  classical
  simp only [toMvPoly, actPerm, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
    rename_C, map_prod, rename_X]
  refine Finset.sum_bij (fun T _ ↦ ⟨T.1.map σ.symm.toEmbedding, by rw [Finset.card_map, T.2]⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro T₁ _ T₂ _ heq
    have hset : T₁.1.map σ.symm.toEmbedding = T₂.1.map σ.symm.toEmbedding :=
      congrArg Subtype.val heq
    exact Subtype.ext (Finset.map_injective _ hset)
  · intro S _
    refine ⟨⟨S.1.map σ.toEmbedding, by rw [Finset.card_map, S.2]⟩, Finset.mem_univ _,
      Subtype.ext ?_⟩
    ext v
    simp
  · intro T _
    congr 1
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp

theorem toMvPoly_actRev4 {R : Type*} [CommSemiring R] (d : ℕ) (f : V d R) :
    toMvPoly d (actRev4 d f) = MvPolynomial.rename rev4 (toMvPoly d f) :=
  toMvPoly_actPerm rev4 d f

theorem toMvPoly_actAnti4 {R : Type*} [CommSemiring R] (d : ℕ) (f : V d R) :
    toMvPoly d (actAnti4 d f) = MvPolynomial.rename anti4 (toMvPoly d f) :=
  toMvPoly_actPerm anti4 d f

theorem actRev4_actRev4 {R : Type*} [CommSemiring R] (d : ℕ) (f : V d R) :
    actRev4 d (actRev4 d f) = f := by
  ext T
  simp only [actRev4, actPerm, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  apply Subtype.ext
  ext v
  simp

theorem actAnti4_actAnti4 {R : Type*} [CommSemiring R] (d : ℕ) (f : V d R) :
    actAnti4 d (actAnti4 d f) = f := by
  ext T
  simp only [actAnti4, actPerm, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  apply Subtype.ext
  ext v
  simp

theorem actRev4_actAnti4 {R : Type*} [CommSemiring R] (d : ℕ) (f : V d R) :
    actRev4 d (actAnti4 d f) = actAnti4 d (actRev4 d f) := by
  ext T
  simp only [actRev4, actAnti4, actPerm, LinearMap.coe_mk, AddHom.coe_mk, rev4_symm, anti4_symm]
  congr 1
  apply Subtype.ext
  ext v
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨anti4 w, ⟨w, hw, rfl⟩, rev4_anti4 w⟩
  · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨rev4 w, ⟨w, hw, rfl⟩, (rev4_anti4 w).symm⟩

theorem deltaStep_actPerm {R : Type*} [CommSemiring R] (σ : Cube.Vertex 4 ≃ Cube.Vertex 4)
    (d : ℕ) (f : V (d + 1) R) :
    deltaStep d (actPerm σ (d + 1) f) = actPerm σ d (deltaStep d f) := by
  classical
  ext T
  simp only [deltaStep, actPerm, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ T.1.map σ.symm.toEmbedding
  · have hv' : σ v ∈ T.1 := by
      rcases Finset.mem_map.mp hv with ⟨u, hu, huv⟩
      have : σ v = u := by
        have := congrArg σ huv.symm
        simpa using this
      exact this ▸ hu
    rw [dite_eq_left hv', dite_eq_left hv]
  · have hv' : σ v ∉ T.1 := fun h ↦ hv (Finset.mem_map.mpr ⟨σ v, h, by simp⟩)
    rw [dite_eq_right hv', dite_eq_right hv]
    congr 1
    apply Subtype.ext
    ext u
    simp only [Finset.mem_map, Finset.mem_insert, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨w, hw | hw, rfl⟩
      · exact Or.inl (by rw [hw]; simp)
      · exact Or.inr ⟨w, hw, rfl⟩
    · rintro (hu | ⟨w, hw, rfl⟩)
      · exact ⟨σ v, Or.inl rfl, by rw [hu]; simp⟩
      · exact ⟨w, Or.inr hw, rfl⟩

theorem deltaStep_actRev4 {R : Type*} [CommSemiring R] (d : ℕ) (f : V (d + 1) R) :
    deltaStep d (actRev4 (d + 1) f) = actRev4 d (deltaStep d f) :=
  deltaStep_actPerm rev4 d f

theorem deltaStep_actAnti4 {R : Type*} [CommSemiring R] (d : ℕ) (f : V (d + 1) R) :
    deltaStep d (actAnti4 (d + 1) f) = actAnti4 d (deltaStep d f) :=
  deltaStep_actPerm anti4 d f

/-! ## Pair-product harmonic polynomials -/

/-- Product of linear differences `∏ (a, b) ∈ pairs, (X b - X a)`. -/
noncomputable def pairProdPoly {R : Type*} [CommRing R]
    (pairs : List (Cube.Vertex 4 × Cube.Vertex 4)) : MvPolynomial (Cube.Vertex 4) R :=
  (pairs.map fun p ↦ X p.2 - X p.1).prod

private theorem sum_pderiv_mul {R : Type*} [CommRing R]
    (P Q : MvPolynomial (Cube.Vertex 4) R) :
    (∑ v : Cube.Vertex 4, MvPolynomial.pderiv v (P * Q)) =
      P * (∑ v : Cube.Vertex 4, MvPolynomial.pderiv v Q) +
        Q * (∑ v : Cube.Vertex 4, MvPolynomial.pderiv v P) := by
  simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]

private theorem sum_pderiv_X_sub_X {R : Type*} [CommRing R] (a b : Cube.Vertex 4) :
    (∑ v : Cube.Vertex 4, MvPolynomial.pderiv v (X b - X a : MvPolynomial (Cube.Vertex 4) R)) =
      0 := by
  classical
  simp only [map_sub, Finset.sum_sub_distrib, pderiv_X]
  have hcast : ∀ c : Cube.Vertex 4,
      (∑ v : Cube.Vertex 4, (Pi.single v (1 : MvPolynomial (Cube.Vertex 4) R) c)) = 1 := by
    intro c
    rw [Finset.sum_eq_single c]
    · simp
    · intro v _ hvc; simp [Pi.single_eq_of_ne hvc.symm]
    · intro h; exact absurd (Finset.mem_univ c) h
  rw [hcast b, hcast a, sub_self]

theorem sum_pderiv_pairProdPoly {R : Type*} [CommRing R]
    (pairs : List (Cube.Vertex 4 × Cube.Vertex 4)) :
    (∑ v : Cube.Vertex 4, MvPolynomial.pderiv v (pairProdPoly (R := R) pairs)) = 0 := by
  induction pairs with
  | nil => simp [pairProdPoly]
  | cons p rest ih =>
    simp only [pairProdPoly, List.map_cons, List.prod_cons]
    rw [sum_pderiv_mul]
    simp only [pairProdPoly] at ih
    rw [ih, sum_pderiv_X_sub_X, mul_zero, mul_zero, add_zero]

private theorem pairProdPoly_support_subset {R : Type*} [CommRing R]
    (pairs : List (Cube.Vertex 4 × Cube.Vertex 4))
    (hnodup : (pairs.flatMap fun p ↦ [p.1, p.2]).Nodup) :
    ∀ m ∈ (pairProdPoly (R := R) pairs).support,
      ∃ S : Finset (Cube.Vertex 4),
        m = sqExp S ∧ S.card = pairs.length ∧
          ∀ v ∈ S, v ∈ pairs.flatMap fun p ↦ [p.1, p.2] := by
  classical
  induction pairs with
  | nil =>
    intro m hm
    simp only [pairProdPoly, List.map_nil, List.prod_nil] at hm
    have hm0 : m = 0 := by
      by_contra hne
      have : (1 : MvPolynomial (Cube.Vertex 4) R).coeff m = 0 := by
        rw [coeff_one, ite_eq_right (Ne.symm hne)]
      exact (mem_support_iff.mp hm) this
    exact ⟨∅, by rw [hm0, sqExp]; simp, rfl, fun _ h ↦ by simp at h⟩
  | cons p rest ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnodup
    obtain ⟨hp1_not, hp2_not, hrest_nodup⟩ := hnodup
    have hp1_not_rest : p.1 ∉ rest.flatMap fun q ↦ [q.1, q.2] :=
      fun h ↦ hp1_not (List.mem_cons_of_mem _ h)
    have hp2_not_rest : p.2 ∉ rest.flatMap fun q ↦ [q.1, q.2] := hp2_not
    intro m hm
    simp only [pairProdPoly, List.map_cons, List.prod_cons] at hm
    rw [sub_mul] at hm
    have hsub : m ∈ (X p.2 * (rest.map fun q : Cube.Vertex 4 × Cube.Vertex 4 ↦
          (X q.2 - X q.1 : MvPolynomial (Cube.Vertex 4) R)).prod).support ∪
        (X p.1 * (rest.map fun q : Cube.Vertex 4 × Cube.Vertex 4 ↦
          (X q.2 - X q.1 : MvPolynomial (Cube.Vertex 4) R)).prod).support :=
      Finsupp.support_sub hm
    rcases Finset.mem_union.mp hsub with hm2 | hm1
    · rw [mul_comm, mem_support_iff, coeff_mul_X'] at hm2
      by_cases hmem : p.2 ∈ m.support
      · rw [ite_eq_left hmem] at hm2
        have hle : Finsupp.single p.2 1 ≤ m :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem))
        obtain ⟨S, hSm, hScard, hSmem⟩ := ih hrest_nodup _ (mem_support_iff.mpr hm2)
        have hp2S : p.2 ∉ S := fun h ↦ hp2_not_rest (hSmem p.2 h)
        refine ⟨insert p.2 S, ?_, ?_, ?_⟩
        · have : m = (m - Finsupp.single p.2 1) + Finsupp.single p.2 1 :=
            (tsub_add_cancel_of_le hle).symm
          rw [this, hSm, sqExp, sqExp, Finset.sum_insert hp2S, add_comm]
        · rw [Finset.card_insert_of_notMem hp2S, hScard, List.length_cons]
        · intro v hv
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons]
          rcases Finset.mem_insert.mp hv with rfl | hvS
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (hSmem v hvS))
      · rw [ite_eq_right hmem] at hm2
        exact absurd rfl hm2
    · rw [mul_comm, mem_support_iff, coeff_mul_X'] at hm1
      by_cases hmem : p.1 ∈ m.support
      · rw [ite_eq_left hmem] at hm1
        have hle : Finsupp.single p.1 1 ≤ m :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem))
        obtain ⟨S, hSm, hScard, hSmem⟩ := ih hrest_nodup _ (mem_support_iff.mpr hm1)
        have hp1S : p.1 ∉ S := fun h ↦ hp1_not_rest (hSmem p.1 h)
        refine ⟨insert p.1 S, ?_, ?_, ?_⟩
        · have : m = (m - Finsupp.single p.1 1) + Finsupp.single p.1 1 :=
            (tsub_add_cancel_of_le hle).symm
          rw [this, hSm, sqExp, sqExp, Finset.sum_insert hp1S, add_comm]
        · rw [Finset.card_insert_of_notMem hp1S, hScard, List.length_cons]
        · intro v hv
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons]
          rcases Finset.mem_insert.mp hv with rfl | hvS
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (hSmem v hvS))
      · rw [ite_eq_right hmem] at hm1
        exact absurd rfl hm1

theorem pairProdPoly_eq_toMvPoly {R : Type*} [CommRing R] {d : ℕ}
    (pairs : List (Cube.Vertex 4 × Cube.Vertex 4))
    (hlen : pairs.length = d + 1)
    (hnodup : (pairs.flatMap fun p ↦ [p.1, p.2]).Nodup) :
    pairProdPoly (R := R) pairs = toMvPoly (d + 1) (ofMvPoly (d + 1) (pairProdPoly pairs)) := by
  classical
  rw [toMvPoly_ofMvPoly, homogSqPart]
  ext m
  rw [coeff_sum]
  simp only [coeff_C_mul, ← monomial_sqExp, coeff_monomial]
  by_cases hm : m ∈ (pairProdPoly (R := R) pairs).support
  · obtain ⟨S, rfl, hcard, _⟩ := pairProdPoly_support_subset pairs hnodup m hm
    rw [hlen] at hcard
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hTS
      have hne : sqExp T ≠ sqExp S := fun h ↦ hTS (sqExp_injective h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩) h
  · have hm0 : (pairProdPoly (R := R) pairs).coeff m = 0 := notMem_support_iff.mp hm
    rw [hm0]
    symm
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    split_ifs with h
    · rw [h, hm0, zero_mul]
    · rw [mul_zero]

theorem ofMvPoly_pairProdPoly_mem_ker_deltaStep {R : Type*} [CommRing R] {d : ℕ}
    (pairs : List (Cube.Vertex 4 × Cube.Vertex 4))
    (hlen : pairs.length = d + 1)
    (hnodup : (pairs.flatMap fun p ↦ [p.1, p.2]).Nodup) :
    ofMvPoly (d + 1) (pairProdPoly (R := R) pairs) ∈ LinearMap.ker (deltaStep d (R := R)) := by
  rw [LinearMap.mem_ker]
  apply toMvPoly_injective d
  rw [toMvPoly_deltaStep, ← pairProdPoly_eq_toMvPoly pairs hlen hnodup,
    sum_pderiv_pairProdPoly, map_zero]

/-! ## Four-block `C₂ × C₂` dimension-counting theorems -/

private noncomputable def proj4 {K : Type*} [Field K] (d : ℕ) (εR εA : K) :
    V d K →ₗ[K] V d K :=
  ((4 : K)⁻¹) • (LinearMap.id + εR • actRev4 d + εA • actAnti4 d +
    (εR * εA) • (actRev4 d).comp (actAnti4 d))

open scoped Classical in
private theorem proj4_of_eigen {K : Type*} [Field K] [CharZero K] (d : ℕ)
    (εR εA sR sA : K) (hsR : sR = 1 ∨ sR = -1) (hsA : sA = 1 ∨ sA = -1)
    (hεR : εR = 1 ∨ εR = -1) (hεA : εA = 1 ∨ εA = -1)
    {f : V d K} (hR : actRev4 d f = sR • f) (hA : actAnti4 d f = sA • f) :
    proj4 d εR εA f = if εR = sR ∧ εA = sA then f else 0 := by
  have hRA : actRev4 d (actAnti4 d f) = (sR * sA) • f := by
    rw [hA, map_smul, hR, smul_smul, mul_comm]
  have hcalc : proj4 d εR εA f =
      ((4 : K)⁻¹ * (1 + εR * sR + εA * sA + (εR * εA) * (sR * sA))) • f := by
    simp only [proj4, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.comp_apply]
    rw [hRA, hR, hA]
    ext S
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hcalc]
  have h4 : (4 : K) ≠ 0 := by norm_num
  have h2 : (2 : K) ≠ 0 := by norm_num
  have hne : (1 : K) ≠ -1 := by intro h; apply h2; linear_combination h
  rcases hεR with rfl | rfl <;> rcases hεA with rfl | rfl <;>
    rcases hsR with rfl | rfl <;> rcases hsA with rfl | rfl
  · simp only [true_and, ite_true]
    have : (4 : K)⁻¹ * (1 + 1 * 1 + 1 * 1 + 1 * 1 * (1 * 1)) = 1 := by field_simp; ring
    rw [this, one_smul]
  · simp only [hne, and_false, ite_false]
    have : (4 : K)⁻¹ * (1 + 1 * 1 + 1 * -1 + 1 * 1 * (1 * -1)) = 0 := by ring
    rw [this, zero_smul]
  · simp only [hne, false_and, ite_false]
    have : (4 : K)⁻¹ * (1 + 1 * -1 + 1 * 1 + 1 * 1 * (-1 * 1)) = 0 := by ring
    rw [this, zero_smul]
  · simp only [hne, and_self, ite_false]
    have : (4 : K)⁻¹ * (1 + 1 * -1 + 1 * -1 + 1 * 1 * (-1 * -1)) = 0 := by ring
    rw [this, zero_smul]
  · simp only [hne.symm, and_false, ite_false]
    have : (4 : K)⁻¹ * (1 + 1 * 1 + -1 * 1 + 1 * -1 * (1 * 1)) = 0 := by ring
    rw [this, zero_smul]
  · simp only [true_and, ite_true]
    have : (4 : K)⁻¹ * (1 + 1 * 1 + -1 * -1 + 1 * -1 * (1 * -1)) = 1 := by field_simp; ring
    rw [this, one_smul]
  · simp only [hne, hne.symm, and_self, ite_false]
    have : (4 : K)⁻¹ * (1 + 1 * -1 + -1 * 1 + 1 * -1 * (-1 * 1)) = 0 := by ring
    rw [this, zero_smul]
  · simp only [hne, false_and, ite_false]
    have : (4 : K)⁻¹ * (1 + 1 * -1 + -1 * -1 + 1 * -1 * (-1 * -1)) = 0 := by ring
    rw [this, zero_smul]
  · simp only [hne.symm, false_and, ite_false]
    have : (4 : K)⁻¹ * (1 + -1 * 1 + 1 * 1 + -1 * 1 * (1 * 1)) = 0 := by ring
    rw [this, zero_smul]
  · simp only [hne, hne.symm, and_self, ite_false]
    have : (4 : K)⁻¹ * (1 + -1 * 1 + 1 * -1 + -1 * 1 * (1 * -1)) = 0 := by ring
    rw [this, zero_smul]
  · simp only [true_and, ite_true]
    have : (4 : K)⁻¹ * (1 + -1 * -1 + 1 * 1 + -1 * 1 * (-1 * 1)) = 1 := by field_simp; ring
    rw [this, one_smul]
  · simp only [hne, and_false, ite_false]
    have : (4 : K)⁻¹ * (1 + -1 * -1 + 1 * -1 + -1 * 1 * (-1 * -1)) = 0 := by ring
    rw [this, zero_smul]
  · simp only [hne.symm, and_self, ite_false]
    have : (4 : K)⁻¹ * (1 + -1 * 1 + -1 * 1 + -1 * -1 * (1 * 1)) = 0 := by ring
    rw [this, zero_smul]
  · simp only [hne.symm, false_and, ite_false]
    have : (4 : K)⁻¹ * (1 + -1 * 1 + -1 * -1 + -1 * -1 * (1 * -1)) = 0 := by ring
    rw [this, zero_smul]
  · simp only [hne.symm, and_false, ite_false]
    have : (4 : K)⁻¹ * (1 + -1 * -1 + -1 * 1 + -1 * -1 * (-1 * 1)) = 0 := by ring
    rw [this, zero_smul]
  · simp only [true_and, ite_true]
    have : (4 : K)⁻¹ * (1 + -1 * -1 + -1 * -1 + -1 * -1 * (-1 * -1)) = 1 := by field_simp; ring
    rw [this, one_smul]

private theorem map_proj4_eq_zero {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
    {d : ℕ} {T : V d K →ₗ[K] W}
    (hRev : ∀ f, T f = 0 → T (actRev4 d f) = 0)
    (hAnti : ∀ f, T f = 0 → T (actAnti4 d f) = 0)
    (εR εA : K) {f : V d K} (hf : T f = 0) :
    T (proj4 d εR εA f) = 0 := by
  have h1 : T (actRev4 d f) = 0 := hRev f hf
  have h2 : T (actAnti4 d f) = 0 := hAnti f hf
  have h3 : T (actRev4 d (actAnti4 d f)) = 0 := hRev _ h2
  simp only [proj4, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.comp_apply, map_smul, map_add, hf, h1, h2, h3, smul_zero, add_zero]

open scoped Classical in
private theorem proj4_sum_eigen {K : Type*} [Field K] [CharZero K] {d n : ℕ}
    (εR εA sR sA : K) (hsR : sR = 1 ∨ sR = -1) (hsA : sA = 1 ∨ sA = -1)
    (hεR : εR = 1 ∨ εR = -1) (hεA : εA = 1 ∨ εA = -1)
    (v : Fin n → V d K)
    (hR : ∀ k, actRev4 d (v k) = sR • v k)
    (hA : ∀ k, actAnti4 d (v k) = sA • v k)
    (c : Fin n → K) :
    proj4 d εR εA (∑ k, c k • v k) = if εR = sR ∧ εA = sA then ∑ k, c k • v k else 0 := by
  rw [map_sum]
  have hterm : ∀ k : Fin n, proj4 d εR εA (c k • v k) =
      if εR = sR ∧ εA = sA then c k • v k else 0 := by
    intro k
    rw [map_smul, proj4_of_eigen d εR εA sR sA hsR hsA hεR hεA (hR k) (hA k)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  split_ifs <;> simp

private theorem ker_delta_four_blocks_surj {K : Type*} [Field K] [CharZero K]
    {W : Type*} [AddCommGroup W] [Module K W]
    {d : ℕ} (hd : d < 8)
    (T : V (d + 1) K →ₗ[K] W)
    (hRev : ∀ f, T f = 0 → T (actRev4 (d + 1) f) = 0)
    (hAnti : ∀ f, T f = 0 → T (actAnti4 (d + 1) f) = 0)
    {n_pp n_pm n_mp n_mm : ℕ}
    (v_pp : Fin n_pp → V (d + 1) K)
    (v_pm : Fin n_pm → V (d + 1) K)
    (v_mp : Fin n_mp → V (d + 1) K)
    (v_mm : Fin n_mm → V (d + 1) K)
    (hker_pp : ∀ k, v_pp k ∈ LinearMap.ker (deltaStep d (R := K)))
    (hker_pm : ∀ k, v_pm k ∈ LinearMap.ker (deltaStep d (R := K)))
    (hker_mp : ∀ k, v_mp k ∈ LinearMap.ker (deltaStep d (R := K)))
    (hker_mm : ∀ k, v_mm k ∈ LinearMap.ker (deltaStep d (R := K)))
    (hR_pp : ∀ k, actRev4 (d + 1) (v_pp k) = v_pp k)
    (hA_pp : ∀ k, actAnti4 (d + 1) (v_pp k) = v_pp k)
    (hR_pm : ∀ k, actRev4 (d + 1) (v_pm k) = v_pm k)
    (hA_pm : ∀ k, actAnti4 (d + 1) (v_pm k) = -(v_pm k))
    (hR_mp : ∀ k, actRev4 (d + 1) (v_mp k) = -(v_mp k))
    (hA_mp : ∀ k, actAnti4 (d + 1) (v_mp k) = v_mp k)
    (hR_mm : ∀ k, actRev4 (d + 1) (v_mm k) = -(v_mm k))
    (hA_mm : ∀ k, actAnti4 (d + 1) (v_mm k) = -(v_mm k))
    (hinj_pp : Function.Injective fun c : Fin n_pp → K ↦ T (∑ k, c k • v_pp k))
    (hinj_pm : Function.Injective fun c : Fin n_pm → K ↦ T (∑ k, c k • v_pm k))
    (hinj_mp : Function.Injective fun c : Fin n_mp → K ↦ T (∑ k, c k • v_mp k))
    (hinj_mm : Function.Injective fun c : Fin n_mm → K ↦ T (∑ k, c k • v_mm k))
    (hsum : n_pp + n_pm + n_mp + n_mm = Nat.choose 16 (d + 1) - Nat.choose 16 d) :
    ∀ f ∈ LinearMap.ker (deltaStep d (R := K)),
      ∃ (c_pp : Fin n_pp → K) (c_pm : Fin n_pm → K) (c_mp : Fin n_mp → K) (c_mm : Fin n_mm → K),
        f = (∑ k, c_pp k • v_pp k) + (∑ k, c_pm k • v_pm k) +
            (∑ k, c_mp k • v_mp k) + (∑ k, c_mm k • v_mm k) := by
  let Dom := (Fin n_pp → K) × (Fin n_pm → K) × (Fin n_mp → K) × (Fin n_mm → K)
  let Φ : Dom →ₗ[K] LinearMap.ker (deltaStep d (R := K)) :=
    { toFun := fun c ↦
        ⟨(∑ k, c.1 k • v_pp k) + (∑ k, c.2.1 k • v_pm k) +
          (∑ k, c.2.2.1 k • v_mp k) + (∑ k, c.2.2.2 k • v_mm k), by
          refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
          · exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hker_pp k)
          · exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hker_pm k)
          · exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hker_mp k)
          · exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hker_mm k)⟩
      map_add' := fun a b ↦ by
        apply Subtype.ext
        ext S
        simp only [Submodule.coe_add, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change (∑ k, (a.1 k + b.1 k) * v_pp k S) + (∑ k, (a.2.1 k + b.2.1 k) * v_pm k S) +
            (∑ k, (a.2.2.1 k + b.2.2.1 k) * v_mp k S) + (∑ k, (a.2.2.2 k + b.2.2.2 k) * v_mm k S) =
          ((∑ k, a.1 k * v_pp k S) + (∑ k, a.2.1 k * v_pm k S) +
            (∑ k, a.2.2.1 k * v_mp k S) + (∑ k, a.2.2.2 k * v_mm k S)) +
          ((∑ k, b.1 k * v_pp k S) + (∑ k, b.2.1 k * v_pm k S) +
            (∑ k, b.2.2.1 k * v_mp k S) + (∑ k, b.2.2.2 k * v_mm k S))
        simp only [add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun r a ↦ by
        apply Subtype.ext
        ext S
        simp only [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, Pi.add_apply,
          Finset.sum_apply, smul_eq_mul]
        change (∑ k, (r * a.1 k) * v_pp k S) + (∑ k, (r * a.2.1 k) * v_pm k S) +
            (∑ k, (r * a.2.2.1 k) * v_mp k S) + (∑ k, (r * a.2.2.2 k) * v_mm k S) =
          r * ((∑ k, a.1 k * v_pp k S) + (∑ k, a.2.1 k * v_pm k S) +
            (∑ k, a.2.2.1 k * v_mp k S) + (∑ k, a.2.2.2 k * v_mm k S))
        simp only [mul_assoc, ← Finset.mul_sum]
        ring }
  have h1ne : (1 : K) ≠ -1 := by
    intro h
    have h2 : (2 : K) = 0 := by linear_combination h
    exact (by norm_num : (2 : K) ≠ 0) h2
  have hT_inj : ∀ c : Dom, T (Φ c).1 = 0 → c = 0 := by
    intro c hc
    have hR1 : ∀ k, actRev4 (d + 1) (v_pp k) = (1 : K) • v_pp k := fun k ↦ by simp [hR_pp k]
    have hA1 : ∀ k, actAnti4 (d + 1) (v_pp k) = (1 : K) • v_pp k := fun k ↦ by simp [hA_pp k]
    have hR2 : ∀ k, actRev4 (d + 1) (v_pm k) = (1 : K) • v_pm k := fun k ↦ by simp [hR_pm k]
    have hA2 : ∀ k, actAnti4 (d + 1) (v_pm k) = (-1 : K) • v_pm k := fun k ↦ by simp [hA_pm k]
    have hR3 : ∀ k, actRev4 (d + 1) (v_mp k) = (-1 : K) • v_mp k := fun k ↦ by simp [hR_mp k]
    have hA3 : ∀ k, actAnti4 (d + 1) (v_mp k) = (1 : K) • v_mp k := fun k ↦ by simp [hA_mp k]
    have hR4 : ∀ k, actRev4 (d + 1) (v_mm k) = (-1 : K) • v_mm k := fun k ↦ by simp [hR_mm k]
    have hA4 : ∀ k, actAnti4 (d + 1) (v_mm k) = (-1 : K) • v_mm k := fun k ↦ by simp [hA_mm k]
    have hpp0 : T (∑ k, c.1 k • v_pp k) = 0 := by
      have hp := map_proj4_eq_zero hRev hAnti 1 1 hc
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        proj4_sum_eigen 1 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) v_pp hR1 hA1,
        proj4_sum_eigen 1 1 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) v_pm hR2 hA2,
        proj4_sum_eigen 1 1 (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) v_mp hR3 hA3,
        proj4_sum_eigen 1 1 (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) v_mm hR4 hA4,
        h1ne, and_true, and_false, ite_true, ite_false, add_zero] at hp
      exact hp
    have hpm0 : T (∑ k, c.2.1 k • v_pm k) = 0 := by
      have hp := map_proj4_eq_zero hRev hAnti 1 (-1) hc
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        proj4_sum_eigen 1 (-1) 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) v_pp hR1 hA1,
        proj4_sum_eigen 1 (-1) 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) v_pm hR2 hA2,
        proj4_sum_eigen 1 (-1) (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) v_mp hR3 hA3,
        proj4_sum_eigen 1 (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) v_mm hR4 hA4,
        h1ne, h1ne.symm, and_true, and_false, ite_true, ite_false, zero_add, add_zero] at hp
      exact hp
    have hmp0 : T (∑ k, c.2.2.1 k • v_mp k) = 0 := by
      have hp := map_proj4_eq_zero hRev hAnti (-1) 1 hc
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        proj4_sum_eigen (-1) 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) v_pp hR1 hA1,
        proj4_sum_eigen (-1) 1 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) v_pm hR2 hA2,
        proj4_sum_eigen (-1) 1 (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) v_mp hR3 hA3,
        proj4_sum_eigen (-1) 1 (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) v_mm hR4 hA4,
        h1ne, h1ne.symm, and_true, and_false, ite_true, ite_false, zero_add, add_zero] at hp
      exact hp
    have hmm0 : T (∑ k, c.2.2.2 k • v_mm k) = 0 := by
      have hp := map_proj4_eq_zero hRev hAnti (-1) (-1) hc
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        proj4_sum_eigen (-1) (-1) 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) v_pp hR1 hA1,
        proj4_sum_eigen (-1) (-1) 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) v_pm hR2 hA2,
        proj4_sum_eigen (-1) (-1) (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) v_mp hR3 hA3,
        proj4_sum_eigen (-1) (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) v_mm hR4 hA4,
        h1ne.symm, and_true, and_false, ite_true, ite_false, zero_add, add_zero] at hp
      exact hp
    have hc1 : c.1 = 0 := hinj_pp (by simpa using hpp0)
    have hc2 : c.2.1 = 0 := hinj_pm (by simpa using hpm0)
    have hc3 : c.2.2.1 = 0 := hinj_mp (by simpa using hmp0)
    have hc4 : c.2.2.2 = 0 := hinj_mm (by simpa using hmm0)
    exact Prod.ext hc1 (Prod.ext hc2 (Prod.ext hc3 hc4))
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    exact hT_inj c (by rw [hc]; simp)
  have hfin : Module.finrank K Dom = Module.finrank K (LinearMap.ker (deltaStep d (R := K))) := by
    rw [finrank_ker_deltaStep hd]
    simp only [Dom, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
    omega
  have hΦ_surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hΦ_inj
  intro f hf
  obtain ⟨c, hc⟩ := hΦ_surj ⟨f, hf⟩
  exact ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, (congrArg Subtype.val hc).symm⟩

/-- Four-block `C₂ × C₂` dimension-counting criterion for `ker (deltaStep d)` (`d < 8`). -/
theorem ker_delta_eq_zero_of_four_blocks {K : Type*} [Field K] [CharZero K]
    {W : Type*} [AddCommGroup W] [Module K W]
    {d : ℕ} (hd : d < 8)
    (T : V (d + 1) K →ₗ[K] W)
    (hRev : ∀ f, T f = 0 → T (actRev4 (d + 1) f) = 0)
    (hAnti : ∀ f, T f = 0 → T (actAnti4 (d + 1) f) = 0)
    {n_pp n_pm n_mp n_mm : ℕ}
    (v_pp : Fin n_pp → V (d + 1) K)
    (v_pm : Fin n_pm → V (d + 1) K)
    (v_mp : Fin n_mp → V (d + 1) K)
    (v_mm : Fin n_mm → V (d + 1) K)
    (hker_pp : ∀ k, v_pp k ∈ LinearMap.ker (deltaStep d (R := K)))
    (hker_pm : ∀ k, v_pm k ∈ LinearMap.ker (deltaStep d (R := K)))
    (hker_mp : ∀ k, v_mp k ∈ LinearMap.ker (deltaStep d (R := K)))
    (hker_mm : ∀ k, v_mm k ∈ LinearMap.ker (deltaStep d (R := K)))
    (hR_pp : ∀ k, actRev4 (d + 1) (v_pp k) = v_pp k)
    (hA_pp : ∀ k, actAnti4 (d + 1) (v_pp k) = v_pp k)
    (hR_pm : ∀ k, actRev4 (d + 1) (v_pm k) = v_pm k)
    (hA_pm : ∀ k, actAnti4 (d + 1) (v_pm k) = -(v_pm k))
    (hR_mp : ∀ k, actRev4 (d + 1) (v_mp k) = -(v_mp k))
    (hA_mp : ∀ k, actAnti4 (d + 1) (v_mp k) = v_mp k)
    (hR_mm : ∀ k, actRev4 (d + 1) (v_mm k) = -(v_mm k))
    (hA_mm : ∀ k, actAnti4 (d + 1) (v_mm k) = -(v_mm k))
    (hinj_pp : Function.Injective fun c : Fin n_pp → K ↦ T (∑ k, c k • v_pp k))
    (hinj_pm : Function.Injective fun c : Fin n_pm → K ↦ T (∑ k, c k • v_pm k))
    (hinj_mp : Function.Injective fun c : Fin n_mp → K ↦ T (∑ k, c k • v_mp k))
    (hinj_mm : Function.Injective fun c : Fin n_mm → K ↦ T (∑ k, c k • v_mm k))
    (hsum : n_pp + n_pm + n_mp + n_mm = Nat.choose 16 (d + 1) - Nat.choose 16 d) :
    ∀ f ∈ LinearMap.ker (deltaStep d (R := K)), T f = 0 → f = 0 := by
  intro f hf hTf
  obtain ⟨c_pp, c_pm, c_mp, c_mm, hf_eq⟩ := ker_delta_four_blocks_surj hd T hRev hAnti
    v_pp v_pm v_mp v_mm hker_pp hker_pm hker_mp hker_mm
    hR_pp hA_pp hR_pm hA_pm hR_mp hA_mp hR_mm hA_mm
    hinj_pp hinj_pm hinj_mp hinj_mm hsum f hf
  have h1ne : (1 : K) ≠ -1 := by
    intro h
    have h2 : (2 : K) = 0 := by linear_combination h
    exact (by norm_num : (2 : K) ≠ 0) h2
  have hR1 : ∀ k, actRev4 (d + 1) (v_pp k) = (1 : K) • v_pp k := fun k ↦ by simp [hR_pp k]
  have hA1 : ∀ k, actAnti4 (d + 1) (v_pp k) = (1 : K) • v_pp k := fun k ↦ by simp [hA_pp k]
  have hR2 : ∀ k, actRev4 (d + 1) (v_pm k) = (1 : K) • v_pm k := fun k ↦ by simp [hR_pm k]
  have hA2 : ∀ k, actAnti4 (d + 1) (v_pm k) = (-1 : K) • v_pm k := fun k ↦ by simp [hA_pm k]
  have hR3 : ∀ k, actRev4 (d + 1) (v_mp k) = (-1 : K) • v_mp k := fun k ↦ by simp [hR_mp k]
  have hA3 : ∀ k, actAnti4 (d + 1) (v_mp k) = (1 : K) • v_mp k := fun k ↦ by simp [hA_mp k]
  have hR4 : ∀ k, actRev4 (d + 1) (v_mm k) = (-1 : K) • v_mm k := fun k ↦ by simp [hR_mm k]
  have hA4 : ∀ k, actAnti4 (d + 1) (v_mm k) = (-1 : K) • v_mm k := fun k ↦ by simp [hA_mm k]
  have hc1 : c_pp = 0 := by
    apply hinj_pp
    have hp := map_proj4_eq_zero hRev hAnti 1 1 hTf
    rw [hf_eq] at hp
    simp only [map_add,
      proj4_sum_eigen 1 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) v_pp hR1 hA1,
      proj4_sum_eigen 1 1 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) v_pm hR2 hA2,
      proj4_sum_eigen 1 1 (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) v_mp hR3 hA3,
      proj4_sum_eigen 1 1 (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) v_mm hR4 hA4,
      h1ne, and_true, and_false, ite_true, ite_false, add_zero] at hp
    simpa using hp
  have hc2 : c_pm = 0 := by
    apply hinj_pm
    have hp := map_proj4_eq_zero hRev hAnti 1 (-1) hTf
    rw [hf_eq] at hp
    simp only [map_add,
      proj4_sum_eigen 1 (-1) 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) v_pp hR1 hA1,
      proj4_sum_eigen 1 (-1) 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) v_pm hR2 hA2,
      proj4_sum_eigen 1 (-1) (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) v_mp hR3 hA3,
      proj4_sum_eigen 1 (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) v_mm hR4 hA4,
      h1ne, h1ne.symm, and_true, and_false, ite_true, ite_false, zero_add, add_zero] at hp
    simpa using hp
  have hc3 : c_mp = 0 := by
    apply hinj_mp
    have hp := map_proj4_eq_zero hRev hAnti (-1) 1 hTf
    rw [hf_eq] at hp
    simp only [map_add,
      proj4_sum_eigen (-1) 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) v_pp hR1 hA1,
      proj4_sum_eigen (-1) 1 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) v_pm hR2 hA2,
      proj4_sum_eigen (-1) 1 (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) v_mp hR3 hA3,
      proj4_sum_eigen (-1) 1 (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) v_mm hR4 hA4,
      h1ne, h1ne.symm, and_true, and_false, ite_true, ite_false, zero_add, add_zero] at hp
    simpa using hp
  have hc4 : c_mm = 0 := by
    apply hinj_mm
    have hp := map_proj4_eq_zero hRev hAnti (-1) (-1) hTf
    rw [hf_eq] at hp
    simp only [map_add,
      proj4_sum_eigen (-1) (-1) 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) v_pp hR1 hA1,
      proj4_sum_eigen (-1) (-1) 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) v_pm hR2 hA2,
      proj4_sum_eigen (-1) (-1) (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) v_mp hR3 hA3,
      proj4_sum_eigen (-1) (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) v_mm hR4 hA4,
      h1ne.symm, and_true, and_false, ite_true, ite_false, zero_add, add_zero] at hp
    simpa using hp
  rw [hf_eq, hc1, hc2, hc3, hc4]
  simp

/-! ## Degree-4 non-harmonic generator `F0_deg4` -/

/-- Explicit `(+, +)`-invariant degree-4 vector whose image under `δ` is `60 • e_3(g X)`. -/
def F0_deg4 {R : Type*} [CommRing R] : V 4 R :=
  fun S ↦ (6 * (∏ v ∈ S.1, g4 v) + 1) * (∑ v ∈ S.1, g4 v)

theorem g4_rev4 {R : Type*} [Ring R] (v : Cube.Vertex 4) : g4 (R := R) (rev4 v) = g4 v := by
  have hw : weight (rev4 v) = weight v := by
    unfold weight rev4
    simp only [Equiv.coe_fn_mk]
    refine Finset.card_bij (fun j _ ↦ (⟨3 - j.val, by omega⟩ : Fin 4)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ heq
      ext; have := congrArg Fin.val heq; dsimp at this; omega
    · intro j hj
      refine ⟨⟨3 - j.val, by omega⟩, ?_, by ext; dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have : (⟨3 - (3 - j.val), by omega⟩ : Fin 4) = j := by ext; dsimp; omega
      rwa [this]
  simp [g4, altSign, hw]

theorem g4_anti4 {R : Type*} [Ring R] (v : Cube.Vertex 4) : g4 (R := R) (anti4 v) = g4 v := by
  have hw : weight (anti4 v) + weight v = 4 := by
    unfold weight anti4
    simp only [Equiv.coe_fn_mk]
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin 4 ↦ (!v i) = true)
        (Finset.univ.filter fun i : Fin 4 ↦ v i = true) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      simp [h2] at h1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (Finset.univ.filter fun i : Fin 4 ↦ (!v i) = true) ∪
        (Finset.univ.filter fun i : Fin 4 ↦ v i = true) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases v i <;> simp
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  have heq : ((-1 : R) ^ weight (anti4 v)) * ((-1 : R) ^ weight v) = 1 := by
    rw [← pow_add, hw]
    norm_num
  have hsq : ((-1 : R) ^ weight v) * ((-1 : R) ^ weight v) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  unfold g4 altSign
  calc (-1 : R) ^ weight (anti4 v)
      = (-1 : R) ^ weight (anti4 v) * (((-1 : R) ^ weight v) * ((-1 : R) ^ weight v)) := by
        rw [hsq, mul_one]
    _ = ((-1 : R) ^ weight (anti4 v) * (-1 : R) ^ weight v) * (-1 : R) ^ weight v := by
        rw [mul_assoc]
    _ = (-1 : R) ^ weight v := by rw [heq, one_mul]

theorem actRev4_F0_deg4 {R : Type*} [CommRing R] : actRev4 4 (F0_deg4 (R := R)) = F0_deg4 := by
  ext S
  simp only [actRev4, actPerm, F0_deg4, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.prod_map, Finset.sum_map, Equiv.coe_toEmbedding, rev4_symm, g4_rev4]

theorem actAnti4_F0_deg4 {R : Type*} [CommRing R] : actAnti4 4 (F0_deg4 (R := R)) = F0_deg4 := by
  ext S
  simp only [actAnti4, actPerm, F0_deg4, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.prod_map, Finset.sum_map, Equiv.coe_toEmbedding, anti4_symm, g4_anti4]

private theorem ofMvPoly_elemSymSigned {R : Type*} [CommRing R] (d : ℕ) (T : SqSet d) :
    ofMvPoly d (elemSymSigned (n := 4) (R := R) d) T = ∏ v ∈ T.1, g4 v := by
  classical
  simp only [ofMvPoly, elemSymSigned, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum]
  rw [Finset.sum_eq_single T.1]
  · have hprod : (∏ v ∈ T.1, (C (altSign R v) * X v : MvPolynomial (Cube.Vertex 4) R)) =
        C (∏ v ∈ T.1, altSign R v) * ∏ v ∈ T.1, X v := by
      rw [Finset.prod_mul_distrib, map_prod]
    rw [hprod, coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_left rfl, mul_one]
  · intro S _ hST
    have hprod : (∏ v ∈ S, (C (altSign R v) * X v : MvPolynomial (Cube.Vertex 4) R)) =
        C (∏ v ∈ S, altSign R v) * ∏ v ∈ S, X v := by
      rw [Finset.prod_mul_distrib, map_prod]
    have hne : sqExp S ≠ sqExp T.1 := fun h ↦ hST (sqExp_injective h)
    rw [hprod, coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_right hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.2⟩) h

theorem deltaStep_F0_deg4 {R : Type*} [CommRing R] :
    deltaStep 3 (F0_deg4 (R := R)) = (60 : R) • ofMvPoly 3 (elemSymSigned 3) := by
  classical
  ext T
  simp only [deltaStep, F0_deg4, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
    ofMvPoly_elemSymSigned]
  set p : R := ∏ u ∈ T.1, g4 u
  set s : R := ∑ u ∈ T.1, g4 u
  have hp2 : p * p = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun u _ ↦ altSign_sq u
  have hs2 : s * s = 3 + 2 * p * s := by
    obtain ⟨x, y, z, hxy, hxz, hyz, hT⟩ := Finset.card_eq_three.mp T.2
    have hxs : g4 (R := R) x * g4 x = 1 := altSign_sq x
    have hys : g4 (R := R) y * g4 y = 1 := altSign_sq y
    have hzs : g4 (R := R) z * g4 z = 1 := altSign_sq z
    have hpeq : p = g4 x * g4 y * g4 z := by
      simp [p, hT, hxy, hxz, hyz, mul_assoc]
    have hseq : s = g4 x + g4 y + g4 z := by
      simp [s, hT, hxy, hxz, hyz, add_assoc]
    rw [hpeq, hseq]
    linear_combination (1 - 2 * g4 y * g4 z) * hxs + (1 - 2 * g4 x * g4 z) * hys +
      (1 - 2 * g4 x * g4 y) * hzs
  have hsum_compl : ∑ v ∈ T.1ᶜ, g4 (R := R) v = -s := by
    have h := Finset.sum_add_sum_compl T.1 (fun v ↦ g4 (R := R) v)
    rw [sum_g4] at h
    linear_combination h
  have hcard_compl : T.1ᶜ.card = 13 := by
    rw [Finset.card_compl, card_vertex4, T.2]
  have hrew : (∑ v : Cube.Vertex 4,
      if h : v ∈ T.1 then (0 : R)
      else (6 * (∏ u ∈ insert v T.1, g4 u) + 1) * (∑ u ∈ insert v T.1, g4 u)) =
      ∑ v ∈ T.1ᶜ, ((6 * p + s) + (6 * p * s + 1) * g4 v) := by
    have h1 : (∑ v : Cube.Vertex 4,
        if h : v ∈ T.1 then (0 : R)
        else (6 * (∏ u ∈ insert v T.1, g4 u) + 1) * (∑ u ∈ insert v T.1, g4 u)) =
        ∑ v ∈ T.1ᶜ, (6 * (∏ u ∈ insert v T.1, g4 u) + 1) * (∑ u ∈ insert v T.1, g4 u) := by
      have hfilt : (Finset.univ : Finset (Cube.Vertex 4)).filter (fun v ↦ v ∉ T.1) = T.1ᶜ := by
        ext v; simp
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ T.1 <;> simp [hv]
    rw [h1]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvT : v ∉ T.1 := Finset.mem_compl.mp hv
    rw [Finset.prod_insert hvT, Finset.sum_insert hvT]
    have hgv : g4 (R := R) v * g4 v = 1 := altSign_sq v
    linear_combination 6 * p * hgv
  rw [hrew, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, hcard_compl, hsum_compl,
    nsmul_eq_mul]
  norm_num
  linear_combination -6 * p * hs2 - 12 * s * hp2

/-- Degree-4 four-block criterion: adding `F0_deg4` to the `(+, +)` block kills any `f : V 4 K`
with `δ f ∈ span {e_3(g X)}` and `T f = 0`. -/
theorem deg4_eq_zero_of_four_blocks {K : Type*} [Field K] [CharZero K]
    {W : Type*} [AddCommGroup W] [Module K W]
    (T : V 4 K →ₗ[K] W)
    (hRev : ∀ f, T f = 0 → T (actRev4 4 f) = 0)
    (hAnti : ∀ f, T f = 0 → T (actAnti4 4 f) = 0)
    {n_pp n_pm n_mp n_mm : ℕ}
    (v_pp : Fin n_pp → V 4 K)
    (v_pm : Fin n_pm → V 4 K)
    (v_mp : Fin n_mp → V 4 K)
    (v_mm : Fin n_mm → V 4 K)
    (hker_pp : ∀ k, v_pp k ∈ LinearMap.ker (deltaStep 3 (R := K)))
    (hker_pm : ∀ k, v_pm k ∈ LinearMap.ker (deltaStep 3 (R := K)))
    (hker_mp : ∀ k, v_mp k ∈ LinearMap.ker (deltaStep 3 (R := K)))
    (hker_mm : ∀ k, v_mm k ∈ LinearMap.ker (deltaStep 3 (R := K)))
    (hR_pp : ∀ k, actRev4 4 (v_pp k) = v_pp k)
    (hA_pp : ∀ k, actAnti4 4 (v_pp k) = v_pp k)
    (hR_pm : ∀ k, actRev4 4 (v_pm k) = v_pm k)
    (hA_pm : ∀ k, actAnti4 4 (v_pm k) = -(v_pm k))
    (hR_mp : ∀ k, actRev4 4 (v_mp k) = -(v_mp k))
    (hA_mp : ∀ k, actAnti4 4 (v_mp k) = v_mp k)
    (hR_mm : ∀ k, actRev4 4 (v_mm k) = -(v_mm k))
    (hA_mm : ∀ k, actAnti4 4 (v_mm k) = -(v_mm k))
    (hinj_pp_ext : Function.Injective fun p : K × (Fin n_pp → K) ↦
      T (p.1 • F0_deg4 + ∑ k, p.2 k • v_pp k))
    (hinj_pm : Function.Injective fun c : Fin n_pm → K ↦ T (∑ k, c k • v_pm k))
    (hinj_mp : Function.Injective fun c : Fin n_mp → K ↦ T (∑ k, c k • v_mp k))
    (hinj_mm : Function.Injective fun c : Fin n_mm → K ↦ T (∑ k, c k • v_mm k))
    (hsum : n_pp + n_pm + n_mp + n_mm = Nat.choose 16 4 - Nat.choose 16 3) :
    ∀ f : V 4 K,
      deltaStep 3 f ∈ Submodule.span K {ofMvPoly 3 (elemSymSigned 3)} →
      T f = 0 → f = 0 := by
  have hinj_pp : Function.Injective fun c : Fin n_pp → K ↦ T (∑ k, c k • v_pp k) := by
    intro c₁ c₂ h
    have hpair : ((0 : K), c₁) = (0, c₂) := hinj_pp_ext (by simpa using h)
    exact congrArg Prod.snd hpair
  intro f hspan hTf
  rw [Submodule.mem_span_singleton] at hspan
  obtain ⟨a, ha⟩ := hspan
  set c₀ : K := a / 60
  have hker_sub : f - c₀ • F0_deg4 ∈ LinearMap.ker (deltaStep 3 (R := K)) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, deltaStep_F0_deg4, smul_smul, ← ha]
    have h60 : (60 : K) ≠ 0 := by norm_num
    have hc₀ : c₀ * 60 = a := div_mul_cancel₀ a h60
    rw [hc₀, sub_self]
  obtain ⟨c_pp, c_pm, c_mp, c_mm, hf'⟩ := ker_delta_four_blocks_surj (by omega) T hRev hAnti
    v_pp v_pm v_mp v_mm hker_pp hker_pm hker_mp hker_mm
    hR_pp hA_pp hR_pm hA_pm hR_mp hA_mp hR_mm hA_mm
    hinj_pp hinj_pm hinj_mp hinj_mm hsum (f - c₀ • F0_deg4) hker_sub
  have hf_eq : f = (c₀ • F0_deg4 + ∑ k, c_pp k • v_pp k) + (∑ k, c_pm k • v_pm k) +
      (∑ k, c_mp k • v_mp k) + (∑ k, c_mm k • v_mm k) := by
    have h := eq_add_of_sub_eq hf'
    rw [h]
    abel
  have h1ne : (1 : K) ≠ -1 := by
    intro h
    have h2 : (2 : K) = 0 := by linear_combination h
    exact (by norm_num : (2 : K) ≠ 0) h2
  have hRF0 : actRev4 4 (F0_deg4 (R := K)) = (1 : K) • F0_deg4 := by simp [actRev4_F0_deg4]
  have hAF0 : actAnti4 4 (F0_deg4 (R := K)) = (1 : K) • F0_deg4 := by simp [actAnti4_F0_deg4]
  have hR1 : ∀ k, actRev4 4 (v_pp k) = (1 : K) • v_pp k := fun k ↦ by simp [hR_pp k]
  have hA1 : ∀ k, actAnti4 4 (v_pp k) = (1 : K) • v_pp k := fun k ↦ by simp [hA_pp k]
  have hR2 : ∀ k, actRev4 4 (v_pm k) = (1 : K) • v_pm k := fun k ↦ by simp [hR_pm k]
  have hA2 : ∀ k, actAnti4 4 (v_pm k) = (-1 : K) • v_pm k := fun k ↦ by simp [hA_pm k]
  have hR3 : ∀ k, actRev4 4 (v_mp k) = (-1 : K) • v_mp k := fun k ↦ by simp [hR_mp k]
  have hA3 : ∀ k, actAnti4 4 (v_mp k) = (1 : K) • v_mp k := fun k ↦ by simp [hA_mp k]
  have hR4 : ∀ k, actRev4 4 (v_mm k) = (-1 : K) • v_mm k := fun k ↦ by simp [hR_mm k]
  have hA4 : ∀ k, actAnti4 4 (v_mm k) = (-1 : K) • v_mm k := fun k ↦ by simp [hA_mm k]
  have hpair : (c₀, c_pp) = (0, 0) := by
    apply hinj_pp_ext
    have hp := map_proj4_eq_zero hRev hAnti 1 1 hTf
    rw [hf_eq] at hp
    simp only [map_add, map_smul,
      proj4_of_eigen 4 1 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hRF0 hAF0,
      proj4_sum_eigen 1 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) v_pp hR1 hA1,
      proj4_sum_eigen 1 1 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) v_pm hR2 hA2,
      proj4_sum_eigen 1 1 (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) v_mp hR3 hA3,
      proj4_sum_eigen 1 1 (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) v_mm hR4 hA4,
      h1ne, and_true, and_false, ite_true, ite_false, add_zero] at hp
    simpa [map_add, map_smul] using hp
  have hc₀ : c₀ = 0 := congrArg Prod.fst hpair
  have hc1 : c_pp = 0 := congrArg Prod.snd hpair
  have hc2 : c_pm = 0 := by
    apply hinj_pm
    have hp := map_proj4_eq_zero hRev hAnti 1 (-1) hTf
    rw [hf_eq] at hp
    simp only [map_add, map_smul,
      proj4_of_eigen 4 1 (-1) 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) hRF0 hAF0,
      proj4_sum_eigen 1 (-1) 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) v_pp hR1 hA1,
      proj4_sum_eigen 1 (-1) 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) v_pm hR2 hA2,
      proj4_sum_eigen 1 (-1) (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) v_mp hR3 hA3,
      proj4_sum_eigen 1 (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) v_mm hR4 hA4,
      h1ne, h1ne.symm, and_true, and_false, ite_true, ite_false, zero_add, add_zero, smul_zero] at hp
    simpa using hp
  have hc3 : c_mp = 0 := by
    apply hinj_mp
    have hp := map_proj4_eq_zero hRev hAnti (-1) 1 hTf
    rw [hf_eq] at hp
    simp only [map_add, map_smul,
      proj4_of_eigen 4 (-1) 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) hRF0 hAF0,
      proj4_sum_eigen (-1) 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) v_pp hR1 hA1,
      proj4_sum_eigen (-1) 1 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) v_pm hR2 hA2,
      proj4_sum_eigen (-1) 1 (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) v_mp hR3 hA3,
      proj4_sum_eigen (-1) 1 (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) v_mm hR4 hA4,
      h1ne, h1ne.symm, and_true, and_false, ite_true, ite_false, zero_add, add_zero, smul_zero] at hp
    simpa using hp
  have hc4 : c_mm = 0 := by
    apply hinj_mm
    have hp := map_proj4_eq_zero hRev hAnti (-1) (-1) hTf
    rw [hf_eq] at hp
    simp only [map_add, map_smul,
      proj4_of_eigen 4 (-1) (-1) 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) hRF0 hAF0,
      proj4_sum_eigen (-1) (-1) 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) v_pp hR1 hA1,
      proj4_sum_eigen (-1) (-1) 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) v_pm hR2 hA2,
      proj4_sum_eigen (-1) (-1) (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) v_mp hR3 hA3,
      proj4_sum_eigen (-1) (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) v_mm hR4 hA4,
      h1ne.symm, and_true, and_false, ite_true, ite_false, zero_add, add_zero, smul_zero] at hp
    simpa using hp
  rw [hf_eq, hc₀, hc1, hc2, hc3, hc4]
  simp

end IntegrableSystems.BHCC.AllMinusAllDeg
