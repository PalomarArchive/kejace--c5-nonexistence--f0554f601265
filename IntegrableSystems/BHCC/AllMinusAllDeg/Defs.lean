module

public import IntegrableSystems.Cube.Basic
public import IntegrableSystems.BHCC.Spec
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finset.Powerset

/-!
# Core definitions for the all-degree alternating background classification

Defines:
- the alternating gradient `g4 v = (-1) ^ weight v`;
- the odd elementary symmetric polynomial family `Qκ κ` on `Vertex 4` and `Qκ3 κ` on `Vertex 3`;
- the multiaffine Möbius transformation `mobiusTransform t P` expanding
  `∏ v, (1 + t X_v) * P(X_v / (1 + t X_v))`, with its exact multiaffinity, evaluation, and
  additive group law `mobiusTransform s (mobiusTransform t P) = mobiusTransform (s + t) P`;
- the universal quadratic extension ring `QuadExt R κ ≅ R[s]/(s² - κ)` used uniformly (including
  `κ = 0`) for both formal consistency of `Qκ` and the E1-edge pairing identity.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusAllDeg

open Cube MvPolynomial

/-! ## Alternating gradient and squarefree monomials -/

/-- The alternating gradient `g_v = (-1)^|v|` on `Vertex n`. -/
def altSign {n : ℕ} (R : Type*) [Ring R] (v : Vertex n) : R :=
  (-1 : R) ^ weight v

/-- Integer alternating gradient on the 4-cube. -/
abbrev g4Z (v : Vertex 4) : ℤ := altSign ℤ v

/-- Alternating gradient on the 4-cube in any ring. -/
abbrev g4 {R : Type*} [Ring R] (v : Vertex 4) : R := altSign R v

/-- Alternating gradient on the 3-cube in any ring. -/
abbrev g3 {R : Type*} [Ring R] (w : Vertex 3) : R := altSign R w

theorem altSign_sq {n : ℕ} {R : Type*} [CommRing R] (v : Vertex n) :
    altSign R v * altSign R v = 1 := by
  unfold altSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

theorem g4_top {R : Type*} [Ring R] : g4 (R := R) (fun _ ↦ true) = 1 := by
  have hw : weight (fun _ : Fin 4 ↦ true) = 4 := by decide
  norm_num [g4, altSign, hw]

theorem sum_g4 {R : Type*} [CommRing R] : ∑ v : Vertex 4, g4 (R := R) v = 0 := by
  have hZ : ∑ v : Vertex 4, g4Z v = 0 := by decide
  have h := congrArg (Int.cast : ℤ → R) hZ
  simpa [g4, g4Z, altSign] using h

/-- Squarefree monomial exponent `∑ v ∈ S, single v 1`. -/
noncomputable def sqExp {σ : Type*} (S : Finset σ) : σ →₀ ℕ :=
  ∑ v ∈ S, Finsupp.single v 1

theorem sqExp_apply {σ : Type*} [DecidableEq σ] (S : Finset σ) (v : σ) :
    sqExp S v = if v ∈ S then 1 else 0 := by
  classical
  simp [sqExp, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem sqExp_injective {σ : Type*} : Function.Injective (sqExp (σ := σ)) := by
  classical
  intro S T h
  ext v
  have hv := congrArg (fun f : σ →₀ ℕ ↦ f v) h
  simp only [sqExp_apply] at hv
  by_cases hS : v ∈ S <;> by_cases hT : v ∈ T <;> simp_all

theorem sqExp_union_of_disjoint {σ : Type*} [DecidableEq σ] {S T : Finset σ} (h : Disjoint S T) :
    sqExp (S ∪ T) = sqExp S + sqExp T := by
  simp only [sqExp, Finset.sum_union h]

theorem monomial_sqExp {σ R : Type*} [CommSemiring R] (S : Finset σ) :
    (monomial (sqExp S) (1 : R) : MvPolynomial σ R) = ∏ v ∈ S, X v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sqExp]
  | @insert a S ha ih =>
    rw [sqExp, Finset.sum_insert ha, ← sqExp, Finset.prod_insert ha, ← ih, X,
      monomial_mul_monomial, one_mul]

/-- Every multiaffine polynomial is the sum of its squarefree monomials. -/
theorem eq_sum_sqExp_of_multiaffine {σ R : Type*} [Fintype σ] [CommSemiring R]
    {P : MvPolynomial σ R} (hP : ∀ v, P.degreeOf v ≤ 1) :
    P = ∑ S : Finset σ, C (P.coeff (sqExp S)) * ∏ v ∈ S, X v := by
  classical
  ext m
  rw [coeff_sum]
  simp only [coeff_C_mul, ← monomial_sqExp, coeff_monomial]
  by_cases hm : ∀ v, m v ≤ 1
  · let S : Finset σ := Finset.univ.filter fun v ↦ m v = 1
    have hmS : m = sqExp S := by
      ext v
      rw [sqExp_apply]
      have hmv := hm v
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h1 <;> omega
    rw [Finset.sum_eq_single S]
    · simp [hmS]
    · intro T _ hTS
      have hne : sqExp T ≠ m := fun h ↦ hTS (sqExp_injective (h.trans hmS))
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ S) h
  · push Not at hm
    obtain ⟨v, hv⟩ := hm
    have hcoeff : P.coeff m = 0 := by
      by_contra hne
      have hle : m v ≤ P.degreeOf v := by
        rw [degreeOf_eq_sup]
        exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s v) (mem_support_iff.mpr hne)
      have := hP v
      omega
    rw [hcoeff]
    symm
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    have hne : sqExp S ≠ m := by
      intro h
      have := congrArg (fun f : σ →₀ ℕ ↦ f v) h
      rw [sqExp_apply] at this
      split_ifs at this <;> omega
    simp [hne]

/-- The homogeneous degree-`d` squarefree part of a polynomial. -/
noncomputable def homogSqPart {σ R : Type*} [Fintype σ] [CommSemiring R] (d : ℕ)
    (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ S ∈ (Finset.univ : Finset σ).powersetCard d, C (P.coeff (sqExp S)) * ∏ v ∈ S, X v

theorem sum_homogSqPart_of_multiaffine {σ R : Type*} [Fintype σ] [CommSemiring R]
    {P : MvPolynomial σ R} (hP : ∀ v, P.degreeOf v ≤ 1) :
    ∑ d ∈ Finset.range (Fintype.card σ + 1), homogSqPart d P = P := by
  classical
  conv_rhs => rw [eq_sum_sqExp_of_multiaffine hP]
  unfold homogSqPart
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.mem_univ, iff_true]
    exact ⟨S.card, Nat.lt_succ_of_le (Finset.card_le_univ S), rfl⟩
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    rw [Finset.mem_powersetCard] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-! ## The alternating linear polynomial and `Q_κ` -/

/-- The alternating linear polynomial `L = ∑_v (-1)^|v| X_v` on `Vertex 4`. -/
noncomputable def linPoly4 {R : Type*} [CommRing R] : MvPolynomial (Vertex 4) R :=
  ∑ v : Vertex 4, C (g4 v) * X v

/-- Degree-`j` signed elementary symmetric polynomial `e_j(((-1)^|v| X_v)_v)` on `Vertex n`. -/
noncomputable def elemSymSigned {n : ℕ} {R : Type*} [CommRing R] (j : ℕ) :
    MvPolynomial (Vertex n) R :=
  ∑ S ∈ (Finset.univ : Finset (Vertex n)).powersetCard j, ∏ v ∈ S, (C (altSign R v) * X v)

/-- The all-degree classified odd polynomial `Q_κ` on the 4-cube:
`Q_κ(X) = ∑_{r=0}^7 κ^r e_{2r+1}(((-1)^|v| X_v)_v)`. -/
noncomputable def Qκ {R : Type*} [CommRing R] (κ : R) : MvPolynomial (Vertex 4) R :=
  ∑ r ∈ Finset.range 8, C (κ ^ r) * elemSymSigned (2 * r + 1)

/-- The corresponding odd polynomial `Q_{κ,3}` on the 3-cube:
`Q_{κ,3}(Z) = ∑_{r=0}^3 κ^r e_{2r+1}(((-1)^|w| Z_w)_w)`. -/
noncomputable def Qκ3 {R : Type*} [CommRing R] (κ : R) : MvPolynomial (Vertex 3) R :=
  ∑ r ∈ Finset.range 4, C (κ ^ r) * elemSymSigned (2 * r + 1)

theorem degreeOf_prod_X_le_one {σ R : Type*} [CommRing R] (S : Finset σ) (v : σ) :
    (∏ u ∈ S, (X u : MvPolynomial σ R)).degreeOf v ≤ 1 := by
  classical
  rw [← monomial_sqExp]
  by_cases h : (1 : R) = 0
  · have : (monomial (sqExp S) (1 : R) : MvPolynomial σ R) = 0 := by rw [h, map_zero]
    rw [this, degreeOf_zero]; exact Nat.zero_le 1
  · rw [degreeOf_monomial_eq _ _ h, sqExp_apply]
    split_ifs <;> omega

theorem degreeOf_elemSymSigned_le_one {n : ℕ} {R : Type*} [CommRing R] (j : ℕ) (v : Vertex n) :
    (elemSymSigned (n := n) (R := R) j).degreeOf v ≤ 1 := by
  classical
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  have hprod : (∏ u ∈ S, (C (altSign R u) * X u : MvPolynomial (Vertex n) R)) =
      C (∏ u ∈ S, altSign R u) * ∏ u ∈ S, X u := by
    rw [Finset.prod_mul_distrib, map_prod]
  rw [hprod]
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_X_le_one S v)

theorem degreeOf_Qκ_le_one {R : Type*} [CommRing R] (κ : R) (v : Vertex 4) :
    (Qκ κ).degreeOf v ≤ 1 := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun r _ ↦ ?_)
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_elemSymSigned_le_one _ v)

/-! ## Multiaffine Möbius transformation -/

/-- Multiaffine expansion of `∏_v (1 + t X_v) * P(X_v / (1 + t X_v))`. -/
noncomputable def mobiusTransform {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (t : R) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ S : Finset σ,
    C (P.coeff (sqExp S)) * (∏ v ∈ S, X v) * (∏ v ∈ Sᶜ, (1 + C t * X v))

theorem mobiusTransform_add {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (t : R) (P Q : MvPolynomial σ R) :
    mobiusTransform t (P + Q) = mobiusTransform t P + mobiusTransform t Q := by
  unfold mobiusTransform
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul, add_mul]

theorem mobiusTransform_smul {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (t c : R) (P : MvPolynomial σ R) :
    mobiusTransform t (C c * P) = C c * mobiusTransform t P := by
  simp only [mobiusTransform, coeff_C_mul, map_mul, mul_assoc, Finset.mul_sum]

theorem mobiusTransform_zero {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    {P : MvPolynomial σ R} (hP : ∀ v, P.degreeOf v ≤ 1) :
    mobiusTransform 0 P = P := by
  simp only [mobiusTransform, map_zero, zero_mul, add_zero, Finset.prod_const_one, mul_one]
  exact (eq_sum_sqExp_of_multiaffine hP).symm

theorem degreeOf_X_le_one {σ R : Type*} [CommRing R] (u v : σ) :
    (X u : MvPolynomial σ R).degreeOf v ≤ 1 := by
  simpa using degreeOf_prod_X_le_one (R := R) ({u} : Finset σ) v

theorem degreeOf_X_of_ne {σ R : Type*} [CommRing R] {u v : σ} (h : u ≠ v) :
    (X u : MvPolynomial σ R).degreeOf v = 0 :=
  MvPolynomial.degreeOf_X_of_ne h.symm

theorem degreeOf_mobiusTransform_le_one {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (t : R) (P : MvPolynomial σ R) (v : σ) :
    (mobiusTransform t P).degreeOf v ≤ 1 := by
  classical
  have hexp : ∀ S : Finset σ,
      C (P.coeff (sqExp S)) * (∏ u ∈ S, X u) * (∏ u ∈ Sᶜ, (1 + C t * X u)) =
        ∑ T ∈ Sᶜ.powerset, C (P.coeff (sqExp S) * t ^ T.card) * ∏ u ∈ S ∪ T, X u := by
    intro S
    have hcomm : ∏ u ∈ Sᶜ, ((1 : MvPolynomial σ R) + C t * X u) =
        ∏ u ∈ Sᶜ, (C t * X u + 1) :=
      Finset.prod_congr rfl fun _ _ ↦ add_comm _ _
    rw [hcomm, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hdisj : Disjoint S T := disjoint_compl_right.mono_right (Finset.mem_powerset.mp hT)
    simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
      map_pow, map_mul, Finset.prod_union hdisj]
    ring
  unfold mobiusTransform
  rw [Finset.sum_congr rfl fun S _ ↦ hexp S]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun T _ ↦ ?_)
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_X_le_one (S ∪ T) v)

theorem coeff_mobiusTransform_sqExp {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (t : R) (P : MvPolynomial σ R) (U : Finset σ) :
    (mobiusTransform t P).coeff (sqExp U) =
      ∑ S ∈ U.powerset, P.coeff (sqExp S) * t ^ (U.card - S.card) := by
  classical
  unfold mobiusTransform
  rw [coeff_sum]
  have hterm (S : Finset σ) :
      (C (P.coeff (sqExp S)) * (∏ v ∈ S, X v) * (∏ v ∈ Sᶜ, (1 + C t * X v))).coeff (sqExp U) =
        if S ⊆ U then P.coeff (sqExp S) * t ^ (U.card - S.card) else 0 := by
    have hexp : ∏ v ∈ Sᶜ, ((1 : MvPolynomial σ R) + C t * X v) =
        ∑ T ∈ Sᶜ.powerset, C (t ^ T.card) * ∏ v ∈ T, X v := by
      have hcomm : ∏ v ∈ Sᶜ, ((1 : MvPolynomial σ R) + C t * X v) =
          ∏ v ∈ Sᶜ, (C t * X v + 1) :=
        Finset.prod_congr rfl fun _ _ ↦ add_comm _ _
      rw [hcomm, Finset.prod_add]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib,
        Finset.prod_const, map_pow]
    rw [hexp, Finset.mul_sum, coeff_sum]
    have hsub (T : Finset σ) (hT : T ∈ Sᶜ.powerset) :
        (C (P.coeff (sqExp S)) * (∏ v ∈ S, X v) * (C (t ^ T.card) * ∏ v ∈ T, X v)).coeff
          (sqExp U) =
        if S ∪ T = U then P.coeff (sqExp S) * t ^ T.card else 0 := by
      have hdisj : Disjoint S T :=
        disjoint_compl_right.mono_right (Finset.mem_powerset.mp hT)
      have hrew : C (P.coeff (sqExp S)) * (∏ v ∈ S, X v) * (C (t ^ T.card) * ∏ v ∈ T, X v) =
          C (P.coeff (sqExp S) * t ^ T.card) * ∏ v ∈ S ∪ T, X v := by
        rw [Finset.prod_union hdisj, map_mul]; ring
      rw [hrew, coeff_C_mul, ← monomial_sqExp, coeff_monomial]
      by_cases h : S ∪ T = U
      · simp [h]
      · have hne : sqExp (S ∪ T) ≠ sqExp U := fun heq ↦ h (sqExp_injective heq)
        simp [h, hne]
    rw [Finset.sum_congr rfl hsub]
    by_cases hSU : S ⊆ U
    · rw [ite_eq_left hSU, Finset.sum_eq_single (U \ S)]
      · have hu : S ∪ (U \ S) = U := Finset.union_sdiff_of_subset hSU
        rw [ite_eq_left hu, Finset.card_sdiff_of_subset hSU]
      · intro T hT hne
        have hdisj : Disjoint S T := disjoint_compl_right.mono_right (Finset.mem_powerset.mp hT)
        have : S ∪ T ≠ U := by
          intro hu
          apply hne
          rw [← hu, Finset.union_sdiff_cancel_left hdisj]
        simp [this]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_powerset]
        intro v hv
        simp only [Finset.mem_sdiff] at hv
        simp [hv.2]
    · rw [ite_eq_right hSU]
      refine Finset.sum_eq_zero fun T _ ↦ ?_
      have : S ∪ T ≠ U := fun hu ↦ hSU (hu ▸ Finset.subset_union_left)
      simp [this]
  rw [Finset.sum_congr rfl fun S _ ↦ hterm S, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S
  simp

theorem coeff_mobiusTransform_comp_sqExp {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (s t : R) (P : MvPolynomial σ R) (U : Finset σ) :
    (mobiusTransform s (mobiusTransform t P)).coeff (sqExp U) =
      (mobiusTransform (s + t) P).coeff (sqExp U) := by
  rw [coeff_mobiusTransform_sqExp, coeff_mobiusTransform_sqExp]
  have hstep : ∑ T ∈ U.powerset, (mobiusTransform t P).coeff (sqExp T) * s ^ (U.card - T.card) =
      ∑ T ∈ U.powerset, ∑ S ∈ U.powerset,
        if S ⊆ T then P.coeff (sqExp S) * t ^ (T.card - S.card) * s ^ (U.card - T.card) else 0 := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [coeff_mobiusTransform_sqExp, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.trans (Finset.mem_powerset.mp hT), h⟩, fun h ↦ h.2⟩
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSU : S ⊆ U := Finset.mem_powerset.mp hS
  rw [← Finset.sum_filter]
  have hfilt : U.powerset.filter (fun T ↦ S ⊆ T) = (U \ S).powerset.image (S ∪ ·) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hTU, hST⟩
      exact ⟨T \ S, Finset.sdiff_subset_sdiff hTU le_rfl, Finset.union_sdiff_of_subset hST⟩
    · rintro ⟨W, hW, rfl⟩
      exact ⟨Finset.union_subset hSU (hW.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  rw [hfilt, Finset.sum_image]
  · have hbin : (s + t) ^ (U.card - S.card) =
        ∑ W ∈ (U \ S).powerset, t ^ W.card * s ^ ((U \ S).card - W.card) := by
      rw [← Finset.card_sdiff_of_subset hSU, add_comm]
      have hpa := Finset.prod_add (fun _ : σ ↦ t) (fun _ : σ ↦ s) (U \ S)
      simp only [Finset.prod_const] at hpa
      rw [hpa]
      refine Finset.sum_congr rfl fun W hW ↦ ?_
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hW)]
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W hW ↦ ?_
    have hWS : Disjoint S W :=
      Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hW)
    have hcard : (S ∪ W).card = S.card + W.card := Finset.card_union_of_disjoint hWS
    have hUcard : U.card - (S ∪ W).card = (U \ S).card - W.card := by
      rw [hcard, Finset.card_sdiff_of_subset hSU]; omega
    rw [hUcard, hcard, Nat.add_sub_cancel_left]
    ring
  · intro W₁ hW₁ W₂ hW₂ heq
    have hd₁ : Disjoint S W₁ :=
      Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hW₁)
    have hd₂ : Disjoint S W₂ :=
      Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hW₂)
    have hdiff := congrArg (· \ S) heq
    rwa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] at hdiff

theorem mobiusTransform_comp {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (s t : R) (P : MvPolynomial σ R) :
    mobiusTransform s (mobiusTransform t P) = mobiusTransform (s + t) P := by
  have h1 := degreeOf_mobiusTransform_le_one s (mobiusTransform t P)
  have h2 := degreeOf_mobiusTransform_le_one (s + t) P
  rw [eq_sum_sqExp_of_multiaffine h1, eq_sum_sqExp_of_multiaffine h2]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [coeff_mobiusTransform_comp_sqExp]

/-- Evaluation identity for `mobiusTransform` in any commutative ring where `1 + t * f v` are
explicitly inverted by `inv v`. -/
theorem eval₂_mobiusTransform {σ R S : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] [CommRing S]
    (φ : R →+* S) (t : R) {P : MvPolynomial σ R} (hP : ∀ v, P.degreeOf v ≤ 1)
    (f inv : σ → S) (hinv : ∀ v, (1 + φ t * f v) * inv v = 1) :
    eval₂ φ f (mobiusTransform t P) =
      (∏ v, (1 + φ t * f v)) * eval₂ φ (fun v ↦ f v * inv v) P := by
  classical
  conv_rhs => rw [eq_sum_sqExp_of_multiaffine hP]
  simp only [mobiusTransform, eval₂_sum, eval₂_mul, eval₂_C, eval₂_prod, eval₂_X,
    eval₂_add, eval₂_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hsplit : (∏ v : σ, (1 + φ t * f v)) =
      (∏ v ∈ T, (1 + φ t * f v)) * (∏ v ∈ Tᶜ, (1 + φ t * f v)) :=
    (Finset.prod_mul_prod_compl T _).symm
  have hcancel : (∏ v ∈ T, (1 + φ t * f v)) * (∏ v ∈ T, (f v * inv v)) = ∏ v ∈ T, f v := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    calc (1 + φ t * f v) * (f v * inv v)
        = f v * ((1 + φ t * f v) * inv v) := by ring
      _ = f v * 1 := by rw [hinv v]
      _ = f v := mul_one _
  calc φ (P.coeff (sqExp T)) * (∏ v ∈ T, f v) * ∏ v ∈ Tᶜ, (1 + φ t * f v)
      = (∏ v ∈ T, (1 + φ t * f v)) * (∏ v ∈ Tᶜ, (1 + φ t * f v)) *
          (φ (P.coeff (sqExp T)) * ∏ v ∈ T, (f v * inv v)) := by
        rw [← hcancel]; ring
    _ = (∏ v : σ, (1 + φ t * f v)) * (φ (P.coeff (sqExp T)) * ∏ v ∈ T, (f v * inv v)) := by
        rw [hsplit]

theorem eval_mobiusTransform {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K]
    (t : K) {P : MvPolynomial σ K} (hP : ∀ v, P.degreeOf v ≤ 1)
    (f : σ → K) (hf : ∀ v, 1 + t * f v ≠ 0) :
    eval f (mobiusTransform t P) =
      (∏ v, (1 + t * f v)) * eval (fun v ↦ f v / (1 + t * f v)) P := by
  have h := eval₂_mobiusTransform (RingHom.id K) t hP f (fun v ↦ (1 + t * f v)⁻¹)
    (fun v ↦ mul_inv_cancel₀ (hf v))
  simpa only [eval₂_id, RingHom.id_apply, ← div_eq_mul_inv] using h

/-! ## Universal quadratic ring `R[s]/(s² - κ)` -/

/-- The commutative ring `R[s]/(s² - κ)`, represented as pairs `(a, b)` for `a + b * s`. -/
@[ext]
structure QuadExt (R : Type*) (κ : R) where
  fst : R
  snd : R

namespace QuadExt

variable {R : Type*} [CommRing R] {κ : R}

instance : Zero (QuadExt R κ) := ⟨⟨0, 0⟩⟩
instance : One (QuadExt R κ) := ⟨⟨1, 0⟩⟩
instance : Add (QuadExt R κ) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance : Neg (QuadExt R κ) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance : Sub (QuadExt R κ) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance : Mul (QuadExt R κ) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst + κ * x.snd * y.snd, x.fst * y.snd + x.snd * y.fst⟩⟩

@[simp] theorem zero_fst : (0 : QuadExt R κ).fst = 0 := rfl
@[simp] theorem zero_snd : (0 : QuadExt R κ).snd = 0 := rfl
@[simp] theorem one_fst : (1 : QuadExt R κ).fst = 1 := rfl
@[simp] theorem one_snd : (1 : QuadExt R κ).snd = 0 := rfl
@[simp] theorem add_fst (x y : QuadExt R κ) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem add_snd (x y : QuadExt R κ) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem neg_fst (x : QuadExt R κ) : (-x).fst = -x.fst := rfl
@[simp] theorem neg_snd (x : QuadExt R κ) : (-x).snd = -x.snd := rfl
@[simp] theorem sub_fst (x y : QuadExt R κ) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem sub_snd (x y : QuadExt R κ) : (x - y).snd = x.snd - y.snd := rfl
@[simp] theorem mul_fst (x y : QuadExt R κ) :
    (x * y).fst = x.fst * y.fst + κ * x.snd * y.snd := rfl
@[simp] theorem mul_snd (x y : QuadExt R κ) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := rfl

instance : CommRing (QuadExt R κ) where
  add_assoc a b c := by apply QuadExt.ext <;> simp only [add_fst, add_snd] <;> ring
  zero_add a := by apply QuadExt.ext <;> simp only [add_fst, add_snd, zero_fst, zero_snd] <;> ring
  add_zero a := by apply QuadExt.ext <;> simp only [add_fst, add_snd, zero_fst, zero_snd] <;> ring
  add_comm a b := by apply QuadExt.ext <;> simp only [add_fst, add_snd] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply QuadExt.ext <;> simp only [add_fst, add_snd, neg_fst, neg_snd, zero_fst, zero_snd] <;> ring
  sub_eq_add_neg a b := by apply QuadExt.ext <;> simp only [sub_fst, sub_snd, add_fst, add_snd, neg_fst, neg_snd] <;> ring
  mul_assoc a b c := by apply QuadExt.ext <;> simp only [mul_fst, mul_snd] <;> ring
  one_mul a := by apply QuadExt.ext <;> simp only [mul_fst, mul_snd, one_fst, one_snd] <;> ring
  mul_one a := by apply QuadExt.ext <;> simp only [mul_fst, mul_snd, one_fst, one_snd] <;> ring
  left_distrib a b c := by apply QuadExt.ext <;> simp only [mul_fst, mul_snd, add_fst, add_snd] <;> ring
  right_distrib a b c := by apply QuadExt.ext <;> simp only [mul_fst, mul_snd, add_fst, add_snd] <;> ring
  zero_mul a := by apply QuadExt.ext <;> simp only [mul_fst, mul_snd, zero_fst, zero_snd] <;> ring
  mul_zero a := by apply QuadExt.ext <;> simp only [mul_fst, mul_snd, zero_fst, zero_snd] <;> ring
  mul_comm a b := by apply QuadExt.ext <;> simp only [mul_fst, mul_snd] <;> ring

/-- Canonical embedding `R →+* QuadExt R κ`. -/
def ofR : R →+* QuadExt R κ where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' a b := by apply QuadExt.ext <;> simp
  map_zero' := rfl
  map_add' a b := by apply QuadExt.ext <;> simp

@[simp] theorem ofR_fst (r : R) : (ofR (κ := κ) r).fst = r := rfl
@[simp] theorem ofR_snd (r : R) : (ofR (κ := κ) r).snd = 0 := rfl

/-- The square-root generator `s = (0, 1)` with `s² = ofR κ`. -/
def s : QuadExt R κ := ⟨0, 1⟩

@[simp] theorem s_fst : (s (κ := κ)).fst = 0 := rfl
@[simp] theorem s_snd : (s (κ := κ)).snd = 1 := rfl

theorem s_sq : (s (κ := κ)) ^ 2 = ofR κ := by
  apply QuadExt.ext <;> simp [pow_two]

theorem s_pow_even (r : ℕ) : (s (κ := κ)) ^ (2 * r) = ofR (κ ^ r) := by
  rw [pow_mul, s_sq, map_pow]

theorem s_pow_odd (r : ℕ) : (s (κ := κ)) ^ (2 * r + 1) = ⟨0, κ ^ r⟩ := by
  rw [pow_succ, s_pow_even]
  apply QuadExt.ext <;> simp only [mul_fst, mul_snd, ofR_fst, ofR_snd, s_fst, s_snd] <;> ring

theorem sum_snd {ι : Type*} (t : Finset ι) (f : ι → QuadExt R κ) :
    (∑ i ∈ t, f i).snd = ∑ i ∈ t, (f i).snd := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, ih]

/-- Product expansion of `∏ v, (1 + s * g_v * x_v)` in `QuadExt R κ` has `snd`-part equal to
the odd elementary symmetric sum `∑_{r} κ^r e_{2r+1}((g_v x_v)_v)`. -/
theorem prod_one_add_s_snd {n : ℕ} (m : ℕ) (hm : Fintype.card (Vertex n) = 2 * m)
    (x : Vertex n → R) :
    (∏ v : Vertex n, (1 + s (κ := κ) * ofR (altSign R v * x v))).snd =
      ∑ r ∈ Finset.range m,
        κ ^ r * eval x (elemSymSigned (n := n) (2 * r + 1)) := by
  classical
  have hprod : ∏ v : Vertex n, ((1 : QuadExt R κ) + s * ofR (altSign R v * x v)) =
      ∑ j ∈ Finset.range (2 * m + 1),
        (s (κ := κ)) ^ j * ofR (eval x (elemSymSigned (n := n) j)) := by
    have hcomm : ∏ v : Vertex n, ((1 : QuadExt R κ) + s * ofR (altSign R v * x v)) =
        ∏ v : Vertex n, (s * ofR (altSign R v * x v) + 1) :=
      Finset.prod_congr rfl fun _ _ ↦ add_comm _ _
    rw [hcomm, Finset.prod_add]
    have hpart : (Finset.univ : Finset (Vertex n)).powerset =
        (Finset.range (2 * m + 1)).biUnion
          (fun j ↦ (Finset.univ : Finset (Vertex n)).powersetCard j) := by
      ext S
      simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard, true_and, true_iff]
      exact ⟨S.card, by rw [← hm]; exact Nat.lt_succ_of_le (Finset.card_le_univ S), rfl⟩
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [elemSymSigned, map_sum, map_prod, eval_mul, eval_C, eval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Finset.mem_powersetCard] at hS
      simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, hS.2]
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_powersetCard] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hprod, sum_snd]
  have hsplit : ∀ k : ℕ, ∑ j ∈ Finset.range (2 * k + 1),
        ((s (κ := κ)) ^ j * ofR (eval x (elemSymSigned (n := n) j))).snd =
      ∑ r ∈ Finset.range k,
        ((s (κ := κ)) ^ (2 * r + 1) * ofR (eval x (elemSymSigned (n := n) (2 * r + 1)))).snd := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have heven : ((s (κ := κ)) ^ (2 * (k + 1)) *
          ofR (eval x (elemSymSigned (n := n) (2 * (k + 1))))).snd = 0 := by
        rw [s_pow_even, ← map_mul]; rfl
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, heven, add_zero]
  rw [hsplit m]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [s_pow_odd]
  simp

/-- Specialized to the 4-cube: `snd` of `∏_v (1 + s g_v x_v)` is `eval x (Qκ κ)`. -/
theorem prod_one_add_s_snd_4 (x : Vertex 4 → R) :
    (∏ v : Vertex 4, (1 + s (κ := κ) * ofR (g4 v * x v))).snd = eval x (Qκ κ) := by
  have hc : Fintype.card (Vertex 4) = 2 * 8 := by decide
  rw [prod_one_add_s_snd 8 hc x]
  simp [Qκ, map_sum]

/-- Specialized to the 3-cube: `snd` of `∏_w (1 + s g_w z_w)` is `eval z (Qκ3 κ)`. -/
theorem prod_one_add_s_snd_3 (z : Vertex 3 → R) :
    (∏ w : Vertex 3, (1 + s (κ := κ) * ofR (g3 w * z w))).snd = eval z (Qκ3 κ) := by
  have hc : Fintype.card (Vertex 3) = 2 * 4 := by decide
  rw [prod_one_add_s_snd 4 hc z]
  simp [Qκ3, map_sum]

end QuadExt

end IntegrableSystems.BHCC.AllMinusAllDeg
