module

public import IntegrableSystems.BHCC.AllMinusAllDeg.Defs
public import IntegrableSystems.BHCC.AllMinusAllDeg.HarmonicSpace
public import IntegrableSystems.BHCC.AllMinusAllDeg.FormalConsistencyQ
public import IntegrableSystems.BHCC.AllMinusAllDeg.JetBridge

/-!
# Core definitions for the all-degree all-plus (`r = (1, 1, 1, 1)`) regular constant background

Defines:
- the all-plus linear polynomial `linPolyPlus`, elementary symmetric polynomials `elemSym`,
  and odd family `QPlus κ = ∑_{r=0}^7 κ^r e_{2r+1}(X)` (plus 3-cube `QPlus3 κ`);
- the sign-twist involution `signTwist` (`X v ↦ C (g4 v) * X v`) conjugating `QPlus κ` to
  `AllMinusAllDeg.Qκ κ` and `elemSym j` to `AllMinusAllDeg.elemSymSigned j`;
- `exists_series_completion_QPlus`: formal 5-cube consistency of `QPlus κ` derived directly from
  `AllMinusAllDeg.exists_series_completion_Qκ` via the 5-cube sign gauge `g5 x = (-1)^|x|`;
- `F0_deg3`: explicit `(+, +)`-invariant degree-3 generator satisfying
  `deltaStep 2 F0_deg3 = 84 • ofMvPoly 2 (elemSymSigned 2)`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg

/-! ## All-plus polynomials and the odd family `QPlus` -/

/-- The all-plus linear polynomial `L⁺ = ∑_v X_v` on `Vertex 4`. -/
noncomputable def linPolyPlus {R : Type*} [CommRing R] : MvPolynomial (Vertex 4) R :=
  ∑ v : Vertex 4, X v

/-- Degree-`j` elementary symmetric polynomial `e_j((X_v)_v)` on `Vertex n`. -/
noncomputable def elemSym {n : ℕ} {R : Type*} [CommRing R] (j : ℕ) :
    MvPolynomial (Vertex n) R :=
  ∑ S ∈ (Finset.univ : Finset (Vertex n)).powersetCard j, ∏ v ∈ S, X v

/-- The all-degree classified odd polynomial `Q⁺_κ` on the 4-cube:
`Q⁺_κ(X) = ∑_{r=0}^7 κ^r e_{2r+1}(X)`. -/
noncomputable def QPlus {R : Type*} [CommRing R] (κ : R) : MvPolynomial (Vertex 4) R :=
  ∑ r ∈ Finset.range 8, C (κ ^ r) * elemSym (2 * r + 1)

/-- The corresponding odd polynomial `Q⁺_{κ,3}` on the 3-cube. -/
noncomputable def QPlus3 {R : Type*} [CommRing R] (κ : R) : MvPolynomial (Vertex 3) R :=
  ∑ r ∈ Finset.range 4, C (κ ^ r) * elemSym (2 * r + 1)

theorem degreeOf_elemSym_le_one {n : ℕ} {R : Type*} [CommRing R] (j : ℕ) (v : Vertex n) :
    (elemSym (n := n) (R := R) j).degreeOf v ≤ 1 := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  exact degreeOf_prod_X_le_one S v

theorem degreeOf_QPlus_le_one {R : Type*} [CommRing R] (κ : R) (v : Vertex 4) :
    (QPlus κ).degreeOf v ≤ 1 := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun r _ ↦ ?_)
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_elemSym_le_one _ v)

theorem degreeOf_linPolyPlus_le_one {R : Type*} [CommRing R] (v : Vertex 4) :
    (linPolyPlus (R := R)).degreeOf v ≤ 1 := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun u _ ↦ ?_)
  exact degreeOf_X_le_one u v

theorem coeff_elemSym_sqExp {n : ℕ} {R : Type*} [CommRing R] (j : ℕ) (U : Finset (Vertex n)) :
    (elemSym (n := n) (R := R) j).coeff (sqExp U) = if U.card = j then 1 else 0 := by
  classical
  unfold elemSym
  rw [coeff_sum]
  by_cases hU : U.card = j
  · rw [ite_eq_left hU, Finset.sum_eq_single U]
    · rw [← monomial_sqExp, coeff_monomial, ite_eq_left rfl]
    · intro S _ hSU
      rw [← monomial_sqExp, coeff_monomial, ite_eq_right (fun h ↦ hSU (sqExp_injective h))]
    · intro hnot
      exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU⟩) hnot
  · rw [ite_eq_right hU]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hcard : S.card = j := (Finset.mem_powersetCard.mp hS).2
    have hne : sqExp S ≠ sqExp U := fun h ↦ hU (by rw [← sqExp_injective h, hcard])
    rw [← monomial_sqExp, coeff_monomial, ite_eq_right hne]

theorem homogSqPart_elemSym {R : Type*} [CommRing R] (d j : ℕ) :
    homogSqPart d (elemSym (n := 4) (R := R) j) = if d = j then elemSym j else 0 := by
  classical
  by_cases hdj : d = j
  · subst hdj
    rw [ite_eq_left rfl]
    unfold homogSqPart elemSym
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
    change C ((elemSym (n := 4) (R := R) d).coeff (sqExp S)) * ∏ v ∈ S, X v = ∏ v ∈ S, X v
    rw [coeff_elemSym_sqExp, ite_eq_left hcard, map_one, one_mul]
  · rw [ite_eq_right hdj]
    unfold homogSqPart
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
    rw [coeff_elemSym_sqExp, ite_eq_right (by omega), map_zero, zero_mul]

private theorem homogSqPart_sum' {σ R : Type*} [Fintype σ] [CommRing R] {ι : Type*}
    (s : Finset ι) (d : ℕ) (f : ι → MvPolynomial σ R) :
    homogSqPart d (∑ r ∈ s, f r) = ∑ r ∈ s, homogSqPart d (f r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [homogSqPart]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, homogSqPart_add, ih]

theorem homogSqPart_QPlus_zero {R : Type*} [CommRing R] (κ : R) :
    homogSqPart 0 (QPlus κ) = 0 := by
  unfold QPlus
  rw [homogSqPart_sum']
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [homogSqPart_C_mul, homogSqPart_elemSym, ite_eq_right (by omega), mul_zero]

theorem homogSqPart_QPlus_one {R : Type*} [CommRing R] (κ : R) :
    homogSqPart 1 (QPlus κ) = linPolyPlus := by
  unfold QPlus
  rw [homogSqPart_sum', Finset.sum_eq_single 0]
  · rw [homogSqPart_C_mul, homogSqPart_elemSym, ite_eq_left (by omega)]
    simp only [pow_zero, map_one, one_mul, Nat.mul_zero, Nat.zero_add]
    unfold elemSym linPolyPlus
    rw [Finset.powersetCard_one, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ ↦ by simp
  · intro r _ hr
    rw [homogSqPart_C_mul, homogSqPart_elemSym, ite_eq_right (by omega), mul_zero]
  · intro h; exact absurd (by simp) h

theorem homogSqPart_QPlus_two {R : Type*} [CommRing R] (κ : R) :
    homogSqPart 2 (QPlus κ) = 0 := by
  unfold QPlus
  rw [homogSqPart_sum']
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [homogSqPart_C_mul, homogSqPart_elemSym, ite_eq_right (by omega), mul_zero]

theorem homogSqPart_QPlus_three {R : Type*} [CommRing R] (κ : R) :
    homogSqPart 3 (QPlus κ) = C κ * elemSym 3 := by
  unfold QPlus
  rw [homogSqPart_sum', Finset.sum_eq_single 1]
  · rw [homogSqPart_C_mul, homogSqPart_elemSym, ite_eq_left (by omega)]
    simp
  · intro r _ hr
    rw [homogSqPart_C_mul, homogSqPart_elemSym, ite_eq_right (by omega), mul_zero]
  · intro h; exact absurd (by simp) h

theorem eval_zero_linPolyPlus {R : Type*} [CommRing R] :
    eval (0 : Vertex 4 → R) (linPolyPlus (R := R)) = 0 := by
  simp [linPolyPlus]

theorem eval_zero_pderiv_linPolyPlus {R : Type*} [CommRing R] (v : Vertex 4) :
    eval (0 : Vertex 4 → R) (pderiv v (linPolyPlus (R := R))) = 1 := by
  classical
  simp only [linPolyPlus, map_sum, pderiv_X]
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ huv; simp [Pi.single_eq_of_ne huv]
  · intro h; exact absurd (Finset.mem_univ v) h

theorem homogSqPart_linPolyPlus_of_ge_two {R : Type*} [CommRing R] {d : ℕ} (hd : 2 ≤ d) :
    homogSqPart d (linPolyPlus (R := R)) = 0 := by
  classical
  unfold homogSqPart
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
  have hcoeff : (linPolyPlus (R := R)).coeff (sqExp S) = 0 := by
    unfold linPolyPlus
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [X, coeff_monomial]
    have hne : Finsupp.single v 1 ≠ sqExp S := by
      intro h
      have h1 : ({v} : Finset (Vertex 4)) = S := sqExp_injective (by simpa [sqExp] using h)
      have := congrArg Finset.card h1
      simp only [Finset.card_singleton, hcard] at this
      omega
    simp [hne]
  rw [hcoeff, map_zero, zero_mul]

theorem eval_zero_QPlus {R : Type*} [CommRing R] (κ : R) :
    eval (0 : Vertex 4 → R) (QPlus κ) = 0 := by
  have h0 := homogSqPart_QPlus_zero (R := R) κ
  rw [homogSqPart_zero_deg] at h0
  exact MvPolynomial.C_injective (Vertex 4) R (h0.trans (map_zero C).symm)

theorem eval_zero_pderiv_QPlus {R : Type*} [CommRing R] (κ : R) (v : Vertex 4) :
    eval (0 : Vertex 4 → R) (pderiv v (QPlus κ)) = 1 := by
  have h1 := homogSqPart_QPlus_one (R := R) κ
  have hcoeff := congrArg (fun Q : MvPolynomial (Vertex 4) R ↦
    Q.coeff (sqExp ({v} : Finset (Vertex 4)))) h1
  rw [coeff_homogSqPart_sqExp, ite_eq_left (Finset.card_singleton v),
    ← eval_zero_pderiv_eq_coeff_single] at hcoeff
  rw [hcoeff, ← eval_zero_pderiv_eq_coeff_single, eval_zero_pderiv_linPolyPlus]

/-! ## The sign-twist involution `X_v ↦ (-1)^|v| X_v` -/

/-- The alternating sign-twist `K`-algebra automorphism `X_v ↦ (-1)^|v| X_v` on `Vertex 4`. -/
noncomputable def signTwist {R : Type*} [CommRing R] :
    MvPolynomial (Vertex 4) R →ₐ[R] MvPolynomial (Vertex 4) R :=
  aeval fun v ↦ C (g4 v) * X v

theorem signTwist_C {R : Type*} [CommRing R] (a : R) : signTwist (C a) = C a := by
  simp [signTwist]

theorem signTwist_X {R : Type*} [CommRing R] (v : Vertex 4) :
    signTwist (X v : MvPolynomial (Vertex 4) R) = C (g4 v) * X v := by
  simp [signTwist]

theorem signTwist_invol {R : Type*} [CommRing R] (P : MvPolynomial (Vertex 4) R) :
    signTwist (signTwist P) = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p v ihp =>
    rw [map_mul, map_mul, ihp, signTwist_X, map_mul, signTwist_C, signTwist_X,
      ← mul_assoc (C (g4 v)), ← map_mul, altSign_sq, map_one, one_mul]

theorem signTwist_injective {R : Type*} [CommRing R] :
    Function.Injective (signTwist (R := R)) :=
  Function.Involutive.injective signTwist_invol

theorem eval_signTwist {R : Type*} [CommRing R] (f : Vertex 4 → R)
    (P : MvPolynomial (Vertex 4) R) :
    eval f (signTwist P) = eval (fun v ↦ g4 v * f v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p v ihp => simp [map_mul, signTwist_X, ihp]

theorem eval₂_signTwist {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : Vertex 4 → S) (P : MvPolynomial (Vertex 4) R) :
    eval₂ φ f (signTwist P) = eval₂ φ (fun v ↦ φ (g4 v) * f v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [map_add, eval₂_add, ihp, ihq]
  | mul_X p v ihp => simp [map_mul, eval₂_mul, signTwist_X, ihp]

theorem signTwist_elemSym {R : Type*} [CommRing R] (j : ℕ) :
    signTwist (elemSym (n := 4) (R := R) j) = elemSymSigned j := by
  unfold elemSym elemSymSigned
  simp only [map_sum, map_prod, signTwist_X]

theorem signTwist_QPlus {R : Type*} [CommRing R] (κ : R) :
    signTwist (QPlus κ) = Qκ κ := by
  unfold QPlus Qκ
  simp only [map_sum, map_mul, signTwist_C, signTwist_elemSym]

theorem signTwist_homogSqPart {R : Type*} [CommRing R] (d : ℕ)
    (P : MvPolynomial (Vertex 4) R) :
    signTwist (homogSqPart d P) = homogSqPart d (signTwist P) := by
  classical
  have hprod : ∀ S : Finset (Vertex 4),
      signTwist (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) R)) =
        C (∏ v ∈ S, g4 v) * ∏ v ∈ S, X v := by
    intro S
    rw [map_prod]
    simp_rw [signTwist_X]
    rw [Finset.prod_mul_distrib, map_prod]
  have hcoeff : ∀ U : Finset (Vertex 4),
      (signTwist P).coeff (sqExp U) = (∏ v ∈ U, g4 v) * P.coeff (sqExp U) := by
    intro U
    induction P using MvPolynomial.induction_on generalizing U with
    | C a =>
      rw [signTwist_C, coeff_C]
      by_cases hU : (0 : Vertex 4 →₀ ℕ) = sqExp U
      · have hUe : U = ∅ := sqExp_injective (by simpa [sqExp] using hU.symm)
        subst hUe; simp [hU]
      · simp [hU]
    | add p q ihp ihq =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihp, ihq, mul_add]
    | mul_X p v ihp =>
      rw [map_mul, signTwist_X, ← mul_assoc, mul_comm (signTwist p) (C (g4 v)), mul_assoc,
        coeff_C_mul, coeff_mul_X', coeff_mul_X']
      by_cases hv : v ∈ U
      · have hsqv : sqExp U v = 1 := by simp [sqExp_apply, hv]
        have hsub : sqExp U - Finsupp.single v 1 = sqExp (U.erase v) := by
          ext u
          simp only [Finsupp.tsub_apply, sqExp_apply, Finsupp.single_apply, Finset.mem_erase]
          by_cases huv : u = v
          · subst huv; simp [hv]
          · simp [huv, Ne.symm huv]
        have hmem : v ∈ (sqExp U).support := Finsupp.mem_support_iff.mpr (by omega)
        simp only [hmem, ↓reduceIte, hsub, ihp (U.erase v), ← mul_assoc,
          ← Finset.prod_insert (Finset.notMem_erase v U), Finset.insert_erase hv]
      · have hsqv : sqExp U v = 0 := by simp [sqExp_apply, hv]
        have hmem : v ∉ (sqExp U).support := Finsupp.notMem_support_iff.mpr hsqv
        simp only [hmem, ↓reduceIte, mul_zero]
  unfold homogSqPart
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_mul, signTwist_C, hprod, hcoeff, map_mul]
  ring

theorem eval_neg_homogSqPart {R : Type*} [CommRing R] (d : ℕ)
    (P : MvPolynomial (Vertex 4) R) (f : Vertex 4 → R) :
    eval (fun v ↦ -f v) (homogSqPart d P) = (-1 : R) ^ d * eval f (homogSqPart d P) := by
  unfold homogSqPart
  simp only [eval_sum, eval_mul, eval_C, eval_prod, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
  have hneg : ∏ v ∈ S, (-f v) = (-1 : R) ^ d * ∏ v ∈ S, f v := by
    rw [← hcard, Finset.prod_neg]
  rw [hneg]; ring

theorem eval₂_neg_QPlus {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (κ : R)
    (f : Vertex 4 → S) :
    eval₂ φ (fun v ↦ -f v) (QPlus κ) = -eval₂ φ f (QPlus κ) := by
  unfold QPlus elemSym
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_prod, eval₂_X, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← mul_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hcard : T.card = 2 * r + 1 := (Finset.mem_powersetCard.mp hT).2
  rw [Finset.prod_neg, hcard, pow_add, pow_mul]
  norm_num

/-! ## Möbius transformation on low degrees for all-plus -/

/-- Exact low-degree cancellation under `mobiusTransform (-t)` when `homogSqPart 2 P = C (2 * t) * elemSym 2`. -/
theorem mobiusTransform_plus_low_degrees {K : Type*} [CommRing K]
    (t : K) {P : MvPolynomial (Vertex 4) K}
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = 1)
    (h2 : homogSqPart 2 P = C (2 * t) * elemSym 2) :
    eval 0 (mobiusTransform (-t) P) = 0 ∧
    (∀ v, eval 0 (pderiv v (mobiusTransform (-t) P)) = 1) ∧
    homogSqPart 2 (mobiusTransform (-t) P) = 0 := by
  classical
  have hc0 : P.coeff (sqExp (∅ : Finset (Vertex 4))) = 0 := by
    rw [show sqExp (∅ : Finset (Vertex 4)) = 0 by simp [sqExp], ← eval_zero_eq_coeff_zero]
    exact h0
  have hc1 : ∀ v : Vertex 4, P.coeff (sqExp ({v} : Finset (Vertex 4))) = 1 := fun v ↦ by
    rw [← eval_zero_pderiv_eq_coeff_single, hg v]
  have hc2 : ∀ (S : Finset (Vertex 4)), S.card = 2 → P.coeff (sqExp S) = 2 * t := by
    intro S hS
    have h := congrArg (fun Q : MvPolynomial (Vertex 4) K ↦ Q.coeff (sqExp S)) h2
    rw [coeff_homogSqPart_sqExp, ite_eq_left hS, coeff_C_mul, coeff_elemSym_sqExp,
      ite_eq_left hS, mul_one] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_zero_eq_coeff_zero, show (0 : Vertex 4 →₀ ℕ) = sqExp ∅ by simp [sqExp],
      coeff_mobiusTransform_sqExp]
    simp [hc0]
  · intro v
    rw [eval_zero_pderiv_eq_coeff_single, coeff_mobiusTransform_sqExp]
    have hpow : ({v} : Finset (Vertex 4)).powerset = {∅, {v}} := by
      ext S; simp [Finset.subset_singleton_iff]
    rw [hpow, Finset.sum_pair (Finset.singleton_ne_empty v).symm, hc0, hc1 v]
    simp
  · unfold homogSqPart
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have hpow : ({a, b} : Finset (Vertex 4)).powerset = {∅, {a}, {b}, {a, b}} := by
      ext T
      simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hT
        by_cases ha : a ∈ T <;> by_cases hb : b ∈ T
        · right; right; right
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hx ↦ by simpa using hT hx, fun hx ↦ by rcases hx with rfl | rfl <;> assumption⟩
        · right; left
          ext x; simp only [Finset.mem_singleton]
          exact ⟨fun hx ↦ by rcases Finset.mem_insert.mp (hT hx) with rfl | hxb
                             · rfl
                             · exact absurd (Finset.mem_singleton.mp hxb ▸ hx) hb,
                 fun hx ↦ hx ▸ ha⟩
        · right; right; left
          ext x; simp only [Finset.mem_singleton]
          exact ⟨fun hx ↦ by rcases Finset.mem_insert.mp (hT hx) with rfl | hxb
                             · exact absurd hx ha
                             · exact Finset.mem_singleton.mp hxb,
                 fun hx ↦ hx ▸ hb⟩
        · left
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx
          rcases Finset.mem_insert.mp (hT hx) with rfl | hxb
          · exact ha hx
          · exact hb (Finset.mem_singleton.mp hxb ▸ hx)
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    have hne0a : (∅ : Finset (Vertex 4)) ≠ {a} := (Finset.singleton_ne_empty a).symm
    have hne0b : (∅ : Finset (Vertex 4)) ≠ {b} := (Finset.singleton_ne_empty b).symm
    have hne0ab : (∅ : Finset (Vertex 4)) ≠ {a, b} := fun h ↦
      Finset.notMem_empty a (h ▸ Finset.mem_insert_self a {b})
    have hneab : ({a} : Finset (Vertex 4)) ≠ {b} := fun h ↦ hab (Finset.singleton_injective h)
    have hnea_ab : ({a} : Finset (Vertex 4)) ≠ {a, b} := fun h ↦ by
      have := congrArg Finset.card h; simp [Finset.card_pair hab] at this
    have hneb_ab : ({b} : Finset (Vertex 4)) ≠ {a, b} := fun h ↦ by
      have := congrArg Finset.card h; simp [Finset.card_pair hab] at this
    have hcoeff : (mobiusTransform (-t) P).coeff (sqExp ({a, b} : Finset (Vertex 4))) = 0 := by
      rw [coeff_mobiusTransform_sqExp, hpow,
        Finset.sum_insert (by simp [hne0a, hne0b, hne0ab]),
        Finset.sum_insert (by simp [hneab, hnea_ab]),
        Finset.sum_insert (by simp [hneb_ab]),
        Finset.sum_singleton, hc0, hc1 a, hc1 b, hc2 {a, b} (Finset.card_pair hab),
        Finset.card_pair hab]
      simp; ring
    rw [hcoeff, map_zero, zero_mul]

/-! ## Formal 5-cube consistency of `QPlus κ` via 5-cube sign gauge -/

/-- Alternating sign `(-1)^|x|` on `Vertex 5`. -/
abbrev g5 {R : Type*} [Ring R] (x : Vertex 5) : R := altSign R x

theorem g5_insertNth_false {R : Type*} [Ring R] (j : Fin 5) (v : Vertex 4) :
    g5 (R := R) (Fin.insertNth j false v) = g4 v := by
  have hw : weight (Fin.insertNth j false v) = weight v := by revert j v; decide
  simp [g5, g4, altSign, hw]

theorem g5_insertNth_true {R : Type*} [Ring R] (i : Fin 5) (v : Vertex 4) :
    g5 (R := R) (Fin.insertNth i true v) = -g4 v := by
  have hw : weight (Fin.insertNth i true v) = weight v + 1 := by revert i v; decide
  simp [g5, g4, altSign, hw, pow_succ]

/-- Every zero-constant-term initial power series extends to a formal 5-cube solution of `QPlus κ`. -/
theorem exists_series_completion_QPlus {K : Type*} [Field K] [CharZero K] (κ : K)
    (a : InitialData 4 (PowerSeries K))
    (ha : ∀ v, PowerSeries.constantCoeff (a v) = 0) :
    ∃ x : Vertex 5 → PowerSeries K,
      (∀ v : InitialVertex 4, x v.val = a v) ∧
      (∀ v : Vertex 5, PowerSeries.constantCoeff (x v) = 0) ∧
      (∀ (i : Fin 5) (b : Bool),
        eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) (QPlus κ) = 0) := by
  let a' : InitialData 4 (PowerSeries K) := fun v ↦ PowerSeries.C (g5 v.val) * a v
  have ha' : ∀ v, PowerSeries.constantCoeff (a' v) = 0 := fun v ↦ by
    simp [a', ha v]
  obtain ⟨x', hxi, hxc, hxf⟩ := exists_series_completion_Qκ κ a' ha'
  refine ⟨fun w ↦ PowerSeries.C (g5 w) * x' w, ?_, ?_, ?_⟩
  · intro v
    dsimp only
    rw [hxi v]
    simp only [a', ← mul_assoc, ← map_mul, altSign_sq, map_one, one_mul]
  · intro w
    simp [hxc w]
  · intro i b
    have hface := hxf i b
    rw [← signTwist_QPlus, eval₂_signTwist] at hface
    cases b
    · have hfun : (fun v ↦ PowerSeries.C (g5 (Fin.insertNth i false v)) *
            x' (Fin.insertNth i false v)) =
          (fun v ↦ PowerSeries.C (g4 v) * x' (Fin.insertNth i false v)) := by
        funext v; rw [g5_insertNth_false]
      rw [hfun]; exact hface
    · have hfun : (fun v ↦ PowerSeries.C (g5 (Fin.insertNth i true v)) *
            x' (Fin.insertNth i true v)) =
          (fun v ↦ -(PowerSeries.C (g4 v) * x' (Fin.insertNth i true v))) := by
        funext v; rw [g5_insertNth_true, map_neg, neg_mul]
      rw [hfun, eval₂_neg_QPlus, hface, neg_zero]

/-! ## Degree-3 non-harmonic generator `F0_deg3` -/

/-- Explicit `(+, +)`-invariant degree-3 vector whose image under `δ` is `84 • e_2(g X)`. -/
def F0_deg3 {R : Type*} [CommRing R] : V 3 R :=
  fun S ↦ 7 * (∑ T ∈ S.1.powersetCard 2, ∏ u ∈ T, g4 u) + 1

theorem actRev4_F0_deg3 {R : Type*} [CommRing R] : actRev4 3 (F0_deg3 (R := R)) = F0_deg3 := by
  classical
  ext S
  simp only [actRev4, actPerm, F0_deg3, LinearMap.coe_mk, AddHom.coe_mk]
  congr 2
  refine Finset.sum_bij (fun T _ ↦ T.map rev4.toEmbedding) ?_ ?_ ?_ ?_
  · intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨hsub, hcard⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, by simp [hcard]⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    have hy' := hsub hy
    obtain ⟨z, hz, hyz⟩ := Finset.mem_map.mp hy'
    simp only [Equiv.coe_toEmbedding, rev4_symm] at hyz ⊢
    have : rev4 y = z := by rw [← hyz]; exact rev4.apply_symm_apply z
    rwa [this]
  · intro T₁ _ T₂ _ heq
    ext x
    have := congrArg (rev4 x ∈ ·) heq
    simpa [Finset.mem_map] using this
  · intro U hU
    rcases Finset.mem_powersetCard.mp hU with ⟨hsub, hcard⟩
    refine ⟨U.map rev4.symm.toEmbedding, Finset.mem_powersetCard.mpr ⟨?_, by simp [hcard]⟩, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨y, hsub hy, rfl⟩
    · ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, rev4_symm]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        have : rev4 (rev4 z) = z := rev4.apply_symm_apply z
        rwa [this]
      · intro hx
        exact ⟨rev4 x, ⟨x, hx, rfl⟩, rev4.apply_symm_apply x⟩
  · intro T _
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    simp [g4_rev4]

theorem actAnti4_F0_deg3 {R : Type*} [CommRing R] : actAnti4 3 (F0_deg3 (R := R)) = F0_deg3 := by
  classical
  ext S
  simp only [actAnti4, actPerm, F0_deg3, LinearMap.coe_mk, AddHom.coe_mk]
  congr 2
  refine Finset.sum_bij (fun T _ ↦ T.map anti4.toEmbedding) ?_ ?_ ?_ ?_
  · intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨hsub, hcard⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, by simp [hcard]⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    have hy' := hsub hy
    obtain ⟨z, hz, hyz⟩ := Finset.mem_map.mp hy'
    simp only [Equiv.coe_toEmbedding, anti4_symm] at hyz ⊢
    have : anti4 y = z := by rw [← hyz]; exact anti4.apply_symm_apply z
    rwa [this]
  · intro T₁ _ T₂ _ heq
    ext x
    have := congrArg (anti4 x ∈ ·) heq
    simpa [Finset.mem_map] using this
  · intro U hU
    rcases Finset.mem_powersetCard.mp hU with ⟨hsub, hcard⟩
    refine ⟨U.map anti4.symm.toEmbedding, Finset.mem_powersetCard.mpr ⟨?_, by simp [hcard]⟩, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨y, hsub hy, rfl⟩
    · ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, anti4_symm]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        have : anti4 (anti4 z) = z := anti4.apply_symm_apply z
        rwa [this]
      · intro hx
        exact ⟨anti4 x, ⟨x, hx, rfl⟩, anti4.apply_symm_apply x⟩
  · intro T _
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    simp [g4_anti4]

theorem ofMvPoly_elemSymSigned_two {R : Type*} [CommRing R] (T : SqSet 2) :
    ofMvPoly 2 (elemSymSigned (n := 4) (R := R) 2) T = ∏ v ∈ T.1, g4 v := by
  classical
  simp only [ofMvPoly, elemSymSigned, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum]
  rw [Finset.sum_eq_single T.1]
  · rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, ← monomial_sqExp, coeff_monomial,
      ite_eq_left rfl, mul_one]
  · intro S _ hST
    rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, ← monomial_sqExp, coeff_monomial,
      ite_eq_right (fun h ↦ hST (sqExp_injective h)), mul_zero]
  · intro h
    exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.2⟩) h

theorem deltaStep_F0_deg3 {R : Type*} [CommRing R] :
    deltaStep 2 (F0_deg3 (R := R)) = (84 : R) • ofMvPoly 2 (elemSymSigned 2) := by
  classical
  ext T
  simp only [deltaStep, F0_deg3, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
    ofMvPoly_elemSymSigned_two]
  obtain ⟨x, y, hxy, hT⟩ := Finset.card_eq_two.mp T.2
  have hxs : g4 (R := R) x * g4 x = 1 := altSign_sq x
  have hys : g4 (R := R) y * g4 y = 1 := altSign_sq y
  set p : R := g4 x * g4 y
  set s : R := g4 x + g4 y
  have hprodT : ∏ u ∈ T.1, g4 (R := R) u = p := by rw [hT, Finset.prod_pair hxy]
  have hsumT : ∑ u ∈ T.1, g4 (R := R) u = s := by rw [hT, Finset.sum_pair hxy]
  have hsum_compl : ∑ v ∈ T.1ᶜ, g4 (R := R) v = -s := by
    have h := Finset.sum_add_sum_compl T.1 (fun v ↦ g4 (R := R) v)
    rw [sum_g4, hsumT] at h
    linear_combination h
  have hcard_compl : T.1ᶜ.card = 14 := by
    rw [Finset.card_compl, card_vertex4, T.2]
  have hterm : ∀ v ∈ T.1ᶜ,
      (7 * (∑ U ∈ (insert v T.1).powersetCard 2, ∏ u ∈ U, g4 (R := R) u) + 1) =
        (7 * p + 1) + 7 * s * g4 v := by
    intro v hv
    have hvT : v ∉ T.1 := Finset.mem_compl.mp hv
    have hvx : v ≠ x := fun h ↦ hvT (by rw [h, hT]; simp)
    have hvy : v ≠ y := fun h ↦ hvT (by rw [h, hT]; simp)
    have hpow : (insert v T.1).powersetCard 2 = {{x, y}, {v, x}, {v, y}} := by
      rw [hT]
      ext U
      simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, hcard⟩
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
        have ha := hsub (Finset.mem_insert_self a {b})
        have hb := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · right; left; rfl
        · right; right; rfl
        · right; left; exact Finset.pair_comm _ _
        · exact absurd rfl hab
        · left; rfl
        · right; right; exact Finset.pair_comm _ _
        · left; exact Finset.pair_comm _ _
        · exact absurd rfl hab
      · rintro (rfl | rfl | rfl)
        · exact ⟨fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto,
            Finset.card_pair hxy⟩
        · exact ⟨fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto,
            Finset.card_pair hvx⟩
        · exact ⟨fun u hu ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto,
            Finset.card_pair hvy⟩
    have hne1 : ({x, y} : Finset (Vertex 4)) ≠ {v, x} := fun h ↦ by
      have hmem : v ∈ ({x, y} : Finset (Vertex 4)) := by rw [h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hvx rfl
      · exact hvy rfl
    have hne2 : ({x, y} : Finset (Vertex 4)) ≠ {v, y} := fun h ↦ by
      have hmem : v ∈ ({x, y} : Finset (Vertex 4)) := by rw [h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hvx rfl
      · exact hvy rfl
    have hne3 : ({v, x} : Finset (Vertex 4)) ≠ {v, y} := fun h ↦ by
      have hmem : x ∈ ({v, y} : Finset (Vertex 4)) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hvx rfl
      · exact hxy rfl
    rw [hpow, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
      Finset.sum_singleton, Finset.prod_pair hxy, Finset.prod_pair hvx, Finset.prod_pair hvy]
    simp only [p, s]; ring
  have h1 : (∑ v : Vertex 4,
      if h : v ∈ T.1 then (0 : R)
      else 7 * (∑ U ∈ (insert v T.1).powersetCard 2, ∏ u ∈ U, g4 u) + 1) =
      ∑ v ∈ T.1ᶜ, ((7 * p + 1) + 7 * s * g4 v) := by
    have hfilt : (Finset.univ : Finset (Vertex 4)).filter (fun v ↦ v ∉ T.1) = T.1ᶜ := by
      ext v; simp
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ T.1
    · simp [hv]
    · simp only [hv, not_false_eq_true, ↓reduceIte, ↓reduceDIte]
      exact hterm v (Finset.mem_compl.mpr hv)
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, hcard_compl, hsum_compl,
    nsmul_eq_mul, hprodT]
  simp only [p, s]
  linear_combination -7 * hxs - 7 * hys

private noncomputable def proj4' {K : Type*} [Field K] (d : ℕ) (εR εA : K) :
    V d K →ₗ[K] V d K :=
  (4 : K)⁻¹ • (LinearMap.id + εR • actRev4 d + εA • actAnti4 d +
    (εR * εA) • (actRev4 d).comp (actAnti4 d))

open scoped Classical in
private theorem proj4'_of_eigen {K : Type*} [Field K] [CharZero K] (d : ℕ)
    (εR εA sR sA : K) (hsR : sR = 1 ∨ sR = -1) (hsA : sA = 1 ∨ sA = -1)
    (hεR : εR = 1 ∨ εR = -1) (hεA : εA = 1 ∨ εA = -1)
    {f : V d K} (hR : actRev4 d f = sR • f) (hA : actAnti4 d f = sA • f) :
    proj4' d εR εA f = if εR = sR ∧ εA = sA then f else 0 := by
  have hRA : actRev4 d (actAnti4 d f) = (sR * sA) • f := by
    rw [hA, map_smul, hR, smul_smul, mul_comm]
  have hval : proj4' d εR εA f = ((4 : K)⁻¹ * (1 + εR * sR + εA * sA + εR * εA * (sR * sA))) • f := by
    ext S
    have hRS := congrFun hR S
    have hAS := congrFun hA S
    have hRAS := congrFun hRA S
    simp only [proj4', LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.comp_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hRS hAS hRAS ⊢
    rw [hRS, hAS, hRAS]
    ring
  have hne : (1 : K) ≠ -1 := by
    intro h; have h2 : (2 : K) = 0 := by linear_combination h
    exact (by norm_num : (2 : K) ≠ 0) h2
  rw [hval]
  rcases hsR with rfl | rfl <;> rcases hsA with rfl | rfl <;>
    rcases hεR with rfl | rfl <;> rcases hεA with rfl | rfl <;>
    simp only [hne, hne.symm, and_true, and_false, ite_true, ite_false] <;>
    (ext S; simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul];
      first | (field_simp; ring) | ring)

private theorem map_proj4_eq_zero' {K : Type*} [Field K]
    {W : Type*} [AddCommGroup W] [Module K W] {d : ℕ}
    {T : V d K →ₗ[K] W}
    (hRev : ∀ f, T f = 0 → T (actRev4 d f) = 0)
    (hAnti : ∀ f, T f = 0 → T (actAnti4 d f) = 0)
    (εR εA : K) {f : V d K} (hf : T f = 0) :
    T (proj4' d εR εA f) = 0 := by
  have h1 : T (actRev4 d f) = 0 := hRev f hf
  have h2 : T (actAnti4 d f) = 0 := hAnti f hf
  have h3 : T (actRev4 d (actAnti4 d f)) = 0 := hRev _ h2
  simp only [proj4', LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.comp_apply, map_smul, map_add, hf, h1, h2, h3, smul_zero, add_zero]

open scoped Classical in
private theorem proj4_sum_eigen' {K : Type*} [Field K] [CharZero K] {d n : ℕ}
    (εR εA sR sA : K) (hsR : sR = 1 ∨ sR = -1) (hsA : sA = 1 ∨ sA = -1)
    (hεR : εR = 1 ∨ εR = -1) (hεA : εA = 1 ∨ εA = -1)
    (v : Fin n → V d K)
    (hR : ∀ k, actRev4 d (v k) = sR • v k)
    (hA : ∀ k, actAnti4 d (v k) = sA • v k)
    (c : Fin n → K) :
    proj4' d εR εA (∑ k, c k • v k) = if εR = sR ∧ εA = sA then ∑ k, c k • v k else 0 := by
  rw [map_sum]
  have hterm : ∀ k : Fin n, proj4' d εR εA (c k • v k) =
      if εR = sR ∧ εA = sA then c k • v k else 0 := by
    intro k
    rw [map_smul, proj4'_of_eigen d εR εA sR sA hsR hsA hεR hεA (hR k) (hA k)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  split_ifs <;> simp

private theorem ker_delta_four_blocks_surj' {K : Type*} [Field K] [CharZero K]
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
        apply Subtype.ext; ext S
        simp only [Submodule.coe_add, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change (∑ k, (a.1 k + b.1 k) * v_pp k S) + (∑ k, (a.2.1 k + b.2.1 k) * v_pm k S) +
            (∑ k, (a.2.2.1 k + b.2.2.1 k) * v_mp k S) + (∑ k, (a.2.2.2 k + b.2.2.2 k) * v_mm k S) =
          ((∑ k, a.1 k * v_pp k S) + (∑ k, a.2.1 k * v_pm k S) +
            (∑ k, a.2.2.1 k * v_mp k S) + (∑ k, a.2.2.2 k * v_mm k S)) +
          ((∑ k, b.1 k * v_pp k S) + (∑ k, b.2.1 k * v_pm k S) +
            (∑ k, b.2.2.1 k * v_mp k S) + (∑ k, b.2.2.2 k * v_mm k S))
        simp only [add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun r a ↦ by
        apply Subtype.ext; ext S
        simp only [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, Pi.add_apply,
          Finset.sum_apply, smul_eq_mul]
        change (∑ k, (r * a.1 k) * v_pp k S) + (∑ k, (r * a.2.1 k) * v_pm k S) +
            (∑ k, (r * a.2.2.1 k) * v_mp k S) + (∑ k, (r * a.2.2.2 k) * v_mm k S) =
          r * ((∑ k, a.1 k * v_pp k S) + (∑ k, a.2.1 k * v_pm k S) +
            (∑ k, a.2.2.1 k * v_mp k S) + (∑ k, a.2.2.2 k * v_mm k S))
        simp only [mul_assoc, ← Finset.mul_sum]; ring }
  have h1ne : (1 : K) ≠ -1 := by
    intro h; have h2 : (2 : K) = 0 := by linear_combination h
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
      have hp := map_proj4_eq_zero' hRev hAnti 1 1 hc
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        proj4_sum_eigen' 1 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) v_pp hR1 hA1,
        proj4_sum_eigen' 1 1 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) v_pm hR2 hA2,
        proj4_sum_eigen' 1 1 (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) v_mp hR3 hA3,
        proj4_sum_eigen' 1 1 (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) v_mm hR4 hA4,
        h1ne, and_true, and_false, ite_true, ite_false, add_zero] at hp
      exact hp
    have hpm0 : T (∑ k, c.2.1 k • v_pm k) = 0 := by
      have hp := map_proj4_eq_zero' hRev hAnti 1 (-1) hc
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        proj4_sum_eigen' 1 (-1) 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) v_pp hR1 hA1,
        proj4_sum_eigen' 1 (-1) 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) v_pm hR2 hA2,
        proj4_sum_eigen' 1 (-1) (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) v_mp hR3 hA3,
        proj4_sum_eigen' 1 (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) v_mm hR4 hA4,
        h1ne, h1ne.symm, and_true, and_false, ite_true, ite_false, zero_add, add_zero] at hp
      exact hp
    have hmp0 : T (∑ k, c.2.2.1 k • v_mp k) = 0 := by
      have hp := map_proj4_eq_zero' hRev hAnti (-1) 1 hc
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        proj4_sum_eigen' (-1) 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) v_pp hR1 hA1,
        proj4_sum_eigen' (-1) 1 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) v_pm hR2 hA2,
        proj4_sum_eigen' (-1) 1 (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) v_mp hR3 hA3,
        proj4_sum_eigen' (-1) 1 (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) v_mm hR4 hA4,
        h1ne, h1ne.symm, and_true, and_false, ite_true, ite_false, zero_add, add_zero] at hp
      exact hp
    have hmm0 : T (∑ k, c.2.2.2 k • v_mm k) = 0 := by
      have hp := map_proj4_eq_zero' hRev hAnti (-1) (-1) hc
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        proj4_sum_eigen' (-1) (-1) 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) v_pp hR1 hA1,
        proj4_sum_eigen' (-1) (-1) 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) v_pm hR2 hA2,
        proj4_sum_eigen' (-1) (-1) (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) v_mp hR3 hA3,
        proj4_sum_eigen' (-1) (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) v_mm hR4 hA4,
        h1ne.symm, and_true, and_false, ite_true, ite_false, zero_add, add_zero] at hp
      exact hp
    exact Prod.ext (hinj_pp (by simpa using hpp0))
      (Prod.ext (hinj_pm (by simpa using hpm0))
        (Prod.ext (hinj_mp (by simpa using hmp0)) (hinj_mm (by simpa using hmm0))))
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro c hc; exact hT_inj c (by rw [hc]; simp)
  have hfin : Module.finrank K Dom = Module.finrank K (LinearMap.ker (deltaStep d (R := K))) := by
    rw [finrank_ker_deltaStep hd]
    simp only [Dom, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]; omega
  have hΦ_surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hΦ_inj
  intro f hf
  obtain ⟨c, hc⟩ := hΦ_surj ⟨f, hf⟩
  exact ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, (congrArg Subtype.val hc).symm⟩

/-- Degree-3 four-block criterion: adding `F0_deg3` to the `(+, +)` block kills any `f : V 3 K`
with `δ f ∈ span {e_2(g X)}` and `T f = 0`. -/
theorem deg3_eq_zero_of_four_blocks {K : Type*} [Field K] [CharZero K]
    {W : Type*} [AddCommGroup W] [Module K W]
    (T : V 3 K →ₗ[K] W)
    (hRev : ∀ f, T f = 0 → T (actRev4 3 f) = 0)
    (hAnti : ∀ f, T f = 0 → T (actAnti4 3 f) = 0)
    {n_pp n_pm n_mp n_mm : ℕ}
    (v_pp : Fin n_pp → V 3 K)
    (v_pm : Fin n_pm → V 3 K)
    (v_mp : Fin n_mp → V 3 K)
    (v_mm : Fin n_mm → V 3 K)
    (hker_pp : ∀ k, v_pp k ∈ LinearMap.ker (deltaStep 2 (R := K)))
    (hker_pm : ∀ k, v_pm k ∈ LinearMap.ker (deltaStep 2 (R := K)))
    (hker_mp : ∀ k, v_mp k ∈ LinearMap.ker (deltaStep 2 (R := K)))
    (hker_mm : ∀ k, v_mm k ∈ LinearMap.ker (deltaStep 2 (R := K)))
    (hR_pp : ∀ k, actRev4 3 (v_pp k) = v_pp k)
    (hA_pp : ∀ k, actAnti4 3 (v_pp k) = v_pp k)
    (hR_pm : ∀ k, actRev4 3 (v_pm k) = v_pm k)
    (hA_pm : ∀ k, actAnti4 3 (v_pm k) = -(v_pm k))
    (hR_mp : ∀ k, actRev4 3 (v_mp k) = -(v_mp k))
    (hA_mp : ∀ k, actAnti4 3 (v_mp k) = v_mp k)
    (hR_mm : ∀ k, actRev4 3 (v_mm k) = -(v_mm k))
    (hA_mm : ∀ k, actAnti4 3 (v_mm k) = -(v_mm k))
    (hinj_pp_ext : Function.Injective fun p : K × (Fin n_pp → K) ↦
      T (p.1 • F0_deg3 + ∑ k, p.2 k • v_pp k))
    (hinj_pm : Function.Injective fun c : Fin n_pm → K ↦ T (∑ k, c k • v_pm k))
    (hinj_mp : Function.Injective fun c : Fin n_mp → K ↦ T (∑ k, c k • v_mp k))
    (hinj_mm : Function.Injective fun c : Fin n_mm → K ↦ T (∑ k, c k • v_mm k))
    (hsum : n_pp + n_pm + n_mp + n_mm = Nat.choose 16 3 - Nat.choose 16 2) :
    ∀ f : V 3 K,
      deltaStep 2 f ∈ Submodule.span K {ofMvPoly 2 (elemSymSigned 2)} →
      T f = 0 → f = 0 := by
  have hinj_pp : Function.Injective fun c : Fin n_pp → K ↦ T (∑ k, c k • v_pp k) := by
    intro c₁ c₂ h
    have hpair : ((0 : K), c₁) = (0, c₂) := hinj_pp_ext (by simpa using h)
    exact congrArg Prod.snd hpair
  intro f hspan hTf
  rw [Submodule.mem_span_singleton] at hspan
  obtain ⟨a, ha⟩ := hspan
  set c₀ : K := a / 84
  have hker_sub : f - c₀ • F0_deg3 ∈ LinearMap.ker (deltaStep 2 (R := K)) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, deltaStep_F0_deg3, smul_smul, ← ha]
    have h84 : (84 : K) ≠ 0 := by norm_num
    rw [div_mul_cancel₀ a h84, sub_self]
  obtain ⟨c_pp, c_pm, c_mp, c_mm, hf'⟩ := ker_delta_four_blocks_surj' (by omega) T hRev hAnti
    v_pp v_pm v_mp v_mm hker_pp hker_pm hker_mp hker_mm
    hR_pp hA_pp hR_pm hA_pm hR_mp hA_mp hR_mm hA_mm
    hinj_pp hinj_pm hinj_mp hinj_mm hsum (f - c₀ • F0_deg3) hker_sub
  have hf_eq : f = (c₀ • F0_deg3 + ∑ k, c_pp k • v_pp k) + (∑ k, c_pm k • v_pm k) +
      (∑ k, c_mp k • v_mp k) + (∑ k, c_mm k • v_mm k) := by
    have h := eq_add_of_sub_eq hf'; rw [h]; abel
  have h1ne : (1 : K) ≠ -1 := by
    intro h
    have h2 : (2 : K) = 0 := by linear_combination h
    exact (by norm_num : (2 : K) ≠ 0) h2
  have hRF0 : actRev4 3 (F0_deg3 (R := K)) = (1 : K) • F0_deg3 := by simp [actRev4_F0_deg3]
  have hAF0 : actAnti4 3 (F0_deg3 (R := K)) = (1 : K) • F0_deg3 := by simp [actAnti4_F0_deg3]
  have hR1 : ∀ k, actRev4 3 (v_pp k) = (1 : K) • v_pp k := fun k ↦ by simp [hR_pp k]
  have hA1 : ∀ k, actAnti4 3 (v_pp k) = (1 : K) • v_pp k := fun k ↦ by simp [hA_pp k]
  have hR2 : ∀ k, actRev4 3 (v_pm k) = (1 : K) • v_pm k := fun k ↦ by simp [hR_pm k]
  have hA2 : ∀ k, actAnti4 3 (v_pm k) = (-1 : K) • v_pm k := fun k ↦ by simp [hA_pm k]
  have hR3 : ∀ k, actRev4 3 (v_mp k) = (-1 : K) • v_mp k := fun k ↦ by simp [hR_mp k]
  have hA3 : ∀ k, actAnti4 3 (v_mp k) = (1 : K) • v_mp k := fun k ↦ by simp [hA_mp k]
  have hR4 : ∀ k, actRev4 3 (v_mm k) = (-1 : K) • v_mm k := fun k ↦ by simp [hR_mm k]
  have hA4 : ∀ k, actAnti4 3 (v_mm k) = (-1 : K) • v_mm k := fun k ↦ by simp [hA_mm k]
  have hpair : (c₀, c_pp) = (0, 0) := by
    apply hinj_pp_ext
    have hp := map_proj4_eq_zero' hRev hAnti 1 1 hTf
    rw [hf_eq] at hp
    simp only [map_add, map_smul,
      proj4'_of_eigen 3 1 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hRF0 hAF0,
      proj4_sum_eigen' 1 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) v_pp hR1 hA1,
      proj4_sum_eigen' 1 1 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) v_pm hR2 hA2,
      proj4_sum_eigen' 1 1 (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) v_mp hR3 hA3,
      proj4_sum_eigen' 1 1 (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) v_mm hR4 hA4,
      h1ne, and_true, and_false, ite_true, ite_false, add_zero] at hp
    simpa [map_add, map_smul] using hp
  have hc₀ : c₀ = 0 := congrArg Prod.fst hpair
  have hc1 : c_pp = 0 := congrArg Prod.snd hpair
  have hc2 : c_pm = 0 := by
    apply hinj_pm
    have hp := map_proj4_eq_zero' hRev hAnti 1 (-1) hTf
    rw [hf_eq] at hp
    simp only [map_add, map_smul,
      proj4'_of_eigen 3 1 (-1) 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) hRF0 hAF0,
      proj4_sum_eigen' 1 (-1) 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) v_pp hR1 hA1,
      proj4_sum_eigen' 1 (-1) 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) v_pm hR2 hA2,
      proj4_sum_eigen' 1 (-1) (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) v_mp hR3 hA3,
      proj4_sum_eigen' 1 (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) v_mm hR4 hA4,
      h1ne, h1ne.symm, and_true, and_false, ite_true, ite_false, zero_add, add_zero, smul_zero] at hp
    simpa using hp
  have hc3 : c_mp = 0 := by
    apply hinj_mp
    have hp := map_proj4_eq_zero' hRev hAnti (-1) 1 hTf
    rw [hf_eq] at hp
    simp only [map_add, map_smul,
      proj4'_of_eigen 3 (-1) 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) hRF0 hAF0,
      proj4_sum_eigen' (-1) 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) v_pp hR1 hA1,
      proj4_sum_eigen' (-1) 1 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) v_pm hR2 hA2,
      proj4_sum_eigen' (-1) 1 (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) v_mp hR3 hA3,
      proj4_sum_eigen' (-1) 1 (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) v_mm hR4 hA4,
      h1ne, h1ne.symm, and_true, and_false, ite_true, ite_false, zero_add, add_zero, smul_zero] at hp
    simpa using hp
  have hc4 : c_mm = 0 := by
    apply hinj_mm
    have hp := map_proj4_eq_zero' hRev hAnti (-1) (-1) hTf
    rw [hf_eq] at hp
    simp only [map_add, map_smul,
      proj4'_of_eigen 3 (-1) (-1) 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) hRF0 hAF0,
      proj4_sum_eigen' (-1) (-1) 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) v_pp hR1 hA1,
      proj4_sum_eigen' (-1) (-1) 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) v_pm hR2 hA2,
      proj4_sum_eigen' (-1) (-1) (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) v_mp hR3 hA3,
      proj4_sum_eigen' (-1) (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) v_mm hR4 hA4,
      h1ne.symm, and_true, and_false, ite_true, ite_false, zero_add, add_zero, smul_zero] at hp
    simpa using hp
  rw [hf_eq, hc₀, hc1, hc2, hc3, hc4]
  simp

end IntegrableSystems.BHCC.AllDegConstBg
