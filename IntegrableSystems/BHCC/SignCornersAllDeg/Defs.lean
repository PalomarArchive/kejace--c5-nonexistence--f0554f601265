module

public import IntegrableSystems.BHCC.AllDegConstBg.SignCornerE1
public import IntegrableSystems.BHCC.QuadricCert.Torus.AxisRev

/-!
# Core definitions and symmetry reductions for all 16 sign corners (`SignCornersAllDeg`)

For every sign corner `s : Fin 4 → Bool` (representing Segre parameters
`r_k = signVal (s k) = if s k then -1 else 1 ∈ {±1}` and vertex gradient
`signGrad s v = ∏_{k : v k = false} r_k`):

1. Defines coordinate reversal `sRev s := fun k ↦ s k.rev`, global sign flip
   `sNeg s := fun k ↦ !(s k)`, sign product `sProd s := ∏ k, signVal (s k)`, and mixed-corner
   predicate `sMixed s := ∃ k, s k = true` (which implies `∑ v, signGrad s v = 0`).
2. Proves low-degree properties of `linPolySign s`, `mobQuadSign s`, `elemSymSign s d`, and
   `QSign s κ`, together with `mobiusTransform_sign_low_degrees` and
   `deltaStep_elemSymSign_three` (`δ(e_3^{(s)}) = -M_2^{(s)}`).
3. Defines the unified degree-4 non-harmonic generator `F0_deg4Sign s` satisfying
   `deltaStep 3 (F0_deg4Sign s) = 60 • ofMvPoly 3 (elemSymSign s 3)` and
   `actAnti4 4 (F0_deg4Sign s) = sProd s • F0_deg4Sign s` for every mixed sign corner.
4. Proves the coordinate-reversal classification transfer `signCorner_classification_of_rev`
   (via `AxisRev.consistent5_rev`), plus the 2-block (`C₂ = ⟨anti4⟩`) and 4-block
   (`C₂ × C₂ = ⟨rev4, anti4⟩`) harmonic dimension-counting criteria.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.SignCornersAllDeg

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllDegConstBg
open IntegrableSystems.BHCC.QuadricCert.Torus

/-! ## Sign-corner operations and gradient symmetries -/

/-- Coordinate reversal on sign corners (`(r₀, r₁, r₂, r₃) ↦ (r₃, r₂, r₁, r₀)`). -/
def sRev (s : Fin 4 → Bool) : Fin 4 → Bool := fun k ↦ s k.rev

/-- Global sign flip on sign corners (`(r₀, r₁, r₂, r₃) ↦ (-r₀, -r₁, -r₂, -r₃)`). -/
def sNeg (s : Fin 4 → Bool) : Fin 4 → Bool := fun k ↦ !(s k)

/-- Product of all four sign parameters `∏ k : Fin 4, signVal (s k) ∈ {±1}`. -/
def sProd {R : Type*} [CommRing R] (s : Fin 4 → Bool) : R :=
  ∏ k : Fin 4, signVal (s k)

/-- Predicate asserting that `s` has at least one `-1` coordinate (all 15 corners other than all-plus). -/
def sMixed (s : Fin 4 → Bool) : Prop := ∃ k : Fin 4, s k = true

@[simp] theorem sRev_sRev (s : Fin 4 → Bool) : sRev (sRev s) = s := by
  funext k; simp [sRev]

@[simp] theorem sNeg_sNeg (s : Fin 4 → Bool) : sNeg (sNeg s) = s := by
  funext k; simp [sNeg]

theorem signVal_not {R : Type*} [CommRing R] (b : Bool) :
    signVal (R := R) (!b) = -signVal b := by
  cases b <;> simp

theorem sProd_mul_self {R : Type*} [CommRing R] (s : Fin 4 → Bool) :
    sProd (R := R) s * sProd s = 1 := by
  unfold sProd
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k _ ↦ signVal_mul_self (s k)

theorem sProd_eq_one_or_neg_one {R : Type*} [CommRing R] (s : Fin 4 → Bool) :
    sProd (R := R) s = 1 ∨ sProd s = -1 := by
  simp only [sProd, Fin.prod_univ_four]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> simp

theorem signGrad_rev4 {R : Type*} [CommRing R] (s : Fin 4 → Bool) (v : Vertex 4) :
    signGrad (R := R) s (rev4 v) = signGrad (sRev s) v := by
  unfold signGrad sRev
  refine Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ ?_
  have hrv : rev4 v j = v j.rev := by
    change v ⟨3 - j.val, _⟩ = v j.rev
    congr 1; ext; simp [Fin.rev]
  simp only [Fin.revPerm_apply, hrv, Fin.rev_rev]

theorem signGrad_revV4 {R : Type*} [CommRing R] (s : Fin 4 → Bool) (v : Vertex 4) :
    signGrad (R := R) s (revV4 v) = signGrad (sRev s) v := by
  have h : revV4 v = rev4 v := by
    funext j; change v j.rev = v ⟨3 - j.val, _⟩; congr 1; ext; simp [Fin.rev]
  rw [h, signGrad_rev4]

theorem signGrad_rev4V {R : Type*} [CommRing R] (s : Fin 4 → Bool) (v : Vertex 4) :
    signGrad (R := R) s (rev4V v) = signGrad (sRev s) v :=
  signGrad_rev4 s v

theorem signGrad_anti4 {R : Type*} [CommRing R] (s : Fin 4 → Bool) (v : Vertex 4) :
    signGrad (R := R) s (anti4 v) = sProd s * signGrad s v := by
  unfold signGrad sProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  change (if (!v j) = false then signVal (s j) else 1) =
    signVal (s j) * (if v j = false then signVal (s j) else 1)
  cases v j
  · simp [signVal_mul_self]
  · simp

theorem signGrad_anti4V {R : Type*} [CommRing R] (s : Fin 4 → Bool) (v : Vertex 4) :
    signGrad (R := R) s (anti4V v) = sProd s * signGrad s v :=
  signGrad_anti4 s v

theorem signGrad_sNeg {R : Type*} [CommRing R] (s : Fin 4 → Bool) (v : Vertex 4) :
    signGrad (R := R) (sNeg s) v = g4 v * signGrad s v := by
  rw [← signGrad_allTrue]
  unfold signGrad sNeg
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  cases v j <;> simp [signVal_not]

/-- Every mixed (or all-minus) sign corner has zero total gradient sum `∑ v, signGrad s v = 0`. -/
theorem sum_signGrad_eq_zero {R : Type*} [CommRing R] {s : Fin 4 → Bool} (hm : sMixed s) :
    ∑ v : Vertex 4, signGrad (R := R) s v = 0 := by
  classical
  obtain ⟨k, hk⟩ := hm
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Vertex 4))
    (fun v ↦ v k = true) (fun v ↦ signGrad (R := R) s v)).symm
  rw [hsplit]
  have hneg : ∑ v ∈ (Finset.univ : Finset (Vertex 4)).filter (fun v ↦ ¬ v k = true),
      signGrad (R := R) s v =
      -∑ v ∈ (Finset.univ : Finset (Vertex 4)).filter (fun v ↦ v k = true),
        signGrad (R := R) s v := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun v _ ↦ Function.update v k true) ?_ ?_ ?_ ?_
    · intro v _; simp
    · intro v1 hv1 v2 hv2 heq
      have h1 : v1 k = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hv1).2
      have h2 : v2 k = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hv2).2
      funext j
      by_cases hj : j = k
      · subst hj; rw [h1, h2]
      · have := congrFun heq j; simpa [hj] using this
    · intro u hu
      have huk : u k = true := (Finset.mem_filter.mp hu).2
      refine ⟨Function.update u k false, by simp, ?_⟩
      funext j
      by_cases hj : j = k
      · subst hj; simp [huk]
      · simp [hj]
    · intro v hv
      have hvk : v k = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hv).2
      unfold signGrad
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      simp only [hvk, ite_true, hk, signVal_true, Function.update_self, Bool.true_eq_false,
        ite_false, one_mul, neg_one_mul]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hneg, add_neg_cancel]

/-! ## Linear polynomial, Möbius quadric, and low-degree parts of `QSign s κ` -/

/-- The linear polynomial `L_s = ∑ v, signGrad s v · X_v` at sign corner `s`. -/
noncomputable def linPolySign {R : Type*} [CommRing R] (s : Fin 4 → Bool) :
    MvPolynomial (Vertex 4) R :=
  ∑ v : Vertex 4, C (signGrad s v) * X v

/-- The Möbius quadratic generator `M_{2,s} = ∑_{|S|=2} (∑_{v ∈ S} signGrad s v) ∏_{v ∈ S} X_v`. -/
noncomputable def mobQuadSign {R : Type*} [CommRing R] (s : Fin 4 → Bool) :
    MvPolynomial (Vertex 4) R :=
  ∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 2,
    C (∑ v ∈ S, signGrad s v) * ∏ v ∈ S, X v

theorem degreeOf_linPolySign_le_one {R : Type*} [CommRing R] (s : Fin 4 → Bool) (v : Vertex 4) :
    (linPolySign (R := R) s).degreeOf v ≤ 1 := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun u _ ↦ ?_)
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_X_le_one u v)

theorem eval_zero_linPolySign {R : Type*} [CommRing R] (s : Fin 4 → Bool) :
    eval (0 : Vertex 4 → R) (linPolySign s) = 0 := by
  simp [linPolySign]

theorem eval_zero_pderiv_linPolySign {R : Type*} [CommRing R] (s : Fin 4 → Bool) (v : Vertex 4) :
    eval (0 : Vertex 4 → R) (pderiv v (linPolySign s)) = signGrad s v := by
  classical
  simp only [linPolySign, map_sum, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
    pderiv_X, eval_mul, eval_C]
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ huv; simp [Pi.single_eq_of_ne huv]
  · intro h; exact absurd (Finset.mem_univ v) h

theorem homogSqPart_linPolySign_of_ge_two {R : Type*} [CommRing R] (s : Fin 4 → Bool)
    {d : ℕ} (hd : 2 ≤ d) :
    homogSqPart d (linPolySign (R := R) s) = 0 := by
  classical
  unfold homogSqPart
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
  have hcoeff : (linPolySign (R := R) s).coeff (sqExp S) = 0 := by
    unfold linPolySign
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [coeff_C_mul, X, coeff_monomial]
    have hne : Finsupp.single v 1 ≠ sqExp S := by
      intro h
      have h1 : ({v} : Finset (Vertex 4)) = S := sqExp_injective (by simpa [sqExp] using h)
      have := congrArg Finset.card h1
      simp only [Finset.card_singleton, hcard] at this
      omega
    simp [hne]
  rw [hcoeff, map_zero, zero_mul]

theorem coeff_mobQuadSign_sqExp {R : Type*} [CommRing R] (s : Fin 4 → Bool)
    (U : Finset (Vertex 4)) :
    (mobQuadSign (R := R) s).coeff (sqExp U) =
      if U.card = 2 then ∑ v ∈ U, signGrad s v else 0 := by
  classical
  unfold mobQuadSign
  rw [coeff_sum]
  by_cases hU : U.card = 2
  · rw [ite_eq_left hU, Finset.sum_eq_single U]
    · rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_left rfl, mul_one]
    · intro S _ hSU
      rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial,
        ite_eq_right (fun h ↦ hSU (sqExp_injective h)), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU⟩) hnot
  · rw [ite_eq_right hU]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
    have hne : sqExp S ≠ sqExp U := fun h ↦ hU (by rw [← sqExp_injective h, hcard])
    rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_right hne, mul_zero]

theorem homogSqPart_mobQuadSign {R : Type*} [CommRing R] (s : Fin 4 → Bool) :
    homogSqPart 2 (mobQuadSign (R := R) s) = mobQuadSign s := by
  unfold homogSqPart
  conv_rhs => unfold mobQuadSign
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [coeff_mobQuadSign_sqExp, ite_eq_left (Finset.mem_powersetCard.mp hS).2]

theorem coeff_elemSymSign_sqExp' {R : Type*} [CommRing R] (s : Fin 4 → Bool) (d : ℕ)
    (U : Finset (Vertex 4)) :
    (elemSymSign (R := R) s d).coeff (sqExp U) =
      if U.card = d then ∏ v ∈ U, signGrad s v else 0 := by
  classical
  unfold elemSymSign
  rw [coeff_sum]
  by_cases hU : U.card = d
  · rw [ite_eq_left hU, Finset.sum_eq_single U]
    · rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, ← monomial_sqExp, coeff_monomial,
        ite_eq_left rfl, mul_one]
    · intro S _ hSU
      rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, ← monomial_sqExp, coeff_monomial,
        ite_eq_right (fun h ↦ hSU (sqExp_injective h)), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU⟩) hnot
  · rw [ite_eq_right hU]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
    have hne : sqExp S ≠ sqExp U := fun h ↦ hU (by rw [← sqExp_injective h, hcard])
    rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, ← monomial_sqExp, coeff_monomial,
      ite_eq_right hne, mul_zero]

theorem homogSqPart_elemSymSign {R : Type*} [CommRing R] (s : Fin 4 → Bool) (d j : ℕ) :
    homogSqPart d (elemSymSign (R := R) s j) = if d = j then elemSymSign s j else 0 := by
  classical
  by_cases hdj : d = j
  · subst hdj
    rw [ite_eq_left rfl]
    unfold homogSqPart
    conv_rhs => unfold elemSymSign
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
    rw [coeff_elemSymSign_sqExp', ite_eq_left hcard, Finset.prod_mul_distrib, ← map_prod]
  · rw [ite_eq_right hdj]
    unfold homogSqPart
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
    rw [coeff_elemSymSign_sqExp', ite_eq_right (by omega), map_zero, zero_mul]

private theorem homogSqPart_sum_sign {σ R : Type*} [Fintype σ] [CommRing R] {ι : Type*}
    (t : Finset ι) (d : ℕ) (f : ι → MvPolynomial σ R) :
    homogSqPart d (∑ r ∈ t, f r) = ∑ r ∈ t, homogSqPart d (f r) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [homogSqPart]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, homogSqPart_add, ih]

theorem homogSqPart_QSign_zero {R : Type*} [CommRing R] (s : Fin 4 → Bool) (κ : R) :
    homogSqPart 0 (QSign s κ) = 0 := by
  unfold QSign
  rw [homogSqPart_sum_sign]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [homogSqPart_C_mul, homogSqPart_elemSymSign, ite_eq_right (by omega), mul_zero]

theorem homogSqPart_QSign_one {R : Type*} [CommRing R] (s : Fin 4 → Bool) (κ : R) :
    homogSqPart 1 (QSign s κ) = linPolySign s := by
  unfold QSign
  rw [homogSqPart_sum_sign, Finset.sum_eq_single 0]
  · rw [homogSqPart_C_mul, homogSqPart_elemSymSign, ite_eq_left (by omega)]
    simp only [pow_zero, map_one, one_mul, Nat.mul_zero, Nat.zero_add]
    unfold elemSymSign linPolySign
    rw [Finset.powersetCard_one, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ ↦ by simp
  · intro r _ hr
    rw [homogSqPart_C_mul, homogSqPart_elemSymSign, ite_eq_right (by omega), mul_zero]
  · intro h; exact absurd (by simp) h

theorem homogSqPart_QSign_two {R : Type*} [CommRing R] (s : Fin 4 → Bool) (κ : R) :
    homogSqPart 2 (QSign s κ) = 0 := by
  unfold QSign
  rw [homogSqPart_sum_sign]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [homogSqPart_C_mul, homogSqPart_elemSymSign, ite_eq_right (by omega), mul_zero]

theorem homogSqPart_QSign_three {R : Type*} [CommRing R] (s : Fin 4 → Bool) (κ : R) :
    homogSqPart 3 (QSign s κ) = C κ * elemSymSign s 3 := by
  unfold QSign
  rw [homogSqPart_sum_sign, Finset.sum_eq_single 1]
  · rw [homogSqPart_C_mul, homogSqPart_elemSymSign, ite_eq_left (by omega)]
    simp
  · intro r _ hr
    rw [homogSqPart_C_mul, homogSqPart_elemSymSign, ite_eq_right (by omega), mul_zero]
  · intro h; exact absurd (by simp) h

theorem eval_zero_QSign {R : Type*} [CommRing R] (s : Fin 4 → Bool) (κ : R) :
    eval (0 : Vertex 4 → R) (QSign s κ) = 0 := by
  have h0 := homogSqPart_QSign_zero (R := R) s κ
  rw [homogSqPart_zero_deg] at h0
  exact MvPolynomial.C_injective (Vertex 4) R (h0.trans (map_zero C).symm)

theorem eval_zero_pderiv_QSign {R : Type*} [CommRing R] (s : Fin 4 → Bool) (κ : R) (v : Vertex 4) :
    eval (0 : Vertex 4 → R) (pderiv v (QSign s κ)) = signGrad s v := by
  have h1 := homogSqPart_QSign_one (R := R) s κ
  have hcoeff := congrArg (fun Q : MvPolynomial (Vertex 4) R ↦
    Q.coeff (sqExp ({v} : Finset (Vertex 4)))) h1
  rw [coeff_homogSqPart_sqExp, ite_eq_left (Finset.card_singleton v),
    ← eval_zero_pderiv_eq_coeff_single] at hcoeff
  rw [hcoeff, ← eval_zero_pderiv_eq_coeff_single, eval_zero_pderiv_linPolySign]

theorem signTwist_elemSymSign {R : Type*} [CommRing R] (s : Fin 4 → Bool) (d : ℕ) :
    signTwist (elemSymSign (R := R) s d) = elemSymSign (sNeg s) d := by
  unfold elemSymSign
  simp only [map_sum, map_prod, map_mul, signTwist_C, signTwist_X]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
  rw [← mul_assoc, ← map_mul, mul_comm (signGrad s v) (g4 v), ← signGrad_sNeg]

/-! ## Möbius low-degree normalization at any sign corner `s` -/

private theorem powerset_pair {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ({a, b} : Finset α).powerset = {∅, {a}, {b}, {a, b}} := by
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

private theorem coeff_mobiusTransform_pair {R : Type*} [CommRing R] (t : R)
    (P : MvPolynomial (Vertex 4) R) {a b : Vertex 4} (hab : a ≠ b) :
    (mobiusTransform t P).coeff (sqExp ({a, b} : Finset (Vertex 4))) =
      P.coeff (sqExp ∅) * t ^ 2 +
      P.coeff (sqExp {a}) * t +
      P.coeff (sqExp {b}) * t +
      P.coeff (sqExp {a, b}) := by
  classical
  have hne0a : (∅ : Finset (Vertex 4)) ≠ {a} := (Finset.singleton_ne_empty a).symm
  have hne0b : (∅ : Finset (Vertex 4)) ≠ {b} := (Finset.singleton_ne_empty b).symm
  have hne0ab : (∅ : Finset (Vertex 4)) ≠ {a, b} := fun h ↦
    Finset.notMem_empty a (h ▸ Finset.mem_insert_self a {b})
  have hneab : ({a} : Finset (Vertex 4)) ≠ {b} := fun h ↦ hab (Finset.singleton_injective h)
  have hnea_ab : ({a} : Finset (Vertex 4)) ≠ {a, b} := fun h ↦ by
    have := congrArg Finset.card h; simp [Finset.card_pair hab] at this
  have hneb_ab : ({b} : Finset (Vertex 4)) ≠ {a, b} := fun h ↦ by
    have := congrArg Finset.card h; simp [Finset.card_pair hab] at this
  rw [coeff_mobiusTransform_sqExp, powerset_pair hab,
    Finset.sum_insert (by simp [hne0a, hne0b, hne0ab]),
    Finset.sum_insert (by simp [hneab, hnea_ab]),
    Finset.sum_insert (by simp [hneb_ab]),
    Finset.sum_singleton, Finset.card_pair hab]
  simp; ring

/-- Exact degree-2 part of `mobiusTransform t (linPolySign s)` is `C t * mobQuadSign s`. -/
theorem homogSqPart_two_mobiusTransform_linPolySign {R : Type*} [CommRing R]
    (s : Fin 4 → Bool) (t : R) :
    homogSqPart 2 (mobiusTransform t (linPolySign s)) = C t * mobQuadSign s := by
  classical
  have hc0 : (linPolySign (R := R) s).coeff (sqExp (∅ : Finset (Vertex 4))) = 0 := by
    rw [show sqExp (∅ : Finset (Vertex 4)) = 0 by simp [sqExp], ← eval_zero_eq_coeff_zero,
      eval_zero_linPolySign]
  have hc1 : ∀ v : Vertex 4, (linPolySign (R := R) s).coeff (sqExp ({v} : Finset (Vertex 4))) =
      signGrad s v := fun v ↦ by
    rw [← eval_zero_pderiv_eq_coeff_single, eval_zero_pderiv_linPolySign]
  have hc2 : ∀ (S : Finset (Vertex 4)), S.card = 2 →
      (linPolySign (R := R) s).coeff (sqExp S) = 0 := fun S hS ↦ by
    have h := congrArg (fun Q : MvPolynomial (Vertex 4) R ↦ Q.coeff (sqExp S))
      (homogSqPart_linPolySign_of_ge_two (R := R) s (d := 2) le_rfl)
    rw [coeff_homogSqPart_sqExp] at h
    simpa [hS] using h
  unfold homogSqPart mobQuadSign
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  rw [coeff_mobiusTransform_pair t (linPolySign s) hab, hc0, hc1 a, hc1 b,
    hc2 {a, b} (Finset.card_pair hab), Finset.sum_pair hab]
  simp only [zero_mul, zero_add, add_zero, ← mul_assoc, ← map_mul]
  congr 1; congr 1; ring

/-- Exact low-degree cancellation under `mobiusTransform (-t)` when
`homogSqPart 2 P = C t * mobQuadSign s`. -/
theorem mobiusTransform_sign_low_degrees {K : Type*} [CommRing K]
    (s : Fin 4 → Bool) (t : K) {P : MvPolynomial (Vertex 4) K}
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = signGrad s v)
    (h2 : homogSqPart 2 P = C t * mobQuadSign s) :
    eval 0 (mobiusTransform (-t) P) = 0 ∧
    (∀ v, eval 0 (pderiv v (mobiusTransform (-t) P)) = signGrad s v) ∧
    homogSqPart 2 (mobiusTransform (-t) P) = 0 := by
  classical
  have hc0 : P.coeff (sqExp (∅ : Finset (Vertex 4))) = 0 := by
    rw [show sqExp (∅ : Finset (Vertex 4)) = 0 by simp [sqExp], ← eval_zero_eq_coeff_zero]; exact h0
  have hc1 : ∀ v : Vertex 4, P.coeff (sqExp ({v} : Finset (Vertex 4))) = signGrad s v := fun v ↦ by
    rw [← eval_zero_pderiv_eq_coeff_single, hg v]
  have hc2 : ∀ (S : Finset (Vertex 4)), S.card = 2 →
      P.coeff (sqExp S) = t * ∑ v ∈ S, signGrad s v := fun S hS ↦ by
    have h := congrArg (fun Q : MvPolynomial (Vertex 4) K ↦ Q.coeff (sqExp S)) h2
    rw [coeff_homogSqPart_sqExp, ite_eq_left hS, coeff_C_mul, coeff_mobQuadSign_sqExp,
      ite_eq_left hS] at h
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
    have hcoeff : (mobiusTransform (-t) P).coeff (sqExp ({a, b} : Finset (Vertex 4))) = 0 := by
      rw [coeff_mobiusTransform_pair (-t) P hab, hc0, hc1 a, hc1 b,
        hc2 {a, b} (Finset.card_pair hab), Finset.sum_pair hab]
      ring
    rw [hcoeff, map_zero, zero_mul]

/-! ## Lowering `e_3^{(s)}` to `-M_2^{(s)}` and `F0_deg4Sign s` to `60 • e_3^{(s)}` -/

theorem ofMvPoly_elemSymSign {R : Type*} [CommRing R] (s : Fin 4 → Bool) (d : ℕ) (T : SqSet d) :
    ofMvPoly d (elemSymSign (R := R) s d) T = ∏ v ∈ T.1, signGrad s v := by
  simp only [ofMvPoly, LinearMap.coe_mk, AddHom.coe_mk, coeff_elemSymSign_sqExp',
    ite_eq_left T.2]

theorem ofMvPoly_mobQuadSign {R : Type*} [CommRing R] (s : Fin 4 → Bool) (T : SqSet 2) :
    ofMvPoly 2 (mobQuadSign (R := R) s) T = ∑ v ∈ T.1, signGrad s v := by
  simp only [ofMvPoly, LinearMap.coe_mk, AddHom.coe_mk, coeff_mobQuadSign_sqExp,
    ite_eq_left T.2]

/-- At every mixed sign corner `s`, `δ(e_3^{(s)}) = -M_2^{(s)}`. -/
theorem deltaStep_elemSymSign_three {R : Type*} [CommRing R] {s : Fin 4 → Bool} (hm : sMixed s) :
    deltaStep 2 (ofMvPoly 3 (elemSymSign (R := R) s 3)) = -ofMvPoly 2 (mobQuadSign s) := by
  classical
  ext T
  simp only [deltaStep, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, ofMvPoly_elemSymSign,
    ofMvPoly_mobQuadSign]
  obtain ⟨x, y, hxy, hT⟩ := Finset.card_eq_two.mp T.2
  have hxs : signGrad (R := R) s x * signGrad s x = 1 := signGrad_mul_self s x
  have hys : signGrad (R := R) s y * signGrad s y = 1 := signGrad_mul_self s y
  have hsum_compl : ∑ v ∈ T.1ᶜ, signGrad (R := R) s v = -(signGrad s x + signGrad s y) := by
    have h := Finset.sum_add_sum_compl T.1 (fun v ↦ signGrad (R := R) s v)
    rw [sum_signGrad_eq_zero hm] at h
    have hTsum : ∑ v ∈ T.1, signGrad (R := R) s v = signGrad s x + signGrad s y := by
      rw [hT, Finset.sum_pair hxy]
    rw [hTsum] at h
    linear_combination h
  have hrew : (∑ v : Vertex 4,
      if h : v ∈ T.1 then (0 : R) else ∏ u ∈ insert v T.1, signGrad s u) =
      (∏ u ∈ T.1, signGrad s u) * ∑ v ∈ T.1ᶜ, signGrad s v := by
    have hfilt : (Finset.univ : Finset (Vertex 4)).filter (fun v ↦ v ∉ T.1) = T.1ᶜ := by
      ext v; simp
    rw [Finset.mul_sum, ← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ T.1
    · simp [hv]
    · simp only [hv, not_false_eq_true, ↓reduceIte, ↓reduceDIte, Finset.prod_insert hv, mul_comm]
  rw [hrew, hsum_compl, hT, Finset.prod_pair hxy, Finset.sum_pair hxy]
  linear_combination -(signGrad s y) * hxs - (signGrad s x) * hys

/-- Unified degree-4 non-harmonic generator `F_0^{(4)}(s)` for every mixed sign corner `s`. -/
def F0_deg4Sign {R : Type*} [CommRing R] (s : Fin 4 → Bool) : V 4 R :=
  fun S ↦ (6 * (∏ v ∈ S.1, signGrad s v) + 1) * (∑ v ∈ S.1, signGrad s v)

theorem actAnti4_F0_deg4Sign {R : Type*} [CommRing R] (s : Fin 4 → Bool) :
    actAnti4 4 (F0_deg4Sign (R := R) s) = sProd (R := R) s • F0_deg4Sign s := by
  ext S
  simp only [actAnti4, actPerm, F0_deg4Sign, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.smul_apply, smul_eq_mul, Finset.prod_map, Finset.sum_map, Equiv.coe_toEmbedding, anti4_symm]
  have hprod : ∏ v ∈ S.1, signGrad (R := R) s (anti4 v) = ∏ v ∈ S.1, signGrad s v := by
    simp_rw [signGrad_anti4]
    rw [Finset.prod_mul_distrib, Finset.prod_const, S.2]
    have hp4 : sProd (R := R) s ^ 4 = 1 := by
      have hp2 := sProd_mul_self (R := R) s
      calc sProd (R := R) s ^ 4 = (sProd s * sProd s) * (sProd s * sProd s) := by ring
        _ = 1 * 1 := by rw [hp2]
        _ = 1 := one_mul 1
    rw [hp4, one_mul]
  have hsum : ∑ v ∈ S.1, signGrad (R := R) s (anti4 v) = sProd s * ∑ v ∈ S.1, signGrad s v := by
    simp_rw [signGrad_anti4]; rw [← Finset.mul_sum]
  rw [hprod, hsum]; ring

theorem actRev4_F0_deg4Sign {R : Type*} [CommRing R] {s : Fin 4 → Bool} (hrev : sRev s = s) :
    actRev4 4 (F0_deg4Sign (R := R) s) = F0_deg4Sign s := by
  ext S
  simp only [actRev4, actPerm, F0_deg4Sign, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.prod_map, Finset.sum_map, Equiv.coe_toEmbedding, rev4_symm, signGrad_rev4, hrev]

/-- At every mixed sign corner `s`, `δ(F_0^{(4)}(s)) = 60 • e_3^{(s)}`. -/
theorem deltaStep_F0_deg4Sign {R : Type*} [CommRing R] {s : Fin 4 → Bool} (hm : sMixed s) :
    deltaStep 3 (F0_deg4Sign (R := R) s) = (60 : R) • ofMvPoly 3 (elemSymSign s 3) := by
  classical
  ext T
  simp only [deltaStep, F0_deg4Sign, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
    ofMvPoly_elemSymSign]
  set p : R := ∏ u ∈ T.1, signGrad s u
  set σ : R := ∑ u ∈ T.1, signGrad s u
  have hp2 : p * p = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun u _ ↦ signGrad_mul_self s u
  have hσ2 : σ * σ = 3 + 2 * p * σ := by
    obtain ⟨x, y, z, hxy, hxz, hyz, hT⟩ := Finset.card_eq_three.mp T.2
    have hxs : signGrad (R := R) s x * signGrad s x = 1 := signGrad_mul_self s x
    have hys : signGrad (R := R) s y * signGrad s y = 1 := signGrad_mul_self s y
    have hzs : signGrad (R := R) s z * signGrad s z = 1 := signGrad_mul_self s z
    have hpeq : p = signGrad s x * signGrad s y * signGrad s z := by
      simp [p, hT, hxy, hxz, hyz, mul_assoc]
    have hseq : σ = signGrad s x + signGrad s y + signGrad s z := by
      simp [σ, hT, hxy, hxz, hyz, add_assoc]
    rw [hpeq, hseq]
    linear_combination (1 - 2 * signGrad s y * signGrad s z) * hxs +
      (1 - 2 * signGrad s x * signGrad s z) * hys +
      (1 - 2 * signGrad s x * signGrad s y) * hzs
  have hsum_compl : ∑ v ∈ T.1ᶜ, signGrad (R := R) s v = -σ := by
    have h := Finset.sum_add_sum_compl T.1 (fun v ↦ signGrad (R := R) s v)
    rw [sum_signGrad_eq_zero hm] at h
    linear_combination h
  have hcard_compl : T.1ᶜ.card = 13 := by
    rw [Finset.card_compl, card_vertex4, T.2]
  have hrew : (∑ v : Vertex 4,
      if h : v ∈ T.1 then (0 : R)
      else (6 * (∏ u ∈ insert v T.1, signGrad s u) + 1) * (∑ u ∈ insert v T.1, signGrad s u)) =
      ∑ v ∈ T.1ᶜ, ((6 * p + σ) + (6 * p * σ + 1) * signGrad s v) := by
    have h1 : (∑ v : Vertex 4,
        if h : v ∈ T.1 then (0 : R)
        else (6 * (∏ u ∈ insert v T.1, signGrad s u) + 1) * (∑ u ∈ insert v T.1, signGrad s u)) =
        ∑ v ∈ T.1ᶜ, (6 * (∏ u ∈ insert v T.1, signGrad s u) + 1) * (∑ u ∈ insert v T.1, signGrad s u) := by
      have hfilt : (Finset.univ : Finset (Vertex 4)).filter (fun v ↦ v ∉ T.1) = T.1ᶜ := by
        ext v; simp
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ T.1 <;> simp [hv]
    rw [h1]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvT : v ∉ T.1 := Finset.mem_compl.mp hv
    rw [Finset.prod_insert hvT, Finset.sum_insert hvT]
    have hgv : signGrad (R := R) s v * signGrad s v = 1 := signGrad_mul_self s v
    linear_combination 6 * p * hgv
  rw [hrew, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, hcard_compl, hsum_compl,
    nsmul_eq_mul]
  norm_num
  linear_combination -6 * p * hσ2 - 12 * σ * hp2

/-! ## Coordinate-reversal (`Fin.rev`) transfer of all-degree classification -/

private theorem rename_revV4_invol {R : Type*} [CommRing R] (P : MvPolynomial (Vertex 4) R) :
    rename revV4 (rename revV4 P) = P := by
  rw [rename_rename]
  have hcomp : revV4 ∘ revV4 = id := by funext v; exact revV4_revV4 v
  rw [hcomp, rename_id]; rfl

private theorem degreeOf_rename_revV4_le_one {R : Type*} [CommRing R]
    {P : MvPolynomial (Vertex 4) R} (hP : ∀ v, P.degreeOf v ≤ 1) (v : Vertex 4) :
    (rename revV4 P).degreeOf v ≤ 1 := by
  classical
  conv_lhs => rw [eq_sum_sqExp_of_multiaffine hP]
  rw [map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  rw [map_mul, rename_C, map_prod]
  simp_rw [rename_X]
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  have hbij : (∏ u ∈ S, (X (revV4 u) : MvPolynomial (Vertex 4) R)) =
      ∏ u ∈ S.image revV4, X u := by
    rw [Finset.prod_image]
    intro a _ b _ h
    have := congrArg revV4 h
    simpa [revV4_revV4] using this
  rw [hbij]
  exact degreeOf_prod_X_le_one _ v

private theorem pderiv_rename_revV4 {R : Type*} [CommRing R] (v : Vertex 4)
    (P : MvPolynomial (Vertex 4) R) :
    pderiv v (rename revV4 P) = rename revV4 (pderiv (revV4 v) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p u ih =>
    rw [map_mul, rename_X, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, rename_X, ih, pderiv_X, pderiv_X]
    by_cases huv : u = revV4 v
    · subst huv; simp [revV4_revV4]
    · have hne : revV4 u ≠ v := fun h ↦ huv (by rw [← revV4_revV4 u, h])
      simp [Pi.single_eq_of_ne huv, Pi.single_eq_of_ne hne]

private theorem rename_revV4_elemSymSign {R : Type*} [CommRing R] (s : Fin 4 → Bool) (d : ℕ) :
    rename revV4 (elemSymSign (R := R) s d) = elemSymSign (sRev s) d := by
  classical
  unfold elemSymSign
  rw [map_sum]
  refine Finset.sum_bij (fun S _ ↦ S.image revV4) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hS
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by
      have := congrArg revV4 h; simpa [revV4_revV4] using this), hcard]
  · intro S1 _ S2 _ heq
    ext v
    have := congrArg (revV4 v ∈ ·) heq
    simp only [Finset.mem_image] at this
    constructor
    · intro hv
      obtain ⟨u, hu, huv⟩ := this.mp ⟨v, hv, rfl⟩
      have : u = v := by have := congrArg revV4 huv; simpa [revV4_revV4] using this
      rwa [← this]
    · intro hv
      obtain ⟨u, hu, huv⟩ := this.mpr ⟨v, hv, rfl⟩
      have : u = v := by have := congrArg revV4 huv; simpa [revV4_revV4] using this
      rwa [← this]
  · intro T hT
    obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hT
    refine ⟨T.image revV4, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun a b h ↦ by
        have := congrArg revV4 h; simpa [revV4_revV4] using this), hcard]
    · ext v; simp only [Finset.mem_image]
      exact ⟨by rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩; simpa [revV4_revV4] using hw,
             fun hv ↦ ⟨revV4 v, ⟨v, hv, rfl⟩, revV4_revV4 v⟩⟩
  · intro S _
    rw [map_prod, Finset.prod_image (fun a _ b _ h ↦ by
      have := congrArg revV4 h; simpa [revV4_revV4] using this)]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [map_mul, rename_C, rename_X, ← signGrad_revV4, revV4_revV4]

private theorem rename_revV4_QSign {R : Type*} [CommRing R] (s : Fin 4 → Bool) (κ : R) :
    rename revV4 (QSign s κ) = QSign (sRev s) κ := by
  unfold QSign
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, rename_C, rename_revV4_elemSymSign]

private theorem rename_revV4_mobiusTransform {R : Type*} [CommRing R] (t : R)
    (P : MvPolynomial (Vertex 4) R) :
    rename revV4 (mobiusTransform t P) = mobiusTransform t (rename revV4 P) := by
  classical
  have hinj : Function.Injective revV4 := fun a b h ↦ by
    have := congrArg revV4 h; simpa [revV4_revV4] using this
  have hcoeff : ∀ S : Finset (Vertex 4),
      (rename revV4 P).coeff (sqExp (S.image revV4)) = P.coeff (sqExp S) := by
    intro S
    have heq : sqExp (S.image revV4) = Finsupp.mapDomain revV4 (sqExp S) := by
      unfold sqExp
      rw [Finsupp.mapDomain_finsetSum, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
      refine Finset.sum_congr rfl fun v _ ↦ by rw [Finsupp.mapDomain_single]
    rw [heq]
    exact MvPolynomial.coeff_rename_mapDomain revV4 hinj P (sqExp S)
  unfold mobiusTransform
  rw [map_sum]
  refine Finset.sum_bij (fun S _ ↦ S.image revV4) (fun _ _ ↦ Finset.mem_univ _)
    (fun S1 _ S2 _ heq ↦ by
      ext v; have := congrArg (revV4 v ∈ ·) heq; simp only [Finset.mem_image] at this
      exact ⟨fun hv ↦ by obtain ⟨u, hu, huv⟩ := this.mp ⟨v, hv, rfl⟩; rwa [← hinj huv],
             fun hv ↦ by obtain ⟨u, hu, huv⟩ := this.mpr ⟨v, hv, rfl⟩; rwa [← hinj huv]⟩)
    (fun T _ ↦ ⟨T.image revV4, Finset.mem_univ _, by
      ext v; simp only [Finset.mem_image]
      exact ⟨by rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩; simpa [revV4_revV4] using hw,
             fun hv ↦ ⟨revV4 v, ⟨v, hv, rfl⟩, revV4_revV4 v⟩⟩⟩)
    (fun S _ ↦ ?_)
  rw [map_mul, map_mul, rename_C, hcoeff S, map_prod, map_prod]
  simp_rw [map_add, map_one, map_mul, rename_C, rename_X]
  congr 1
  · congr 1
    rw [Finset.prod_image (fun a _ b _ h ↦ hinj h)]
  · have hcompl : (S.image revV4)ᶜ = Sᶜ.image revV4 := by
      ext v; simp only [Finset.mem_compl, Finset.mem_image]
      constructor
      · intro hv
        refine ⟨revV4 v, fun hmem ↦ hv ⟨revV4 v, hmem, revV4_revV4 v⟩, revV4_revV4 v⟩
      · rintro ⟨u, hu, rfl⟩ ⟨w, hw, hwu⟩
        exact hu (hinj hwu ▸ hw)
    rw [hcompl, Finset.prod_image (fun a _ b _ h ↦ hinj h)]

/-- **Coordinate-reversal classification transfer:** all-degree classification at `sRev s`
transfers unconditionally to `s`. -/
theorem signCorner_classification_of_rev {K : Type*} [Field K] [CharZero K]
    (s : Fin 4 → Bool)
    (hrev : ∀ (P' : MvPolynomial (Vertex 4) K),
      (∀ v, P'.degreeOf v ≤ 1) → Consistent5 (polyFn P') → eval 0 P' = 0 →
      (∀ v, eval 0 (pderiv v P') = signGrad (sRev s) v) →
      ∃ t κ : K, P' = mobiusTransform t (QSign (sRev s) κ))
    {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc5 : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = signGrad s v) :
    ∃ t κ : K, P = mobiusTransform t (QSign s κ) := by
  let P' : MvPolynomial (Vertex 4) K := rename revV4 P
  have hP'_ma : ∀ v, P'.degreeOf v ≤ 1 := degreeOf_rename_revV4_le_one hP
  have hP'_eval : polyFn P' = fun f ↦ polyFn P (fun v ↦ f (revV4 v)) := by
    funext f; simp [P', polyFn, eval_rename, Function.comp_def]
  have hP'_c5 : Consistent5 (polyFn P') := by
    rw [hP'_eval]; exact consistent5_rev hc5
  have hP'_0 : eval 0 P' = 0 := by
    change polyFn P' 0 = 0; rw [hP'_eval]; exact h0
  have hP'_g : ∀ v, eval 0 (pderiv v P') = signGrad (sRev s) v := by
    intro v
    rw [pderiv_rename_revV4, eval_rename]
    change eval 0 (pderiv (revV4 v) P) = _
    rw [hg (revV4 v), signGrad_revV4]
  obtain ⟨t, κ, hP'_eq⟩ := hrev P' hP'_ma hP'_c5 hP'_0 hP'_g
  refine ⟨t, κ, ?_⟩
  have hren := congrArg (rename revV4) hP'_eq
  rw [show rename revV4 P' = P from rename_revV4_invol P,
    rename_revV4_mobiusTransform, rename_revV4_QSign, sRev_sRev] at hren
  exact hren

/-! ## Two-block (`C₂ = ⟨anti4⟩`) harmonic dimension-counting criteria -/

private noncomputable def proj2 {K : Type*} [Field K] (d : ℕ) (εA : K) :
    V d K →ₗ[K] V d K :=
  (2 : K)⁻¹ • (LinearMap.id + εA • actAnti4 d)

open scoped Classical in
private theorem proj2_of_eigen {K : Type*} [Field K] [CharZero K] (d : ℕ)
    (εA sA : K) (hsA : sA = 1 ∨ sA = -1) (hεA : εA = 1 ∨ εA = -1)
    {f : V d K} (hA : actAnti4 d f = sA • f) :
    proj2 d εA f = if εA = sA then f else 0 := by
  have hcalc : proj2 d εA f = ((2 : K)⁻¹ * (1 + εA * sA)) • f := by
    simp only [proj2, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
    rw [hA]; ext S; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hcalc]
  have h2 : (2 : K) ≠ 0 := by norm_num
  have hne : (1 : K) ≠ -1 := by intro h; apply h2; linear_combination h
  rcases hεA with rfl | rfl <;> rcases hsA with rfl | rfl
  · simp only [ite_true]
    have : (2 : K)⁻¹ * (1 + 1 * 1) = 1 := by field_simp; ring
    rw [this, one_smul]
  · simp only [hne, ite_false]
    have : (2 : K)⁻¹ * (1 + 1 * -1) = 0 := by ring
    rw [this, zero_smul]
  · simp only [hne.symm, ite_false]
    have : (2 : K)⁻¹ * (1 + -1 * 1) = 0 := by ring
    rw [this, zero_smul]
  · simp only [ite_true]
    have : (2 : K)⁻¹ * (1 + -1 * -1) = 1 := by field_simp; ring
    rw [this, one_smul]

private theorem map_proj2_eq_zero {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
    {d : ℕ} {T : V d K →ₗ[K] W}
    (hAnti : ∀ f, T f = 0 → T (actAnti4 d f) = 0)
    (εA : K) {f : V d K} (hf : T f = 0) :
    T (proj2 d εA f) = 0 := by
  have h1 : T (actAnti4 d f) = 0 := hAnti f hf
  simp only [proj2, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    map_smul, map_add, hf, h1, smul_zero, add_zero]

open scoped Classical in
private theorem proj2_sum_eigen {K : Type*} [Field K] [CharZero K] {d n : ℕ}
    (εA sA : K) (hsA : sA = 1 ∨ sA = -1) (hεA : εA = 1 ∨ εA = -1)
    (v : Fin n → V d K)
    (hA : ∀ k, actAnti4 d (v k) = sA • v k)
    (c : Fin n → K) :
    proj2 d εA (∑ k, c k • v k) = if εA = sA then ∑ k, c k • v k else 0 := by
  rw [map_sum]
  have hterm : ∀ k : Fin n, proj2 d εA (c k • v k) = if εA = sA then c k • v k else 0 := fun k ↦ by
    rw [map_smul, proj2_of_eigen d εA sA hsA hεA (hA k)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  split_ifs <;> simp

private theorem ker_delta_two_blocks_surj {K : Type*} [Field K] [CharZero K]
    {W : Type*} [AddCommGroup W] [Module K W]
    {d : ℕ} (hd : d < 8)
    (T : V (d + 1) K →ₗ[K] W)
    (hAnti : ∀ f, T f = 0 → T (actAnti4 (d + 1) f) = 0)
    {n_p n_m : ℕ}
    (v_p : Fin n_p → V (d + 1) K)
    (v_m : Fin n_m → V (d + 1) K)
    (hker_p : ∀ k, v_p k ∈ LinearMap.ker (deltaStep d (R := K)))
    (hker_m : ∀ k, v_m k ∈ LinearMap.ker (deltaStep d (R := K)))
    (hA_p : ∀ k, actAnti4 (d + 1) (v_p k) = v_p k)
    (hA_m : ∀ k, actAnti4 (d + 1) (v_m k) = -(v_m k))
    (hinj_p : Function.Injective fun c : Fin n_p → K ↦ T (∑ k, c k • v_p k))
    (hinj_m : Function.Injective fun c : Fin n_m → K ↦ T (∑ k, c k • v_m k))
    (hsum : n_p + n_m = Nat.choose 16 (d + 1) - Nat.choose 16 d) :
    ∀ f ∈ LinearMap.ker (deltaStep d (R := K)),
      ∃ (c_p : Fin n_p → K) (c_m : Fin n_m → K),
        f = (∑ k, c_p k • v_p k) + (∑ k, c_m k • v_m k) := by
  let Dom := (Fin n_p → K) × (Fin n_m → K)
  let Φ : Dom →ₗ[K] LinearMap.ker (deltaStep d (R := K)) :=
    { toFun := fun c ↦
        ⟨(∑ k, c.1 k • v_p k) + (∑ k, c.2 k • v_m k),
          Submodule.add_mem _
            (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hker_p k))
            (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hker_m k))⟩
      map_add' := fun a b ↦ by
        apply Subtype.ext; ext S
        simp only [Submodule.coe_add, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change (∑ k, (a.1 k + b.1 k) * v_p k S) + (∑ k, (a.2 k + b.2 k) * v_m k S) =
          ((∑ k, a.1 k * v_p k S) + (∑ k, a.2 k * v_m k S)) +
          ((∑ k, b.1 k * v_p k S) + (∑ k, b.2 k * v_m k S))
        simp only [add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun r a ↦ by
        apply Subtype.ext; ext S
        simp only [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, Pi.add_apply,
          Finset.sum_apply, smul_eq_mul]
        change (∑ k, (r * a.1 k) * v_p k S) + (∑ k, (r * a.2 k) * v_m k S) =
          r * ((∑ k, a.1 k * v_p k S) + (∑ k, a.2 k * v_m k S))
        simp only [mul_assoc, ← Finset.mul_sum]; ring }
  have h1ne : (1 : K) ≠ -1 := by
    intro h; have h2 : (2 : K) = 0 := by linear_combination h
    exact (by norm_num : (2 : K) ≠ 0) h2
  have hT_inj : ∀ c : Dom, T (Φ c).1 = 0 → c = 0 := by
    intro c hc
    have hA1 : ∀ k, actAnti4 (d + 1) (v_p k) = (1 : K) • v_p k := fun k ↦ by simp [hA_p k]
    have hA2 : ∀ k, actAnti4 (d + 1) (v_m k) = (-1 : K) • v_m k := fun k ↦ by simp [hA_m k]
    have hp0 : T (∑ k, c.1 k • v_p k) = 0 := by
      have hp := map_proj2_eq_zero hAnti 1 hc
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        proj2_sum_eigen 1 1 (Or.inl rfl) (Or.inl rfl) v_p hA1,
        proj2_sum_eigen 1 (-1) (Or.inr rfl) (Or.inl rfl) v_m hA2,
        h1ne, ite_true, ite_false, add_zero] at hp
      exact hp
    have hm0 : T (∑ k, c.2 k • v_m k) = 0 := by
      have hp := map_proj2_eq_zero hAnti (-1) hc
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        proj2_sum_eigen (-1) 1 (Or.inl rfl) (Or.inr rfl) v_p hA1,
        proj2_sum_eigen (-1) (-1) (Or.inr rfl) (Or.inr rfl) v_m hA2,
        h1ne.symm, ite_true, ite_false, zero_add] at hp
      exact hp
    exact Prod.ext (hinj_p (by simpa using hp0)) (hinj_m (by simpa using hm0))
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc; exact hT_inj c (by rw [hc]; simp)
  have hfin : Module.finrank K Dom = Module.finrank K (LinearMap.ker (deltaStep d (R := K))) := by
    rw [finrank_ker_deltaStep hd]
    simp only [Dom, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
    omega
  have hΦ_surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hΦ_inj
  intro f hf
  obtain ⟨c, hc⟩ := hΦ_surj ⟨f, hf⟩
  exact ⟨c.1, c.2, (congrArg Subtype.val hc).symm⟩

/-- Two-block (`C₂ = ⟨anti4⟩`) dimension-counting criterion for `ker (deltaStep d)` (`d < 8`). -/
theorem ker_delta_eq_zero_of_two_blocks {K : Type*} [Field K] [CharZero K]
    {W : Type*} [AddCommGroup W] [Module K W]
    {d : ℕ} (hd : d < 8)
    (T : V (d + 1) K →ₗ[K] W)
    (hAnti : ∀ f, T f = 0 → T (actAnti4 (d + 1) f) = 0)
    {n_p n_m : ℕ}
    (v_p : Fin n_p → V (d + 1) K)
    (v_m : Fin n_m → V (d + 1) K)
    (hker_p : ∀ k, v_p k ∈ LinearMap.ker (deltaStep d (R := K)))
    (hker_m : ∀ k, v_m k ∈ LinearMap.ker (deltaStep d (R := K)))
    (hA_p : ∀ k, actAnti4 (d + 1) (v_p k) = v_p k)
    (hA_m : ∀ k, actAnti4 (d + 1) (v_m k) = -(v_m k))
    (hinj_p : Function.Injective fun c : Fin n_p → K ↦ T (∑ k, c k • v_p k))
    (hinj_m : Function.Injective fun c : Fin n_m → K ↦ T (∑ k, c k • v_m k))
    (hsum : n_p + n_m = Nat.choose 16 (d + 1) - Nat.choose 16 d) :
    ∀ f ∈ LinearMap.ker (deltaStep d (R := K)), T f = 0 → f = 0 := by
  intro f hf hTf
  obtain ⟨c_p, c_m, hf_eq⟩ := ker_delta_two_blocks_surj hd T hAnti v_p v_m hker_p hker_m
    hA_p hA_m hinj_p hinj_m hsum f hf
  have h1ne : (1 : K) ≠ -1 := by
    intro h; have h2 : (2 : K) = 0 := by linear_combination h
    exact (by norm_num : (2 : K) ≠ 0) h2
  have hA1 : ∀ k, actAnti4 (d + 1) (v_p k) = (1 : K) • v_p k := fun k ↦ by simp [hA_p k]
  have hA2 : ∀ k, actAnti4 (d + 1) (v_m k) = (-1 : K) • v_m k := fun k ↦ by simp [hA_m k]
  have hc1 : c_p = 0 := by
    apply hinj_p
    have hp := map_proj2_eq_zero hAnti 1 hTf
    rw [hf_eq] at hp
    simp only [map_add,
      proj2_sum_eigen 1 1 (Or.inl rfl) (Or.inl rfl) v_p hA1,
      proj2_sum_eigen 1 (-1) (Or.inr rfl) (Or.inl rfl) v_m hA2,
      h1ne, ite_true, ite_false, add_zero] at hp
    simpa using hp
  have hc2 : c_m = 0 := by
    apply hinj_m
    have hp := map_proj2_eq_zero hAnti (-1) hTf
    rw [hf_eq] at hp
    simp only [map_add,
      proj2_sum_eigen (-1) 1 (Or.inl rfl) (Or.inr rfl) v_p hA1,
      proj2_sum_eigen (-1) (-1) (Or.inr rfl) (Or.inr rfl) v_m hA2,
      h1ne.symm, ite_true, ite_false, zero_add] at hp
    simpa using hp
  rw [hf_eq, hc1, hc2]; simp

/-- Degree-4 two-block criterion when `sProd s = 1` (`F0_deg4Sign s` lies in the `anti4 = +1` block). -/
theorem deg4_eq_zero_of_two_blocks_pos {K : Type*} [Field K] [CharZero K]
    {W : Type*} [AddCommGroup W] [Module K W]
    {s : Fin 4 → Bool} (hm : sMixed s) (hsP : sProd (R := K) s = 1)
    (T : V 4 K →ₗ[K] W)
    (hAnti : ∀ f, T f = 0 → T (actAnti4 4 f) = 0)
    {n_p n_m : ℕ}
    (v_p : Fin n_p → V 4 K)
    (v_m : Fin n_m → V 4 K)
    (hker_p : ∀ k, v_p k ∈ LinearMap.ker (deltaStep 3 (R := K)))
    (hker_m : ∀ k, v_m k ∈ LinearMap.ker (deltaStep 3 (R := K)))
    (hA_p : ∀ k, actAnti4 4 (v_p k) = v_p k)
    (hA_m : ∀ k, actAnti4 4 (v_m k) = -(v_m k))
    (hinj_p_ext : Function.Injective fun p : K × (Fin n_p → K) ↦
      T (p.1 • F0_deg4Sign s + ∑ k, p.2 k • v_p k))
    (hinj_m : Function.Injective fun c : Fin n_m → K ↦ T (∑ k, c k • v_m k))
    (hsum : n_p + n_m = Nat.choose 16 4 - Nat.choose 16 3) :
    ∀ f : V 4 K,
      deltaStep 3 f ∈ Submodule.span K {ofMvPoly 3 (elemSymSign s 3)} →
      T f = 0 → f = 0 := by
  have hinj_p : Function.Injective fun c : Fin n_p → K ↦ T (∑ k, c k • v_p k) := by
    intro c₁ c₂ h
    have hpair : ((0 : K), c₁) = (0, c₂) := hinj_p_ext (by simpa using h)
    exact congrArg Prod.snd hpair
  intro f hspan hTf
  rw [Submodule.mem_span_singleton] at hspan
  obtain ⟨a, ha⟩ := hspan
  set c₀ : K := a / 60
  have hker_sub : f - c₀ • F0_deg4Sign s ∈ LinearMap.ker (deltaStep 3 (R := K)) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, deltaStep_F0_deg4Sign hm, smul_smul, ← ha]
    have h60 : (60 : K) ≠ 0 := by norm_num
    rw [div_mul_cancel₀ a h60, sub_self]
  obtain ⟨c_p, c_m, hf'⟩ := ker_delta_two_blocks_surj (by omega) T hAnti v_p v_m hker_p hker_m
    hA_p hA_m hinj_p hinj_m hsum (f - c₀ • F0_deg4Sign s) hker_sub
  have hf_eq : f = (c₀ • F0_deg4Sign s + ∑ k, c_p k • v_p k) + (∑ k, c_m k • v_m k) := by
    rw [eq_add_of_sub_eq hf']; abel
  have h1ne : (1 : K) ≠ -1 := by
    intro h; have h2 : (2 : K) = 0 := by linear_combination h
    exact (by norm_num : (2 : K) ≠ 0) h2
  have hAF0 : actAnti4 4 (F0_deg4Sign (R := K) s) = (1 : K) • F0_deg4Sign s := by
    rw [actAnti4_F0_deg4Sign, hsP]
  have hA1 : ∀ k, actAnti4 4 (v_p k) = (1 : K) • v_p k := fun k ↦ by simp [hA_p k]
  have hA2 : ∀ k, actAnti4 4 (v_m k) = (-1 : K) • v_m k := fun k ↦ by simp [hA_m k]
  have hpair : (c₀, c_p) = (0, 0) := by
    apply hinj_p_ext
    have hp := map_proj2_eq_zero hAnti 1 hTf
    rw [hf_eq] at hp
    simp only [map_add, map_smul,
      proj2_of_eigen 4 1 1 (Or.inl rfl) (Or.inl rfl) hAF0,
      proj2_sum_eigen 1 1 (Or.inl rfl) (Or.inl rfl) v_p hA1,
      proj2_sum_eigen 1 (-1) (Or.inr rfl) (Or.inl rfl) v_m hA2,
      h1ne, ite_true, ite_false, add_zero] at hp
    simpa [map_add, map_smul] using hp
  have hc_m : c_m = 0 := by
    apply hinj_m
    have hp := map_proj2_eq_zero hAnti (-1) hTf
    rw [hf_eq] at hp
    simp only [map_add, map_smul,
      proj2_of_eigen 4 (-1) 1 (Or.inl rfl) (Or.inr rfl) hAF0,
      proj2_sum_eigen (-1) 1 (Or.inl rfl) (Or.inr rfl) v_p hA1,
      proj2_sum_eigen (-1) (-1) (Or.inr rfl) (Or.inr rfl) v_m hA2,
      h1ne.symm, ite_true, ite_false, smul_zero, zero_add] at hp
    simpa using hp
  have hc₀ : c₀ = 0 := congrArg Prod.fst hpair
  have hc_p : c_p = 0 := congrArg Prod.snd hpair
  rw [hf_eq, hc₀, hc_p, hc_m]; simp

/-- Degree-4 two-block criterion when `sProd s = -1` (`F0_deg4Sign s` lies in the `anti4 = -1` block). -/
theorem deg4_eq_zero_of_two_blocks_neg {K : Type*} [Field K] [CharZero K]
    {W : Type*} [AddCommGroup W] [Module K W]
    {s : Fin 4 → Bool} (hm : sMixed s) (hsP : sProd (R := K) s = -1)
    (T : V 4 K →ₗ[K] W)
    (hAnti : ∀ f, T f = 0 → T (actAnti4 4 f) = 0)
    {n_p n_m : ℕ}
    (v_p : Fin n_p → V 4 K)
    (v_m : Fin n_m → V 4 K)
    (hker_p : ∀ k, v_p k ∈ LinearMap.ker (deltaStep 3 (R := K)))
    (hker_m : ∀ k, v_m k ∈ LinearMap.ker (deltaStep 3 (R := K)))
    (hA_p : ∀ k, actAnti4 4 (v_p k) = v_p k)
    (hA_m : ∀ k, actAnti4 4 (v_m k) = -(v_m k))
    (hinj_p : Function.Injective fun c : Fin n_p → K ↦ T (∑ k, c k • v_p k))
    (hinj_m_ext : Function.Injective fun p : K × (Fin n_m → K) ↦
      T (p.1 • F0_deg4Sign s + ∑ k, p.2 k • v_m k))
    (hsum : n_p + n_m = Nat.choose 16 4 - Nat.choose 16 3) :
    ∀ f : V 4 K,
      deltaStep 3 f ∈ Submodule.span K {ofMvPoly 3 (elemSymSign s 3)} →
      T f = 0 → f = 0 := by
  have hinj_m : Function.Injective fun c : Fin n_m → K ↦ T (∑ k, c k • v_m k) := by
    intro c₁ c₂ h
    have hpair : ((0 : K), c₁) = (0, c₂) := hinj_m_ext (by simpa using h)
    exact congrArg Prod.snd hpair
  intro f hspan hTf
  rw [Submodule.mem_span_singleton] at hspan
  obtain ⟨a, ha⟩ := hspan
  set c₀ : K := a / 60
  have hker_sub : f - c₀ • F0_deg4Sign s ∈ LinearMap.ker (deltaStep 3 (R := K)) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, deltaStep_F0_deg4Sign hm, smul_smul, ← ha]
    have h60 : (60 : K) ≠ 0 := by norm_num
    rw [div_mul_cancel₀ a h60, sub_self]
  obtain ⟨c_p, c_m, hf'⟩ := ker_delta_two_blocks_surj (by omega) T hAnti v_p v_m hker_p hker_m
    hA_p hA_m hinj_p hinj_m hsum (f - c₀ • F0_deg4Sign s) hker_sub
  have hf_eq : f = (∑ k, c_p k • v_p k) + (c₀ • F0_deg4Sign s + ∑ k, c_m k • v_m k) := by
    rw [eq_add_of_sub_eq hf']; abel
  have h1ne : (1 : K) ≠ -1 := by
    intro h; have h2 : (2 : K) = 0 := by linear_combination h
    exact (by norm_num : (2 : K) ≠ 0) h2
  have hAF0 : actAnti4 4 (F0_deg4Sign (R := K) s) = (-1 : K) • F0_deg4Sign s := by
    rw [actAnti4_F0_deg4Sign, hsP]
  have hA1 : ∀ k, actAnti4 4 (v_p k) = (1 : K) • v_p k := fun k ↦ by simp [hA_p k]
  have hA2 : ∀ k, actAnti4 4 (v_m k) = (-1 : K) • v_m k := fun k ↦ by simp [hA_m k]
  have hc_p : c_p = 0 := by
    apply hinj_p
    have hp := map_proj2_eq_zero hAnti 1 hTf
    rw [hf_eq] at hp
    simp only [map_add, map_smul,
      proj2_of_eigen 4 1 (-1) (Or.inr rfl) (Or.inl rfl) hAF0,
      proj2_sum_eigen 1 1 (Or.inl rfl) (Or.inl rfl) v_p hA1,
      proj2_sum_eigen 1 (-1) (Or.inr rfl) (Or.inl rfl) v_m hA2,
      h1ne, ite_true, ite_false, smul_zero, add_zero] at hp
    simpa using hp
  have hpair : (c₀, c_m) = (0, 0) := by
    apply hinj_m_ext
    have hp := map_proj2_eq_zero hAnti (-1) hTf
    rw [hf_eq] at hp
    simp only [map_add, map_smul,
      proj2_of_eigen 4 (-1) (-1) (Or.inr rfl) (Or.inr rfl) hAF0,
      proj2_sum_eigen (-1) 1 (Or.inl rfl) (Or.inr rfl) v_p hA1,
      proj2_sum_eigen (-1) (-1) (Or.inr rfl) (Or.inr rfl) v_m hA2,
      h1ne.symm, ite_true, ite_false, zero_add] at hp
    simpa [map_add, map_smul] using hp
  have hc₀ : c₀ = 0 := congrArg Prod.fst hpair
  have hc_m : c_m = 0 := congrArg Prod.snd hpair
  rw [hf_eq, hc_p, hc₀, hc_m]; simp

/-! ## Four-block (`C₂ × C₂`) degree-4 criterion for `rev4`-self-dual mixed sign corners (`E`, `E'`) -/

private noncomputable def proj4S {K : Type*} [Field K] (d : ℕ) (εR εA : K) :
    V d K →ₗ[K] V d K :=
  (4 : K)⁻¹ • (LinearMap.id + εR • actRev4 d + εA • actAnti4 d +
    (εR * εA) • (actRev4 d).comp (actAnti4 d))

open scoped Classical in
private theorem proj4S_of_eigen {K : Type*} [Field K] [CharZero K] (d : ℕ)
    (εR εA sR sA : K) (hsR : sR = 1 ∨ sR = -1) (hsA : sA = 1 ∨ sA = -1)
    (hεR : εR = 1 ∨ εR = -1) (hεA : εA = 1 ∨ εA = -1)
    {f : V d K} (hR : actRev4 d f = sR • f) (hA : actAnti4 d f = sA • f) :
    proj4S d εR εA f = if εR = sR ∧ εA = sA then f else 0 := by
  have hRA : actRev4 d (actAnti4 d f) = (sR * sA) • f := by
    rw [hA, map_smul, hR, smul_smul, mul_comm]
  have hval : proj4S d εR εA f = ((4 : K)⁻¹ * (1 + εR * sR + εA * sA + εR * εA * (sR * sA))) • f := by
    ext S
    have hRS := congrFun hR S; have hAS := congrFun hA S; have hRAS := congrFun hRA S
    simp only [proj4S, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.comp_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hRS hAS hRAS ⊢
    rw [hRS, hAS, hRAS]; ring
  have hne : (1 : K) ≠ -1 := by
    intro h; have h2 : (2 : K) = 0 := by linear_combination h
    exact (by norm_num : (2 : K) ≠ 0) h2
  rw [hval]
  rcases hsR with rfl | rfl <;> rcases hsA with rfl | rfl <;>
    rcases hεR with rfl | rfl <;> rcases hεA with rfl | rfl <;>
    simp only [hne, hne.symm, and_true, and_false, ite_true, ite_false] <;>
    (ext S; simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; field_simp; ring)

private theorem map_proj4S_eq_zero {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
    {d : ℕ} {T : V d K →ₗ[K] W}
    (hRev : ∀ f, T f = 0 → T (actRev4 d f) = 0)
    (hAnti : ∀ f, T f = 0 → T (actAnti4 d f) = 0)
    (εR εA : K) {f : V d K} (hf : T f = 0) :
    T (proj4S d εR εA f) = 0 := by
  have h1 := hRev f hf; have h2 := hAnti f hf; have h3 := hRev _ h2
  simp only [proj4S, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.comp_apply, map_smul, map_add, hf, h1, h2, h3, smul_zero, add_zero]

open scoped Classical in
private theorem proj4S_sum_eigen {K : Type*} [Field K] [CharZero K] {d n : ℕ}
    (εR εA sR sA : K) (hsR : sR = 1 ∨ sR = -1) (hsA : sA = 1 ∨ sA = -1)
    (hεR : εR = 1 ∨ εR = -1) (hεA : εA = 1 ∨ εA = -1)
    (v : Fin n → V d K)
    (hR : ∀ k, actRev4 d (v k) = sR • v k)
    (hA : ∀ k, actAnti4 d (v k) = sA • v k)
    (c : Fin n → K) :
    proj4S d εR εA (∑ k, c k • v k) = if εR = sR ∧ εA = sA then ∑ k, c k • v k else 0 := by
  rw [map_sum]
  have hterm : ∀ k : Fin n, proj4S d εR εA (c k • v k) =
      if εR = sR ∧ εA = sA then c k • v k else 0 := fun k ↦ by
    rw [map_smul, proj4S_of_eigen d εR εA sR sA hsR hsA hεR hεA (hR k) (hA k)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  split_ifs <;> simp

/-- Degree-4 four-block criterion for `rev4`-self-dual mixed corners (`E`, `E'`), where
`sRev s = s` and `sProd s = 1`, so `F0_deg4Sign s` lies in the `(+, +)` block. -/
theorem deg4_eq_zero_of_four_blocks_sign {K : Type*} [Field K] [CharZero K]
    {W : Type*} [AddCommGroup W] [Module K W]
    {s : Fin 4 → Bool} (hm : sMixed s) (hrevS : sRev s = s) (hsP : sProd (R := K) s = 1)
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
      T (p.1 • F0_deg4Sign s + ∑ k, p.2 k • v_pp k))
    (hinj_pm : Function.Injective fun c : Fin n_pm → K ↦ T (∑ k, c k • v_pm k))
    (hinj_mp : Function.Injective fun c : Fin n_mp → K ↦ T (∑ k, c k • v_mp k))
    (hinj_mm : Function.Injective fun c : Fin n_mm → K ↦ T (∑ k, c k • v_mm k))
    (hsum : n_pp + n_pm + n_mp + n_mm = Nat.choose 16 4 - Nat.choose 16 3) :
    ∀ f : V 4 K,
      deltaStep 3 f ∈ Submodule.span K {ofMvPoly 3 (elemSymSign s 3)} →
      T f = 0 → f = 0 := by
  have hinj_pp : Function.Injective fun c : Fin n_pp → K ↦ T (∑ k, c k • v_pp k) := by
    intro c₁ c₂ h
    have hpair : ((0 : K), c₁) = (0, c₂) := hinj_pp_ext (by simpa using h)
    exact congrArg Prod.snd hpair
  -- Prove surjectivity of the 4 harmonic blocks onto `ker (deltaStep 3)`.
  let Dom := (Fin n_pp → K) × (Fin n_pm → K) × (Fin n_mp → K) × (Fin n_mm → K)
  let Φ : Dom →ₗ[K] LinearMap.ker (deltaStep 3 (R := K)) :=
    { toFun := fun c ↦
        ⟨(∑ k, c.1 k • v_pp k) + (∑ k, c.2.1 k • v_pm k) +
          (∑ k, c.2.2.1 k • v_mp k) + (∑ k, c.2.2.2 k • v_mm k),
          Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hker_pp k))
            (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hker_pm k)))
            (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hker_mp k)))
            (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hker_mm k))⟩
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
  have hR1 : ∀ k, actRev4 4 (v_pp k) = (1 : K) • v_pp k := fun k ↦ by simp [hR_pp k]
  have hA1 : ∀ k, actAnti4 4 (v_pp k) = (1 : K) • v_pp k := fun k ↦ by simp [hA_pp k]
  have hR2 : ∀ k, actRev4 4 (v_pm k) = (1 : K) • v_pm k := fun k ↦ by simp [hR_pm k]
  have hA2 : ∀ k, actAnti4 4 (v_pm k) = (-1 : K) • v_pm k := fun k ↦ by simp [hA_pm k]
  have hR3 : ∀ k, actRev4 4 (v_mp k) = (-1 : K) • v_mp k := fun k ↦ by simp [hR_mp k]
  have hA3 : ∀ k, actAnti4 4 (v_mp k) = (1 : K) • v_mp k := fun k ↦ by simp [hA_mp k]
  have hR4 : ∀ k, actRev4 4 (v_mm k) = (-1 : K) • v_mm k := fun k ↦ by simp [hR_mm k]
  have hA4 : ∀ k, actAnti4 4 (v_mm k) = (-1 : K) • v_mm k := fun k ↦ by simp [hA_mm k]
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hTc : T (Φ c).1 = 0 := by rw [hc]; simp
    have h1 : c.1 = 0 := hinj_pp (by
      have hp := map_proj4S_eq_zero hRev hAnti 1 1 hTc
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        proj4S_sum_eigen 1 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) v_pp hR1 hA1,
        proj4S_sum_eigen 1 1 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) v_pm hR2 hA2,
        proj4S_sum_eigen 1 1 (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) v_mp hR3 hA3,
        proj4S_sum_eigen 1 1 (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) v_mm hR4 hA4,
        h1ne, and_true, and_false, ite_true, ite_false, add_zero] at hp
      simpa using hp)
    have h2 : c.2.1 = 0 := hinj_pm (by
      have hp := map_proj4S_eq_zero hRev hAnti 1 (-1) hTc
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        proj4S_sum_eigen 1 (-1) 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) v_pp hR1 hA1,
        proj4S_sum_eigen 1 (-1) 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) v_pm hR2 hA2,
        proj4S_sum_eigen 1 (-1) (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) v_mp hR3 hA3,
        proj4S_sum_eigen 1 (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) v_mm hR4 hA4,
        h1ne, h1ne.symm, and_true, and_false, ite_true, ite_false, zero_add, add_zero] at hp
      simpa using hp)
    have h3 : c.2.2.1 = 0 := hinj_mp (by
      have hp := map_proj4S_eq_zero hRev hAnti (-1) 1 hTc
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        proj4S_sum_eigen (-1) 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) v_pp hR1 hA1,
        proj4S_sum_eigen (-1) 1 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) v_pm hR2 hA2,
        proj4S_sum_eigen (-1) 1 (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) v_mp hR3 hA3,
        proj4S_sum_eigen (-1) 1 (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) v_mm hR4 hA4,
        h1ne, h1ne.symm, and_true, and_false, ite_true, ite_false, zero_add, add_zero] at hp
      simpa using hp)
    have h4 : c.2.2.2 = 0 := hinj_mm (by
      have hp := map_proj4S_eq_zero hRev hAnti (-1) (-1) hTc
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        proj4S_sum_eigen (-1) (-1) 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) v_pp hR1 hA1,
        proj4S_sum_eigen (-1) (-1) 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) v_pm hR2 hA2,
        proj4S_sum_eigen (-1) (-1) (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) v_mp hR3 hA3,
        proj4S_sum_eigen (-1) (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) v_mm hR4 hA4,
        h1ne.symm, and_true, and_false, ite_true, ite_false, zero_add, add_zero] at hp
      simpa using hp)
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  have hfin : Module.finrank K Dom = Module.finrank K (LinearMap.ker (deltaStep 3 (R := K))) := by
    rw [finrank_ker_deltaStep (by omega)]
    simp only [Dom, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
    change n_pp + (n_pm + (n_mp + n_mm)) = Nat.choose 16 4 - Nat.choose 16 3
    omega
  have hΦ_surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hΦ_inj
  intro f hspan hTf
  rw [Submodule.mem_span_singleton] at hspan
  obtain ⟨a, ha⟩ := hspan
  set c₀ : K := a / 60
  have hker_sub : f - c₀ • F0_deg4Sign s ∈ LinearMap.ker (deltaStep 3 (R := K)) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, deltaStep_F0_deg4Sign hm, smul_smul, ← ha]
    have h60 : (60 : K) ≠ 0 := by norm_num
    rw [div_mul_cancel₀ a h60, sub_self]
  obtain ⟨⟨c_pp, c_pm, c_mp, c_mm⟩, hf'⟩ := hΦ_surj ⟨f - c₀ • F0_deg4Sign s, hker_sub⟩
  have hf_sub : f - c₀ • F0_deg4Sign s =
      (∑ k, c_pp k • v_pp k) + (∑ k, c_pm k • v_pm k) +
      (∑ k, c_mp k • v_mp k) + (∑ k, c_mm k • v_mm k) :=
    (congrArg Subtype.val hf').symm
  have hf_eq : f = (c₀ • F0_deg4Sign s + ∑ k, c_pp k • v_pp k) + (∑ k, c_pm k • v_pm k) +
      (∑ k, c_mp k • v_mp k) + (∑ k, c_mm k • v_mm k) := by
    rw [eq_add_of_sub_eq hf_sub]; abel
  have hRF0 : actRev4 4 (F0_deg4Sign (R := K) s) = (1 : K) • F0_deg4Sign s := by
    simp [actRev4_F0_deg4Sign hrevS]
  have hAF0 : actAnti4 4 (F0_deg4Sign (R := K) s) = (1 : K) • F0_deg4Sign s := by
    rw [actAnti4_F0_deg4Sign, hsP]
  have hpair : (c₀, c_pp) = (0, 0) := by
    apply hinj_pp_ext
    have hp := map_proj4S_eq_zero hRev hAnti 1 1 hTf
    rw [hf_eq] at hp
    simp only [map_add, map_smul,
      proj4S_of_eigen 4 1 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hRF0 hAF0,
      proj4S_sum_eigen 1 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) v_pp hR1 hA1,
      proj4S_sum_eigen 1 1 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) v_pm hR2 hA2,
      proj4S_sum_eigen 1 1 (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) v_mp hR3 hA3,
      proj4S_sum_eigen 1 1 (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) v_mm hR4 hA4,
      h1ne, and_true, and_false, ite_true, ite_false, add_zero] at hp
    simpa [map_add, map_smul] using hp
  have hc2 : c_pm = 0 := by
    apply hinj_pm
    have hp := map_proj4S_eq_zero hRev hAnti 1 (-1) hTf
    rw [hf_eq] at hp
    simp only [map_add, map_smul,
      proj4S_of_eigen 4 1 (-1) 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) hRF0 hAF0,
      proj4S_sum_eigen 1 (-1) 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) v_pp hR1 hA1,
      proj4S_sum_eigen 1 (-1) 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) v_pm hR2 hA2,
      proj4S_sum_eigen 1 (-1) (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) v_mp hR3 hA3,
      proj4S_sum_eigen 1 (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) v_mm hR4 hA4,
      h1ne, h1ne.symm, and_true, and_false, ite_true, ite_false, zero_add, add_zero, smul_zero] at hp
    simpa using hp
  have hc3 : c_mp = 0 := by
    apply hinj_mp
    have hp := map_proj4S_eq_zero hRev hAnti (-1) 1 hTf
    rw [hf_eq] at hp
    simp only [map_add, map_smul,
      proj4S_of_eigen 4 (-1) 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) hRF0 hAF0,
      proj4S_sum_eigen (-1) 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) v_pp hR1 hA1,
      proj4S_sum_eigen (-1) 1 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) v_pm hR2 hA2,
      proj4S_sum_eigen (-1) 1 (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) v_mp hR3 hA3,
      proj4S_sum_eigen (-1) 1 (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) v_mm hR4 hA4,
      h1ne, h1ne.symm, and_true, and_false, ite_true, ite_false, zero_add, add_zero, smul_zero] at hp
    simpa using hp
  have hc4 : c_mm = 0 := by
    apply hinj_mm
    have hp := map_proj4S_eq_zero hRev hAnti (-1) (-1) hTf
    rw [hf_eq] at hp
    simp only [map_add, map_smul,
      proj4S_of_eigen 4 (-1) (-1) 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) hRF0 hAF0,
      proj4S_sum_eigen (-1) (-1) 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) v_pp hR1 hA1,
      proj4S_sum_eigen (-1) (-1) 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) v_pm hR2 hA2,
      proj4S_sum_eigen (-1) (-1) (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) v_mp hR3 hA3,
      proj4S_sum_eigen (-1) (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) v_mm hR4 hA4,
      h1ne.symm, and_true, and_false, ite_true, ite_false, zero_add, add_zero, smul_zero] at hp
    simpa using hp
  have hc₀ : c₀ = 0 := congrArg Prod.fst hpair
  have hc1 : c_pp = 0 := congrArg Prod.snd hpair
  rw [hf_eq, hc₀, hc1, hc2, hc3, hc4]; simp

end IntegrableSystems.BHCC.SignCornersAllDeg
