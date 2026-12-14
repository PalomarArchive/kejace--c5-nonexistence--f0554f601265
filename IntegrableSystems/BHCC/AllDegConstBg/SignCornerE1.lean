module

public import IntegrableSystems.BHCC.AllDegConstBg.PlusE1Exclusion
public import IntegrableSystems.BHCC.AllMinusAllDeg.FormalConsistencyQ

/-!
# Unified 16-sign-corner family `Q_{s, κ}`: formal 5-cube consistency and E1-edge exclusion

For every one of the 16 sign corners `s : Fin 4 → Bool` (representing Segre parameter
`r_j = if s j then -1 else 1 ∈ {±1}` and vertex gradient
`signGrad s v = ∏_{j : v j = false} r_j ∈ {±1}`), defines the odd elementary-symmetric family
`QSign s κ = ∑_{r=0}^7 κ^r e_{2r+1}((signGrad s v · X_v)_v)` and proves unconditionally:

1. `QSign_allFalse` and `QSign_allTrue`: specializes to `QPlus κ` at `r = (1,1,1,1)` and
   `Qκ κ` at `r = (-1,-1,-1,-1)`.
2. `exists_series_completion_QSign`: over every characteristic-zero field `K` and every `κ : K`,
   `QSign s κ` has zero-constant-term formal 5-cube power series completions (and hence so does
   every Möbius transform `mobiusTransform t (QSign s κ)` via `exists_series_completion_mobius`).
3. `potentialLift_mobius_QSign` and `not_e1Edge_of_mobius_QSign`: every irreducible Möbius
   transform `mobiusTransform t (QSign s κ)` fails `E1Edge` via an explicit direction-0 rational
   edge potential (`pairPhiPlus t κ` when `s 0 = false`, `pairPhi t κ` when `s 0 = true`).
4. `not_isBHCCPoly_of_signCorner_constantRoot_of_classification`: conditional on all-degree
   classification at sign corner `s`, no `IsBHCCPoly P` over an algebraically closed
   characteristic-zero field has a constant root with gradient `l · signGrad s`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open scoped PowerSeries
open PowerSeries (HasSubst)

/-! ## Sign-corner gradients and odd families `QSign s κ`, `QSign3 s3 κ` -/

/-- Sign value `false ↦ +1`, `true ↦ -1`. -/
def signVal {R : Type*} [CommRing R] (b : Bool) : R := if b then -1 else 1

@[simp] theorem signVal_false {R : Type*} [CommRing R] : signVal (R := R) false = 1 := rfl
@[simp] theorem signVal_true {R : Type*} [CommRing R] : signVal (R := R) true = -1 := rfl

theorem signVal_mul_self {R : Type*} [CommRing R] (b : Bool) : signVal (R := R) b * signVal b = 1 := by
  cases b <;> simp

theorem signVal_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (b : Bool) :
    φ (signVal b) = signVal b := by
  cases b <;> simp

/-- Segre vertex gradient at the sign corner `s : Fin 4 → Bool`, normalized so `signGrad s top4V = 1`. -/
def signGrad {R : Type*} [CommRing R] (s : Fin 4 → Bool) (v : Cube.Vertex 4) : R :=
  ∏ j : Fin 4, if v j = false then signVal (s j) else 1

/-- 3-cube Segre vertex gradient at `s3 : Fin 3 → Bool`. -/
def signGrad3 {R : Type*} [CommRing R] (s3 : Fin 3 → Bool) (w : Cube.Vertex 3) : R :=
  ∏ j : Fin 3, if w j = false then signVal (s3 j) else 1

theorem signGrad_mul_self {R : Type*} [CommRing R] (s : Fin 4 → Bool) (v : Cube.Vertex 4) :
    signGrad (R := R) s v * signGrad s v = 1 := by
  unfold signGrad
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  split_ifs
  · exact signVal_mul_self (s j)
  · exact mul_one 1

theorem signGrad3_mul_self {R : Type*} [CommRing R] (s3 : Fin 3 → Bool) (w : Cube.Vertex 3) :
    signGrad3 (R := R) s3 w * signGrad3 s3 w = 1 := by
  unfold signGrad3
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  split_ifs
  · exact signVal_mul_self (s3 j)
  · exact mul_one 1

theorem signGrad_eq_one_or_neg_one {R : Type*} [CommRing R] (s : Fin 4 → Bool) (v : Cube.Vertex 4) :
    signGrad (R := R) s v = 1 ∨ signGrad (R := R) s v = -1 := by
  unfold signGrad
  have hprod : ∀ (t : Finset (Fin 4)) (f : Fin 4 → R),
      (∀ j ∈ t, f j = 1 ∨ f j = -1) → (∏ j ∈ t, f j) = 1 ∨ (∏ j ∈ t, f j) = -1 := by
    intro t f hf
    classical
    induction t using Finset.induction_on with
    | empty => left; simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha]
      rcases hf a (Finset.mem_insert_self a t) with h1 | h1 <;>
        rcases ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) with h2 | h2 <;>
        simp [h1, h2]
  refine hprod Finset.univ _ fun j _ ↦ ?_
  by_cases hv : v j = false
  · rw [ite_eq_left hv]; cases s j <;> simp
  · rw [ite_eq_right hv]; left; rfl

theorem signGrad_top4V {R : Type*} [CommRing R] (s : Fin 4 → Bool) :
    signGrad (R := R) s top4V = 1 := by
  unfold signGrad top4V
  refine Finset.prod_eq_one fun j _ ↦ by simp

theorem signGrad_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (s : Fin 4 → Bool) (v : Cube.Vertex 4) :
    φ (signGrad s v) = signGrad s v := by
  unfold signGrad
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs
  · exact signVal_map φ (s j)
  · exact map_one φ

theorem signGrad_allFalse {R : Type*} [CommRing R] (v : Cube.Vertex 4) :
    signGrad (R := R) (fun _ ↦ false) v = 1 := by
  unfold signGrad
  refine Finset.prod_eq_one fun j _ ↦ by split_ifs <;> simp

theorem signGrad_allTrue {R : Type*} [CommRing R] (v : Cube.Vertex 4) :
    signGrad (R := R) (fun _ ↦ true) v = g4 (R := R) v := by
  unfold signGrad g4 altSign weight
  have h1 : (∏ j : Fin 4, if v j = false then (-1 : R) else 1) =
      (-1 : R) ^ (Finset.univ.filter (fun j : Fin 4 ↦ v j = false)).card := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hcard : (Finset.univ.filter (fun j : Fin 4 ↦ v j = false)).card +
      (Finset.univ.filter (fun j : Fin 4 ↦ v j = true)).card = 4 := by
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin 4 ↦ v j = false))
        (Finset.univ.filter (fun j : Fin 4 ↦ v j = true)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; exact Bool.noConfusion h2
    have hunion : (Finset.univ.filter (fun j : Fin 4 ↦ v j = false)) ∪
        (Finset.univ.filter (fun j : Fin 4 ↦ v j = true)) = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases v j <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hparity : (-1 : R) ^ (Finset.univ.filter (fun j : Fin 4 ↦ v j = false)).card =
      (-1 : R) ^ (Finset.univ.filter (fun j : Fin 4 ↦ v j = true)).card := by
    set a := (Finset.univ.filter (fun j : Fin 4 ↦ v j = false)).card
    set b := (Finset.univ.filter (fun j : Fin 4 ↦ v j = true)).card
    have h4 : (-1 : R) ^ a * (-1 : R) ^ b = 1 := by
      rw [← pow_add, hcard]; norm_num
    have hb2 : (-1 : R) ^ b * (-1 : R) ^ b = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : R) ^ a = (-1 : R) ^ a * ((-1 : R) ^ b * (-1 : R) ^ b) := by rw [hb2, mul_one]
      _ = ((-1 : R) ^ a * (-1 : R) ^ b) * (-1 : R) ^ b := by ring
      _ = (-1 : R) ^ b := by rw [h4, one_mul]
  simpa [signVal] using h1.trans hparity

theorem signGrad_insertNth_zero_true {R : Type*} [CommRing R] (s : Fin 4 → Bool) (w : Cube.Vertex 3) :
    signGrad (R := R) s (Fin.insertNth 0 true w) = signGrad3 (s ∘ Fin.succ) w := by
  unfold signGrad signGrad3
  rw [Fin.prod_univ_succ]
  simp

theorem signGrad_insertNth_zero_false {R : Type*} [CommRing R] (s : Fin 4 → Bool) (w : Cube.Vertex 3) :
    signGrad (R := R) s (Fin.insertNth 0 false w) = signVal (s 0) * signGrad3 (s ∘ Fin.succ) w := by
  unfold signGrad signGrad3
  rw [Fin.prod_univ_succ]
  simp

/-- Degree-`d` elementary symmetric polynomial weighted by `signGrad s`. -/
noncomputable def elemSymSign {R : Type*} [CommRing R] (s : Fin 4 → Bool) (d : ℕ) :
    MvPolynomial (Cube.Vertex 4) R :=
  ∑ S ∈ (Finset.univ : Finset (Cube.Vertex 4)).powersetCard d,
    ∏ v ∈ S, (C (signGrad s v) * X v)

/-- Degree-`d` elementary symmetric polynomial on the 3-cube weighted by `signGrad3 s3`. -/
noncomputable def elemSymSign3 {R : Type*} [CommRing R] (s3 : Fin 3 → Bool) (d : ℕ) :
    MvPolynomial (Cube.Vertex 3) R :=
  ∑ S ∈ (Finset.univ : Finset (Cube.Vertex 3)).powersetCard d,
    ∏ w ∈ S, (C (signGrad3 s3 w) * X w)

/-- The canonical 4-cube odd family `Q_{s, κ}` at sign corner `s : Fin 4 → Bool`. -/
noncomputable def QSign {R : Type*} [CommRing R] (s : Fin 4 → Bool) (κ : R) :
    MvPolynomial (Cube.Vertex 4) R :=
  ∑ r ∈ Finset.range 8, C (κ ^ r) * elemSymSign s (2 * r + 1)

/-- The 3-cube reduced family `Q^{(3)}_{s3, κ}` at sign corner `s3 : Fin 3 → Bool`. -/
noncomputable def QSign3 {R : Type*} [CommRing R] (s3 : Fin 3 → Bool) (κ : R) :
    MvPolynomial (Cube.Vertex 3) R :=
  ∑ r ∈ Finset.range 4, C (κ ^ r) * elemSymSign3 s3 (2 * r + 1)

theorem QSign_allFalse {R : Type*} [CommRing R] (κ : R) :
    QSign (fun _ ↦ false) κ = QPlus κ := by
  unfold QSign QPlus elemSymSign elemSym
  refine Finset.sum_congr rfl fun r _ ↦ congrArg (C (κ ^ r) * ·) ?_
  refine Finset.sum_congr rfl fun S _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
  rw [signGrad_allFalse, map_one, one_mul]

theorem QSign_allTrue {R : Type*} [CommRing R] (κ : R) :
    QSign (fun _ ↦ true) κ = Qκ κ := by
  unfold QSign Qκ elemSymSign elemSymSigned
  refine Finset.sum_congr rfl fun r _ ↦ congrArg (C (κ ^ r) * ·) ?_
  refine Finset.sum_congr rfl fun S _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
  rw [signGrad_allTrue]

theorem degreeOf_QSign_le_one {R : Type*} [CommRing R] (s : Fin 4 → Bool) (κ : R)
    (v : Cube.Vertex 4) : (QSign s κ).degreeOf v ≤ 1 := by
  unfold QSign elemSymSign
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun r _ ↦ ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_sum_le _ _ _).trans (Finset.sup_le fun S _ ↦ ?_))
  have hprod : (∏ u ∈ S, (C (signGrad (R := R) s u) * X u)) =
      C (∏ u ∈ S, signGrad s u) * ∏ u ∈ S, X u := by
    rw [Finset.prod_mul_distrib, map_prod]
  rw [hprod]
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_X_le_one S v)

private theorem coeff_elemSymSign_sqExp {R : Type*} [CommRing R] (s : Fin 4 → Bool) (d : ℕ)
    (S : Finset (Cube.Vertex 4)) :
    (elemSymSign (R := R) s d).coeff (sqExp S) =
      if S.card = d then ∏ v ∈ S, signGrad s v else 0 := by
  classical
  unfold elemSymSign
  rw [coeff_sum]
  have hterm : ∀ T ∈ (Finset.univ : Finset (Cube.Vertex 4)).powersetCard d,
      (∏ v ∈ T, (C (signGrad (R := R) s v) * X v)).coeff (sqExp S) =
        if T = S then ∏ v ∈ S, signGrad s v else 0 := by
    intro T _
    have hprod : (∏ v ∈ T, (C (signGrad (R := R) s v) * X v)) =
        C (∏ v ∈ T, signGrad s v) * ∏ v ∈ T, X v := by
      rw [Finset.prod_mul_distrib, map_prod]
    rw [hprod, coeff_C_mul, ← monomial_sqExp, coeff_monomial]
    by_cases hTS : T = S
    · subst hTS; simp
    · have hne : sqExp T ≠ sqExp S := fun h ↦ hTS (sqExp_injective h)
      simp [hTS, hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hd : S.card = d
  · rw [ite_eq_left hd]
    have hmem : S ∈ (Finset.univ : Finset (Cube.Vertex 4)).powersetCard d :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hd⟩
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hTS; exact ite_eq_right hTS
    · intro h; exact absurd hmem h
  · rw [ite_eq_right hd]
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    have hTS : T ≠ S := fun h ↦ hd (h ▸ (Finset.mem_powersetCard.mp hT).2)
    exact ite_eq_right hTS

private theorem coeff_QSign_sqExp {R : Type*} [CommRing R] (s : Fin 4 → Bool) (κ : R)
    (S : Finset (Cube.Vertex 4)) :
    (QSign s κ).coeff (sqExp S) =
      if S.card % 2 = 1 then κ ^ (S.card / 2) * ∏ v ∈ S, signGrad s v else 0 := by
  classical
  simp only [QSign, coeff_sum, coeff_C_mul]
  have hterm : ∀ r ∈ Finset.range 8,
      κ ^ r * (elemSymSign (R := R) s (2 * r + 1)).coeff (sqExp S) =
        if S.card = 2 * r + 1 then κ ^ r * ∏ v ∈ S, signGrad s v else 0 := by
    intro r _
    rw [coeff_elemSymSign_sqExp]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  have hle : S.card ≤ 16 := by
    calc S.card ≤ Fintype.card (Cube.Vertex 4) := Finset.card_le_univ S
      _ = 16 := by decide
  by_cases hodd : S.card % 2 = 1
  · rw [ite_eq_left hodd]
    have hr : S.card / 2 ∈ Finset.range 8 := by rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (S.card / 2)]
    · rw [ite_eq_left (by omega)]
    · intro r _ hne; rw [ite_eq_right (by omega)]
    · intro h; exact absurd hr h
  · rw [ite_eq_right hodd]
    refine Finset.sum_eq_zero fun r _ ↦ by rw [ite_eq_right (by omega)]

/-! ## Unified edge-pairing identity and E1-edge failure for all 16 sign corners -/

/-- Edge pairing denominator along direction 0: `pairDelta` when `b0 = true` (`r_0 = -1`),
`pairDeltaPlus` when `b0 = false` (`r_0 = +1`). -/
def signDelta {K : Type*} [CommRing K] (b0 : Bool) (t κ a b : K) : K :=
  if b0 then pairDelta t κ a b else pairDeltaPlus t κ a b

/-- Edge potential along direction 0: `pairPhi` when `b0 = true`, `pairPhiPlus` when `b0 = false`. -/
noncomputable def signPhi {K : Type*} [Field K] (b0 : Bool) (t κ : K) : RatFun2 K :=
  if b0 then pairPhi t κ else pairPhiPlus t κ

/-- Product of the 8 edge denominators along direction 0. -/
noncomputable def signH {K : Type*} [CommRing K] (b0 : Bool) (t κ : K) :
    MvPolynomial (Cube.Vertex 4) K :=
  if b0 then pairH t κ else pairHPlus t κ

theorem eval_signH {K : Type*} [CommRing K] (b0 : Bool) (t κ : K) (f : Cube.Vertex 4 → K) :
    eval f (signH b0 t κ) =
      ∏ w : Cube.Vertex 3, signDelta b0 t κ (f (Fin.insertNth 0 false w))
        (f (Fin.insertNth 0 true w)) := by
  cases b0
  · simpa [signH, signDelta] using eval_pairHPlus t κ f
  · simpa [signH, signDelta] using eval_pairH t κ f

theorem eval_signH_zero {K : Type*} [CommRing K] (b0 : Bool) (t κ : K) :
    eval 0 (signH b0 t κ) = 1 := by
  cases b0
  · exact eval_pairHPlus_zero t κ
  · exact eval_pairH_zero t κ

private theorem eval_mobiusTransform_eq_prod_snd_generic {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (P : MvPolynomial σ R) (g : σ → R) (t κ : R) (f : σ → R)
    (hc : ∀ S : Finset σ, P.coeff (sqExp S) =
      if S.card % 2 = 1 then κ ^ (S.card / 2) * ∏ v ∈ S, g v else 0) :
    eval f (mobiusTransform t P) =
      (∏ v : σ, (1 + (QuadExt.ofR (κ := κ) t + QuadExt.ofR (g v) * QuadExt.s) *
        QuadExt.ofR (f v))).snd := by
  classical
  have hprod :
      (∏ v : σ,
        ((1 : QuadExt R κ) +
          (QuadExt.ofR t + QuadExt.ofR (g v) * QuadExt.s) * QuadExt.ofR (f v))) =
      ∑ S : Finset (σ),
        (QuadExt.s (κ := κ)) ^ S.card *
          QuadExt.ofR ((∏ v ∈ S, g v * f v) * ∏ v ∈ Sᶜ, (1 + t * f v)) := by
    have hsplit : ∀ v : σ,
        ((1 : QuadExt R κ) +
          (QuadExt.ofR t + QuadExt.ofR (g v) * QuadExt.s) * QuadExt.ofR (f v)) =
        QuadExt.s * QuadExt.ofR (g v * f v) + QuadExt.ofR (1 + t * f v) := by
      intro v; apply QuadExt.ext <;> simp
    rw [Finset.prod_congr rfl fun v _ ↦ hsplit v, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hcompl : Finset.univ \ S = Sᶜ := by ext v; simp
    rw [hcompl, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← map_prod,
      mul_assoc, ← map_mul]
  rw [hprod, QuadExt.sum_snd]
  conv_lhs =>
    simp only [mobiusTransform, map_sum, map_mul, eval_C, map_prod, eval_X, map_add, map_one]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [hc]
  by_cases hodd : S.card % 2 = 1
  · have hcard : S.card = 2 * (S.card / 2) + 1 := by omega
    rw [ite_eq_left hodd]
    conv_rhs => rw [hcard, QuadExt.s_pow_odd]
    simp only [QuadExt.mul_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, mul_zero, zero_add]
    rw [Finset.prod_mul_distrib]
    ring
  · have hcard : S.card = 2 * (S.card / 2) := by omega
    rw [ite_eq_right hodd, zero_mul, zero_mul]
    conv_rhs => rw [hcard, QuadExt.s_pow_even, ← map_mul, QuadExt.ofR_snd]

theorem eval_mobiusTransform_QSign_eq_prod_snd {R : Type*} [CommRing R]
    (s : Fin 4 → Bool) (t κ : R) (f : Cube.Vertex 4 → R) :
    eval f (mobiusTransform t (QSign s κ)) =
      (∏ v : Cube.Vertex 4,
        (1 + (QuadExt.ofR (κ := κ) t + QuadExt.ofR (signGrad s v) * QuadExt.s) *
          QuadExt.ofR (f v))).snd := by
  exact eval_mobiusTransform_eq_prod_snd_generic (QSign s κ) (signGrad s) t κ f
    (coeff_QSign_sqExp s κ)

private theorem prod_one_add_s_snd_QSign3 {R : Type*} [CommRing R]
    (s3 : Fin 3 → Bool) (κ : R) (z : Cube.Vertex 3 → R) :
    (∏ w : Cube.Vertex 3,
      (1 + QuadExt.s (κ := κ) * QuadExt.ofR (signGrad3 s3 w * z w))).snd =
      eval z (QSign3 s3 κ) := by
  classical
  have hprod :
      (∏ w : Cube.Vertex 3, ((1 : QuadExt R κ) + QuadExt.s * QuadExt.ofR (signGrad3 s3 w * z w))) =
      ∑ S : Finset (Cube.Vertex 3),
        (QuadExt.s (κ := κ)) ^ S.card * QuadExt.ofR (∏ w ∈ S, signGrad3 s3 w * z w) := by
    have hcomm : ∀ w : Cube.Vertex 3,
        ((1 : QuadExt R κ) + QuadExt.s * QuadExt.ofR (signGrad3 s3 w * z w)) =
          QuadExt.s * QuadExt.ofR (signGrad3 s3 w * z w) + 1 := fun w ↦ add_comm _ _
    rw [Finset.prod_congr rfl fun w _ ↦ hcomm w, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod]
  rw [hprod, QuadExt.sum_snd]
  have hterm : ∀ S : Finset (Cube.Vertex 3),
      ((QuadExt.s (κ := κ)) ^ S.card * QuadExt.ofR (∏ w ∈ S, signGrad3 s3 w * z w)).snd =
        if S.card % 2 = 1 then κ ^ (S.card / 2) * ∏ w ∈ S, signGrad3 s3 w * z w else 0 := by
    intro S
    by_cases hodd : S.card % 2 = 1
    · have hcard : S.card = 2 * (S.card / 2) + 1 := by omega
      rw [ite_eq_left hodd]
      conv_lhs => rw [hcard, QuadExt.s_pow_odd]
      simp only [QuadExt.mul_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, mul_zero, zero_add]
    · have hcard : S.card = 2 * (S.card / 2) := by omega
      rw [ite_eq_right hodd]
      conv_lhs => rw [hcard, QuadExt.s_pow_even, ← map_mul, QuadExt.ofR_snd]
  rw [Finset.sum_congr rfl fun S _ ↦ hterm S]
  unfold QSign3 elemSymSign3
  simp only [eval_sum, eval_mul, eval_C, eval_prod, eval_X, Finset.mul_sum]
  have hrhs : ∑ r ∈ Finset.range 4, ∑ S ∈ (Finset.univ : Finset (Cube.Vertex 3)).powersetCard (2 * r + 1),
        κ ^ r * ∏ w ∈ S, signGrad3 s3 w * z w =
      ∑ r ∈ Finset.range 4, ∑ S ∈ (Finset.univ : Finset (Cube.Vertex 3)).powersetCard (2 * r + 1),
        κ ^ (S.card / 2) * ∏ w ∈ S, signGrad3 s3 w * z w := by
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun S hS ↦ ?_
    have hc : S.card = 2 * r + 1 := (Finset.mem_powersetCard.mp hS).2
    rw [show S.card / 2 = r by omega]
  rw [hrhs, ← Finset.sum_biUnion]
  · rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun S _ ↦ S) ?_ (fun _ _ _ _ h ↦ h) ?_ ?_
    · intro S hS
      have hodd : S.card % 2 = 1 := (Finset.mem_filter.mp hS).2
      have hle : S.card ≤ 8 := by
        calc S.card ≤ Fintype.card (Cube.Vertex 3) := Finset.card_le_univ S
          _ = 8 := by decide
      refine Finset.mem_biUnion.mpr ⟨S.card / 2, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, by omega⟩⟩
    · intro S hS
      obtain ⟨r, _, hSr⟩ := Finset.mem_biUnion.mp hS
      have hc : S.card = 2 * r + 1 := (Finset.mem_powersetCard.mp hSr).2
      exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, by omega⟩, rfl⟩
    · intro S _; rfl
  · intro r1 _ r2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    have c1 := (Finset.mem_powersetCard.mp h1).2
    have c2 := (Finset.mem_powersetCard.mp h2).2
    omega

/-- Exact edge-pairing identity along direction 0 for `mobiusTransform t (QSign s κ)` at ALL 16 sign corners. -/
theorem eval_mobiusTransform_QSign_eq_pairing {K : Type*} [Field K] (s : Fin 4 → Bool) (t κ : K)
    (f : Cube.Vertex 4 → K) (hf : eval f (signH (s 0) t κ) ≠ 0) :
    eval f (mobiusTransform t (QSign s κ)) =
      eval f (signH (s 0) t κ) *
        eval (fun w : Cube.Vertex 3 ↦
          (signPhi (s 0) t κ).eval (f (Fin.insertNth 0 false w)) (f (Fin.insertNth 0 true w)))
          (QSign3 (s ∘ Fin.succ) κ) := by
  have hΔ : ∀ w : Cube.Vertex 3,
      signDelta (s 0) t κ (f (Fin.insertNth 0 false w)) (f (Fin.insertNth 0 true w)) ≠ 0 := by
    rw [eval_signH, Finset.prod_ne_zero_iff] at hf
    exact fun w ↦ hf w (Finset.mem_univ w)
  rw [eval_mobiusTransform_QSign_eq_prod_snd]
  have hsplit :
      (∏ v : Cube.Vertex 4,
        ((1 : QuadExt K κ) +
          (QuadExt.ofR t + QuadExt.ofR (signGrad s v) * QuadExt.s) * QuadExt.ofR (f v))) =
      ∏ w : Cube.Vertex 3,
        (((1 : QuadExt K κ) +
          (QuadExt.ofR t + QuadExt.ofR (signGrad s (Fin.insertNth 0 false w)) * QuadExt.s) *
            QuadExt.ofR (f (Fin.insertNth 0 false w))) *
         ((1 : QuadExt K κ) +
          (QuadExt.ofR t + QuadExt.ofR (signGrad s (Fin.insertNth 0 true w)) * QuadExt.s) *
            QuadExt.ofR (f (Fin.insertNth 0 true w)))) := by
    let e : Bool × Cube.Vertex 3 ≃ Cube.Vertex 4 :=
      { toFun := fun ⟨b, w⟩ ↦ Fin.insertNth 0 b w
        invFun := fun v ↦ (v 0, Fin.removeNth 0 v)
        left_inv := fun ⟨b, w⟩ ↦ by ext <;> simp
        right_inv := fun v ↦ by simp }
    rw [← Equiv.prod_comp e, Fintype.prod_prod_type, Fintype.prod_bool, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ mul_comm _ _
  have hpair : ∀ w : Cube.Vertex 3,
      (((1 : QuadExt K κ) +
        (QuadExt.ofR t + QuadExt.ofR (signGrad s (Fin.insertNth 0 false w)) * QuadExt.s) *
          QuadExt.ofR (f (Fin.insertNth 0 false w))) *
       ((1 : QuadExt K κ) +
        (QuadExt.ofR t + QuadExt.ofR (signGrad s (Fin.insertNth 0 true w)) * QuadExt.s) *
          QuadExt.ofR (f (Fin.insertNth 0 true w)))) =
      QuadExt.ofR (signDelta (s 0) t κ (f (Fin.insertNth 0 false w)) (f (Fin.insertNth 0 true w))) *
        (1 + QuadExt.s (κ := κ) *
          QuadExt.ofR (signGrad3 (s ∘ Fin.succ) w *
            (signPhi (s 0) t κ).eval (f (Fin.insertNth 0 false w))
              (f (Fin.insertNth 0 true w)))) := by
    intro w
    set a := f (Fin.insertNth 0 false w)
    set b := f (Fin.insertNth 0 true w)
    set gw : K := signGrad3 (s ∘ Fin.succ) w
    have hgw2 : gw * gw = 1 := signGrad3_mul_self (s ∘ Fin.succ) w
    have hΔw : signDelta (s 0) t κ a b ≠ 0 := hΔ w
    rw [signGrad_insertNth_zero_false, signGrad_insertNth_zero_true]
    cases hs0 : s 0 with
    | false =>
      have hΔ' : pairDeltaPlus t κ a b ≠ 0 := by simpa [signDelta, hs0] using hΔw
      have hφ : (signPhi false t κ).eval a b = (a + b + 2 * t * a * b) / pairDeltaPlus t κ a b := by
        simp [signPhi, pairPhiPlus, pairDeltaPlus, RatFun2.eval]
      simp only [signDelta, signVal_false, one_mul, Bool.false_eq_true, ↓reduceIte]
      rw [hφ]
      apply QuadExt.ext
      · simp only [QuadExt.mul_fst, QuadExt.mul_snd, QuadExt.add_fst, QuadExt.add_snd,
          QuadExt.one_fst, QuadExt.one_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, QuadExt.s_fst,
          QuadExt.s_snd, pairDeltaPlus]
        linear_combination κ * a * b * hgw2
      · simp only [QuadExt.mul_fst, QuadExt.mul_snd, QuadExt.add_fst, QuadExt.add_snd,
          QuadExt.one_fst, QuadExt.one_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, QuadExt.s_fst,
          QuadExt.s_snd, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one]
        rw [show pairDeltaPlus t κ a b * (gw * ((a + b + 2 * t * a * b) / pairDeltaPlus t κ a b)) =
            gw * (a + b + 2 * t * a * b) by field_simp [hΔ']]
        ring
    | true =>
      have hΔ' : pairDelta t κ a b ≠ 0 := by simpa [signDelta, hs0] using hΔw
      have hφ : (signPhi true t κ).eval a b = (b - a) / pairDelta t κ a b := by
        simp [signPhi, pairPhi, pairDelta, RatFun2.eval]
      simp only [signDelta, signVal_true, neg_one_mul, ↓reduceIte]
      rw [hφ]
      apply QuadExt.ext
      · simp only [QuadExt.mul_fst, QuadExt.mul_snd, QuadExt.add_fst, QuadExt.add_snd,
          QuadExt.one_fst, QuadExt.one_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, QuadExt.s_fst,
          QuadExt.s_snd, pairDelta]
        linear_combination -(κ * a * b * hgw2)
      · simp only [QuadExt.mul_fst, QuadExt.mul_snd, QuadExt.add_fst, QuadExt.add_snd,
          QuadExt.one_fst, QuadExt.one_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, QuadExt.s_fst,
          QuadExt.s_snd, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one]
        rw [show pairDelta t κ a b * (gw * ((b - a) / pairDelta t κ a b)) =
            gw * (b - a) by field_simp [hΔ']]
        ring
  rw [hsplit, Finset.prod_congr rfl fun w _ ↦ hpair w, Finset.prod_mul_distrib,
    ← map_prod, ← eval_signH]
  simp only [QuadExt.mul_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, zero_mul, add_zero,
    prod_one_add_s_snd_QSign3]

private theorem eval_mobiusTransform_QSign_zero {K : Type*} [CommRing K]
    (s : Fin 4 → Bool) (t κ : K) :
    eval 0 (mobiusTransform t (QSign s κ)) = 0 := by
  rw [eval_mobiusTransform_QSign_eq_prod_snd]
  simp

private theorem eval_pderiv_mobiusTransform_QSign_zero {K : Type*} [CommRing K]
    (s : Fin 4 → Bool) (t κ : K) (v : Cube.Vertex 4) :
    eval 0 (pderiv v (mobiusTransform t (QSign s κ))) = signGrad s v := by
  classical
  rw [eval_zero_pderiv_eq_coeff_single, coeff_mobiusTransform_sqExp]
  have hpow : ({v} : Finset (Cube.Vertex 4)).powerset = {∅, {v}} := by
    ext S; simp [Finset.subset_singleton_iff]
  rw [hpow, Finset.sum_pair (Finset.singleton_ne_empty v).symm, coeff_QSign_sqExp, coeff_QSign_sqExp]
  simp

private theorem localPoleFree_one_sign {K : Type*} [Field K] (b : Bool) (f : Cube.Vertex 4 → K) :
    LocalPoleFree (1 : MobPair K) b f := fun v ↦ by
  have hc : component (1 : MobPair K) (vertexParity b v) = 1 := by
    unfold component; split_ifs <;> rfl
  simp [NonPole, hc]

private theorem actSystem_one_sign {K : Type*} [Field K] (Q : (Cube.Vertex 4 → K) → K)
    (b : Bool) (f : Cube.Vertex 4 → K) :
    actSystem (1 : MobPair K) (autonomous Q) b f ↔ Q f = 0 := by
  have : (fun v ↦ mob (component (1 : MobPair K) (vertexParity b v))⁻¹ (f v)) = f := by
    funext v
    have hc : component (1 : MobPair K) (vertexParity b v) = 1 := by
      unfold component; split_ifs <;> rfl
    simp [hc, mob]
  simp only [actSystem, autonomous, this]

/-- Explicit potential lift of `mobiusTransform t (QSign s κ)` along direction 0 for ALL 16 sign corners. -/
theorem potentialLift_mobius_QSign {K : Type*} [Field K] [CharZero K]
    (s : Fin 4 → Bool) (t κ : K)
    (hirr : Irreducible (mobiusTransform t (QSign s κ))) :
    PotentialLift (polyFn (mobiusTransform t (QSign s κ))) 0 1 false
      (fun _ ↦ signPhi (s 0) t κ) (fun z ↦ eval z (QSign3 (s ∘ Fin.succ) κ) = 0)
      (signH (s 0) t κ) := by
  have hgen : GenericIn {f | eval f (signH (s 0) t κ) ≠ 0}
      (SolLocus (polyFn (mobiusTransform t (QSign s κ))) 1 false) :=
    genericIn_of_irreducible_multiaffine hirr (degreeOf_mobiusTransform_le_one t (QSign s κ) top4V)
      0 (eval_mobiusTransform_QSign_zero s t κ)
      (by rw [eval_pderiv_mobiusTransform_QSign_zero, signGrad_top4V]; exact one_ne_zero)
      (by rw [eval_signH_zero]; exact one_ne_zero)
  refine ⟨hgen, fun f hf ↦ ⟨localPoleFree_one_sign false f, fun w ↦ ?_, ?_⟩⟩
  · have hΔ := eval_signH (s 0) t κ f ▸ hf
    rw [Finset.prod_ne_zero_iff] at hΔ
    have hw := hΔ w (Finset.mem_univ w)
    cases hs0 : s 0 with
    | false => simpa [RatFun2.Defined, signPhi, signDelta, hs0, pairPhiPlus, pairDeltaPlus] using hw
    | true => simpa [RatFun2.Defined, signPhi, signDelta, hs0, pairPhi, pairDelta] using hw
  · rw [actSystem_one_sign]
    change eval f (mobiusTransform t (QSign s κ)) = 0 ↔ _
    rw [eval_mobiusTransform_QSign_eq_pairing s t κ f hf, mul_eq_zero]
    simp [hf]

/-- Every irreducible Möbius transform of `QSign s κ` fails `E1Edge`, at ALL 16 sign corners `s`. -/
theorem not_e1Edge_of_mobius_QSign {K : Type*} [Field K] [CharZero K]
    (s : Fin 4 → Bool) (t κ : K)
    (hirr : Irreducible (mobiusTransform t (QSign s κ))) :
    ¬ E1Edge (polyFn (mobiusTransform t (QSign s κ))) :=
  fun h ↦ h _ _ _ _ _ _ (potentialLift_mobius_QSign s t κ hirr)

/-! ## Conditional BHCC exclusion at any of the 16 sign corners -/

private noncomputable def shiftEquivSign {K : Type*} [Field K] (c : K) :
    MvPolynomial (Cube.Vertex 4) K ≃ₐ[K] MvPolynomial (Cube.Vertex 4) K :=
  AlgEquiv.ofAlgHom
    (aeval fun v ↦ X v + C c)
    (aeval fun v ↦ X v - C c)
    (by apply MvPolynomial.algHom_ext; intro v; simp)
    (by apply MvPolynomial.algHom_ext; intro v; simp)

private theorem shiftEquivSign_eq_substitute {K : Type*} [Field K] (c : K)
    (P : MvPolynomial (Cube.Vertex 4) K) :
    shiftEquivSign c P = AffineCubeConjugacy.substitute (fun _ ↦ 1) (fun _ ↦ c) P := by
  have h : (shiftEquivSign c : MvPolynomial (Cube.Vertex 4) K →ₐ[K] MvPolynomial (Cube.Vertex 4) K) =
      bind₁ (fun v ↦ C 1 * X v + C c) := by
    apply MvPolynomial.algHom_ext; intro v; simp [shiftEquivSign]
  exact AlgHom.congr_fun h P

private theorem eval_shiftEquivSign {K : Type*} [Field K] (c : K) (f : Cube.Vertex 4 → K)
    (P : MvPolynomial (Cube.Vertex 4) K) :
    eval f (shiftEquivSign c P) = eval (fun v ↦ f v + c) P := by
  rw [shiftEquivSign_eq_substitute, AffineCubeConjugacy.eval_substitute]; simp

private theorem pderiv_shiftEquivSign {K : Type*} [Field K] (c : K) (v : Cube.Vertex 4)
    (P : MvPolynomial (Cube.Vertex 4) K) :
    pderiv v (shiftEquivSign c P) = shiftEquivSign c (pderiv v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [shiftEquivSign]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p u ih =>
    have hX : shiftEquivSign c (X u) = X u + C c := by simp [shiftEquivSign]
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hX, ih]
    simp only [map_add, pderiv_C, add_zero, pderiv_X]
    by_cases huv : u = v
    · subst huv; simp
    · simp [Pi.single_eq_of_ne huv]

private theorem degreeOf_shiftEquivSign_le_one {K : Type*} [Field K] (c : K)
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : ∀ v, P.degreeOf v ≤ 1) (v : Cube.Vertex 4) :
    (shiftEquivSign c P).degreeOf v ≤ 1 := by
  classical
  conv_lhs => rw [eq_sum_sqExp_of_multiaffine hP]
  rw [map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  have hterm : shiftEquivSign c (C (P.coeff (sqExp S)) * ∏ u ∈ S, X u) =
      ∑ T ∈ S.powerset, C (P.coeff (sqExp S) * c ^ (S.card - T.card)) * ∏ u ∈ T, X u := by
    rw [map_mul, map_prod]
    have hC : shiftEquivSign c (C (P.coeff (sqExp S))) = C (P.coeff (sqExp S)) := by simp [shiftEquivSign]
    have hX : ∀ u ∈ S, shiftEquivSign c (X u) = X u + C c := fun u _ ↦ by simp [shiftEquivSign]
    rw [hC, Finset.prod_congr rfl hX, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT), ← map_pow,
      map_mul]
    ring
  rw [hterm]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun T _ ↦ ?_)
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_X_le_one T v)

private def transGLSign {K : Type*} [Field K] (c : K) : GL (Fin 2) K :=
  ⟨!![1, -c; 0, 1], !![1, c; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private theorem nonPole_transGLSign_inv {K : Type*} [Field K] (c y : K) :
    NonPole (transGLSign c)⁻¹ y := by
  simp [NonPole, transGLSign]

private theorem mob_transGLSign_inv {K : Type*} [Field K] (c y : K) :
    mob (transGLSign c)⁻¹ y = y + c := by
  simp [mob, transGLSign]

/-- Conditional on all-degree classification at sign corner `s : Fin 4 → Bool`, no `IsBHCCPoly`
over an algebraically closed characteristic-zero field has a constant root `c` with gradient
`l * signGrad s v` (`l ≠ 0`). -/
theorem not_isBHCCPoly_of_signCorner_constantRoot_of_classification.{u}
    (s : Fin 4 → Bool)
    (hclass : ∀ {K : Type u} [Field K] [CharZero K] (P : MvPolynomial (Cube.Vertex 4) K),
      (∀ v, P.degreeOf v ≤ 1) → Consistent5 (polyFn P) → eval 0 P = 0 →
      (∀ v, eval 0 (pderiv v P) = signGrad s v) → ∃ t κ : K, P = mobiusTransform t (QSign s κ))
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    (P : MvPolynomial (Cube.Vertex 4) K) (c l : K) (hl : l ≠ 0)
    (hbhcc : IsBHCCPoly P)
    (hroot : polyFn P (fun _ ↦ c) = 0)
    (hgrad : ∀ v, eval (fun _ ↦ c) (pderiv v P) = l * signGrad s v) : False := by
  set P₀ : MvPolynomial (Cube.Vertex 4) K := C l⁻¹ * shiftEquivSign c P
  have hP₀_eval : ∀ f : Cube.Vertex 4 → K, polyFn P₀ f = l⁻¹ * polyFn P (fun v ↦ f v + c) := by
    intro f; simp [P₀, polyFn, eval_shiftEquivSign]
  have hP₀_ma : ∀ v, P₀.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_C_mul_le _ _ _).trans (degreeOf_shiftEquivSign_le_one c hbhcc.multiaffine v)
  have hP₀_cons : Consistent5 (polyFn P₀) := by
    obtain ⟨_, _, _, hc, _, _⟩ := hbhcc
    refine AffineCubeConjugacy.consistent5_of_face_affine (fun _ ↦ 1) (fun _ ↦ c) (fun _ _ ↦ l)
      (fun _ ↦ one_ne_zero) (fun _ _ ↦ hl) (fun i b f ↦ ?_) hc
    rw [hP₀_eval]
    simp only [one_mul, ← mul_assoc, mul_inv_cancel₀ hl, one_mul]
  have hP₀_zero : eval 0 P₀ = 0 := by
    have h := hP₀_eval 0
    simp only [polyFn, Pi.zero_apply, zero_add] at h
    have hroot' : eval (fun _ ↦ c) P = 0 := hroot
    rw [h, hroot', mul_zero]
  have hP₀_grad : ∀ v, eval 0 (pderiv v P₀) = signGrad s v := by
    intro v
    simp only [P₀, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
      pderiv_shiftEquivSign, map_mul, eval_C, eval_shiftEquivSign, Pi.zero_apply, zero_add, hgrad v]
    rw [← mul_assoc, inv_mul_cancel₀ hl, one_mul]
  obtain ⟨t, κ, hP₀_eq⟩ := hclass P₀ hP₀_ma hP₀_cons hP₀_zero hP₀_grad
  have hP₀_irr : Irreducible P₀ := by
    have hP_irr : Irreducible P := irreducible_of_absIrreducible_of_isAlgClosed hbhcc.1
    have hshift_irr : Irreducible (shiftEquivSign c P) := hP_irr.map (shiftEquivSign c).toMulEquiv
    have hunit : IsUnit (C l⁻¹ : MvPolynomial (Cube.Vertex 4) K) :=
      (isUnit_iff_ne_zero.mpr (inv_ne_zero hl)).map C
    exact (Associated.irreducible ⟨hunit.unit, mul_comm _ _⟩ hshift_irr)
  have hmob_irr : Irreducible (mobiusTransform t (QSign s κ)) := hP₀_eq ▸ hP₀_irr
  have hlift := potentialLift_mobius_QSign s t κ hmob_irr
  rw [← hP₀_eq] at hlift
  let γ : MobPair K := (transGLSign c, transGLSign c)
  have hpf : ∀ f : Cube.Vertex 4 → K, LocalPoleFree γ false f := fun f v ↦ by
    have hc : component γ (vertexParity false v) = transGLSign c := by
      unfold component; split_ifs <;> rfl
    rw [hc]; exact nonPole_transGLSign_inv c (f v)
  have hact : ∀ f : Cube.Vertex 4 → K,
      actSystem γ (autonomous (polyFn P)) false f ↔ polyFn P₀ f = 0 := by
    intro f
    have hpull : (fun v ↦ mob (component γ (vertexParity false v))⁻¹ (f v)) =
        fun v ↦ f v + c := by
      funext v
      have hc : component γ (vertexParity false v) = transGLSign c := by
        unfold component; split_ifs <;> rfl
      rw [hc, mob_transGLSign_inv]
    change polyFn P (fun v ↦ mob (component γ (vertexParity false v))⁻¹ (f v)) = 0 ↔ _
    rw [hpull, hP₀_eval, mul_eq_zero, or_iff_right (inv_ne_zero hl)]
  have hsol : SolLocus (polyFn P) γ false = SolLocus (polyFn P₀) 1 false := by
    ext f; rw [solLocus_one]
    simp only [SolLocus, Set.mem_ofPred_eq, hpf, true_and, hact]
  have hliftP : PotentialLift (polyFn P) 0 γ false (fun _ ↦ signPhi (s 0) t κ)
      (fun z ↦ eval z (QSign3 (s ∘ Fin.succ) κ) = 0) (signH (s 0) t κ) := by
    refine ⟨hsol.symm ▸ hlift.1, fun f hf ↦ ?_⟩
    obtain ⟨_, hdef, hiff⟩ := hlift.2 f hf
    rw [actSystem_one_sign] at hiff
    exact ⟨hpf f, hdef, (hact f).trans hiff⟩
  exact hbhcc.e1Edge 0 γ false (fun _ ↦ signPhi (s 0) t κ)
    (fun z ↦ eval z (QSign3 (s ∘ Fin.succ) κ) = 0) (signH (s 0) t κ) hliftP

/-! ## Unified formal 5-cube consistency of `QSign s κ` for all 16 sign corners -/

private def linLowerTopSign {R : Type*} [CommRing R] (s : Fin 4 → Bool)
    (z : InitialData 4 R) (j : Fin 5) : R :=
  -∑ v ∈ (Finset.univ : Finset (Cube.Vertex 4)).erase top4V,
    signGrad s v * (if h : weight (Fin.insertNth j false v) < 4 then z ⟨_, h⟩ else 0)

private def linExt1Sign {R : Type*} [CommRing R] (s : Fin 4 → Bool)
    (z : InitialData 4 R) (x : Cube.Vertex 5) : R :=
  if h : weight x < 4 then z ⟨x, h⟩
  else if weight x = 4 then linLowerTopSign s z (missCoord x)
  else 0

private def linUpperTopSign {R : Type*} [CommRing R] (s : Fin 4 → Bool)
    (z : InitialData 4 R) (i : Fin 5) : R :=
  -∑ v ∈ (Finset.univ : Finset (Cube.Vertex 4)).erase top4V,
    signGrad s v * linExt1Sign s z (Fin.insertNth i true v)

private def linSolSign {R : Type*} [CommRing R] (s : Fin 4 → Bool)
    (z : InitialData 4 R) (x : Cube.Vertex 5) : R :=
  if x = top5V then linUpperTopSign s z 0 else linExt1Sign s z x

private theorem succAbove_succ_eq_castSucc {k m : Fin 4} (hmk : m ≠ k) :
    k.succ.succAbove m = k.castSucc.succAbove m := by
  revert k m hmk; decide

private theorem insertNth_castSucc_succ_eq_of_eq (k : Fin 4) (b : Bool) (v : Cube.Vertex 4)
    (hv : v k = b) :
    (Fin.insertNth k.castSucc b v : Cube.Vertex 5) = Fin.insertNth k.succ b v := by
  funext j
  by_cases hj0 : j = k.castSucc
  · subst hj0
    rw [Fin.insertNth_apply_same]
    have hpred : k.succ.succAbove k = k.castSucc := by simp [Fin.succAbove]
    rw [← hpred, Fin.insertNth_apply_succAbove, hv]
  · by_cases hj1 : j = k.succ
    · subst hj1
      rw [Fin.insertNth_apply_same]
      have hpred : k.castSucc.succAbove k = k.succ := by simp [Fin.succAbove]
      rw [← hpred, Fin.insertNth_apply_succAbove, hv]
    · obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hj0
      have hmk : m ≠ k := fun h ↦ hj1 (by rw [← hm, h]; simp [Fin.succAbove])
      rw [← hm, Fin.insertNth_apply_succAbove, ← succAbove_succ_eq_castSucc hmk,
        Fin.insertNth_apply_succAbove]

private theorem insertNth_castSucc_true_eq_succ_false (k : Fin 4) (v : Cube.Vertex 4)
    (hv : v k = false) :
    (Fin.insertNth k.castSucc true v : Cube.Vertex 5) =
      Fin.insertNth (α := fun _ ↦ Bool) k.succ false (Function.update v k true) := by
  funext j
  by_cases hj0 : j = k.castSucc
  · subst hj0
    rw [Fin.insertNth_apply_same]
    have hpred : k.succ.succAbove k = k.castSucc := by simp [Fin.succAbove]
    rw [← hpred, Fin.insertNth_apply_succAbove, Function.update_self]
  · by_cases hj1 : j = k.succ
    · subst hj1
      rw [Fin.insertNth_apply_same]
      have hpred : k.castSucc.succAbove k = k.succ := by simp [Fin.succAbove]
      rw [← hpred, Fin.insertNth_apply_succAbove, hv]
    · obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hj0
      have hmk : m ≠ k := fun h ↦ hj1 (by rw [← hm, h]; simp [Fin.succAbove])
      rw [← hm, Fin.insertNth_apply_succAbove, ← succAbove_succ_eq_castSucc hmk,
        Fin.insertNth_apply_succAbove, Function.update_of_ne hmk]

private theorem insertNth_succ_true_eq_castSucc_false (k : Fin 4) (v : Cube.Vertex 4)
    (hv : v k = false) :
    (Fin.insertNth k.succ true v : Cube.Vertex 5) =
      Fin.insertNth (α := fun _ ↦ Bool) k.castSucc false (Function.update v k true) := by
  funext j
  by_cases hj0 : j = k.castSucc
  · subst hj0
    rw [Fin.insertNth_apply_same]
    have hpred : k.succ.succAbove k = k.castSucc := by simp [Fin.succAbove]
    rw [← hpred, Fin.insertNth_apply_succAbove, hv]
  · by_cases hj1 : j = k.succ
    · subst hj1
      rw [Fin.insertNth_apply_same]
      have hpred : k.castSucc.succAbove k = k.succ := by simp [Fin.succAbove]
      rw [← hpred, Fin.insertNth_apply_succAbove, Function.update_self]
    · obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hj0
      have hmk : m ≠ k := fun h ↦ hj1 (by rw [← hm, h]; simp [Fin.succAbove])
      rw [← hm, Fin.insertNth_apply_succAbove, ← succAbove_succ_eq_castSucc hmk,
        Fin.insertNth_apply_succAbove, Function.update_of_ne hmk]

private theorem signGrad_update_true {R : Type*} [CommRing R] (s : Fin 4 → Bool) (k : Fin 4)
    (v : Cube.Vertex 4) (hv : v k = false) :
    signGrad (R := R) s v = signVal (s k) * signGrad s (Function.update v k true) := by
  unfold signGrad
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [hv, ite_true, Function.update_self, Bool.true_eq_false, ite_false, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem weight_insertNth_false_lt_four (i : Fin 5) {u : Cube.Vertex 4} (hu : u ≠ top4V) :
    weight (Fin.insertNth i false u) < 4 := by
  have hwf : weight (Fin.insertNth i false u) = weight u := by
    unfold weight
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ i]
    simp
  rw [hwf]
  have hle : weight u ≤ 4 := by
    calc weight u ≤ Fintype.card (Fin 4) := Finset.card_le_univ _
      _ = 4 := by decide
  by_contra hge
  have h4 : weight u = 4 := by omega
  apply hu; funext j
  have hall : Finset.univ.filter (fun m : Fin 4 ↦ u m = true) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [weight] using h4)
  have hj : j ∈ Finset.univ.filter (fun m : Fin 4 ↦ u m = true) := by
    rw [hall]; exact Finset.mem_univ j
  exact (Finset.mem_filter.mp hj).2

private theorem sum_false_upper_eq {R : Type*} [CommRing R] (s : Fin 4 → Bool)
    (z : InitialData 4 R) (k : Fin 4) (i₀ i₁ : Fin 5)
    (hswap : ∀ v : Cube.Vertex 4, v k = false →
      (Fin.insertNth i₀ true v : Cube.Vertex 5) =
        Fin.insertNth (α := fun _ ↦ Bool) i₁ false (Function.update v k true)) :
    (∑ v ∈ ((Finset.univ : Finset (Cube.Vertex 4)).erase top4V).filter (fun v ↦ v k = false),
      signGrad s v * linExt1Sign s z (Fin.insertNth i₀ true v)) =
    -signVal (s k) *
      ∑ u ∈ ((Finset.univ : Finset (Cube.Vertex 4)).erase top4V).filter (fun u ↦ u k = false),
        signGrad s u * linExt1Sign s z (Fin.insertNth i₁ false u) := by
  classical
  let vk : Cube.Vertex 4 := Function.update top4V k false
  have hvk_mem : vk ∈ ((Finset.univ : Finset (Cube.Vertex 4)).erase top4V).filter (fun v ↦ v k = false) := by
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, vk, Function.update_self]
    intro h; have := congrFun h k; simp [top4V] at this
  have hvk_upd : Function.update vk k true = top4V := by
    funext j; by_cases hj : j = k
    · subst hj; simp [vk, top4V]
    · simp [vk, hj, top4V]
  have hvk_grad : signGrad (R := R) s vk = signVal (s k) := by
    rw [signGrad_update_true s k vk (by simp [vk]), hvk_upd, signGrad_top4V, mul_one]
  have hvk_ext : linExt1Sign s z (Fin.insertNth i₀ true vk) = linLowerTopSign s z i₁ := by
    rw [hswap vk (by simp [vk]), hvk_upd]
    simp [linExt1Sign, weight_insertNth_false_top, missCoord_insertNth_false_top]
  rw [← Finset.add_sum_erase _ _ hvk_mem, hvk_grad, hvk_ext]
  -- Biject the remaining `v k = false, v ≠ vk` with `u ≠ top4V, u k = true` via `Function.update · k true`.
  have hbij :
      ∑ v ∈ (((Finset.univ : Finset (Cube.Vertex 4)).erase top4V).filter (fun v ↦ v k = false)).erase vk,
        signGrad s v * linExt1Sign s z (Fin.insertNth i₀ true v) =
      signVal (s k) *
        ∑ u ∈ ((Finset.univ : Finset (Cube.Vertex 4)).erase top4V).filter (fun u ↦ u k = true),
          signGrad s u * linExt1Sign s z (Fin.insertNth i₁ false u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun v _ ↦ Function.update v k true) ?_ ?_ ?_ ?_
    · intro v hv
      have hne_vk : v ≠ vk := Finset.ne_of_mem_erase hv
      have hvk_f : v k = false := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Function.update_self]
      intro h; apply hne_vk
      funext j; by_cases hj : j = k
      · subst hj; simp [vk, hvk_f]
      · have := congrFun h j; simpa [vk, hj] using this
    · intro v1 hv1 v2 hv2 heq
      have h1 : v1 k = false := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv1)).2
      have h2 : v2 k = false := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv2)).2
      funext j; by_cases hj : j = k
      · subst hj; rw [h1, h2]
      · have := congrFun heq j; simpa [hj] using this
    · intro u hu
      have hne_top : u ≠ top4V := (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).1
      have huk : u k = true := (Finset.mem_filter.mp hu).2
      refine ⟨Function.update u k false, ?_, ?_⟩
      · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, Function.update_self]
        refine ⟨fun h ↦ hne_top ?_, fun h ↦ ?_⟩
        · funext j; by_cases hj : j = k
          · subst hj; simp [top4V, huk]
          · have := congrFun h j; simpa [vk, hj] using this
        · have := congrFun h k; simp [top4V] at this
      · funext j; by_cases hj : j = k
        · subst hj; simp [huk]
        · simp [hj]
    · intro v hv
      have hvk_f : v k = false := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
      rw [signGrad_update_true s k v hvk_f, hswap v hvk_f, mul_assoc]
  rw [hbij]
  -- Now expand `linLowerTopSign s z i₁` by splitting `Finset.univ.erase top4V` into `u k = true` and `u k = false`.
  have hlow_eq : linLowerTopSign s z i₁ =
      -∑ u ∈ (Finset.univ : Finset (Cube.Vertex 4)).erase top4V,
        signGrad s u * linExt1Sign s z (Fin.insertNth i₁ false u) := by
    unfold linLowerTopSign
    congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hlt := weight_insertNth_false_lt_four i₁ (Finset.ne_of_mem_erase hu)
    simp [linExt1Sign, hlt]
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (Cube.Vertex 4)).erase top4V) (fun u ↦ u k = true)
    (fun u ↦ signGrad s u * linExt1Sign s z (Fin.insertNth i₁ false u))).symm
  have hnot_eq : ((Finset.univ : Finset (Cube.Vertex 4)).erase top4V).filter (fun u ↦ ¬ u k = true) =
      ((Finset.univ : Finset (Cube.Vertex 4)).erase top4V).filter (fun u ↦ u k = false) := by
    ext u; simp
  rw [hnot_eq] at hsplit
  rw [hlow_eq, hsplit]
  ring

private theorem linUpperTopSign_succ_eq_castSucc {R : Type*} [CommRing R] (s : Fin 4 → Bool)
    (z : InitialData 4 R) (k : Fin 4) :
    linUpperTopSign s z k.succ = linUpperTopSign s z k.castSucc := by
  unfold linUpperTopSign
  congr 1
  have hsplit1 := (Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (Cube.Vertex 4)).erase top4V) (fun v ↦ v k = true)
    (fun v ↦ signGrad s v * linExt1Sign s z (Fin.insertNth k.succ true v))).symm
  have hsplit0 := (Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (Cube.Vertex 4)).erase top4V) (fun v ↦ v k = true)
    (fun v ↦ signGrad s v * linExt1Sign s z (Fin.insertNth k.castSucc true v))).symm
  have hnot_eq : ((Finset.univ : Finset (Cube.Vertex 4)).erase top4V).filter (fun v ↦ ¬ v k = true) =
      ((Finset.univ : Finset (Cube.Vertex 4)).erase top4V).filter (fun v ↦ v k = false) := by
    ext v; simp
  rw [hnot_eq] at hsplit1 hsplit0
  rw [hsplit1, hsplit0]
  congr 1
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [insertNth_castSucc_succ_eq_of_eq k true v (Finset.mem_filter.mp hv).2]
  · rw [sum_false_upper_eq s z k k.succ k.castSucc (insertNth_succ_true_eq_castSucc_false k),
      sum_false_upper_eq s z k k.castSucc k.succ (insertNth_castSucc_true_eq_succ_false k)]
    congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [insertNth_castSucc_succ_eq_of_eq k false u (Finset.mem_filter.mp hu).2]

private theorem linUpperTopSign_eq_zero {R : Type*} [CommRing R] (s : Fin 4 → Bool)
    (z : InitialData 4 R) (i : Fin 5) :
    linUpperTopSign s z i = linUpperTopSign s z 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ k ih => exact (linUpperTopSign_succ_eq_castSucc s z k).trans ih

private theorem linSolSign_face {R : Type*} [CommRing R] (s : Fin 4 → Bool)
    (z : InitialData 4 R) (i : Fin 5) (b : Bool) :
    ∑ v : Cube.Vertex 4, signGrad s v * linSolSign s z (Fin.insertNth i b v) = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V), signGrad_top4V, one_mul]
  cases b with
  | false =>
    have htop_ne : Fin.insertNth i false top4V ≠ top5V := fun h ↦ by
      have := congrFun h i; simp [top5V] at this
    have hw4 : weight (Fin.insertNth i false top4V) = 4 := weight_insertNth_false_top i
    have hmc : missCoord (Fin.insertNth i false top4V) = i := missCoord_insertNth_false_top i
    have htop_val : linSolSign s z (Fin.insertNth i false top4V) = linLowerTopSign s z i := by
      simp [linSolSign, htop_ne, linExt1Sign, hw4, hmc]
    rw [htop_val]
    have hrest : ∑ v ∈ Finset.univ.erase top4V, signGrad s v * linSolSign s z (Fin.insertNth i false v) =
        -linLowerTopSign s z i := by
      unfold linLowerTopSign; rw [neg_neg]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne4 : v ≠ top4V := Finset.ne_of_mem_erase hv
      have hlt : weight (Fin.insertNth i false v) < 4 := weight_insertNth_false_lt_four i hne4
      have hne5 : Fin.insertNth i false v ≠ top5V := fun h ↦ by
        have := congrFun h i; simp [top5V] at this
      simp [linSolSign, hne5, linExt1Sign, hlt]
    rw [hrest, add_neg_cancel]
  | true =>
    have htop_eq : Fin.insertNth i true top4V = top5V := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [top5V]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [top4V, top5V]
    have htop_val : linSolSign s z (Fin.insertNth i true top4V) = linUpperTopSign s z i := by
      rw [htop_eq, linSolSign, ite_eq_left rfl]
      exact (linUpperTopSign_eq_zero s z i).symm
    rw [htop_val]
    have hrest : ∑ v ∈ Finset.univ.erase top4V, signGrad s v * linSolSign s z (Fin.insertNth i true v) =
        -linUpperTopSign s z i := by
      unfold linUpperTopSign; rw [neg_neg]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne4 : v ≠ top4V := Finset.ne_of_mem_erase hv
      have hne5 : Fin.insertNth i true v ≠ top5V := fun h ↦ by
        apply hne4; funext k
        have := congrFun h (i.succAbove k)
        simpa [top5V] using this
      simp [linSolSign, hne5]
    rw [hrest, add_neg_cancel]

private theorem linSolSign_initial {R : Type*} [CommRing R] (s : Fin 4 → Bool)
    (z : InitialData 4 R) (v : InitialVertex 4) :
    linSolSign s z v.val = z v := by
  have hne : v.val ≠ top5V := fun h ↦ by
    have hv := v.2; rw [h, weight_top5] at hv; omega
  simp [linSolSign, hne, linExt1Sign, v.2]

private theorem linSolSign_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (s : Fin 4 → Bool) (z : InitialData 4 R) (x : Cube.Vertex 5) :
    φ (linSolSign s z x) = linSolSign s (fun v ↦ φ (z v)) x := by
  have hlow : ∀ j : Fin 5, φ (linLowerTopSign s z j) = linLowerTopSign s (fun v ↦ φ (z v)) j := by
    intro j; unfold linLowerTopSign
    rw [map_neg, map_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun v _ ↦ ?_)
    rw [map_mul, signGrad_map]
    split_ifs <;> simp
  have hext : ∀ w : Cube.Vertex 5, φ (linExt1Sign s z w) = linExt1Sign s (fun v ↦ φ (z v)) w := by
    intro w; unfold linExt1Sign
    split_ifs <;> simp [hlow]
  have hup : ∀ i : Fin 5, φ (linUpperTopSign s z i) = linUpperTopSign s (fun v ↦ φ (z v)) i := by
    intro i; unfold linUpperTopSign
    rw [map_neg, map_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun v _ ↦ ?_)
    rw [map_mul, signGrad_map, hext]
  unfold linSolSign
  split_ifs
  · exact hup 0
  · exact hext x

private theorem linSolSign_zero {R : Type*} [CommRing R] (s : Fin 4 → Bool) (x : Cube.Vertex 5) :
    linSolSign (R := R) s 0 x = 0 := by
  have hlow : ∀ j : Fin 5, linLowerTopSign (R := R) s 0 j = 0 := fun j ↦ by
    unfold linLowerTopSign; simp
  have hext : ∀ w : Cube.Vertex 5, linExt1Sign (R := R) s 0 w = 0 := fun w ↦ by
    unfold linExt1Sign; split_ifs <;> simp [hlow]
  have hup : ∀ i : Fin 5, linUpperTopSign (R := R) s 0 i = 0 := fun i ↦ by
    unfold linUpperTopSign; simp [hext]
  unfold linSolSign; split_ifs <;> simp [hup, hext]

/-! ### Self-contained `exp(2 s θ_κ)` ODE helper for `exists_series_completion_QSign` -/

private theorem constantCoeff_map_eq' {R S : Type*} [CommSemiring R] [CommSemiring S] (h : R →+* S)
    (f : PowerSeries R) : PowerSeries.constantCoeff (f.map h) = h (PowerSeries.constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem derivative_map' {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    (f : PowerSeries R) : d⁄dX (f.map h) = (d⁄dX f).map h := by
  ext n; simp [PowerSeries.coeff_derivative]

private theorem constantCoeff_subst_exp' {A : Type*} [CommRing A] [Algebra ℚ A]
    {u : PowerSeries A} (hu : PowerSeries.constantCoeff u = 0) :
    PowerSeries.constantCoeff ((PowerSeries.exp A).subst u) = 1 := by
  rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hu,
    PowerSeries.constantCoeff_exp, map_one]

private theorem subst_map_eq' {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    {a : PowerSeries R} (ha : PowerSeries.HasSubst a) (f : PowerSeries R) :
    PowerSeries.subst (PowerSeries.map h a) (PowerSeries.map h f) =
      PowerSeries.map h (PowerSeries.subst a f) :=
  (PowerSeries.map_subst ha f).symm

private theorem subst_exp_add' {A : Type*} [CommRing A] [Algebra ℚ A] [HasUniqueDiv A]
    {u w : PowerSeries A} (hu : PowerSeries.constantCoeff u = 0)
    (hw : PowerSeries.constantCoeff w = 0) :
    (PowerSeries.exp A).subst u * (PowerSeries.exp A).subst w =
      (PowerSeries.exp A).subst (u + w) := by
  have huw : PowerSeries.constantCoeff (u + w) = 0 := by simp [hu, hw]
  have hnuw : PowerSeries.constantCoeff (-(u + w)) = 0 := by simp [hu, hw]
  have hsu : HasSubst u := HasSubst.of_constantCoeff_zero' hu
  have hsw : HasSubst w := HasSubst.of_constantCoeff_zero' hw
  have hsn : HasSubst (-(u + w)) := HasSubst.of_constantCoeff_zero' hnuw
  have hinv_aux : ∀ {f : PowerSeries A}, PowerSeries.constantCoeff f = 0 →
      (PowerSeries.exp A).subst f * (PowerSeries.exp A).subst (-f) = 1 := by
    intro f hf
    have hnf : PowerSeries.constantCoeff (-f) = 0 := by simp [hf]
    have hsf : HasSubst f := HasSubst.of_constantCoeff_zero' hf
    have hsnf : HasSubst (-f) := HasSubst.of_constantCoeff_zero' hnf
    refine PowerSeries.derivative.ext ?_ ?_
    · rw [Derivation.leibniz, PowerSeries.derivative_subst hsf, PowerSeries.derivative_subst hsnf,
        PowerSeries.derivative_exp, PowerSeries.derivative_one, map_neg, smul_eq_mul, smul_eq_mul]
      ring
    · rw [map_mul, constantCoeff_subst_exp' hf, constantCoeff_subst_exp' hnf, mul_one, map_one]
  have hprod : (PowerSeries.exp A).subst u * (PowerSeries.exp A).subst w *
      (PowerSeries.exp A).subst (-(u + w)) = 1 := by
    refine PowerSeries.derivative.ext ?_ ?_
    · simp only [Derivation.leibniz, PowerSeries.derivative_subst hsu,
        PowerSeries.derivative_subst hsw, PowerSeries.derivative_subst hsn,
        PowerSeries.derivative_exp, PowerSeries.derivative_one, map_neg, map_add,
        smul_eq_mul]
      ring
    · rw [map_mul, map_mul, constantCoeff_subst_exp' hu, constantCoeff_subst_exp' hw,
        constantCoeff_subst_exp' hnuw, mul_one, mul_one, map_one]
  calc (PowerSeries.exp A).subst u * (PowerSeries.exp A).subst w
      = ((PowerSeries.exp A).subst u * (PowerSeries.exp A).subst w) *
          ((PowerSeries.exp A).subst (-(u + w)) * (PowerSeries.exp A).subst (u + w)) := by
        rw [mul_comm ((PowerSeries.exp A).subst (-(u + w))), hinv_aux huw, mul_one]
    _ = ((PowerSeries.exp A).subst u * (PowerSeries.exp A).subst w *
          (PowerSeries.exp A).subst (-(u + w))) * (PowerSeries.exp A).subst (u + w) := by ring
    _ = (PowerSeries.exp A).subst (u + w) := by rw [hprod, one_mul]

private theorem prod_subst_exp' {A ι : Type*} [CommRing A] [Algebra ℚ A] [HasUniqueDiv A]
    (t : Finset ι) (u : ι → PowerSeries A) (hu : ∀ i ∈ t, PowerSeries.constantCoeff (u i) = 0) :
    (∏ i ∈ t, (PowerSeries.exp A).subst (u i)) = (PowerSeries.exp A).subst (∑ i ∈ t, u i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [PowerSeries.subst_zero_eq_C_constantCoeff]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      ih (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))]
    refine subst_exp_add' (hu a (Finset.mem_insert_self a t)) ?_
    rw [map_sum]
    exact Finset.sum_eq_zero fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)

private theorem hasUniqueDiv_quadExt' {K : Type*} [Field K] [CharZero K] {κ : K} :
    HasUniqueDiv (QuadExt K κ) := by
  refine ⟨fun n hn x y h ↦ ?_⟩
  have hcast : (n : QuadExt K κ) = QuadExt.ofR (n : K) := (map_natCast (QuadExt.ofR (κ := κ)) n).symm
  have hmul : QuadExt.ofR (n : K) * x = QuadExt.ofR (n : K) * y := by
    simpa only [nsmul_eq_mul, hcast] using h
  have h1 : (n : K) * x.fst = (n : K) * y.fst := by
    have := congrArg QuadExt.fst hmul
    simp only [QuadExt.mul_fst, QuadExt.ofR_fst, QuadExt.ofR_snd, mul_zero, zero_mul, add_zero] at this
    exact this
  have h2 : (n : K) * x.snd = (n : K) * y.snd := by
    have := congrArg QuadExt.snd hmul
    simp only [QuadExt.mul_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, zero_mul, add_zero] at this
    exact this
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  exact QuadExt.ext (mul_left_cancel₀ hnK h1) (mul_left_cancel₀ hnK h2)

private theorem one_add_s_X_eq' {K : Type*} [Field K] [CharZero K] (κ : K) :
    letI : Algebra ℚ (QuadExt K κ) := ((QuadExt.ofR (κ := κ)).comp (algebraMap ℚ K)).toAlgebra
    (1 + PowerSeries.C (QuadExt.s (κ := κ)) * PowerSeries.X : PowerSeries (QuadExt K κ)) =
      (1 - PowerSeries.C (QuadExt.s (κ := κ)) * PowerSeries.X) *
        (PowerSeries.exp (QuadExt K κ)).subst
          (PowerSeries.C (2 * QuadExt.s (κ := κ)) *
            (thetaSeries κ).map (QuadExt.ofR (κ := κ))) := by
  let _ : Algebra ℚ (QuadExt K κ) := ((QuadExt.ofR (κ := κ)).comp (algebraMap ℚ K)).toAlgebra
  have _ : HasUniqueDiv (QuadExt K κ) := hasUniqueDiv_quadExt'
  set sQ : QuadExt K κ := QuadExt.s (κ := κ)
  set θQ : PowerSeries (QuadExt K κ) := (thetaSeries κ).map (QuadExt.ofR (κ := κ))
  set arg : PowerSeries (QuadExt K κ) := PowerSeries.C (2 * sQ) * θQ
  have hθ0 : PowerSeries.constantCoeff θQ = 0 := by
    rw [constantCoeff_map_eq', constantCoeff_thetaSeries, map_zero]
  have harg0 : PowerSeries.constantCoeff arg = 0 := by simp [arg, hθ0]
  have hsarg : HasSubst arg := HasSubst.of_constantCoeff_zero' harg0
  have hdθ : d⁄dX θQ * (1 - PowerSeries.C (QuadExt.ofR κ) * PowerSeries.X ^ 2) = 1 := by
    have h := congrArg (PowerSeries.map (QuadExt.ofR (κ := κ))) (derivative_thetaSeries_mul κ)
    simpa [θQ, derivative_map'] using h
  have hfac : (1 - PowerSeries.C (QuadExt.ofR κ) * PowerSeries.X ^ 2 : PowerSeries (QuadExt K κ)) =
      (1 + PowerSeries.C sQ * PowerSeries.X) * (1 - PowerSeries.C sQ * PowerSeries.X) := by
    have hs2 : PowerSeries.C sQ * PowerSeries.C sQ = PowerSeries.C (QuadExt.ofR (κ := κ) κ) := by
      rw [← map_mul, ← pow_two, QuadExt.s_sq]
    calc 1 - PowerSeries.C (QuadExt.ofR κ) * PowerSeries.X ^ 2
        = 1 - (PowerSeries.C sQ * PowerSeries.C sQ) * PowerSeries.X ^ 2 := by rw [hs2]
      _ = (1 + PowerSeries.C sQ * PowerSeries.X) * (1 - PowerSeries.C sQ * PowerSeries.X) := by ring
  set E : PowerSeries (QuadExt K κ) := (PowerSeries.exp (QuadExt K κ)).subst arg
  set A : PowerSeries (QuadExt K κ) := (1 - PowerSeries.C sQ * PowerSeries.X) * E
  have hdE : d⁄dX E = E * (PowerSeries.C (2 * sQ) * d⁄dX θQ) := by
    simp only [E, PowerSeries.derivative_subst hsarg, PowerSeries.derivative_exp, arg,
      Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, mul_zero, add_zero]
  have hdA_mul : d⁄dX A * (1 + PowerSeries.C sQ * PowerSeries.X) *
      (1 - PowerSeries.C sQ * PowerSeries.X) =
      A * PowerSeries.C sQ * (1 - PowerSeries.C sQ * PowerSeries.X) := by
    have hdA : d⁄dX A = -PowerSeries.C sQ * E +
        (1 - PowerSeries.C sQ * PowerSeries.X) * (E * (PowerSeries.C (2 * sQ) * d⁄dX θQ)) := by
      simp only [A, Derivation.leibniz, map_sub, PowerSeries.derivative_one,
        PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul, mul_zero, mul_one, hdE]
      ring
    have h2s : PowerSeries.C (2 * sQ) = 2 * PowerSeries.C sQ := by rw [map_mul, map_ofNat]
    have hstep1 : d⁄dX A * (1 - PowerSeries.C (QuadExt.ofR κ) * PowerSeries.X ^ 2) =
        -PowerSeries.C sQ * E * (1 - PowerSeries.C (QuadExt.ofR κ) * PowerSeries.X ^ 2) +
          (1 - PowerSeries.C sQ * PowerSeries.X) * E * PowerSeries.C (2 * sQ) *
            (d⁄dX θQ * (1 - PowerSeries.C (QuadExt.ofR κ) * PowerSeries.X ^ 2)) := by
      rw [hdA]; ring
    calc d⁄dX A * (1 + PowerSeries.C sQ * PowerSeries.X) * (1 - PowerSeries.C sQ * PowerSeries.X)
        = d⁄dX A * (1 - PowerSeries.C (QuadExt.ofR κ) * PowerSeries.X ^ 2) := by
          rw [mul_assoc, ← hfac]
      _ = -PowerSeries.C sQ * E * (1 - PowerSeries.C (QuadExt.ofR κ) * PowerSeries.X ^ 2) +
          (1 - PowerSeries.C sQ * PowerSeries.X) * E * PowerSeries.C (2 * sQ) *
            (d⁄dX θQ * (1 - PowerSeries.C (QuadExt.ofR κ) * PowerSeries.X ^ 2)) := hstep1
      _ = -PowerSeries.C sQ * E *
            ((1 + PowerSeries.C sQ * PowerSeries.X) * (1 - PowerSeries.C sQ * PowerSeries.X)) +
          (1 - PowerSeries.C sQ * PowerSeries.X) * E * (2 * PowerSeries.C sQ) * 1 := by
          rw [hdθ, hfac, h2s]
      _ = A * PowerSeries.C sQ * (1 - PowerSeries.C sQ * PowerSeries.X) := by simp only [A]; ring
  set u₁ : PowerSeries (QuadExt K κ) := PowerSeries.invOfUnit (1 - PowerSeries.C sQ * PowerSeries.X) 1
  have hu₁ : (1 - PowerSeries.C sQ * PowerSeries.X) * u₁ = 1 := PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hdA_eq : d⁄dX A * (1 + PowerSeries.C sQ * PowerSeries.X) = A * PowerSeries.C sQ := by
    have h := congrArg (· * u₁) hdA_mul
    simpa only [mul_assoc, hu₁, mul_one] using h
  set u₂ : PowerSeries (QuadExt K κ) := PowerSeries.invOfUnit (1 + PowerSeries.C sQ * PowerSeries.X) 1
  have hu₂ : (1 + PowerSeries.C sQ * PowerSeries.X) * u₂ = 1 := PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hdu₂ : d⁄dX u₂ * (1 + PowerSeries.C sQ * PowerSeries.X) + u₂ * PowerSeries.C sQ = 0 := by
    have h := congrArg d⁄dX hu₂
    simp only [Derivation.leibniz, map_add, PowerSeries.derivative_one, PowerSeries.derivative_C,
      PowerSeries.derivative_X, smul_eq_mul, mul_zero, zero_add, mul_one] at h
    linear_combination h
  have hdAu₂ : d⁄dX (A * u₂) = 0 := by
    have hmul0 : d⁄dX (A * u₂) * (1 + PowerSeries.C sQ * PowerSeries.X) = 0 := by
      simp only [Derivation.leibniz, smul_eq_mul]
      linear_combination u₂ * hdA_eq + A * hdu₂
    have h := congrArg (· * u₂) hmul0
    simpa only [mul_assoc, hu₂, mul_one, zero_mul] using h
  have hAu₂_const : PowerSeries.constantCoeff (A * u₂) = 1 := by
    have hE0 : PowerSeries.constantCoeff E = 1 := constantCoeff_subst_exp' harg0
    simp [A, u₂, hE0]
  have hAu₂ : A * u₂ = 1 :=
    PowerSeries.derivative.ext (by rw [hdAu₂, PowerSeries.derivative_one]) (by simp [hAu₂_const])
  symm
  calc A = A * (u₂ * (1 + PowerSeries.C sQ * PowerSeries.X)) := by rw [mul_comm u₂, hu₂, mul_one]
    _ = (A * u₂) * (1 + PowerSeries.C sQ * PowerSeries.X) := (mul_assoc A u₂ _).symm
    _ = 1 + PowerSeries.C sQ * PowerSeries.X := by rw [hAu₂, one_mul]

private theorem map_QSign {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (s : Fin 4 → Bool) (κ : R) :
    MvPolynomial.map φ (QSign s κ) = QSign s (φ κ) := by
  unfold QSign elemSymSign
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, MvPolynomial.map_C, map_pow, map_sum]
  refine congrArg (MvPolynomial.C (φ κ ^ r) * ·) (Finset.sum_congr rfl fun S _ ↦ ?_)
  rw [map_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X, signGrad_map]

private theorem eval₂_C_QSign_eq_eval {K : Type*} [Field K] (s : Fin 4 → Bool) (κ : K)
    (f : Cube.Vertex 4 → PowerSeries K) :
    MvPolynomial.eval₂ PowerSeries.C f (QSign s κ) = MvPolynomial.eval f (QSign s (PowerSeries.C κ)) := by
  rw [← MvPolynomial.eval_map, map_QSign]

/-- **Unified formal 5-cube consistency at all 16 sign corners:**
Over every characteristic-zero field `K`, every sign corner `s : Fin 4 → Bool`, and every `κ : K`,
any zero-constant-term initial power series on the 5-cube extends to a zero-constant-term formal
solution of `QSign s κ` on all ten 4-faces. -/
theorem exists_series_completion_QSign {K : Type*} [Field K] [CharZero K]
    (s : Fin 4 → Bool) (κ : K)
    (a : Cube.InitialData 4 (PowerSeries K))
    (ha : ∀ v, PowerSeries.constantCoeff (a v) = 0) :
    ∃ x : Cube.Vertex 5 → PowerSeries K,
      (∀ v : Cube.InitialVertex 4, x v.val = a v) ∧
      (∀ v, PowerSeries.constantCoeff (x v) = 0) ∧
      ∀ (i : Fin 5) (b : Bool),
        MvPolynomial.eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) (QSign s κ) = 0 := by
  let _ : Algebra ℚ (QuadExt K κ) := ((QuadExt.ofR (κ := κ)).comp (algebraMap ℚ K)).toAlgebra
  have _ : HasUniqueDiv (QuadExt K κ) := hasUniqueDiv_quadExt'
  let b0 : Cube.InitialData 4 (PowerSeries K) := fun v ↦ (thetaSeries κ).subst (a v)
  have hb0 : ∀ v, PowerSeries.constantCoeff (b0 v) = 0 := fun v ↦
    PowerSeries.constantCoeff_subst_eq_zero (ha v) _ (constantCoeff_thetaSeries κ)
  let y : Cube.Vertex 5 → PowerSeries K := linSolSign s b0
  have hy_init : ∀ v : Cube.InitialVertex 4, y v.val = b0 v := fun v ↦ linSolSign_initial s b0 v
  have hy_const : ∀ w, PowerSeries.constantCoeff (y w) = 0 := fun w ↦ by
    dsimp [y]
    rw [linSolSign_map (PowerSeries.constantCoeff (R := K))]
    have h0 : (fun v ↦ PowerSeries.constantCoeff (b0 v)) = 0 := funext hb0
    rw [h0, linSolSign_zero]
  have hy_faces : ∀ (i : Fin 5) (b : Bool),
      ∑ v : Cube.Vertex 4, signGrad (R := PowerSeries K) s v * y (Fin.insertNth i b v) = 0 :=
    fun i b ↦ linSolSign_face s b0 i b
  let x : Cube.Vertex 5 → PowerSeries K := fun w ↦ (psiSeries κ).subst (y w)
  have hx_const : ∀ w, PowerSeries.constantCoeff (x w) = 0 := fun w ↦
    PowerSeries.constantCoeff_subst_eq_zero (hy_const w) _ (constantCoeff_psiSeries κ)
  have hx_init : ∀ v : Cube.InitialVertex 4, x v.val = a v := by
    intro v; dsimp [x]; rw [hy_init v]; dsimp [b0]
    have ha' : HasSubst (a v) := HasSubst.of_constantCoeff_zero' (ha v)
    have hθ' : HasSubst (thetaSeries κ) := HasSubst.of_constantCoeff_zero' (constantCoeff_thetaSeries κ)
    rw [← PowerSeries.subst_comp_subst_apply hθ' ha', subst_psi_theta, PowerSeries.subst_X ha']
  have hθ_x : ∀ w : Cube.Vertex 5, (thetaSeries κ).subst (x w) = y w := by
    intro w; dsimp [x]
    have hy' : HasSubst (y w) := HasSubst.of_constantCoeff_zero' (hy_const w)
    have hψ' : HasSubst (psiSeries κ) := HasSubst.of_constantCoeff_zero' (constantCoeff_psiSeries κ)
    rw [← PowerSeries.subst_comp_subst_apply hψ' hy', subst_theta_psi, PowerSeries.subst_X hy']
  refine ⟨x, hx_init, hx_const, fun i b ↦ ?_⟩
  let f : Cube.Vertex 4 → PowerSeries K := fun v ↦ x (Fin.insertNth i b v)
  let z : Cube.Vertex 4 → PowerSeries K := fun v ↦ y (Fin.insertNth i b v)
  let F : Cube.Vertex 4 → PowerSeries (QuadExt K κ) := fun v ↦ (f v).map (QuadExt.ofR (κ := κ))
  let Z : Cube.Vertex 4 → PowerSeries (QuadExt K κ) := fun v ↦ (z v).map (QuadExt.ofR (κ := κ))
  have hF0 : ∀ v, PowerSeries.constantCoeff (F v) = 0 := fun v ↦ by
    dsimp [F, f]; rw [constantCoeff_map_eq', hx_const, map_zero]
  have hZ0 : ∀ v, PowerSeries.constantCoeff (Z v) = 0 := fun v ↦ by
    dsimp [Z, z]; rw [constantCoeff_map_eq', hy_const, map_zero]
  have hθ_odd : ∀ v : Cube.Vertex 4,
      (thetaSeries κ).subst (PowerSeries.C (signGrad s v) * f v) =
        PowerSeries.C (signGrad s v) * z v := by
    intro v
    have hfv : HasSubst (f v) := HasSubst.of_constantCoeff_zero' (hx_const _)
    rcases signGrad_eq_one_or_neg_one (R := K) s v with h1 | hneg
    · rw [h1, map_one, one_mul, one_mul]; exact hθ_x _
    · rw [hneg, map_neg, map_one, neg_one_mul, neg_one_mul]
      have hnegX : HasSubst (-PowerSeries.X : PowerSeries K) :=
        HasSubst.of_constantCoeff_zero' (by simp)
      have hsub_neg : ∀ p : PowerSeries K, PowerSeries.subst (f v) (-p) = -PowerSeries.subst (f v) p :=
        fun p ↦ by rw [← PowerSeries.coe_substAlgHom hfv, map_neg]
      have hnegf : -(f v) = PowerSeries.subst (f v) (-PowerSeries.X : PowerSeries K) := by
        rw [hsub_neg, PowerSeries.subst_X hfv]
      have hsub : PowerSeries.subst (-(f v)) (thetaSeries κ) =
          PowerSeries.subst (f v) (PowerSeries.subst (-PowerSeries.X : PowerSeries K) (thetaSeries κ)) := by
        rw [hnegf, ← PowerSeries.subst_comp_subst_apply hnegX hfv]
      rw [hsub, subst_neg_X_thetaSeries, hsub_neg, hθ_x]
  have hθQ0 : PowerSeries.constantCoeff ((thetaSeries κ).map (QuadExt.ofR (κ := κ))) = 0 := by
    rw [constantCoeff_map_eq', constantCoeff_thetaSeries, map_zero]
  have hfactor : ∀ v : Cube.Vertex 4,
      (1 + PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (signGrad s v)) * F v :
          PowerSeries (QuadExt K κ)) =
        (1 - PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (signGrad s v)) * F v) *
          (PowerSeries.exp (QuadExt K κ)).subst
            (PowerSeries.C (2 * QuadExt.s (κ := κ) * QuadExt.ofR (signGrad s v)) * Z v) := by
    intro v
    set u : PowerSeries (QuadExt K κ) := PowerSeries.C (QuadExt.ofR (signGrad s v)) * F v
    have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u, hF0 v]
    have hsu : HasSubst u := HasSubst.of_constantCoeff_zero' hu0
    have hsub := congrArg (PowerSeries.subst u) (one_add_s_X_eq' κ)
    have hL : PowerSeries.subst u (1 + PowerSeries.C (QuadExt.s (κ := κ)) * PowerSeries.X) =
        1 + PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (signGrad s v)) * F v := by
      rw [PowerSeries.subst_add hsu, ← map_one PowerSeries.C, PowerSeries.subst_C,
        PowerSeries.subst_mul hsu, PowerSeries.subst_C, PowerSeries.subst_X hsu]
      change PowerSeries.C 1 + PowerSeries.C (QuadExt.s (κ := κ)) *
          (PowerSeries.C (QuadExt.ofR (signGrad s v)) * F v) = _
      rw [map_one, ← mul_assoc, ← map_mul]
    have hR1 : PowerSeries.subst u (1 - PowerSeries.C (QuadExt.s (κ := κ)) * PowerSeries.X) =
        1 - PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (signGrad s v)) * F v := by
      rw [PowerSeries.subst_sub hsu, ← map_one PowerSeries.C, PowerSeries.subst_C,
        PowerSeries.subst_mul hsu, PowerSeries.subst_C, PowerSeries.subst_X hsu]
      change PowerSeries.C 1 - PowerSeries.C (QuadExt.s (κ := κ)) *
          (PowerSeries.C (QuadExt.ofR (signGrad s v)) * F v) = _
      rw [map_one, ← mul_assoc, ← map_mul]
    have hθu : PowerSeries.subst u ((thetaSeries κ).map (QuadExt.ofR (κ := κ))) =
        PowerSeries.C (QuadExt.ofR (signGrad s v)) * Z v := by
      have hu_eq : u = (PowerSeries.C (signGrad s v) * f v).map (QuadExt.ofR (κ := κ)) := by
        simp [u, F, map_mul]
      have hgv_subst : PowerSeries.HasSubst (PowerSeries.C (signGrad s v) * f v) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [f, hx_const])
      rw [hu_eq, subst_map_eq' (QuadExt.ofR (κ := κ)) hgv_subst (thetaSeries κ), hθ_odd v, map_mul]
      simp [Z]
    have harg_subst : HasSubst (PowerSeries.C (2 * QuadExt.s (κ := κ)) *
        (thetaSeries κ).map (QuadExt.ofR (κ := κ))) :=
      HasSubst.of_constantCoeff_zero' (by simp [hθQ0])
    have harg_eq : PowerSeries.subst u (PowerSeries.C (2 * QuadExt.s (κ := κ)) *
          (thetaSeries κ).map (QuadExt.ofR (κ := κ))) =
        PowerSeries.C (2 * QuadExt.s (κ := κ) * QuadExt.ofR (signGrad s v)) * Z v := by
      rw [PowerSeries.subst_mul hsu, PowerSeries.subst_C, hθu]
      change PowerSeries.C (2 * QuadExt.s (κ := κ)) *
          (PowerSeries.C (QuadExt.ofR (signGrad s v)) * Z v) = _
      rw [← mul_assoc, ← map_mul]
    have hR2 : PowerSeries.subst u (PowerSeries.subst
          (PowerSeries.C (2 * QuadExt.s (κ := κ)) *
            (thetaSeries κ).map (QuadExt.ofR (κ := κ)))
          (PowerSeries.exp (QuadExt K κ))) =
        PowerSeries.subst
          (PowerSeries.C (2 * QuadExt.s (κ := κ) * QuadExt.ofR (signGrad s v)) * Z v)
          (PowerSeries.exp (QuadExt K κ)) := by
      rw [PowerSeries.subst_comp_subst_apply harg_subst hsu, harg_eq]
    rw [PowerSeries.subst_mul hsu, hL, hR1, hR2] at hsub
    exact hsub
  have hsumZ : ∑ v : Cube.Vertex 4,
      PowerSeries.C (2 * QuadExt.s (κ := κ) * QuadExt.ofR (signGrad s v)) * Z v = 0 := by
    have hface : ∑ v : Cube.Vertex 4, PowerSeries.C (signGrad s v) * z v = 0 := by
      have h := hy_faces i b
      simpa only [signGrad_map (PowerSeries.C (R := K))] using h
    have hmap := congrArg (PowerSeries.map (QuadExt.ofR (κ := κ))) hface
    rw [map_sum, map_zero] at hmap
    have hrew : (∑ v : Cube.Vertex 4,
        PowerSeries.C (2 * QuadExt.s (κ := κ) * QuadExt.ofR (signGrad s v)) * Z v) =
        PowerSeries.C (2 * QuadExt.s (κ := κ)) *
          ∑ v : Cube.Vertex 4, (PowerSeries.C (signGrad s v) * z v).map (QuadExt.ofR (κ := κ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [Z, map_mul, mul_assoc]
    rw [hrew, hmap, mul_zero]
  have hprod_eq :
      (∏ v : Cube.Vertex 4,
        (1 + PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (signGrad s v)) * F v :
          PowerSeries (QuadExt K κ))) =
      ∏ v : Cube.Vertex 4,
        (1 - PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (signGrad s v)) * F v) := by
    calc (∏ v : Cube.Vertex 4,
            (1 + PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (signGrad s v)) * F v))
        = ∏ v : Cube.Vertex 4,
            ((1 - PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (signGrad s v)) * F v) *
              (PowerSeries.exp (QuadExt K κ)).subst
                (PowerSeries.C (2 * QuadExt.s (κ := κ) * QuadExt.ofR (signGrad s v)) * Z v)) :=
          Finset.prod_congr rfl fun v _ ↦ hfactor v
      _ = (∏ v : Cube.Vertex 4,
            (1 - PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (signGrad s v)) * F v)) *
          (∏ v : Cube.Vertex 4,
            (PowerSeries.exp (QuadExt K κ)).subst
              (PowerSeries.C (2 * QuadExt.s (κ := κ) * QuadExt.ofR (signGrad s v)) * Z v)) :=
          Finset.prod_mul_distrib
      _ = (∏ v : Cube.Vertex 4,
            (1 - PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (signGrad s v)) * F v)) * 1 := by
          rw [prod_subst_exp' _ _ (fun v _ ↦ by simp [hZ0 v]), hsumZ,
            PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp,
            map_one, map_one]
      _ = _ := mul_one _
  have hQeq := congrArg QuadExt.ofPowerSeries hprod_eq
  rw [map_prod, map_prod] at hQeq
  have hgC : ∀ v : Cube.Vertex 4, signGrad (R := PowerSeries K) s v = PowerSeries.C (signGrad s v) :=
    fun v ↦ (signGrad_map (PowerSeries.C (R := K)) s v).symm
  have hterm_plus : ∀ v : Cube.Vertex 4,
      QuadExt.ofPowerSeries (1 + PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (signGrad s v)) * F v) =
        1 + (QuadExt.ofR (κ := PowerSeries.C κ) 0 +
          QuadExt.ofR (signGrad (R := PowerSeries K) s v) * QuadExt.s) * QuadExt.ofR (f v) := by
    intro v
    rw [map_add, map_one, map_mul, QuadExt.ofPowerSeries_C, QuadExt.ofPowerSeries_map_ofR, hgC v]
    apply QuadExt.ext <;> simp
  have hterm_minus : ∀ v : Cube.Vertex 4,
      QuadExt.ofPowerSeries (1 - PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (signGrad s v)) * F v) =
        QuadExt.conj
          (1 + (QuadExt.ofR (κ := PowerSeries.C κ) 0 +
            QuadExt.ofR (signGrad (R := PowerSeries K) s v) * QuadExt.s) * QuadExt.ofR (f v)) := by
    intro v
    rw [map_sub, map_one, map_mul, QuadExt.ofPowerSeries_C, QuadExt.ofPowerSeries_map_ofR, hgC v]
    apply QuadExt.ext <;> simp
  rw [Finset.prod_congr rfl fun v _ ↦ hterm_plus v,
    Finset.prod_congr rfl fun v _ ↦ hterm_minus v, ← map_prod] at hQeq
  set P : QuadExt (PowerSeries K) (PowerSeries.C κ) :=
    ∏ v : Cube.Vertex 4,
      (1 + (QuadExt.ofR (κ := PowerSeries.C κ) 0 +
        QuadExt.ofR (signGrad (R := PowerSeries K) s v) * QuadExt.s) * QuadExt.ofR (f v))
  have hsnd : P.snd = -P.snd := congrArg QuadExt.snd hQeq
  have h2 : (2 : PowerSeries K) * P.snd = 0 := by linear_combination hsnd
  have hP0 : P.snd = 0 := by
    ext n
    have hn := congrArg (PowerSeries.coeff n) h2
    have h2c : (2 : PowerSeries K) = PowerSeries.C (2 : K) := (map_ofNat PowerSeries.C 2).symm
    rw [h2c, PowerSeries.coeff_C_mul, map_zero] at hn
    exact (mul_eq_zero.mp hn).resolve_left (by norm_num)
  have hPsnd : P.snd = MvPolynomial.eval₂ PowerSeries.C f (QSign s κ) := by
    rw [eval₂_C_QSign_eq_eval,
      ← mobiusTransform_zero (degreeOf_QSign_le_one (R := PowerSeries K) s (PowerSeries.C κ)),
      eval_mobiusTransform_QSign_eq_prod_snd]
  exact hPsnd.symm.trans hP0

end IntegrableSystems.BHCC.AllDegConstBg
