module

public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepBotTopDiscAllDeg

/-!
# World II, stratum `(1,1)`: the pure-lag defect of a top solve (lane N11J)

Algebra for the proof of `HypN11UpperPureLagAt` by the lowest-order part of the *defect* of the
top solve at the upper base profile (`docs/conjectures/o1-branch2-world2.md`, §13.4, §15.13).
Write `B`, `A` for the constant term and the slope of the top solve, already shifted to the base
profile `Y` (so `S(Y + y) = −B(y)/A(y)`), and `ȳ = y_q e_q`. The defect

`Ξ(y) = B(ȳ) A(y) − B(y) A(ȳ)`   (`defectPoly q B A`)

vanishes identically iff the top solve depends only on the coordinate `q` near `Y`.

* `defect_transfer`: if two formal curves `d`, `d'` (no constant term) with the same
  `q`-coordinate satisfy the cross identity `B(d) A(d') = B(d') A(d)` and `A(0) ≠ 0`, then the
  lowest-order part `H` of `Ξ` takes the same value at their first-order coefficients. This
  replaces the order-by-order induction of §13.4 (Proposition 13.1): no induction hypothesis is
  needed, because the lower-order parts of `Ξ` vanish by the choice of `k`.
* `barMap q`: restriction to the `q`-line; `barMap_defectPoly : barMap q Ξ = 0`.
* `wPart W D F`: the part of `F` of degree `D` in the variables of `W`; `wDeg W F`: the top such
  degree; `coeff_wDeg_eval₂`: the top coefficient of `F` along a substitution that is affine in a
  parameter on `W` and constant off `W`.
* `barMap_wPart_homogPart_defect`: `barMap q (wPart W D (homogPartBT k Ξ)) = 0`;
  `eq_zero_of_depOn_q_of_barMap`: a polynomial that depends only on `q` and vanishes on the
  `q`-line is zero.

Everything is kernel-checked.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

open MvPolynomial Function
open IntegrableSystems.BHCC.GlobalO1Branch2

variable {K : Type*} [Field K] {σ : Type*} [DecidableEq σ]

/-! ### Restriction to the `q`-line -/

/-- Restriction to the line of the coordinate `q`: `X v ↦ X q` if `v = q`, else `0`. -/
def barMap (q : σ) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun v ↦ if v = q then X q else 0

/-- The point `g` restricted to the `q`-line. -/
def barPt {R : Type*} [Zero R] (q : σ) (g : σ → R) : σ → R := fun v ↦ if v = q then g q else 0

theorem eval₂_barMap {R : Type*} [CommSemiring R] (f : K →+* R) (g : σ → R) (q : σ)
    (F : MvPolynomial σ K) : eval₂ f g (barMap q F) = eval₂ f (barPt q g) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [barMap]
  | add p r hp hr => simp only [map_add, eval₂_add, hp, hr]
  | mul_X p v ih =>
    rw [map_mul, eval₂_mul, eval₂_mul, ih]
    congr 1
    simp only [barMap, aeval_X]
    by_cases hv : v = q
    · subst hv; simp [barPt]
    · simp [hv, barPt]

theorem eval_barMap (g : σ → K) (q : σ) (F : MvPolynomial σ K) :
    eval g (barMap q F) = eval (barPt q g) F := by
  simp only [MvPolynomial.eval, coe_eval₂Hom]; exact eval₂_barMap _ g q F

theorem barMap_barMap (q : σ) (F : MvPolynomial σ K) : barMap q (barMap q F) = barMap q F := by
  have h : (barMap q).comp (barMap q) = (barMap q : MvPolynomial σ K →ₐ[K] MvPolynomial σ K) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [AlgHom.comp_apply, barMap, aeval_X]
    by_cases hv : v = q
    · subst hv; simp
    · simp [hv]
  exact congrArg (fun φ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K ↦ φ F) h

open Classical in
/-- The coefficients of the restriction to the `q`-line. -/
theorem coeff_barMap (q : σ) (F : MvPolynomial σ K) (s : σ →₀ ℕ) :
    (barMap q F).coeff s = if (∀ v, v ≠ q → s v = 0) then F.coeff s else 0 := by
  have hmono : ∀ (t : σ →₀ ℕ) (c : K), barMap q (monomial t c) =
      if (∀ v, v ≠ q → t v = 0) then monomial t c else 0 := by
    intro t c
    rw [barMap, aeval_monomial]
    split_ifs with ht
    · have htq : t = Finsupp.single q (t q) := by
        ext v
        by_cases hv : v = q
        · subst hv; simp
        · rw [Finsupp.single_apply, if_neg (Ne.symm hv), ht v hv]
      conv_lhs => rw [htq]
      rw [Finsupp.prod_single_index (by simp), if_pos rfl]
      conv_rhs => rw [htq]
      rw [← C_mul_X_pow_eq_monomial]
      simp [Algebra.algebraMap_eq_smul_one]
    · push_neg at ht
      obtain ⟨v, hvq, htv⟩ := ht
      rw [Finsupp.prod, Finset.prod_eq_zero (i := v) (Finsupp.mem_support_iff.mpr htv)
        (by rw [if_neg hvq, zero_pow htv]), mul_zero]
  conv_lhs => rw [F.as_sum]
  rw [map_sum, coeff_sum]
  simp_rw [hmono]
  by_cases hs : ∀ v, v ≠ q → s v = 0
  · rw [if_pos hs]
    rw [Finset.sum_eq_single s]
    · rw [if_pos hs, coeff_monomial, if_pos rfl]
    · intro t _ hts
      split_ifs
      · rw [coeff_monomial, if_neg hts]
      · rfl
    · intro hsupp
      rw [if_pos hs, coeff_monomial, if_pos rfl]
      exact notMem_support_iff.mp hsupp
  · rw [if_neg hs]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    split_ifs with ht
    · rw [coeff_monomial, if_neg]
      rintro rfl; exact hs ht
    · rfl

/-! ### The defect -/

/-- The pure-lag defect `Ξ(y) = B(ȳ) A(y) − B(y) A(ȳ)`. -/
def defectPoly (q : σ) (B A : MvPolynomial σ K) : MvPolynomial σ K :=
  barMap q B * A - B * barMap q A

theorem barMap_defectPoly (q : σ) (B A : MvPolynomial σ K) :
    barMap q (defectPoly q B A) = 0 := by
  rw [defectPoly, map_sub, map_mul, map_mul, barMap_barMap, barMap_barMap]; ring

theorem eval_defectPoly (q : σ) (B A : MvPolynomial σ K) (y : σ → K) :
    eval y (defectPoly q B A) =
      eval (barPt q y) B * eval y A - eval y B * eval (barPt q y) A := by
  simp only [defectPoly, map_sub, map_mul, eval_barMap]

/-- **Transfer of the cross identity to the lowest-order part of the defect.** -/
theorem defect_transfer [Fintype σ] (q : σ) (B A : MvPolynomial σ K) (k : ℕ)
    (hk : ∀ m < k, homogPartBT m (defectPoly q B A) = 0)
    (d d' : σ → PowerSeries K) (h0 : ∀ v, PowerSeries.coeff 0 (d v) = 0)
    (h0' : ∀ v, PowerSeries.coeff 0 (d' v) = 0) (hq : d q = d' q)
    (hcross : eval₂ PowerSeries.C d B * eval₂ PowerSeries.C d' A =
      eval₂ PowerSeries.C d' B * eval₂ PowerSeries.C d A)
    (hA : eval 0 A ≠ 0) :
    eval (fun v ↦ PowerSeries.coeff 1 (d v)) (homogPartBT k (defectPoly q B A)) =
      eval (fun v ↦ PowerSeries.coeff 1 (d' v)) (homogPartBT k (defectPoly q B A)) := by
  classical
  set Ξ := defectPoly q B A with hΞ
  have hbar : barPt q d = barPt q d' := by funext v; simp [barPt, hq]
  have hid : eval₂ PowerSeries.C d Ξ * eval₂ PowerSeries.C d' A =
      eval₂ PowerSeries.C d' Ξ * eval₂ PowerSeries.C d A := by
    simp only [hΞ, defectPoly, eval₂_sub, eval₂_mul, eval₂_barMap, hbar]
    linear_combination (-(eval₂ PowerSeries.C (barPt q d') A)) * hcross
  have hA0 (e : σ → PowerSeries K) (he : ∀ v, PowerSeries.coeff 0 (e v) = 0) :
      PowerSeries.coeff 0 (eval₂ PowerSeries.C e A) = eval 0 A := by
    rw [coeff_zero_eval₂_PS_bt]
    exact congrArg (fun z ↦ eval z A) (funext fun v ↦ he v)
  have hkey (e e' : σ → PowerSeries K) (he : ∀ v, PowerSeries.coeff 0 (e v) = 0)
      (he' : ∀ v, PowerSeries.coeff 0 (e' v) = 0) :
      PowerSeries.coeff k (eval₂ PowerSeries.C e Ξ * eval₂ PowerSeries.C e' A) =
        eval (fun v ↦ PowerSeries.coeff 1 (e v)) (homogPartBT k Ξ) * eval 0 A := by
    obtain ⟨hlow, hk'⟩ := coeff_eval₂_PS_of_minOrder hk he
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k, 0)]
    · rw [hk', hA0 e' he']
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      have hi : i < k := by
        rcases Nat.lt_or_ge i k with h | h
        · exact h
        · exfalso; apply hne; simp only [Prod.mk.injEq]; omega
      rw [hlow i hi, zero_mul]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by simp)) h
  have h1 := congrArg (PowerSeries.coeff k) hid
  rw [hkey d d' h0 h0', hkey d' d h0' h0] at h1
  exact mul_right_cancel₀ hA h1

/-! ### Parts of given degree in a set of variables -/

/-- Degree of a monomial in the variables of `W`. -/
def wDegS (W : Finset σ) (s : σ →₀ ℕ) : ℕ := s.sum fun v n ↦ if v ∈ W then n else 0

/-- The part of `F` of degree `D` in the variables of `W`. -/
def wPart (W : Finset σ) (D : ℕ) (F : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ s ∈ F.support.filter (fun s ↦ wDegS W s = D), monomial s (F.coeff s)

theorem coeff_wPart (W : Finset σ) (D : ℕ) (F : MvPolynomial σ K) (s : σ →₀ ℕ) :
    (wPart W D F).coeff s = if wDegS W s = D then F.coeff s else 0 := by
  classical
  unfold wPart
  rw [coeff_sum]
  by_cases hsD : wDegS W s = D
  · rw [if_pos hsD]
    by_cases hs : s ∈ F.support
    · rw [Finset.sum_eq_single s]
      · rw [coeff_monomial, if_pos rfl]
      · intro t _ hts; rw [coeff_monomial, if_neg hts]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨hs, hsD⟩) h
    · rw [notMem_support_iff.mp hs]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hts : t ≠ s := fun h ↦ hs (h ▸ (Finset.mem_filter.mp ht).1)
      rw [coeff_monomial, if_neg hts]
  · rw [if_neg hsD]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hts : t ≠ s := fun h ↦ hsD (h ▸ (Finset.mem_filter.mp ht).2)
    rw [coeff_monomial, if_neg hts]

/-- The top degree of `F` in the variables of `W`. -/
def wDeg (W : Finset σ) (F : MvPolynomial σ K) : ℕ := F.support.sup (wDegS W)

theorem wPart_wDeg_ne_zero (W : Finset σ) {F : MvPolynomial σ K} (hF : F ≠ 0) :
    wPart W (wDeg W F) F ≠ 0 := by
  classical
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image F.support (wDegS W)
    (MvPolynomial.support_nonempty.mpr hF)
  have hsD : wDegS W s = wDeg W F :=
    le_antisymm (Finset.le_sup hs) (Finset.sup_le fun t ht ↦ hmax t ht)
  intro h0
  have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff s) h0
  simp only [coeff_wPart, if_pos hsD, MvPolynomial.coeff_zero] at hc
  exact mem_support_iff.mp hs hc

/-- The substitution "affine in the parameter on `W`, constant off `W`". -/
def affSub (W : Finset σ) (a b c : σ → K) (v : σ) : Polynomial K :=
  if v ∈ W then Polynomial.C (a v) + Polynomial.C (b v) * Polynomial.X else Polynomial.C (c v)

/-- The top point: `b` on `W`, `c` off `W`. -/
def topPt (W : Finset σ) (b c : σ → K) (v : σ) : K := if v ∈ W then b v else c v

private theorem prod_affSub (W : Finset σ) (a b c : σ → K) (s : σ →₀ ℕ) :
    ∀ T : Finset σ,
      (∏ v ∈ T, affSub W a b c v ^ s v).natDegree ≤ ∑ v ∈ T, (if v ∈ W then s v else 0) ∧
      (∏ v ∈ T, affSub W a b c v ^ s v).coeff (∑ v ∈ T, (if v ∈ W then s v else 0)) =
        ∏ v ∈ T, topPt W b c v ^ s v := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a' T ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have hdeg1 : (affSub W a b c a').natDegree ≤ (if a' ∈ W then 1 else 0) := by
      unfold affSub
      split_ifs
      · rw [Polynomial.natDegree_C_add]
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · simp
    have hcoef1 : (affSub W a b c a').coeff (if a' ∈ W then 1 else 0) = topPt W b c a' := by
      unfold affSub topPt
      split_ifs <;> simp
    have hpow_deg : (affSub W a b c a' ^ s a').natDegree ≤ (if a' ∈ W then s a' else 0) := by
      refine (Polynomial.natDegree_pow_le).trans ?_
      calc s a' * (affSub W a b c a').natDegree ≤ s a' * (if a' ∈ W then 1 else 0) :=
            Nat.mul_le_mul_left _ hdeg1
        _ = _ := by split_ifs <;> simp
    have hpow_coef : (affSub W a b c a' ^ s a').coeff (if a' ∈ W then s a' else 0) =
        topPt W b c a' ^ s a' := by
      have h := Polynomial.coeff_pow_of_natDegree_le (m := s a') hdeg1
      rw [hcoef1] at h
      rw [← h]; congr 1; split_ifs <;> simp
    refine ⟨(Polynomial.natDegree_mul_le).trans (Nat.add_le_add hpow_deg ih.1), ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hpow_deg ih.1, hpow_coef, ih.2]

/-- **The top coefficient along an affine substitution.** -/
theorem coeff_wDeg_eval₂ (W : Finset σ) (F : MvPolynomial σ K) (a b c : σ → K) :
    (eval₂ Polynomial.C (affSub W a b c) F).coeff (wDeg W F) =
      eval (topPt W b c) (wPart W (wDeg W F) F) := by
  classical
  set D := wDeg W F with hDdef
  have hL : eval₂ Polynomial.C (affSub W a b c) F =
      ∑ s ∈ F.support, eval₂ Polynomial.C (affSub W a b c) (monomial s (F.coeff s)) := by
    conv_lhs => rw [F.as_sum]
    rw [eval₂_sum]
  have hR : eval (topPt W b c) (wPart W D F) =
      ∑ s ∈ F.support, (if wDegS W s = D then eval (topPt W b c) (monomial s (F.coeff s)) else 0) := by
    rw [wPart, map_sum, Finset.sum_filter]
  rw [hL, Polynomial.finsetSum_coeff, hR]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsle : wDegS W s ≤ D := Finset.le_sup (f := wDegS W) hs
  have hsum : wDegS W s = ∑ v ∈ s.support, (if v ∈ W then s v else 0) := by
    unfold wDegS Finsupp.sum; rfl
  obtain ⟨hdeg, hcoef⟩ := prod_affSub W a b c s s.support
  rw [eval₂_monomial, Polynomial.coeff_C_mul]
  have hprod : (s.prod fun n e ↦ affSub W a b c n ^ e) = ∏ v ∈ s.support, affSub W a b c v ^ s v :=
    rfl
  rw [hprod]
  split_ifs with hD
  · rw [← hD, hsum, hcoef, eval_monomial]
    rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by rw [← hsum]; omega)),
      mul_zero]

/-! ### The defect parts vanish on the `q`-line -/

private theorem coeff_homogPartBT_d (d : ℕ) (Q : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (homogPartBT d Q).coeff m = if m.sum (fun _ e ↦ e) = d then Q.coeff m else 0 :=
  coeff_homogPartBT d Q m

theorem barMap_wPart_homogPart_defect (q : σ) (B A : MvPolynomial σ K) (W : Finset σ)
    (D k : ℕ) : barMap q (wPart W D (homogPartBT k (defectPoly q B A))) = 0 := by
  ext s
  have h := congrArg (fun p : MvPolynomial σ K ↦ p.coeff s) (barMap_defectPoly q B A)
  simp only [coeff_barMap, MvPolynomial.coeff_zero] at h ⊢
  rw [coeff_wPart, coeff_homogPartBT_d]
  split_ifs at h ⊢ <;> simp_all

/-- A polynomial that depends only on `q` and vanishes after restriction to the `q`-line is zero. -/
theorem eq_zero_of_depOn_q_of_barMap [Infinite K] (q : σ) (F : MvPolynomial σ K)
    (hdep : ∀ y y' : σ → K, y q = y' q → eval y F = eval y' F) (hbar : barMap q F = 0) :
    F = 0 := by
  apply MvPolynomial.funext
  intro y
  rw [hdep y (barPt q y) (by simp [barPt]), ← eval_barMap, hbar]

end IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
