module

public import IntegrableSystems.BHCC.ZeroGradAllDeg.AllZeroCornerAllDeg

/-!
# Shared Inductive Engine for Proper-Zero Strata (`ProperZeroEngine.lean`)

Provides the uniform strong-induction (`n ≥ 2`) equations on `Phi_n := phiPart P n` for ANY
proper-zero stratum `Z = {k : Fin 4 | r k = 0}` (`1 ≤ |Z| ≤ 3`) under the inductive hypothesis
  `IH(n): ∀ m < n, ∀ v, ¬inSZ Z v → (phiPart P m).degreeOf v = 0`:

1. `phiPart_adj_eq`: for `k ∈ Z`,
     `eval₂ C (up1Poly r k.castSucc) (phiPart P n) = eval₂ C (up1Poly r k.succ) (phiPart P n)`.
2. `phiPart_consecDefect_indep`: for `p ∉ Z` and `idx` unused by `S_Z`,
     `(eval₂ C (up1Poly r p.castSucc) Phi_n - eval₂ C (up1Poly r p.succ) Phi_n +
       C (r p) * (lowerPoly P p.castSucc n - lowerPoly P p.succ n)).degreeOf idx = 0`.
3. `ruleC4` & `kill_bit_true_of_C4`: for `p ∉ Z` and `w` unused with `w_p = w_{p+1} = false`,
     `∀ u, u p = true → (pderiv v Phi_n).degreeOf u = 0`.
4. `ruleC1`, `ruleC2`, `pullback_C1`, `pullback_C2`: exact polynomial formulas in
   `MvPolynomial (Vertex 4) K` expressing `pderiv vL Phi_n` as `C (r p)⁻¹ * eval₂ C (pbMap) (pderiv vU Phi_n)`!
5. `ruleBloc_left`, `ruleBloc_right`: direct `(eval₂ C (up1Poly r i) (pderiv v Phi_n)) = 0`
   for unused `w` with `w_k ≠ w_{k+1}` (`k ∈ Z`).
6. `phiPart_order_2n_sub_1_indep` & `eval_order_2n_sub_1_diff`: exact order-`(2n - 1)`
   unused-variable independence for `|Z| = 3` strata.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.ZeroGradAllDeg

open Cube MvPolynomial ConstantGradient PolynomialSource
  IntegrableSystems.BHCC IntegrableSystems.BHCC.QuadricCert

section ProperZeroEngine

variable {K : Type*} [Field K]

private theorem vtx5_injective : Function.Injective vtx5 := by
  intro a b h; revert a b h; decide

private theorem coeff_pow_eq_zero_of_lt {R : Type*} [CommSemiring R] {f : PowerSeries R} {a : ℕ}
    (hf : ∀ n < a, PowerSeries.coeff n f = 0) (e : ℕ) :
    ∀ n < e * a, PowerSeries.coeff n (f ^ e) = 0 := by
  induction e with
  | zero => intro n hn; simp at hn
  | succ e ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hpq
    by_cases h1 : pq.1 < e * a
    · rw [ih pq.1 h1, zero_mul]
    · have h2 : pq.2 < a := by rw [Nat.succ_mul] at hn; omega
      rw [hf pq.2 h2, mul_zero]

private theorem coeff_pow_eq_of_lt {R : Type*} [CommSemiring R] {f : PowerSeries R} {a : ℕ}
    (_ha : 1 ≤ a) (hf : ∀ n < a, PowerSeries.coeff n f = 0) (e : ℕ) :
    PowerSeries.coeff (e * a) (f ^ e) = (PowerSeries.coeff a f) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (e * a, a)]
    · rw [ih]
    · intro pq hpq hne
      have hsum := Finset.mem_antidiagonal.mp hpq
      rw [Nat.succ_mul] at hsum
      by_cases h1 : pq.1 < e * a
      · rw [coeff_pow_eq_zero_of_lt hf e pq.1 h1, zero_mul]
      · have h2 : pq.2 < a := by
          by_contra hge
          have h1' : pq.1 = e * a := by omega
          exact hne (Prod.ext h1' (by omega))
        rw [hf pq.2 h2, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (by rw [Nat.succ_mul])) hnot

private theorem coeff_finset_prod_eq_of_lt {ι R : Type*} [CommSemiring R]
    (s : Finset ι) (F : ι → PowerSeries R) (ord : ι → ℕ)
    (hF : ∀ i ∈ s, ∀ n < ord i, PowerSeries.coeff n (F i) = 0) :
    PowerSeries.coeff (∑ i ∈ s, ord i) (∏ i ∈ s, F i) =
      ∏ i ∈ s, PowerSeries.coeff (ord i) (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has, Finset.prod_insert has,
      PowerSeries.coeff_mul, Finset.sum_eq_single (ord a, ∑ i ∈ s, ord i)]
    · rw [ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]
    · intro pq hpq hne
      have hsum := Finset.mem_antidiagonal.mp hpq
      by_cases h1 : pq.1 < ord a
      · rw [hF a (Finset.mem_insert_self a s) pq.1 h1, zero_mul]
      · have h2 : pq.2 < ∑ i ∈ s, ord i := by
          by_contra hge
          have h1' : pq.1 = ord a := by omega
          exact hne (Prod.ext h1' (by omega))
        have hlt_prod : ∀ (t : Finset ι), (∀ i ∈ t, ∀ n < ord i, PowerSeries.coeff n (F i) = 0) →
            ∀ m < ∑ i ∈ t, ord i, PowerSeries.coeff m (∏ i ∈ t, F i) = 0 := by
          intro t; induction t using Finset.induction_on with
          | empty => intro _ m hm; simp at hm
          | @insert b t hbt iht =>
            intro ht m hm
            rw [Finset.sum_insert hbt] at hm
            rw [Finset.prod_insert hbt, PowerSeries.coeff_mul]
            refine Finset.sum_eq_zero fun ab hab ↦ ?_
            have habs := Finset.mem_antidiagonal.mp hab
            by_cases ha : ab.1 < ord b
            · rw [ht b (Finset.mem_insert_self b t) ab.1 ha, zero_mul]
            · rw [iht (fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)) ab.2 (by omega), mul_zero]
        rw [hlt_prod s (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) pq.2 h2, mul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by rfl)) hnot

private theorem list_prod_flatMap {α M : Type*} [Monoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).prod = (l.map (fun a ↦ (f a).prod)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]

private theorem eval₂_eval₂_C {σ τ R : Type*} [CommSemiring R]
    (f : τ → MvPolynomial σ R) (g : σ → MvPolynomial τ R) (Q : MvPolynomial σ R) :
    eval₂ C f (eval₂ C g Q) = eval₂ C (fun v ↦ eval₂ C f (g v)) Q := by
  classical
  rw [Q.as_sum, eval₂_sum, eval₂_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [eval₂_monomial, eval₂_monomial, eval₂_mul, eval₂_C]
  congr 1
  rw [Finsupp.prod, Finsupp.prod, eval₂_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [eval₂_pow]

/-- The surviving linear-support vertices `S_Z = {v ≠ top4V | ∀ k ∈ Z, v k = true}`. -/
def inSZ (Z : Finset (Fin 4)) (v : Vertex 4) : Prop :=
  v ≠ top4V ∧ ∀ k ∈ Z, v k = true

instance (Z : Finset (Fin 4)) (v : Vertex 4) : Decidable (inSZ Z v) := by
  unfold inSZ; infer_instance

/-- Whether an initial-vertex index `idx : Fin 26` is touched by ANY face lift of a vertex in `S_Z`. -/
def isUsedIdx (Z : Finset (Fin 4)) (idx : Fin 26) : Bool :=
  decide (∃ (v : Vertex 4), inSZ Z v ∧ ∃ (i : Fin 5) (b : Bool),
    insertBit (vtxBit v) i b = initBit idx)

/-- Linear upper-face polynomial map `up1Poly r i v = coeff 1 (upFaceSeries P i v) ∈ MvPolynomial (Fin 26) K`. -/
noncomputable def up1Poly (r : Fin 4 → K) (i : Fin 5) (v : Vertex 4) : MvPolynomial (Fin 26) K :=
  let w := insertBit (vtxBit v) i true
  match initIdxOpt w with
  | some idx => X idx
  | none =>
    if w = 31 then 0
    else -∑ u ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
      C (segreGrad r (vtxBit u)) * lowPolyMap (missBit w) u

theorem segreGrad_eq_zero_of_not_inSZ {r : Fin 4 → K} {Z : Finset (Fin 4)}
    (hZ0 : ∀ k ∈ Z, r k = 0) {v : Vertex 4} (hvt : v ≠ top4V) (hnot : ¬inSZ Z v) :
    segreGrad r (vtxBit v) = 0 := by
  have hex : ∃ k ∈ Z, v k = false := by
    by_contra hall
    push Not at hall
    apply hnot
    refine ⟨hvt, fun k hk ↦ ?_⟩
    cases hvk : v k
    · exact absurd hvk (hall k hk)
    · rfl
  obtain ⟨k, hk, hvk⟩ := hex
  unfold segreGrad
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  rw [vtx_vtxBit, hvk]
  exact hZ0 k hk

theorem degreeOf_phiPart_one_zero_of_not_inSZ {P : MvPolynomial (Vertex 4) K}
    {r : Fin 4 → K} {Z : Finset (Fin 4)}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (hZ0 : ∀ k ∈ Z, r k = 0) {v : Vertex 4} (hnot : ¬inSZ Z v) :
    (phiPart P 1).degreeOf v = 0 := by
  rw [phiPart_one_eq_neg_segreGrad r hg, degreeOf_neg]
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun u hu ↦ ?_)
  by_cases huv : u = v
  · subst huv
    have hvt : u ≠ top4V := Finset.ne_of_mem_erase hu
    rw [segreGrad_eq_zero_of_not_inSZ hZ0 hvt hnot, map_zero, zero_mul, degreeOf_zero]
  · refine (degreeOf_mul_le v _ _).trans ?_
    rw [degreeOf_C, zero_add, degreeOf_X, ite_eq_right (Ne.symm huv)]

theorem coeff_one_upFaceSeries_eq_up1Poly {P : MvPolynomial (Vertex 4) K}
    {r : Fin 4 → K} (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (i : Fin 5) (v : Vertex 4) :
    PowerSeries.coeff 1 (upFaceSeries P i v) = up1Poly r i v := by
  unfold upFaceSeries up1Poly
  dsimp only
  cases ho : initIdxOpt (insertBit (vtxBit v) i true) with
  | some idx =>
    rw [← pow_one PowerSeries.X, PowerSeries.coeff_C_mul_X_pow]
    simp
  | none =>
    split_ifs with h31
    · simp
    · rw [PowerSeries.coeff_mk]
      simp only [Nat.one_ne_zero, ite_false, lowerPoly, phiPart_one_eq_neg_segreGrad r hg,
        eval₂_neg, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X]

theorem eval_up1Poly {r : Fin 4 → K} (e : Fin 26 → K) (i : Fin 5) (v : Vertex 4) :
    eval e (up1Poly r i v) = z1Val r e 0 (insertBit (vtxBit v) i true) := by
  unfold up1Poly z1Val
  dsimp only
  cases ho : initIdxOpt (insertBit (vtxBit v) i true) with
  | some idx => simp
  | none =>
    split_ifs with h31
    · simp
    · simp only [map_neg, map_sum, map_mul, eval_C, eval_lowPolyMap, L1]
      congr 1
      refine Finset.sum_bij (fun u _ ↦ vtxBit u) ?_ ?_ ?_ ?_
      · intro u hu
        refine Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hu ?_, Finset.mem_univ _⟩
        rw [← vtx_vtxBit u, h, vtx_top]
      · intro u1 _ u2 _ h
        rw [← vtx_vtxBit u1, ← vtx_vtxBit u2, h]
      · intro b hb
        refine ⟨vtx b, Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hb ?_, Finset.mem_univ _⟩,
          vtxBit_vtx b⟩
        exact vtx_injective (h.trans vtx_top.symm)
      · intro u _
        unfold lowAssign; rfl

/-- If `Q` depends only on `S_Z` (all `v ∉ S_Z` have `Q.degreeOf v = 0`), then `eval₂ C (lowPolyMap j) Q`
is independent of every unused index `idx` (`isUsedIdx Z idx = false`)! -/
theorem degreeOf_eval₂_lowPolyMap_eq_zero_of_unused {Z : Finset (Fin 4)}
    {Q : MvPolynomial (Vertex 4) K} (hQ : ∀ v, ¬inSZ Z v → Q.degreeOf v = 0)
    (j : Fin 5) {idx : Fin 26} (hidx : isUsedIdx Z idx = false) :
    (eval₂ C (lowPolyMap j) Q).degreeOf idx = 0 := by
  classical
  rw [Q.as_sum, eval₂_sum]
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sum_le idx _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [eval₂_monomial]
  refine (degreeOf_mul_le idx _ _).trans ?_
  rw [degreeOf_C, zero_add, Finsupp.prod]
  have hfp : ∀ t : Finset (Vertex 4), (∀ v ∈ t, inSZ Z v) →
      (∏ v ∈ t, (lowPolyMap j v : MvPolynomial (Fin 26) K) ^ s v).degreeOf idx = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert v t hvt iht =>
      intro ht
      rw [Finset.prod_insert hvt]
      have hvSZ : inSZ Z v := ht v (Finset.mem_insert_self v t)
      have hv0 : (lowPolyMap j v : MvPolynomial (Fin 26) K).degreeOf idx = 0 := by
        unfold lowPolyMap
        cases ho : initIdxOpt (insertBit (vtxBit v) j false) with
        | none => simp
        | some idx' =>
          have hne : idx' ≠ idx := by
            intro heq; rw [heq] at ho
            have htrue : isUsedIdx Z idx = true := by
              unfold isUsedIdx
              rw [decide_eq_true_eq]
              exact ⟨v, hvSZ, j, false, ((initIdxOpt_some_iff _ _).mp ho).symm⟩
            exact Bool.noConfusion (hidx.symm.trans htrue)
          rw [degreeOf_X, ite_eq_right (Ne.symm hne)]
      have hpow0 : ((lowPolyMap j v : MvPolynomial (Fin 26) K) ^ s v).degreeOf idx = 0 :=
        Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans (by rw [hv0, mul_zero]))
      exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans
        (by rw [hpow0, iht fun u hu ↦ ht u (Finset.mem_insert_of_mem hu)]))
  refine le_of_eq (hfp s.support fun v hv ↦ ?_)
  by_contra hnot
  have hpos : 0 < s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  have hle := (monomial_le_degreeOf v hs).trans_eq (hQ v hnot)
  omega

/-- For any unused `idx`, `up1Poly r i v` has `degreeOf idx = 0` unless `insertBit (vtxBit v) i true = initBit idx`
(in which case `up1Poly r i v = X idx`)! -/
theorem degreeOf_up1Poly_eq_zero_of_unused_ne {r : Fin 4 → K} {Z : Finset (Fin 4)}
    (hZ0 : ∀ k ∈ Z, r k = 0) (i : Fin 5) (v : Vertex 4) {idx : Fin 26}
    (hidx : isUsedIdx Z idx = false) (hne : insertBit (vtxBit v) i true ≠ initBit idx) :
    (up1Poly r i v).degreeOf idx = 0 := by
  unfold up1Poly
  dsimp only
  cases ho : initIdxOpt (insertBit (vtxBit v) i true) with
  | some idx' =>
    have hidx_ne : idx' ≠ idx := by
      intro heq; rw [heq] at ho
      exact hne ((initIdxOpt_some_iff _ _).mp ho).symm
    rw [degreeOf_X, ite_eq_right (Ne.symm hidx_ne)]
  | none =>
    split_ifs with h31
    · simp
    · rw [degreeOf_neg]
      apply Nat.eq_zero_of_le_zero
      refine (degreeOf_sum_le idx _ _).trans (Finset.sup_le fun u hu ↦ ?_)
      by_cases huSZ : inSZ Z u
      · refine (degreeOf_mul_le idx _ _).trans ?_
        rw [degreeOf_C, zero_add]
        unfold lowPolyMap
        cases hou : initIdxOpt (insertBit (vtxBit u) (missBit (insertBit (vtxBit v) i true)) false) with
        | none => simp
        | some idx' =>
          have hne' : idx' ≠ idx := by
            intro heq; rw [heq] at hou
            have htrue : isUsedIdx Z idx = true := by
              unfold isUsedIdx
              rw [decide_eq_true_eq]
              exact ⟨u, huSZ, missBit (insertBit (vtxBit v) i true), false,
                ((initIdxOpt_some_iff _ _).mp hou).symm⟩
            exact Bool.noConfusion (hidx.symm.trans htrue)
          rw [degreeOf_X, ite_eq_right (Ne.symm hne')]
      · have hseg0 := segreGrad_eq_zero_of_not_inSZ hZ0 (Finset.ne_of_mem_erase hu) huSZ
        rw [hseg0, map_zero, zero_mul, degreeOf_zero]

/-- If `v ∈ S_Z` and `k ∈ Z`, then `insertBit (vtxBit v) k.castSucc true = insertBit (vtxBit v) k.succ true`,
so `upFaceSeries P k.castSucc v = upFaceSeries P k.succ v` identically! -/
theorem insertBit_adj_eq_of_bit_true (b : Fin 16) (k : Fin 4) (hb : vtx b k = true) :
    insertBit b k.castSucc true = insertBit b k.succ true := by
  revert b k hb; decide

theorem upFaceSeries_adj_eq_of_inSZ (P : MvPolynomial (Vertex 4) K) {Z : Finset (Fin 4)}
    {k : Fin 4} (hk : k ∈ Z) {v : Vertex 4} (hv : inSZ Z v) :
    upFaceSeries P k.castSucc v = upFaceSeries P k.succ v := by
  have hb : vtx (vtxBit v) k = true := by rw [vtx_vtxBit]; exact hv.2 k hk
  have hins := insertBit_adj_eq_of_bit_true (vtxBit v) k hb
  unfold upFaceSeries
  dsimp only
  rw [hins]

theorem eval₂_upFaceSeries_eq_of_inSZ {P : MvPolynomial (Vertex 4) K} {Z : Finset (Fin 4)}
    {Q : MvPolynomial (Vertex 4) K} (hQ : ∀ v, ¬inSZ Z v → Q.degreeOf v = 0)
    {i₀ i₁ : Fin 5}
    (hagree : ∀ v, inSZ Z v → insertBit (vtxBit v) i₀ true = insertBit (vtxBit v) i₁ true) :
    eval₂ (PowerSeries.C.comp C) (upFaceSeries P i₀) Q =
      eval₂ (PowerSeries.C.comp C) (upFaceSeries P i₁) Q := by
  classical
  rw [Q.as_sum, eval₂_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [eval₂_monomial, eval₂_monomial]
  congr 1
  rw [Finsupp.prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  congr 1
  have hvSZ : inSZ Z v := by
    by_contra hnot
    have hpos : 0 < s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    have hle := (monomial_le_degreeOf v hs).trans_eq (hQ v hnot)
    omega
  unfold upFaceSeries
  dsimp only
  rw [hagree v hvSZ]

set_option maxHeartbeats 600000 in
/-- **Equation (1) (`phiPart_adj_eq`):** Under IH(`n`), for every zero axis `k ∈ Z`,
`eval₂ C (up1Poly r k.castSucc) (phiPart P n) = eval₂ C (up1Poly r k.succ) (phiPart P n)`! -/
theorem phiPart_adj_eq [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    {Z : Finset (Fin 4)} {n : ℕ} (hn : 1 ≤ n)
    (hIH : ∀ m, 1 ≤ m → m < n → ∀ v, ¬inSZ Z v → (phiPart P m).degreeOf v = 0)
    {k : Fin 4} (hk : k ∈ Z) :
    eval₂ C (up1Poly r k.castSucc) (phiPart P n) =
      eval₂ C (up1Poly r k.succ) (phiPart P n) := by
  have hgtop : eval 0 (pderiv top4V P) = 1 := by
    rw [hg top4V, show vtxBit top4V = 15 by rw [← vtx_top, vtxBit_vtx], segreGrad_top]
  have heq := upperCoeffPoly_eq hP hc h0 hgtop k.castSucc k.succ n
  unfold upperCoeffPoly at heq
  rw [map_sum, map_sum] at heq
  have hsplit : ∀ i : Fin 5,
      (∑ m ∈ Finset.Icc 1 n, PowerSeries.coeff n
        (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i) (phiPart P m))) =
      eval₂ C (up1Poly r i) (phiPart P n) +
      ∑ m ∈ (Finset.Icc 1 n).erase n, PowerSeries.coeff n
        (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i) (phiPart P m)) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)]
    congr 1
    -- Top-order term `m = n`: `coeff n (eval₂ ... (upFaceSeries P i) (phiPart P n)) = eval₂ C (up1Poly r i) (phiPart P n)`!
    have hhom := isHomogeneous_phiPart P n
    rw [(phiPart P n).as_sum, eval₂_sum, eval₂_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval₂_monomial, eval₂_monomial, RingHom.comp_apply, PowerSeries.coeff_C_mul]
    congr 1
    have hsdeg : s.degree = n := by
      change ∑ x ∈ _, _ = n
      simpa [Finsupp.weight_apply, Finsupp.sum] using hhom (mem_support_iff.mp hs)
    have hord_eq : ∑ v ∈ s.support, s v = n := hsdeg
    rw [Finsupp.prod, Finsupp.prod, ← hord_eq]
    have hprod_eq := coeff_finset_prod_eq_of_lt s.support (fun v ↦ upFaceSeries P i v ^ s v) (fun v ↦ s v)
      (fun v _ ↦ by
        have hlt1 : ∀ m < 1, PowerSeries.coeff m (upFaceSeries P i v) = 0 := fun m hm ↦ by
          have hm0 : m = 0 := by omega
          subst hm0
          rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_upFaceSeries]
        simpa [mul_one] using coeff_pow_eq_zero_of_lt hlt1 (s v))
    rw [hprod_eq]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hlt1 : ∀ m < 1, PowerSeries.coeff m (upFaceSeries P i v) = 0 := fun m hm ↦ by
      have hm0 : m = 0 := by omega
      subst hm0
      rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_upFaceSeries]
    have hpow := coeff_pow_eq_of_lt (a := 1) le_rfl hlt1 (s v)
    rw [mul_one, coeff_one_upFaceSeries_eq_up1Poly hg] at hpow
    exact hpow
  rw [hsplit k.castSucc, hsplit k.succ] at heq
  have hlower_eq : (∑ m ∈ (Finset.Icc 1 n).erase n, PowerSeries.coeff n
      (eval₂ (PowerSeries.C.comp C) (upFaceSeries P k.castSucc) (phiPart P m))) =
      ∑ m ∈ (Finset.Icc 1 n).erase n, PowerSeries.coeff n
      (eval₂ (PowerSeries.C.comp C) (upFaceSeries P k.succ) (phiPart P m)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hm)).1
    have hmlt : m < n := lt_of_le_of_ne (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hm)).2
      (Finset.ne_of_mem_erase hm)
    congr 1
    exact eval₂_upFaceSeries_eq_of_inSZ (hIH m hm1 hmlt)
      (fun v hv ↦ insertBit_adj_eq_of_bit_true (vtxBit v) k (by rw [vtx_vtxBit]; exact hv.2 k hk))
  rw [hlower_eq] at heq
  exact add_right_cancel heq

/-- Helper: if `Q` is homogeneous of degree `m` (`2 ≤ m < n`) and depends only on `S_Z`,
then under IH(`n`), `PowerSeries.coeff n (eval₂ ... (upFaceSeries P i) Q)` has `degreeOf idx = 0`
for every unused index `idx`! -/
private theorem degreeOf_coeff_eval₂_mid_eq_zero {P : MvPolynomial (Vertex 4) K}
    {r : Fin 4 → K} {Z : Finset (Fin 4)}
    (hZ0 : ∀ k ∈ Z, r k = 0) {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m < n)
    (hIH : ∀ k, 1 ≤ k → k < n → ∀ v, ¬inSZ Z v → (phiPart P k).degreeOf v = 0)
    (i : Fin 5) {idx : Fin 26} (hidx : isUsedIdx Z idx = false) :
    (PowerSeries.coeff n (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i) (phiPart P m))).degreeOf idx = 0 := by
  have _ := hZ0
  classical
  -- Every factor `upFaceSeries P i v` (`v ∈ S_Z`) has `coeff k` independent of `idx` for ALL `k < n`!
  have hcoeff_lt : ∀ v, inSZ Z v → ∀ k < n,
      (PowerSeries.coeff k (upFaceSeries P i v)).degreeOf idx = 0 := by
    intro v hvSZ k hk
    unfold upFaceSeries
    dsimp only
    cases ho : initIdxOpt (insertBit (vtxBit v) i true) with
    | some idx' =>
      have hne : idx' ≠ idx := by
        intro heq; rw [heq] at ho
        have htrue : isUsedIdx Z idx = true := by
          unfold isUsedIdx; rw [decide_eq_true_eq]
          exact ⟨v, hvSZ, i, true, ((initIdxOpt_some_iff _ _).mp ho).symm⟩
        exact Bool.noConfusion (hidx.symm.trans htrue)
      rw [← pow_one PowerSeries.X, PowerSeries.coeff_C_mul_X_pow]
      split_ifs
      · rw [degreeOf_X, ite_eq_right (Ne.symm hne)]
      · simp
    | none =>
      split_ifs with h31
      · simp
      · rw [PowerSeries.coeff_mk]
        rcases k with _ | k
        · simp
        · simp only [Nat.succ_ne_zero, ite_false]
          exact degreeOf_eval₂_lowPolyMap_eq_zero_of_unused
            (hIH (k + 1) (Nat.succ_pos k) hk) _ hidx
  -- In a product of `≥ 2` zero-constant-term series, extracting `coeff n` only reads `coeff k` for `k ≤ n - 1 < n`!
  have hmul_lt : ∀ (F G : PowerSeries (MvPolynomial (Fin 26) K)) (N : ℕ),
      PowerSeries.constantCoeff F = 0 → PowerSeries.constantCoeff G = 0 →
      (∀ k < N, (PowerSeries.coeff k F).degreeOf idx = 0) →
      (∀ k < N, (PowerSeries.coeff k G).degreeOf idx = 0) →
      ∀ k ≤ N, (PowerSeries.coeff k (F * G)).degreeOf idx = 0 := by
    intro F G N hF0 hG0 hF hG k hk
    rw [PowerSeries.coeff_mul]
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_sum_le idx _ _).trans (Finset.sup_le fun pq hpq ↦ ?_)
    have hsum := Finset.mem_antidiagonal.mp hpq
    rcases Nat.eq_zero_or_pos pq.1 with h1 | h1
    · rw [h1, PowerSeries.coeff_zero_eq_constantCoeff, hF0, zero_mul, degreeOf_zero]
    · rcases Nat.eq_zero_or_pos pq.2 with h2 | h2
      · rw [h2, PowerSeries.coeff_zero_eq_constantCoeff, hG0, mul_zero, degreeOf_zero]
      · exact (degreeOf_mul_le idx _ _).trans (by rw [hF pq.1 (by omega), hG pq.2 (by omega)])
  -- More generally: a product of `e` factors of zero-constant-term series whose `coeff (< n)` have `degreeOf idx = 0`
  -- has `coeff k` with `degreeOf idx = 0` for all `k < n + e - 1` (in particular for `k ≤ n` when `e ≥ 2`, and `k < n` when `e ≥ 1`)!
  have hprod_gen : ∀ (l : List (PowerSeries (MvPolynomial (Fin 26) K))),
      (∀ F ∈ l, PowerSeries.constantCoeff F = 0) →
      (∀ F ∈ l, ∀ k < n, (PowerSeries.coeff k F).degreeOf idx = 0) →
      (∀ k < n, (PowerSeries.coeff k l.prod).degreeOf idx = 0) ∧
      (2 ≤ l.length → (PowerSeries.coeff n l.prod).degreeOf idx = 0) := by
    intro l
    induction l with
    | nil =>
      intro _ _
      refine ⟨fun k _ ↦ ?_, fun h ↦ by simp at h⟩
      rw [List.prod_nil, PowerSeries.coeff_one]
      split_ifs <;> simp
    | cons F l ih =>
      intro h0 hlt
      have hF0 : PowerSeries.constantCoeff F = 0 := h0 F List.mem_cons_self
      have hFlt : ∀ k < n, (PowerSeries.coeff k F).degreeOf idx = 0 := hlt F List.mem_cons_self
      have hl0 : ∀ G ∈ l, PowerSeries.constantCoeff G = 0 := fun G hG ↦ h0 G (List.mem_cons_of_mem F hG)
      have hllt : ∀ G ∈ l, ∀ k < n, (PowerSeries.coeff k G).degreeOf idx = 0 :=
        fun G hG ↦ hlt G (List.mem_cons_of_mem F hG)
      have ih' := ih hl0 hllt
      rw [List.prod_cons]
      cases l with
      | nil =>
        simp only [List.prod_nil, mul_one, List.length_singleton]
        exact ⟨hFlt, fun h ↦ by omega⟩
      | cons G l' =>
        have hGl0 : PowerSeries.constantCoeff (G :: l').prod = 0 := by
          rw [List.prod_cons, map_mul, hl0 G List.mem_cons_self, zero_mul]
        have hall_le := hmul_lt F (G :: l').prod n hF0 hGl0 hFlt ih'.1
        exact ⟨fun k hk ↦ hall_le k (le_of_lt hk), fun _ ↦ hall_le n le_rfl⟩
  rw [(phiPart P m).as_sum, eval₂_sum, map_sum]
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sum_le idx _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [eval₂_monomial, RingHom.comp_apply, PowerSeries.coeff_C_mul]
  refine (degreeOf_mul_le idx _ _).trans ?_
  rw [degreeOf_C, zero_add]
  -- Expand `s.prod (fun v e ↦ upFaceSeries P i v ^ e)` as a list of length `s.degree = m ≥ 2`!
  let l : List (PowerSeries (MvPolynomial (Fin 26) K)) :=
    s.support.toList.flatMap (fun v ↦ List.replicate (s v) (upFaceSeries P i v))
  have hl_prod : l.prod = s.prod (fun v e ↦ upFaceSeries P i v ^ e) := by
    dsimp only [l]
    rw [list_prod_flatMap]
    simp only [List.prod_replicate]
    rw [Finsupp.prod, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  have hl_len : l.length = m := by
    dsimp only [l]
    rw [List.length_flatMap]
    simp only [List.length_replicate]
    have hsum : (s.support.toList.map (fun v ↦ s v)).sum = s.degree := by
      change (s.support.toList.map (fun v ↦ s v)).sum = ∑ v ∈ s.support, s v
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [hsum]
    change ∑ x ∈ _, _ = m
    simpa [Finsupp.weight_apply, Finsupp.sum] using (isHomogeneous_phiPart P m) (mem_support_iff.mp hs)
  have hl_mem : ∀ F ∈ l, ∃ v ∈ s.support, F = upFaceSeries P i v := by
    intro F hF
    obtain ⟨v, hv, hrep⟩ := List.mem_flatMap.mp hF
    exact ⟨v, Finset.mem_toList.mp hv, List.eq_of_mem_replicate hrep⟩
  have hres := hprod_gen l
    (fun F hF ↦ by obtain ⟨v, _, rfl⟩ := hl_mem F hF; exact constantCoeff_upFaceSeries P i v)
    (fun F hF k hk ↦ by
      obtain ⟨v, hv, rfl⟩ := hl_mem F hF
      have hvSZ : inSZ Z v := by
        by_contra hnot
        have hpos : 0 < s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        have hle := (monomial_le_degreeOf v hs).trans_eq (hIH m (by omega) hmn v hnot)
        omega
      exact hcoeff_lt v hvSZ k hk)
  rw [← hl_prod, hres.2 (by omega)]

/-- **Equation (2) (`phiPart_consecDefect_indep`):** Under IH(`n`) (`n ≥ 2`), for every nonzero axis `p ∉ Z`
and every unused index `idx` (`isUsedIdx Z idx = false`),
  `eval₂ C (up1Poly r p.castSucc) Phi_n - eval₂ C (up1Poly r p.succ) Phi_n +
   C (r p) * (lowerPoly P p.castSucc n - lowerPoly P p.succ n)`
has `degreeOf idx = 0`! -/
theorem phiPart_consecDefect_indep [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    {Z : Finset (Fin 4)} (hZ0 : ∀ k ∈ Z, r k = 0)
    {n : ℕ} (hn2 : 2 ≤ n)
    (hIH : ∀ m, 1 ≤ m → m < n → ∀ v, ¬inSZ Z v → (phiPart P m).degreeOf v = 0)
    (p : Fin 4) {idx : Fin 26} (hidx : isUsedIdx Z idx = false) :
    (eval₂ C (up1Poly r p.castSucc) (phiPart P n) - eval₂ C (up1Poly r p.succ) (phiPart P n) +
      C (r p) * (lowerPoly P p.castSucc n - lowerPoly P p.succ n)).degreeOf idx = 0 := by
  classical
  have hgtop : eval 0 (pderiv top4V P) = 1 := by
    rw [hg top4V, show vtxBit top4V = 15 by rw [← vtx_top, vtxBit_vtx], segreGrad_top]
  have heq := upperCoeffPoly_eq hP hc h0 hgtop p.castSucc p.succ n
  unfold upperCoeffPoly at heq
  rw [map_sum, map_sum] at heq
  -- Separate `m = 1`, `m = n`, and `2 ≤ m < n` in `upperCoeffPoly P i n`!
  have h1n : (1 : ℕ) ≠ n := by omega
  have hsplit : ∀ i : Fin 5,
      (∑ m ∈ Finset.Icc 1 n, PowerSeries.coeff n
        (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i) (phiPart P m))) =
      eval₂ C (up1Poly r i) (phiPart P n) +
      (-∑ q : Fin 4, C (r q) * lowerPoly P (i.succAbove q) n) +
      ∑ m ∈ Finset.Icc 2 (n - 1), PowerSeries.coeff n
        (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i) (phiPart P m)) := by
    intro i
    have hIcc : Finset.Icc 1 n = insert n (insert 1 (Finset.Icc 2 (n - 1))) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [add_assoc]
    congr 1
    · -- `m = n` term
      have hhom := isHomogeneous_phiPart P n
      rw [(phiPart P n).as_sum, eval₂_sum, eval₂_sum, map_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [eval₂_monomial, eval₂_monomial, RingHom.comp_apply, PowerSeries.coeff_C_mul]
      congr 1
      have hsdeg : s.degree = n := by
        change ∑ x ∈ _, _ = n
        simpa [Finsupp.weight_apply, Finsupp.sum] using hhom (mem_support_iff.mp hs)
      have hord_eq : ∑ v ∈ s.support, s v = n := hsdeg
      rw [Finsupp.prod, Finsupp.prod, ← hord_eq]
      have hlt1 : ∀ v, ∀ k < 1, PowerSeries.coeff k (upFaceSeries P i v) = 0 := fun v k hk ↦ by
        have hk0 : k = 0 := by omega
        subst hk0; rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_upFaceSeries]
      rw [coeff_finset_prod_eq_of_lt s.support (fun v ↦ upFaceSeries P i v ^ s v) (fun v ↦ s v)
            (fun v _ ↦ by simpa [mul_one] using coeff_pow_eq_zero_of_lt (hlt1 v) (s v))]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      have hpow := coeff_pow_eq_of_lt (a := 1) le_rfl (hlt1 v) (s v)
      rw [mul_one, coeff_one_upFaceSeries_eq_up1Poly hg] at hpow
      exact hpow
    · congr 1
      -- `m = 1` term: `coeff n` of linear `phiPart P 1 = -∑_{v ≠ top4V} segreGrad r v * X v`!
      -- For `v ∉ W_3`, `upFaceSeries P i v = C (X idx') * X` has `coeff n = 0` since `n ≥ 2`!
      -- For `v = lagW3 q`, `segreGrad r (lagIdx q) = r q` and `coeff n = lowerPoly P (i.succAbove q) n`!
      rw [phiPart_one_eq_neg_segreGrad r hg, eval₂_neg, map_neg, eval₂_sum, map_sum]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (Vertex 4)).erase top4V)
        (fun v ↦ ∃ q : Fin 4, v = lagW3 q)]
      have hnotW3_zero : ∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter
          (fun v ↦ ¬∃ q : Fin 4, v = lagW3 q),
          PowerSeries.coeff n (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i)
            (C (segreGrad r (vtxBit v)) * X v)) = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hvt : v ≠ top4V := Finset.ne_of_mem_erase (Finset.mem_filter.mp hv).1
        have hnotW3 : ¬∃ q : Fin 4, v = lagW3 q := (Finset.mem_filter.mp hv).2
        have hv15 : vtxBit v ≠ 15 := fun h ↦ hvt (by rw [← vtx_vtxBit v, h, vtx_top])
        have hvnot : ∀ q : Fin 4, vtxBit v ≠ lagIdx q := fun q h ↦
          hnotW3 ⟨q, by rw [← vtx_vtxBit v, h, ← vtxBit_lagW3, vtx_vtxBit]⟩
        rcases Option.isSome_iff_exists.mp (initIdxOpt_insertBit_true_isSome hv15 hvnot i) with ⟨idx', hidx'⟩
        rw [eval₂_mul, eval₂_C, eval₂_X, RingHom.comp_apply, PowerSeries.coeff_C_mul]
        unfold upFaceSeries; dsimp only
        rw [hidx', ← pow_one PowerSeries.X, PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by omega), mul_zero]
      rw [hnotW3_zero, add_zero]
      refine Finset.sum_bij (fun v hv ↦ Classical.choose (Finset.mem_filter.mp hv).2) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v1 hv1 v2 hv2 heq
        rw [Classical.choose_spec (Finset.mem_filter.mp hv1).2,
            Classical.choose_spec (Finset.mem_filter.mp hv2).2, heq]
      · intro q _
        have hmem : lagW3 q ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter
            (fun v ↦ ∃ q' : Fin 4, v = lagW3 q') :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨lagW3_ne_top4V q, Finset.mem_univ _⟩, ⟨q, rfl⟩⟩
        exact ⟨lagW3 q, hmem, lagW3_injective (Classical.choose_spec (Finset.mem_filter.mp hmem).2).symm⟩
      · intro v hv
        have hq := Classical.choose_spec (Finset.mem_filter.mp hv).2
        set q := Classical.choose (Finset.mem_filter.mp hv).2
        rw [hq, eval₂_mul, eval₂_C, eval₂_X, RingHom.comp_apply, PowerSeries.coeff_C_mul]
        have hseg_lag : segreGrad r (vtxBit (lagW3 q)) = r q := by
          unfold segreGrad
          rw [vtx_vtxBit]
          rw [Finset.prod_eq_single q]
          · simp [lagW3]
          · intro q' _ hne; simp [lagW3, hne]
          · intro hnot; exact absurd (Finset.mem_univ q) hnot
        rw [hseg_lag]
        congr 1
        unfold upFaceSeries; dsimp only
        rw [vtxBit_lagW3, insertBit_lagIdx_true, initIdxOpt_w4Bit, ite_eq_right (w4Bit_ne_31 _),
          PowerSeries.coeff_mk, ite_eq_right (by omega), missBit_w4Bit]
  -- Now compare `i = p.castSucc` and `i = p.succ`!
  -- Notice for `q ≠ p`, `p.castSucc.succAbove q = p.succ.succAbove q`!
  have hsucc_eq : ∀ (a q : Fin 4), q ≠ a → a.castSucc.succAbove q = a.succ.succAbove q := by decide
  have hsucc_p1 : p.castSucc.succAbove p = p.succ := by
    have h : ∀ q : Fin 4, q.castSucc.succAbove q = q.succ := by decide
    exact h p
  have hsucc_p2 : p.succ.succAbove p = p.castSucc := by
    have h : ∀ q : Fin 4, q.succ.succAbove q = q.castSucc := by decide
    exact h p
  have hlow_diff : (-∑ q : Fin 4, C (r q) * lowerPoly P (p.castSucc.succAbove q) n) -
      (-∑ q : Fin 4, C (r q) * lowerPoly P (p.succ.succAbove q) n) =
      C (r p) * (lowerPoly P p.castSucc n - lowerPoly P p.succ n) := by
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single p]
    · rw [hsucc_p1, hsucc_p2]; ring
    · intro q _ hqp; rw [hsucc_eq p q hqp, sub_self]
    · intro hnot; exact absurd (Finset.mem_univ p) hnot
  -- Rearrange `heq` so our target equals `∑ m ∈ Icc 2 (n - 1), (mid_succ - mid_castSucc)`!
  rw [hsplit p.castSucc, hsplit p.succ] at heq
  have htarget : eval₂ C (up1Poly r p.castSucc) (phiPart P n) -
      eval₂ C (up1Poly r p.succ) (phiPart P n) +
      C (r p) * (lowerPoly P p.castSucc n - lowerPoly P p.succ n) =
      (∑ m ∈ Finset.Icc 2 (n - 1), PowerSeries.coeff n
        (eval₂ (PowerSeries.C.comp C) (upFaceSeries P p.succ) (phiPart P m))) -
      (∑ m ∈ Finset.Icc 2 (n - 1), PowerSeries.coeff n
        (eval₂ (PowerSeries.C.comp C) (upFaceSeries P p.castSucc) (phiPart P m))) := by
    linear_combination heq - hlow_diff
  rw [htarget]
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sub_le idx _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_sum_le idx _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    have hm2 := (Finset.mem_Icc.mp hm).1
    have hmn : m < n := by have := (Finset.mem_Icc.mp hm).2; omega
    exact le_of_eq (degreeOf_coeff_eval₂_mid_eq_zero hZ0 hm2 hmn hIH p.succ hidx)
  · refine (degreeOf_sum_le idx _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    have hm2 := (Finset.mem_Icc.mp hm).1
    have hmn : m < n := by have := (Finset.mem_Icc.mp hm).2; omega
    exact le_of_eq (degreeOf_coeff_eval₂_mid_eq_zero hZ0 hm2 hmn hIH p.castSucc hidx)

/-! ### Differentiating Eq (1) and Eq (2) w.r.t. an unused index `idx` -/

/-- Differentiating `eval₂ C (up1Poly r i) Q` w.r.t. an unused index `idx`:
- if `vtx5 (initBit idx) i = true`: equals `eval₂ C (up1Poly r i) (pderiv v Q)` where `v = removeBit (initBit idx) i`!
- if `vtx5 (initBit idx) i = false`: equals `0`! -/
theorem pderiv_eval₂_up1Poly_unused_true {r : Fin 4 → K} {Z : Finset (Fin 4)}
    (hZ0 : ∀ k ∈ Z, r k = 0) (Q : MvPolynomial (Vertex 4) K) (i : Fin 5)
    {idx : Fin 26} (hidx : isUsedIdx Z idx = false)
    (hbit : vtx5 (initBit idx) i = true) :
    pderiv idx (eval₂ C (up1Poly r i) Q) =
      eval₂ C (up1Poly r i) (pderiv (fun q : Fin 4 ↦ vtx5 (initBit idx) (i.succAbove q)) Q) := by
  classical
  let v0 : Vertex 4 := fun q ↦ vtx5 (initBit idx) (i.succAbove q)
  have hins0 : insertBit (vtxBit v0) i true = initBit idx := by
    apply vtx5_injective
    rw [vtx5_insertBit, vtx_vtxBit]
    funext j
    refine Fin.succAboveCases i ?_ ?_ j
    · simp [hbit]
    · intro q; simp [v0]
  rw [pderiv_eval₂_eq_sum, Finset.sum_eq_single v0]
  · unfold up1Poly; dsimp only
    rw [hins0, initIdxOpt_initBit]; dsimp only; rw [pderiv_X_self, mul_one]
  · intro u _ huv
    have hne : insertBit (vtxBit u) i true ≠ initBit idx := fun h ↦
      huv (by rw [← vtx_vtxBit u, ← vtx_vtxBit v0, insertBit_true_injective i (h.trans hins0.symm)])
    have hdeg0 := degreeOf_up1Poly_eq_zero_of_unused_ne hZ0 i u hidx hne
    have hpd0 : pderiv idx (up1Poly r i u) = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun hv ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) hdeg0)
    rw [hpd0, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ v0) hnot

theorem pderiv_eval₂_up1Poly_unused_false {r : Fin 4 → K} {Z : Finset (Fin 4)}
    (hZ0 : ∀ k ∈ Z, r k = 0) (Q : MvPolynomial (Vertex 4) K) (i : Fin 5)
    {idx : Fin 26} (hidx : isUsedIdx Z idx = false)
    (hbit : vtx5 (initBit idx) i = false) :
    pderiv idx (eval₂ C (up1Poly r i) Q) = 0 := by
  classical
  rw [pderiv_eval₂_eq_sum]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hne : insertBit (vtxBit u) i true ≠ initBit idx := by
    intro h
    have ht : vtx5 (initBit idx) i = true := by rw [← h, vtx5_insertBit]; simp
    exact Bool.noConfusion (hbit.symm.trans ht)
  have hdeg0 := degreeOf_up1Poly_eq_zero_of_unused_ne hZ0 i u hidx hne
  have hpd0 : pderiv idx (up1Poly r i u) = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun hv ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) hdeg0)
  rw [hpd0, mul_zero]

theorem pderiv_eval₂_lowPolyMap_of_false (Q : MvPolynomial (Vertex 4) K) (j : Fin 5)
    (idx : Fin 26) (hbit : vtx5 (initBit idx) j = false) :
    pderiv idx (eval₂ C (lowPolyMap j) Q) =
      eval₂ C (lowPolyMap j) (pderiv (fun q : Fin 4 ↦ vtx5 (initBit idx) (j.succAbove q)) Q) := by
  classical
  let v0 : Vertex 4 := fun q ↦ vtx5 (initBit idx) (j.succAbove q)
  have hins0 : insertBit (vtxBit v0) j false = initBit idx := by
    apply vtx5_injective
    rw [vtx5_insertBit, vtx_vtxBit]
    funext k
    refine Fin.succAboveCases j ?_ ?_ k
    · simp [hbit]
    · intro q; simp [v0]
  rw [pderiv_eval₂_eq_sum, Finset.sum_eq_single v0]
  · unfold lowPolyMap; rw [hins0, initIdxOpt_initBit]; dsimp only; rw [pderiv_X_self, mul_one]
  · intro u _ huv
    have hpd0 : pderiv idx (lowPolyMap j u : MvPolynomial (Fin 26) K) = 0 := by
      unfold lowPolyMap
      cases ho : initIdxOpt (insertBit (vtxBit u) j false) with
      | none => simp
      | some idx' =>
        have hne : idx' ≠ idx := by
          intro heq; rw [heq] at ho
          have hw := (initIdxOpt_some_iff _ _).mp ho
          exact huv (by rw [← vtx_vtxBit u, ← vtx_vtxBit v0,
            insertBit_false_injective j (hw.symm.trans hins0.symm)])
        dsimp only; rw [pderiv_X_of_ne hne]
    rw [hpd0, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ v0) hnot

theorem pderiv_eval₂_lowPolyMap_of_true (Q : MvPolynomial (Vertex 4) K) (j : Fin 5)
    (idx : Fin 26) (hbit : vtx5 (initBit idx) j = true) :
    pderiv idx (eval₂ C (lowPolyMap j) Q) = 0 := by
  classical
  rw [pderiv_eval₂_eq_sum]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hpd0 : pderiv idx (lowPolyMap j u : MvPolynomial (Fin 26) K) = 0 := by
    unfold lowPolyMap
    cases ho : initIdxOpt (insertBit (vtxBit u) j false) with
    | none => simp
    | some idx' =>
      have hne : idx' ≠ idx := by
        intro heq; rw [heq] at ho
        have hw := (initIdxOpt_some_iff _ _).mp ho
        have hf : vtx5 (initBit idx) j = false := by rw [hw, vtx5_insertBit]; simp
        exact Bool.noConfusion (hbit.symm.trans hf)
      dsimp only; rw [pderiv_X_of_ne hne]
  rw [hpd0, mul_zero]

theorem degreeOf_eq_zero_of_pderiv_eq_zero [CharZero K] {σ : Type*}
    {Q : MvPolynomial σ K} {u : σ} (hpd : pderiv u Q = 0) : Q.degreeOf u = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  by_contra hpos
  have hge1 : 1 ≤ m u := by omega
  have hsub : m - Finsupp.single u 1 + Finsupp.single u 1 = m := by
    ext v; by_cases hv : v = u
    · subst hv; simp; omega
    · simp [hv]
  have hc := congrArg (fun R : MvPolynomial σ K ↦ R.coeff (m - Finsupp.single u 1)) hpd
  rw [coeff_pderiv, hsub, AddMonoidAlgebra.coeff_zero] at hc
  have hmul0 : Q.coeff m * (((m - Finsupp.single u 1 : σ →₀ ℕ) u : K) + 1) = 0 := hc
  have hne_nat : (((m - Finsupp.single u 1 : σ →₀ ℕ) u : K) + 1) ≠ 0 := by
    have : (((m - Finsupp.single u 1 : σ →₀ ℕ) u : K) + 1) = (((m - Finsupp.single u 1 : σ →₀ ℕ) u + 1 : ℕ) : K) := by
      push_cast; rfl
    rw [this]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rcases mul_eq_zero.mp hmul0 with hq0 | h0'
  · exact mem_support_iff.mp hm hq0
  · exact hne_nat h0'

/-- **Rule C4 (`kill_bit_true_of_low_adj_eq`):** If `Q.degreeOf top4V = 0` and
`eval₂ C (lowPolyMap p.castSucc) Q = eval₂ C (lowPolyMap p.succ) Q`, then
`∀ u : Vertex 4, u p = true → Q.degreeOf u = 0`! -/
theorem kill_bit_true_of_low_adj_eq [CharZero K] {Q : MvPolynomial (Vertex 4) K} (hQtop : Q.degreeOf top4V = 0)
    (p : Fin 4) (heq : eval₂ C (lowPolyMap p.castSucc) Q = eval₂ C (lowPolyMap p.succ) Q)
    {u : Vertex 4} (hup : u p = true) : Q.degreeOf u = 0 := by
  by_cases hut : u = top4V
  · subst hut; exact hQtop
  · have hu15 : vtxBit u ≠ 15 := fun h ↦ hut (by rw [← vtx_vtxBit u, h, vtx_top])
    have his : (initIdxOpt (insertBit (vtxBit u) p.castSucc false)).isSome = true := by
      have hall : ∀ (x : Fin 16) (j : Fin 5), x ≠ 15 → (initIdxOpt (insertBit x j false)).isSome = true := by decide
      exact hall (vtxBit u) p.castSucc hu15
    rcases Option.isSome_iff_exists.mp his with ⟨idx, hidx⟩
    have hw : initBit idx = insertBit (vtxBit u) p.castSucc false := (initIdxOpt_some_iff _ _).mp hidx
    have hb1 : vtx5 (initBit idx) p.castSucc = false := by rw [hw, vtx5_insertBit]; simp
    have hb2 : vtx5 (initBit idx) p.succ = true := by
      have hsucc : ∀ q : Fin 4, q.castSucc.succAbove q = q.succ := by decide
      rw [hw, vtx5_insertBit, ← hsucc p, Fin.insertNth_apply_succAbove, vtx_vtxBit, hup]
    have hv0 : (fun q : Fin 4 ↦ vtx5 (initBit idx) (p.castSucc.succAbove q)) = u := by
      funext q; rw [hw, vtx5_insertBit, Fin.insertNth_apply_succAbove, vtx_vtxBit]
    have hpd := congrArg (pderiv idx) heq
    rw [pderiv_eval₂_lowPolyMap_of_false Q p.castSucc idx hb1, hv0,
        pderiv_eval₂_lowPolyMap_of_true Q p.succ idx hb2] at hpd
    have hpdQ : pderiv u Q = 0 := by
      by_contra hne
      exact eval₂_lowPolyMap_ne_zero
        (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le u top4V Q).trans_eq hQtop))
        hne p.castSucc hpd
    exact degreeOf_eq_zero_of_pderiv_eq_zero hpdQ

/-! ### Exact Pullback Maps `pbMapC1` and `pbMapC2` (`MvPolynomial (Vertex 4) K`) -/

/-- Pullback substitution `pbMapC1 r p : Vertex 4 → MvPolynomial (Vertex 4) K` obtained by setting
`e_{insertBit u p.castSucc false} ↦ X u` (and all other `e ↦ 0`) inside `up1Poly r p.succ`. -/
noncomputable def pbMapC1 (r : Fin 4 → K) (p : Fin 4) (v : Vertex 4) : MvPolynomial (Vertex 4) K :=
  eval₂ C (fun idx : Fin 26 ↦
    if vtx5 (initBit idx) p.castSucc = false then
      X (fun q : Fin 4 ↦ vtx5 (initBit idx) (p.castSucc.succAbove q))
    else 0) (up1Poly r p.succ v)

/-- Pullback substitution `pbMapC2 r p : Vertex 4 → MvPolynomial (Vertex 4) K` obtained by setting
`e_{insertBit u p.succ false} ↦ X u` (and all other `e ↦ 0`) inside `up1Poly r p.castSucc`. -/
noncomputable def pbMapC2 (r : Fin 4 → K) (p : Fin 4) (v : Vertex 4) : MvPolynomial (Vertex 4) K :=
  eval₂ C (fun idx : Fin 26 ↦
    if vtx5 (initBit idx) p.succ = false then
      X (fun q : Fin 4 ↦ vtx5 (initBit idx) (p.succ.succAbove q))
    else 0) (up1Poly r p.castSucc v)

private theorem lift_lowPolyMap_eq_self (j : Fin 5) {Q : MvPolynomial (Vertex 4) K}
    (hQ : Q.degreeOf top4V = 0) :
    eval₂ C (fun idx : Fin 26 ↦
      if vtx5 (initBit idx) j = false then
        X (fun q : Fin 4 ↦ vtx5 (initBit idx) (j.succAbove q))
      else 0) (eval₂ C (lowPolyMap j) Q) = Q := by
  classical
  let lift : Fin 26 → MvPolynomial (Vertex 4) K := fun idx ↦
    if vtx5 (initBit idx) j = false then
      X (fun q : Fin 4 ↦ vtx5 (initBit idx) (j.succAbove q))
    else 0
  have hcomp : ∀ v ≠ top4V, eval₂ C lift (lowPolyMap j v) = X v := by
    intro v hvt
    have hv15 : vtxBit v ≠ 15 := fun h ↦ hvt (by rw [← vtx_vtxBit v, h, vtx_top])
    have his : (initIdxOpt (insertBit (vtxBit v) j false)).isSome = true := by
      have hall : ∀ (x : Fin 16) (k : Fin 5), x ≠ 15 → (initIdxOpt (insertBit x k false)).isSome = true := by decide
      exact hall (vtxBit v) j hv15
    rcases Option.isSome_iff_exists.mp his with ⟨idx, hidx⟩
    unfold lowPolyMap
    rw [hidx, eval₂_X]
    have hw : initBit idx = insertBit (vtxBit v) j false := (initIdxOpt_some_iff _ _).mp hidx
    dsimp only [lift]
    rw [hw]
    have hbit : vtx5 (insertBit (vtxBit v) j false) j = false := by rw [vtx5_insertBit]; simp
    rw [ite_eq_left hbit]
    congr 1
    funext q
    rw [vtx5_insertBit, Fin.insertNth_apply_succAbove, vtx_vtxBit]
  rw [Q.as_sum, eval₂_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [eval₂_monomial, eval₂_mul, eval₂_C, monomial_eq]
  congr 1
  rw [Finsupp.prod, Finsupp.prod, eval₂_prod]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [eval₂_pow]
  congr 1
  have hvt : v ≠ top4V := by
    intro h; subst h
    have hpos : 0 < s top4V := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    have hle := (monomial_le_degreeOf top4V hs).trans_eq hQ
    omega
  exact hcomp v hvt

/-- **Rule C4 (complete):** Under IH(`n`) (`n ≥ 2`), for `p ∉ Z` (`r p ≠ 0`) and unused `idx` with
`w_p = false` and `w_{p+1} = false`, setting `v := removeBit w p`, EVERY vertex `u` with `u p = true`
satisfies `(pderiv v (phiPart P n)).degreeOf u = 0`! -/
theorem ruleC4 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    {Z : Finset (Fin 4)} (hZ0 : ∀ k ∈ Z, r k = 0)
    {n : ℕ} (hn2 : 2 ≤ n)
    (hIH : ∀ m, 1 ≤ m → m < n → ∀ v, ¬inSZ Z v → (phiPart P m).degreeOf v = 0)
    {p : Fin 4} (hrp : r p ≠ 0) {idx : Fin 26} (hidx : isUsedIdx Z idx = false)
    (hb0 : vtx5 (initBit idx) p.castSucc = false) (hb1 : vtx5 (initBit idx) p.succ = false) :
    ∀ u : Vertex 4, u p = true →
      (pderiv (fun q : Fin 4 ↦ vtx5 (initBit idx) (p.castSucc.succAbove q)) (phiPart P n)).degreeOf u = 0 := by
  have hdeg0 := phiPart_consecDefect_indep hP hc h0 hg hZ0 hn2 hIH p hidx
  have hpd0 : pderiv idx (eval₂ C (up1Poly r p.castSucc) (phiPart P n) -
      eval₂ C (up1Poly r p.succ) (phiPart P n) +
      C (r p) * (lowerPoly P p.castSucc n - lowerPoly P p.succ n)) = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun hv ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) hdeg0)
  rw [map_add, map_sub, pderiv_eval₂_up1Poly_unused_false hZ0 _ _ hidx hb0,
      pderiv_eval₂_up1Poly_unused_false hZ0 _ _ hidx hb1, sub_self, zero_add,
      pderiv_C_mul, map_sub] at hpd0
  unfold lowerPoly at hpd0
  rw [pderiv_eval₂_lowPolyMap_of_false _ p.castSucc idx hb0,
      pderiv_eval₂_lowPolyMap_of_false _ p.succ idx hb1] at hpd0
  have hv_eq : (fun q : Fin 4 ↦ vtx5 (initBit idx) (p.succ.succAbove q)) =
      (fun q : Fin 4 ↦ vtx5 (initBit idx) (p.castSucc.succAbove q)) := by
    funext q
    by_cases hqp : q = p
    · subst hqp
      have h1 : ∀ a : Fin 4, a.castSucc.succAbove a = a.succ := by decide
      have h2 : ∀ a : Fin 4, a.succ.succAbove a = a.castSucc := by decide
      rw [h1 q, h2 q, hb0, hb1]
    · have h3 : ∀ a b : Fin 4, b ≠ a → a.castSucc.succAbove b = a.succ.succAbove b := by decide
      rw [h3 p q hqp]
  rw [hv_eq] at hpd0
  have hCne : (C (r p) : MvPolynomial (Fin 26) K) ≠ 0 := by simp [hrp]
  have hsub0 : eval₂ C (lowPolyMap p.castSucc) (pderiv (fun q ↦ vtx5 (initBit idx) (p.castSucc.succAbove q)) (phiPart P n)) -
      eval₂ C (lowPolyMap p.succ) (pderiv (fun q ↦ vtx5 (initBit idx) (p.castSucc.succAbove q)) (phiPart P n)) = 0 :=
    (mul_eq_zero.mp hpd0).resolve_left hCne
  exact fun u hup ↦ kill_bit_true_of_low_adj_eq
    (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ top4V _).trans_eq (degreeOf_top4V_phiPart (hP top4V) n)))
    p (sub_eq_zero.mp hsub0) hup

/-- **Rule C1 + Exact Pullback (`pullback_C1`):** Under IH(`n`) (`n ≥ 2`), for `p ∉ Z` (`r p ≠ 0`) and
unused `idx` with `w_p = false` and `w_{p+1} = true`:
  `pderiv vL (phiPart P n) = C (r p)⁻¹ * eval₂ C (pbMapC1 r p) (pderiv vU (phiPart P n))`
where `vU = removeBit w p.succ` and `vL = removeBit w p.castSucc`! -/
theorem pullback_C1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    {Z : Finset (Fin 4)} (hZ0 : ∀ k ∈ Z, r k = 0)
    {n : ℕ} (hn2 : 2 ≤ n)
    (hIH : ∀ m, 1 ≤ m → m < n → ∀ v, ¬inSZ Z v → (phiPart P m).degreeOf v = 0)
    {p : Fin 4} (hrp : r p ≠ 0) {idx : Fin 26} (hidx : isUsedIdx Z idx = false)
    (hb0 : vtx5 (initBit idx) p.castSucc = false) (hb1 : vtx5 (initBit idx) p.succ = true) :
    pderiv (fun q : Fin 4 ↦ vtx5 (initBit idx) (p.castSucc.succAbove q)) (phiPart P n) =
      C (r p)⁻¹ * eval₂ C (pbMapC1 r p)
        (pderiv (fun q : Fin 4 ↦ vtx5 (initBit idx) (p.succ.succAbove q)) (phiPart P n)) := by
  have hdeg0 := phiPart_consecDefect_indep hP hc h0 hg hZ0 hn2 hIH p hidx
  have hpd0 : pderiv idx (eval₂ C (up1Poly r p.castSucc) (phiPart P n) -
      eval₂ C (up1Poly r p.succ) (phiPart P n) +
      C (r p) * (lowerPoly P p.castSucc n - lowerPoly P p.succ n)) = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun hv ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) hdeg0)
  rw [map_add, map_sub, pderiv_eval₂_up1Poly_unused_false hZ0 _ _ hidx hb0,
      pderiv_eval₂_up1Poly_unused_true hZ0 _ _ hidx hb1, zero_sub,
      pderiv_C_mul, map_sub] at hpd0
  unfold lowerPoly at hpd0
  rw [pderiv_eval₂_lowPolyMap_of_false _ p.castSucc idx hb0,
      pderiv_eval₂_lowPolyMap_of_true _ p.succ idx hb1, sub_zero] at hpd0
  have heq : C (r p) * eval₂ C (lowPolyMap p.castSucc)
      (pderiv (fun q ↦ vtx5 (initBit idx) (p.castSucc.succAbove q)) (phiPart P n)) =
      eval₂ C (up1Poly r p.succ)
      (pderiv (fun q ↦ vtx5 (initBit idx) (p.succ.succAbove q)) (phiPart P n)) := by
    linear_combination hpd0
  -- Apply the exact left-inverse of `eval₂ C (lowPolyMap p.castSucc)`!
  let lift : Fin 26 → MvPolynomial (Vertex 4) K := fun i ↦
    if vtx5 (initBit i) p.castSucc = false then
      X (fun q : Fin 4 ↦ vtx5 (initBit i) (p.castSucc.succAbove q))
    else 0
  have hpb := congrArg (eval₂ C lift) heq
  rw [eval₂_mul, eval₂_C,
      lift_lowPolyMap_eq_self p.castSucc
        (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ top4V _).trans_eq (degreeOf_top4V_phiPart (hP top4V) n)))] at hpb
  have hrhs : eval₂ C lift (eval₂ C (up1Poly r p.succ)
      (pderiv (fun q ↦ vtx5 (initBit idx) (p.succ.succAbove q)) (phiPart P n))) =
      eval₂ C (pbMapC1 r p)
      (pderiv (fun q ↦ vtx5 (initBit idx) (p.succ.succAbove q)) (phiPart P n)) := by
    rw [eval₂_eval₂_C]; rfl
  rw [hrhs] at hpb
  have hmul := congrArg (fun Q ↦ C (r p)⁻¹ * Q) hpb
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hrp, map_one, one_mul] at hmul
  exact hmul

/-- **Rule C2 + Exact Pullback (`pullback_C2`):** Under IH(`n`) (`n ≥ 2`), for `p ∉ Z` (`r p ≠ 0`) and
unused `idx` with `w_p = true` and `w_{p+1} = false`:
  `pderiv vL (phiPart P n) = C (r p)⁻¹ * eval₂ C (pbMapC2 r p) (pderiv vU (phiPart P n))`
where `vU = removeBit w p.castSucc` and `vL = removeBit w p.succ`! -/
theorem pullback_C2 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    {Z : Finset (Fin 4)} (hZ0 : ∀ k ∈ Z, r k = 0)
    {n : ℕ} (hn2 : 2 ≤ n)
    (hIH : ∀ m, 1 ≤ m → m < n → ∀ v, ¬inSZ Z v → (phiPart P m).degreeOf v = 0)
    {p : Fin 4} (hrp : r p ≠ 0) {idx : Fin 26} (hidx : isUsedIdx Z idx = false)
    (hb0 : vtx5 (initBit idx) p.castSucc = true) (hb1 : vtx5 (initBit idx) p.succ = false) :
    pderiv (fun q : Fin 4 ↦ vtx5 (initBit idx) (p.succ.succAbove q)) (phiPart P n) =
      C (r p)⁻¹ * eval₂ C (pbMapC2 r p)
        (pderiv (fun q : Fin 4 ↦ vtx5 (initBit idx) (p.castSucc.succAbove q)) (phiPart P n)) := by
  have hdeg0 := phiPart_consecDefect_indep hP hc h0 hg hZ0 hn2 hIH p hidx
  have hpd0 : pderiv idx (eval₂ C (up1Poly r p.castSucc) (phiPart P n) -
      eval₂ C (up1Poly r p.succ) (phiPart P n) +
      C (r p) * (lowerPoly P p.castSucc n - lowerPoly P p.succ n)) = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun hv ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) hdeg0)
  rw [map_add, map_sub, pderiv_eval₂_up1Poly_unused_true hZ0 _ _ hidx hb0,
      pderiv_eval₂_up1Poly_unused_false hZ0 _ _ hidx hb1, sub_zero,
      pderiv_C_mul, map_sub] at hpd0
  unfold lowerPoly at hpd0
  rw [pderiv_eval₂_lowPolyMap_of_true _ p.castSucc idx hb0,
      pderiv_eval₂_lowPolyMap_of_false _ p.succ idx hb1, zero_sub] at hpd0
  have heq : C (r p) * eval₂ C (lowPolyMap p.succ)
      (pderiv (fun q ↦ vtx5 (initBit idx) (p.succ.succAbove q)) (phiPart P n)) =
      eval₂ C (up1Poly r p.castSucc)
      (pderiv (fun q ↦ vtx5 (initBit idx) (p.castSucc.succAbove q)) (phiPart P n)) := by
    linear_combination -hpd0
  let lift : Fin 26 → MvPolynomial (Vertex 4) K := fun i ↦
    if vtx5 (initBit i) p.succ = false then
      X (fun q : Fin 4 ↦ vtx5 (initBit i) (p.succ.succAbove q))
    else 0
  have hpb := congrArg (eval₂ C lift) heq
  rw [eval₂_mul, eval₂_C,
      lift_lowPolyMap_eq_self p.succ
        (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ top4V _).trans_eq (degreeOf_top4V_phiPart (hP top4V) n)))] at hpb
  have hrhs : eval₂ C lift (eval₂ C (up1Poly r p.castSucc)
      (pderiv (fun q ↦ vtx5 (initBit idx) (p.castSucc.succAbove q)) (phiPart P n))) =
      eval₂ C (pbMapC2 r p)
      (pderiv (fun q ↦ vtx5 (initBit idx) (p.castSucc.succAbove q)) (phiPart P n)) := by
    rw [eval₂_eval₂_C]; rfl
  rw [hrhs] at hpb
  have hmul := congrArg (fun Q ↦ C (r p)⁻¹ * Q) hpb
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hrp, map_one, one_mul] at hmul
  exact hmul

/-- **Rule B-loc (`ruleBloc_left` and `ruleBloc_right`):** Under IH(`n`), for `k ∈ Z` and unused `idx`
with `w_k ≠ w_{k+1}`, the corresponding partial derivative evaluated on `up1Poly` vanishes identically! -/
theorem ruleBloc_left [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    {Z : Finset (Fin 4)} (hZ0 : ∀ k ∈ Z, r k = 0)
    {n : ℕ} (hn : 1 ≤ n)
    (hIH : ∀ m, 1 ≤ m → m < n → ∀ v, ¬inSZ Z v → (phiPart P m).degreeOf v = 0)
    {k : Fin 4} (hk : k ∈ Z) {idx : Fin 26} (hidx : isUsedIdx Z idx = false)
    (hb0 : vtx5 (initBit idx) k.castSucc = true) (hb1 : vtx5 (initBit idx) k.succ = false) :
    eval₂ C (up1Poly r k.castSucc)
      (pderiv (fun q : Fin 4 ↦ vtx5 (initBit idx) (k.castSucc.succAbove q)) (phiPart P n)) = 0 := by
  have heq := congrArg (pderiv idx) (phiPart_adj_eq hP hc h0 hg hn hIH hk)
  rw [pderiv_eval₂_up1Poly_unused_true hZ0 _ _ hidx hb0,
      pderiv_eval₂_up1Poly_unused_false hZ0 _ _ hidx hb1] at heq
  exact heq

theorem ruleBloc_right [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    {Z : Finset (Fin 4)} (hZ0 : ∀ k ∈ Z, r k = 0)
    {n : ℕ} (hn : 1 ≤ n)
    (hIH : ∀ m, 1 ≤ m → m < n → ∀ v, ¬inSZ Z v → (phiPart P m).degreeOf v = 0)
    {k : Fin 4} (hk : k ∈ Z) {idx : Fin 26} (hidx : isUsedIdx Z idx = false)
    (hb0 : vtx5 (initBit idx) k.castSucc = false) (hb1 : vtx5 (initBit idx) k.succ = true) :
    eval₂ C (up1Poly r k.succ)
      (pderiv (fun q : Fin 4 ↦ vtx5 (initBit idx) (k.succ.succAbove q)) (phiPart P n)) = 0 := by
  have heq := congrArg (pderiv idx) (phiPart_adj_eq hP hc h0 hg hn hIH hk)
  rw [pderiv_eval₂_up1Poly_unused_false hZ0 _ _ hidx hb0,
      pderiv_eval₂_up1Poly_unused_true hZ0 _ _ hidx hb1] at heq
  exact heq.symm

/-! ### Order `(2n - 1)` unused-variable independence (for `|Z| = 3` strata) -/

/-- Exact order-`(2n - 1)` quadratic-in-`Phi_n` bilinear polynomial `F_{2n-1}(i)` on upper face `i`. -/
noncomputable def order2nSub1Poly (P : MvPolynomial (Vertex 4) K) (r : Fin 4 → K)
    (i : Fin 5) (n : ℕ) : MvPolynomial (Fin 26) K :=
  ∑ q : Fin 4,
    eval₂ C (up1Poly r i) (pderiv (lagW3 q) (phiPart P n)) *
      lowerPoly P (i.succAbove q) n

set_option maxHeartbeats 800000 in
/-- **Order `2n - 1` Engine (`phiPart_order_2n_sub_1_indep`):**
Under IH(`n`) (`n ≥ 2`), if `i₀, i₁ : Fin 5` agree on all `S_Z` vertices
(`∀ v, inSZ Z v → insertBit (vtxBit v) i₀ true = insertBit (vtxBit v) i₁ true`),
and `idx` is an unused index (`isUsedIdx Z idx = false`) with `w_{i₀} = false` and `w_{i₁} = false`,
then `order2nSub1Poly P r i₀ n - order2nSub1Poly P r i₁ n` has `degreeOf idx = 0`! -/
theorem phiPart_order_2n_sub_1_indep [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    {Z : Finset (Fin 4)}
    {n : ℕ} (hn2 : 2 ≤ n)
    (hIH : ∀ m, 1 ≤ m → m < n → ∀ v, ¬inSZ Z v → (phiPart P m).degreeOf v = 0)
    {i₀ i₁ : Fin 5}
    (hagree : ∀ v, inSZ Z v → insertBit (vtxBit v) i₀ true = insertBit (vtxBit v) i₁ true)
    {idx : Fin 26} (hidx : isUsedIdx Z idx = false)
    (hb0 : vtx5 (initBit idx) i₀ = false) (hb1 : vtx5 (initBit idx) i₁ = false) :
    (order2nSub1Poly P r i₀ n - order2nSub1Poly P r i₁ n).degreeOf idx = 0 := by
  classical
  have hgtop : eval 0 (pderiv top4V P) = 1 := by
    rw [hg top4V, show vtxBit top4V = 15 by rw [← vtx_top, vtxBit_vtx], segreGrad_top]
  set N := 2 * n - 1
  -- Key property of `upFaceSeries P i v` when `vtx5 (initBit idx) i = false`:
  -- for EVERY `v ≠ top4V` and EVERY `k < n`, `(coeff k (upFaceSeries P i v)).degreeOf idx = 0`,
  -- AND if `∀ q, v ≠ lagW3 q`, then `(coeff k (upFaceSeries P i v)).degreeOf idx = 0` for ALL `k`!
  have hup_indep_lt : ∀ (i : Fin 5), vtx5 (initBit idx) i = false →
      ∀ (v : Vertex 4), v ≠ top4V → ∀ k < n,
      (PowerSeries.coeff k (upFaceSeries P i v)).degreeOf idx = 0 := by
    intro i hbi v hvt k hk
    unfold upFaceSeries; dsimp only
    cases ho : initIdxOpt (insertBit (vtxBit v) i true) with
    | some idx' =>
      have hne : idx' ≠ idx := by
        intro heq; rw [heq] at ho
        have hw := (initIdxOpt_some_iff _ _).mp ho
        have ht : vtx5 (initBit idx) i = true := by rw [hw, vtx5_insertBit]; simp
        exact Bool.noConfusion (hbi.symm.trans ht)
      rw [← pow_one PowerSeries.X, PowerSeries.coeff_C_mul_X_pow]
      split_ifs
      · rw [degreeOf_X, ite_eq_right (Ne.symm hne)]
      · simp
    | none =>
      have hw31 : insertBit (vtxBit v) i true ≠ 31 := by
        have hv15 : vtxBit v ≠ 15 := fun h ↦ hvt (by rw [← vtx_vtxBit v, h, vtx_top])
        have hne : ∀ (b : Fin 16) (j : Fin 5), b ≠ 15 → insertBit b j true ≠ 31 := by decide
        exact hne (vtxBit v) i hv15
      rw [ite_eq_right hw31, PowerSeries.coeff_mk]
      rcases k with _ | k
      · simp
      · simp only [Nat.succ_ne_zero, ite_false]
        exact degreeOf_eval₂_lowPolyMap_eq_zero_of_unused (hIH (k + 1) (Nat.succ_pos k) hk) _ hidx
  have hup_indep_notW3 : ∀ (i : Fin 5), vtx5 (initBit idx) i = false →
      ∀ (v : Vertex 4), v ≠ top4V → (∀ q : Fin 4, v ≠ lagW3 q) → ∀ k : ℕ,
      (PowerSeries.coeff k (upFaceSeries P i v)).degreeOf idx = 0 := by
    intro i hbi v hvt hnotW3 k
    have hv15 : vtxBit v ≠ 15 := fun h ↦ hvt (by rw [← vtx_vtxBit v, h, vtx_top])
    have hvnot : ∀ q : Fin 4, vtxBit v ≠ lagIdx q := fun q h ↦
      hnotW3 q (by rw [← vtx_vtxBit v, h, ← vtxBit_lagW3, vtx_vtxBit])
    rcases Option.isSome_iff_exists.mp (initIdxOpt_insertBit_true_isSome hv15 hvnot i) with ⟨idx', hidx'⟩
    have hne : idx' ≠ idx := by
      intro heq; rw [heq] at hidx'
      have hw := (initIdxOpt_some_iff _ _).mp hidx'
      have ht : vtx5 (initBit idx) i = true := by rw [hw, vtx5_insertBit]; simp
      exact Bool.noConfusion (hbi.symm.trans ht)
    unfold upFaceSeries; dsimp only
    rw [hidx', ← pow_one PowerSeries.X, PowerSeries.coeff_C_mul_X_pow]
    split_ifs
    · rw [degreeOf_X, ite_eq_right (Ne.symm hne)]
    · simp
  -- General list-product lemma: for a list `l` of `m` zero-constant-term series where EVERY `F ∈ l` has
  -- `(coeff k F).degreeOf idx = 0` for `k < n`:
  -- 1. If `m ≥ n + 1`, then `(coeff (2*n - 1) l.prod).degreeOf idx = 0`!
  -- 2. If `m = n`, then `(coeff (2*n - 1) l.prod - ∑ t : Fin l.length, coeff n (l.get t) * ∏ j ≠ t, coeff 1 (l.get j)).degreeOf idx = 0`!
  -- Prove the sharper general statement by induction on `l`: for ANY `M < l.length + n - 1` (i.e. `M + 1 < l.length + n`):
  -- `(coeff M l.prod).degreeOf idx = 0`; and at `M = l.length + n - 1` (`l.length ≥ 1`):
  -- `(coeff (l.length + n - 1) l.prod - ∑ t : Fin l.length, coeff n (l.get t) * ∏ j ≠ t, coeff 1 (l.get j)).degreeOf idx = 0`!
  have hprod_lt_and_eq : ∀ (l : List (PowerSeries (MvPolynomial (Fin 26) K))),
      (∀ F ∈ l, PowerSeries.constantCoeff F = 0) →
      (∀ F ∈ l, ∀ k < n, (PowerSeries.coeff k F).degreeOf idx = 0) →
      (∀ M : ℕ, M + 1 < l.length + n → (PowerSeries.coeff M l.prod).degreeOf idx = 0) ∧
      (∀ (hlen : 1 ≤ l.length),
        (PowerSeries.coeff (l.length + n - 1) l.prod -
          ∑ t : Fin l.length, PowerSeries.coeff n (l.get t) *
            ∏ j ∈ (Finset.univ : Finset (Fin l.length)).erase t, PowerSeries.coeff 1 (l.get j)).degreeOf idx = 0) := by
    intro l
    induction l with
    | nil =>
      intro _ _
      refine ⟨fun M _ ↦ ?_, fun h ↦ by simp at h⟩
      rw [List.prod_nil, PowerSeries.coeff_one]; split_ifs <;> simp
    | cons F l ih =>
      intro h0 hlt
      have hF0 : PowerSeries.constantCoeff F = 0 := h0 F List.mem_cons_self
      have hFlt : ∀ k < n, (PowerSeries.coeff k F).degreeOf idx = 0 := hlt F List.mem_cons_self
      have ih' := ih (fun G hG ↦ h0 G (List.mem_cons_of_mem F hG))
        (fun G hG ↦ hlt G (List.mem_cons_of_mem F hG))
      have hzero_list : ∀ (L : List (PowerSeries (MvPolynomial (Fin 26) K))),
          (∀ G ∈ L, PowerSeries.constantCoeff G = 0) →
          ∀ k < L.length, PowerSeries.coeff k L.prod = 0 := by
        intro L; induction L with
        | nil => intro _ k hk; simp at hk
        | cons G L' ihL =>
          intro hL0 k hk
          rw [List.prod_cons, PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun pq hpq ↦ ?_
          have hsum := Finset.mem_antidiagonal.mp hpq
          rcases Nat.eq_zero_or_pos pq.1 with h1 | h1
          · rw [h1, PowerSeries.coeff_zero_eq_constantCoeff, hL0 G List.mem_cons_self, zero_mul]
          · rw [ihL (fun H hH ↦ hL0 H (List.mem_cons_of_mem G hH)) pq.2 (by simp at hk; omega), mul_zero]
      have hl_lt_len : ∀ k < l.length, PowerSeries.coeff k l.prod = 0 :=
        hzero_list l (fun G hG ↦ h0 G (List.mem_cons_of_mem F hG))
      have hl_eq_len : PowerSeries.coeff l.length l.prod =
          ∏ j : Fin l.length, PowerSeries.coeff 1 (l.get j) := by
        clear ih ih' hF0 hFlt hl_lt_len
        induction l with
        | nil => simp
        | cons G l' ihl' =>
          have hlen1 : (G :: l').length = 1 + l'.length := by simp; omega
          conv_lhs => rw [hlen1]
          rw [List.prod_cons, PowerSeries.coeff_mul, Finset.sum_eq_single (1, l'.length)]
          · rw [ihl' (fun H hH ↦ h0 H (by rcases List.mem_cons.mp hH with rfl | h'; exact List.mem_cons_self; exact List.mem_cons_of_mem F (List.mem_cons_of_mem G h')))
                  (fun H hH ↦ hlt H (by rcases List.mem_cons.mp hH with rfl | h'; exact List.mem_cons_self; exact List.mem_cons_of_mem F (List.mem_cons_of_mem G h')))]
            change PowerSeries.coeff 1 G * ∏ j : Fin l'.length, PowerSeries.coeff 1 (l'.get j) =
              ∏ j : Fin (l'.length + 1), PowerSeries.coeff 1 ((G :: l').get j)
            rw [Fin.prod_univ_succ]; rfl
          · intro pq hpq hne
            have hsum := Finset.mem_antidiagonal.mp hpq
            rcases Nat.eq_zero_or_pos pq.1 with h1 | h1
            · rw [h1, PowerSeries.coeff_zero_eq_constantCoeff, h0 G (List.mem_cons_of_mem F List.mem_cons_self), zero_mul]
            · have h2lt : pq.2 < l'.length := by
                by_contra hge
                have h1' : pq.1 = 1 := by omega
                exact hne (Prod.ext h1' (by omega))
              have hzero : PowerSeries.coeff pq.2 l'.prod = 0 :=
                hzero_list l' (fun H hH ↦ h0 H (List.mem_cons_of_mem F (List.mem_cons_of_mem G hH))) pq.2 h2lt
              rw [hzero, mul_zero]
          · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
      constructor
      · intro M hM
        rw [List.prod_cons, PowerSeries.coeff_mul]
        apply Nat.eq_zero_of_le_zero
        refine (degreeOf_sum_le idx _ _).trans (Finset.sup_le fun pq hpq ↦ ?_)
        have hsum := Finset.mem_antidiagonal.mp hpq
        rcases Nat.eq_zero_or_pos pq.1 with h1 | h1
        · rw [h1, PowerSeries.coeff_zero_eq_constantCoeff, hF0, zero_mul, degreeOf_zero]
        · by_cases h2 : pq.2 < l.length
          · rw [hl_lt_len pq.2 h2, mul_zero, degreeOf_zero]
          · have h1lt : pq.1 < n := by simp at hM; omega
            have h2lt : pq.2 + 1 < l.length + n := by simp at hM; omega
            exact (degreeOf_mul_le idx _ _).trans (by rw [hFlt pq.1 h1lt, ih'.1 pq.2 h2lt])
      · intro _
        cases l with
        | nil =>
          simp only [List.length_singleton, List.prod_cons, List.prod_nil, mul_one,
            Nat.add_sub_cancel_left]
          have hsum1 : (∑ t : Fin 1, PowerSeries.coeff n ([F].get t) *
              ∏ j ∈ (Finset.univ : Finset (Fin 1)).erase t, PowerSeries.coeff 1 ([F].get j)) =
              PowerSeries.coeff n F := by
            rw [Fin.sum_univ_one]; simp
          rw [hsum1, sub_self, degreeOf_zero]
        | cons G l' =>
          set L' := G :: l'
          have hL'_pos : 1 ≤ L'.length := by simp [L']
          have hM_eq : (F :: L').length + n - 1 = (L'.length + n - 1) + 1 := by simp [L']; omega
          rw [List.prod_cons, hM_eq, PowerSeries.coeff_mul]
          -- Split the sum at `(n, L'.length)` and `(1, L'.length + n - 1)`: ALL OTHER TERMS have `degreeOf idx = 0`!
          have hne_pair : (n, L'.length) ≠ (1, L'.length + n - 1) := by
            intro h; have := congrArg Prod.fst h; omega
          have hmem1 : (n, L'.length) ∈ Finset.antidiagonal ((L'.length + n - 1) + 1) :=
            Finset.mem_antidiagonal.mpr (by omega)
          have hmem2 : (1, L'.length + n - 1) ∈ (Finset.antidiagonal ((L'.length + n - 1) + 1)).erase (n, L'.length) :=
            Finset.mem_erase.mpr ⟨hne_pair.symm, Finset.mem_antidiagonal.mpr (by omega)⟩
          rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
          -- Split the target sum over `Fin (F :: L').length` at `0` vs `Fin.succ t`!
          have htarget_split : (∑ t : Fin (F :: L').length, PowerSeries.coeff n ((F :: L').get t) *
              ∏ j ∈ (Finset.univ : Finset (Fin (F :: L').length)).erase t, PowerSeries.coeff 1 ((F :: L').get j)) =
              PowerSeries.coeff n F * PowerSeries.coeff L'.length L'.prod +
              PowerSeries.coeff 1 F * ∑ t : Fin L'.length, PowerSeries.coeff n (L'.get t) *
                ∏ j ∈ (Finset.univ : Finset (Fin L'.length)).erase t, PowerSeries.coeff 1 (L'.get j) := by
            change (∑ t : Fin (L'.length + 1), PowerSeries.coeff n ((F :: L').get t) *
              ∏ j ∈ (Finset.univ : Finset (Fin (L'.length + 1))).erase t, PowerSeries.coeff 1 ((F :: L').get j)) = _
            rw [Fin.sum_univ_succ]
            congr 1
            · rw [hl_eq_len]
              congr 1
              refine Finset.prod_bij (fun j _ ↦ j.pred (Finset.ne_of_mem_erase ‹_›)) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro j1 h1 j2 h2 heq
                have := congrArg Fin.succ heq
                simpa [Fin.succ_pred] using this
              · intro j _
                exact ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_univ _⟩, Fin.pred_succ j⟩
              · intro j hj
                have hne0 := Finset.ne_of_mem_erase hj
                have hj' : j = (j.pred hne0).succ := (Fin.succ_pred j hne0).symm
                conv_lhs => rw [hj']
                rfl
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              have h0mem : (0 : Fin (L'.length + 1)) ∈ (Finset.univ : Finset (Fin (L'.length + 1))).erase t.succ :=
                Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero t).symm, Finset.mem_univ _⟩
              rw [← Finset.mul_prod_erase _ _ h0mem]
              have hprod_rest : (∏ j ∈ ((Finset.univ : Finset (Fin (L'.length + 1))).erase t.succ).erase 0,
                  PowerSeries.coeff 1 ((F :: L').get j)) =
                  ∏ j ∈ (Finset.univ : Finset (Fin L'.length)).erase t, PowerSeries.coeff 1 (L'.get j) := by
                refine Finset.prod_bij (fun j hj ↦ j.pred (Finset.ne_of_mem_erase hj)) ?_ ?_ ?_ ?_
                · intro j hj
                  have hne0 := Finset.ne_of_mem_erase hj
                  have hnet := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
                  refine Finset.mem_erase.mpr ⟨fun heq ↦ hnet ?_, Finset.mem_univ _⟩
                  rw [← Fin.succ_pred j hne0, heq]
                · intro j1 h1 j2 h2 heq
                  have := congrArg Fin.succ heq
                  simpa [Fin.succ_pred] using this
                · intro j hj
                  have hne := Finset.ne_of_mem_erase hj
                  refine ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j,
                    Finset.mem_erase.mpr ⟨fun h ↦ hne (Fin.succ_injective _ h), Finset.mem_univ _⟩⟩,
                    Fin.pred_succ j⟩
                · intro j hj
                  have hne0 := Finset.ne_of_mem_erase hj
                  have hj' : j = (j.pred hne0).succ := (Fin.succ_pred j hne0).symm
                  conv_lhs => rw [hj']
                  rfl
              rw [hprod_rest]
              change PowerSeries.coeff n (L'.get t) * (PowerSeries.coeff 1 F * _) = _
              ring
          rw [htarget_split]
          have halg : PowerSeries.coeff n F * PowerSeries.coeff L'.length L'.prod +
              (PowerSeries.coeff 1 F * PowerSeries.coeff (L'.length + n - 1) L'.prod +
                ∑ x ∈ (Finset.antidiagonal ((L'.length + n - 1) + 1)).erase (n, L'.length) |>.erase (1, L'.length + n - 1),
                  PowerSeries.coeff x.1 F * PowerSeries.coeff x.2 L'.prod) -
              (PowerSeries.coeff n F * PowerSeries.coeff L'.length L'.prod +
                PowerSeries.coeff 1 F * ∑ t : Fin L'.length, PowerSeries.coeff n (L'.get t) *
                  ∏ j ∈ (Finset.univ : Finset (Fin L'.length)).erase t, PowerSeries.coeff 1 (L'.get j)) =
              PowerSeries.coeff 1 F * (PowerSeries.coeff (L'.length + n - 1) L'.prod -
                ∑ t : Fin L'.length, PowerSeries.coeff n (L'.get t) *
                  ∏ j ∈ (Finset.univ : Finset (Fin L'.length)).erase t, PowerSeries.coeff 1 (L'.get j)) +
              ∑ x ∈ ((Finset.antidiagonal ((L'.length + n - 1) + 1)).erase (n, L'.length)).erase (1, L'.length + n - 1),
                PowerSeries.coeff x.1 F * PowerSeries.coeff x.2 L'.prod := by ring
          rw [halg]
          apply Nat.eq_zero_of_le_zero
          refine (degreeOf_add_le idx _ _).trans (max_le ?_ ?_)
          · exact (degreeOf_mul_le idx _ _).trans (by rw [hFlt 1 (by omega), ih'.2 hL'_pos])
          · refine (degreeOf_sum_le idx _ _).trans (Finset.sup_le fun pq hpq ↦ ?_)
            have hne2 := Finset.ne_of_mem_erase hpq
            have hne1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hpq)
            have hsum := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpq))
            rcases Nat.eq_zero_or_pos pq.1 with h1 | h1
            · rw [h1, PowerSeries.coeff_zero_eq_constantCoeff, hF0, zero_mul, degreeOf_zero]
            · by_cases h2lt : pq.2 < L'.length
              · rw [hl_lt_len pq.2 h2lt, mul_zero, degreeOf_zero]
              · have h1_ne_n : pq.1 ≠ n := fun h ↦ hne1 (Prod.ext h (by omega))
                have h1_ne_1 : pq.1 ≠ 1 := fun h ↦ hne2 (Prod.ext h (by omega))
                have h1lt : pq.1 < n := by omega
                have h2lt' : pq.2 + 1 < L'.length + n := by omega
                exact (degreeOf_mul_le idx _ _).trans (by rw [hFlt pq.1 h1lt, ih'.1 pq.2 h2lt'])
  -- Now apply `hprod_lt_and_eq` to `upperCoeffPoly P i₀ N = upperCoeffPoly P i₁ N`!
  have heq := upperCoeffPoly_eq hP hc h0 hgtop i₀ i₁ N
  unfold upperCoeffPoly at heq
  rw [map_sum, map_sum] at heq
  -- For `m < n`: `eval₂ ... (upFaceSeries P i₀) (phiPart P m) = eval₂ ... (upFaceSeries P i₁) (phiPart P m)` identically!
  -- For `m > n`: `coeff N (eval₂ ... (upFaceSeries P i) (phiPart P m))` has `degreeOf idx = 0`!
  -- For `m = n`: `(coeff N (eval₂ ... (upFaceSeries P i) (phiPart P n)) - order2nSub1Poly P r i n).degreeOf idx = 0`!
  have hgt_zero : ∀ (i : Fin 5), vtx5 (initBit idx) i = false →
      ∀ m ∈ Finset.Icc 1 N, n < m →
      (PowerSeries.coeff N (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i) (phiPart P m))).degreeOf idx = 0 := by
    intro i hbi m _ hnm
    rw [(phiPart P m).as_sum, eval₂_sum, map_sum]
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_sum_le idx _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    rw [eval₂_monomial, RingHom.comp_apply, PowerSeries.coeff_C_mul]
    refine (degreeOf_mul_le idx _ _).trans ?_
    rw [degreeOf_C, zero_add]
    let l : List (PowerSeries (MvPolynomial (Fin 26) K)) :=
      s.support.toList.flatMap (fun v ↦ List.replicate (s v) (upFaceSeries P i v))
    have hl_prod : l.prod = s.prod (fun v e ↦ upFaceSeries P i v ^ e) := by
      dsimp only [l]; rw [list_prod_flatMap]; simp only [List.prod_replicate]
      rw [Finsupp.prod, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    have hl_len : l.length = m := by
      dsimp only [l]; rw [List.length_flatMap]; simp only [List.length_replicate]
      have hsum : (s.support.toList.map (fun v ↦ s v)).sum = s.degree := by
        change (s.support.toList.map (fun v ↦ s v)).sum = ∑ v ∈ s.support, s v
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hsum]; change ∑ x ∈ _, _ = m
      simpa [Finsupp.weight_apply, Finsupp.sum] using (isHomogeneous_phiPart P m) (mem_support_iff.mp hs)
    have hstop : s top4V = 0 :=
      Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq (degreeOf_top4V_phiPart (hP top4V) m))
    have hres := (hprod_lt_and_eq l
      (fun F hF ↦ by
        obtain ⟨v, _, hrep⟩ := List.mem_flatMap.mp hF
        rw [List.eq_of_mem_replicate hrep]; exact constantCoeff_upFaceSeries P i v)
      (fun F hF k hk ↦ by
        obtain ⟨v, hv, hrep⟩ := List.mem_flatMap.mp hF
        rw [List.eq_of_mem_replicate hrep]
        have hvt : v ≠ top4V := fun h ↦ Finsupp.mem_support_iff.mp (Finset.mem_toList.mp hv) (h ▸ hstop)
        exact hup_indep_lt i hbi v hvt k hk)).1 N (by dsimp only [N]; omega)
    rw [← hl_prod, hres]
  have heq_n_diff : ∀ (i : Fin 5), vtx5 (initBit idx) i = false →
      (PowerSeries.coeff N (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i) (phiPart P n)) -
        order2nSub1Poly P r i n).degreeOf idx = 0 := by
    intro i hbi
    -- Compute `order2nSub1Poly P r i n` monomial by monomial over `(phiPart P n).support`!
    have hord_sum : order2nSub1Poly P r i n =
        ∑ s ∈ (phiPart P n).support,
          C ((phiPart P n).coeff s) *
            ∑ v ∈ s.support.filter (fun v ↦ ∃ q : Fin 4, v = lagW3 q),
              (s v : MvPolynomial (Fin 26) K) *
                PowerSeries.coeff n (upFaceSeries P i v) *
                (up1Poly r i v ^ (s v - 1) * ∏ u ∈ s.support.erase v, up1Poly r i u ^ s u) := by
      -- Expand `order2nSub1Poly` by `pderiv (lagW3 q) (phiPart P n)`!
      unfold order2nSub1Poly
      have hpd_exp : ∀ q : Fin 4,
          eval₂ C (up1Poly r i) (pderiv (lagW3 q) (phiPart P n)) =
          ∑ s ∈ (phiPart P n).support,
            C ((phiPart P n).coeff s) *
              (if lagW3 q ∈ s.support then
                (s (lagW3 q) : MvPolynomial (Fin 26) K) *
                  (up1Poly r i (lagW3 q) ^ (s (lagW3 q) - 1) *
                    ∏ u ∈ s.support.erase (lagW3 q), up1Poly r i u ^ s u)
              else 0) := by
        intro q
        conv_lhs => rw [(phiPart P n).as_sum]
        rw [map_sum, eval₂_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hqmem : lagW3 q ∈ s.support
        · rw [ite_eq_left hqmem]
          have hpos : 1 ≤ s (lagW3 q) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hqmem)
          have hpderiv_mon : pderiv (lagW3 q) (monomial s ((phiPart P n).coeff s)) =
              monomial (s - Finsupp.single (lagW3 q) 1) ((phiPart P n).coeff s * (s (lagW3 q) : K)) := by
            ext m
            rw [coeff_pderiv, coeff_monomial, coeff_monomial]
            by_cases hm : m = s - Finsupp.single (lagW3 q) 1
            · subst hm
              have hrec : s - Finsupp.single (lagW3 q) 1 + Finsupp.single (lagW3 q) 1 = s := by
                ext v; by_cases hv : v = lagW3 q
                · subst hv; simp; omega
                · simp [hv]
              have hval : ((s - Finsupp.single (lagW3 q) 1 : Vertex 4 →₀ ℕ) (lagW3 q) : K) + 1 = (s (lagW3 q) : K) := by
                rw [Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_one (R := K), ← Nat.cast_add,
                  show s (lagW3 q) - 1 + 1 = s (lagW3 q) by omega]
              rw [hrec, ite_eq_left rfl, ite_eq_left rfl, hval]
            · rw [ite_eq_right (Ne.symm hm)]
              by_cases hm2 : s = m + Finsupp.single (lagW3 q) 1
              · exfalso; apply hm
                ext v; rw [hm2]; by_cases hv : v = lagW3 q <;> simp [hv]
              · rw [ite_eq_right hm2, zero_mul]
          rw [hpderiv_mon, eval₂_monomial, map_mul, map_natCast]
          have hprod_sub : (s - Finsupp.single (lagW3 q) 1).prod (fun u e ↦ up1Poly r i u ^ e) =
              up1Poly r i (lagW3 q) ^ (s (lagW3 q) - 1) *
                ∏ u ∈ s.support.erase (lagW3 q), up1Poly r i u ^ s u := by
            rw [Finsupp.prod]
            have hsub_supp : (s - Finsupp.single (lagW3 q) 1).support ⊆ s.support := fun u hu ↦ by
              rw [Finsupp.mem_support_iff] at hu ⊢
              intro h0; apply hu; rw [Finsupp.tsub_apply, h0, Nat.zero_sub]
            rw [Finset.prod_subset hsub_supp (fun u _ hnot ↦ by
              rw [Finsupp.notMem_support_iff.mp hnot, pow_zero])]
            rw [← Finset.mul_prod_erase _ _ hqmem]
            congr 1
            · rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
            · refine Finset.prod_congr rfl fun u hu ↦ ?_
              have hne := Finset.ne_of_mem_erase hu
              rw [Finsupp.tsub_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hne), Nat.sub_zero]
          rw [hprod_sub]; ring
        · rw [ite_eq_right hqmem, mul_zero]
          have hs0 : s (lagW3 q) = 0 := Finsupp.notMem_support_iff.mp hqmem
          have hpd0 : pderiv (lagW3 q) (monomial s ((phiPart P n).coeff s)) = 0 := by
            ext m; rw [coeff_pderiv, coeff_monomial, AddMonoidAlgebra.coeff_zero]
            by_cases hm : s = m + Finsupp.single (lagW3 q) 1
            · exfalso
              have := congrArg (fun g : Vertex 4 →₀ ℕ ↦ g (lagW3 q)) hm
              simp [hs0] at this
            · rw [ite_eq_right hm, zero_mul]; rfl
          rw [hpd0, eval₂_zero]
      simp_rw [hpd_exp, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      have hlow_eq : ∀ q : Fin 4, lowerPoly P (i.succAbove q) n = PowerSeries.coeff n (upFaceSeries P i (lagW3 q)) := by
        intro q; unfold upFaceSeries; dsimp only
        rw [vtxBit_lagW3, insertBit_lagIdx_true, initIdxOpt_w4Bit, ite_eq_right (w4Bit_ne_31 _),
          PowerSeries.coeff_mk, ite_eq_right (by omega), missBit_w4Bit]
      have hterm : ∀ q : Fin 4,
          C ((phiPart P n).coeff s) *
            (if lagW3 q ∈ s.support then
              (s (lagW3 q) : MvPolynomial (Fin 26) K) *
                (up1Poly r i (lagW3 q) ^ (s (lagW3 q) - 1) *
                  ∏ u ∈ s.support.erase (lagW3 q), up1Poly r i u ^ s u)
            else 0) * lowerPoly P (i.succAbove q) n =
          if lagW3 q ∈ s.support then
            C ((phiPart P n).coeff s) *
              ((s (lagW3 q) : MvPolynomial (Fin 26) K) *
                (up1Poly r i (lagW3 q) ^ (s (lagW3 q) - 1) *
                  ∏ u ∈ s.support.erase (lagW3 q), up1Poly r i u ^ s u)) *
              lowerPoly P (i.succAbove q) n
          else 0 := fun q ↦ by split_ifs <;> ring
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun q _ ↦ lagW3 q) ?_ ?_ ?_ ?_
      · intro q hq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).2, ⟨q, rfl⟩⟩
      · intro q1 _ q2 _ h; exact lagW3_injective h
      · intro v hv
        obtain ⟨q, rfl⟩ := (Finset.mem_filter.mp hv).2
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, (Finset.mem_filter.mp hv).1⟩, rfl⟩
      · intro q hq
        rw [hlow_eq q]; ring
    have hlhs : PowerSeries.coeff N (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i) (phiPart P n)) =
        ∑ s ∈ (phiPart P n).support,
          PowerSeries.coeff N (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i) (monomial s ((phiPart P n).coeff s))) := by
      conv_lhs => rw [(phiPart P n).as_sum]
      rw [eval₂_sum, map_sum]
    rw [hlhs, hord_sum, ← Finset.sum_sub_distrib]
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_sum_le idx _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    rw [eval₂_monomial, RingHom.comp_apply, PowerSeries.coeff_C_mul, ← mul_sub]
    refine (degreeOf_mul_le idx _ _).trans ?_
    rw [degreeOf_C, zero_add]
    let l : List (PowerSeries (MvPolynomial (Fin 26) K)) :=
      s.support.toList.flatMap (fun v ↦ List.replicate (s v) (upFaceSeries P i v))
    have hl_prod : l.prod = s.prod (fun v e ↦ upFaceSeries P i v ^ e) := by
      dsimp only [l]; rw [list_prod_flatMap]; simp only [List.prod_replicate]
      rw [Finsupp.prod, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    have hl_len : l.length = n := by
      dsimp only [l]; rw [List.length_flatMap]; simp only [List.length_replicate]
      have hsum : (s.support.toList.map (fun v ↦ s v)).sum = s.degree := by
        change (s.support.toList.map (fun v ↦ s v)).sum = ∑ v ∈ s.support, s v
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hsum]; change ∑ x ∈ _, _ = n
      simpa [Finsupp.weight_apply, Finsupp.sum] using (isHomogeneous_phiPart P n) (mem_support_iff.mp hs)
    have hstop : s top4V = 0 :=
      Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq (degreeOf_top4V_phiPart (hP top4V) n))
    -- Apply `hprod_lt_and_eq` at `l.length = n` (so `l.length + n - 1 = 2 * n - 1 = N`)!
    have hstep := (hprod_lt_and_eq l
      (fun F hF ↦ by
        obtain ⟨v, _, hrep⟩ := List.mem_flatMap.mp hF
        rw [List.eq_of_mem_replicate hrep]; exact constantCoeff_upFaceSeries P i v)
      (fun F hF k hk ↦ by
        obtain ⟨v, hv, hrep⟩ := List.mem_flatMap.mp hF
        rw [List.eq_of_mem_replicate hrep]
        have hvt : v ≠ top4V := fun h ↦ Finsupp.mem_support_iff.mp (Finset.mem_toList.mp hv) (h ▸ hstop)
        exact hup_indep_lt i hbi v hvt k hk)).2 (by omega)
    have hN_eq : l.length + n - 1 = N := by dsimp only [N]; omega
    rw [hN_eq, hl_prod] at hstep
    -- Group `∑ t : Fin l.length, ...` by `v ∈ s.support`: non-`W_3` vertices `v` have `coeff n` with `degreeOf idx = 0`,
    -- while `W_3` vertices `v` match the exact `W_3` filtered sum above!
    have hgroup : (∑ t : Fin l.length, PowerSeries.coeff n (l.get t) *
        ∏ j ∈ (Finset.univ : Finset (Fin l.length)).erase t, PowerSeries.coeff 1 (l.get j)) =
        ∑ v ∈ s.support,
          (s v : MvPolynomial (Fin 26) K) *
            PowerSeries.coeff n (upFaceSeries P i v) *
            (up1Poly r i v ^ (s v - 1) * ∏ u ∈ s.support.erase v, up1Poly r i u ^ s u) := by
      -- Prove the general grouping identity for `flatMap (fun v ↦ replicate (s v) (f v))` over any nodup list `vs`!
      have hgen : ∀ (vs : List (Vertex 4)), vs.Nodup →
          (∀ v ∈ vs, 1 ≤ s v) →
          let L := vs.flatMap (fun v ↦ List.replicate (s v) (upFaceSeries P i v))
          (∑ t : Fin L.length, PowerSeries.coeff n (L.get t) *
            ∏ j ∈ (Finset.univ : Finset (Fin L.length)).erase t, PowerSeries.coeff 1 (L.get j)) =
          ∑ v ∈ vs.toFinset,
            (s v : MvPolynomial (Fin 26) K) * PowerSeries.coeff n (upFaceSeries P i v) *
              (up1Poly r i v ^ (s v - 1) * ∏ u ∈ vs.toFinset.erase v, up1Poly r i u ^ s u) := by
        intro vs
        induction vs with
        | nil => intro _ _; simp
        | cons v vs ih =>
          intro hnd hpos
          have hv_not : v ∉ vs := (List.nodup_cons.mp hnd).1
          have hnd' : vs.Nodup := (List.nodup_cons.mp hnd).2
          have hpos' : ∀ u ∈ vs, 1 ≤ s u := fun u hu ↦ hpos u (List.mem_cons_of_mem v hu)
          have hv_pos : 1 ≤ s v := hpos v List.mem_cons_self
          -- Split `Fin (L1 ++ L2).length` via `finSumFinEquiv`!
          set L1 := List.replicate (s v) (upFaceSeries P i v)
          set L2 := vs.flatMap (fun u ↦ List.replicate (s u) (upFaceSeries P i u))
          have hL_eq : (v :: vs).flatMap (fun u ↦ List.replicate (s u) (upFaceSeries P i u)) = L1 ++ L2 := rfl
          have hprod1 : ∀ (k : ℕ) (a : MvPolynomial (Fin 26) K),
              (∏ _j : Fin k, a) = a ^ k := fun k a ↦ by simp
          have hprod_L1 : (∏ j : Fin L1.length, PowerSeries.coeff 1 (L1.get j)) = up1Poly r i v ^ s v := by
            have heach : ∀ j : Fin L1.length, PowerSeries.coeff 1 (L1.get j) = up1Poly r i v := fun j ↦ by
              have hmem : L1.get j ∈ L1 := List.get_mem L1 j
              rw [List.eq_of_mem_replicate hmem, coeff_one_upFaceSeries_eq_up1Poly hg]
            simp_rw [heach]; simp [L1]
          have hprod_L2 : (∏ j : Fin L2.length, PowerSeries.coeff 1 (L2.get j)) =
              ∏ u ∈ vs.toFinset, up1Poly r i u ^ s u := by
            clear ih hpos hv_pos hL_eq hprod_L1 hprod1 hnd hv_not
            induction vs with
            | nil => simp [L2]
            | cons u us ihu =>
              have hu_not : u ∉ us := (List.nodup_cons.mp hnd').1
              have hnd'' : us.Nodup := (List.nodup_cons.mp hnd').2
              set A := List.replicate (s u) (upFaceSeries P i u)
              set B := us.flatMap (fun w ↦ List.replicate (s w) (upFaceSeries P i w))
              have hAB : (u :: us).flatMap (fun w ↦ List.replicate (s w) (upFaceSeries P i w)) = A ++ B := rfl
              have hsplit_p : (∏ j : Fin (A ++ B).length, PowerSeries.coeff 1 ((A ++ B).get j)) =
                  (∏ j : Fin A.length, PowerSeries.coeff 1 (A.get j)) *
                  (∏ j : Fin B.length, PowerSeries.coeff 1 (B.get j)) := by
                have hlen_eq : (A ++ B).length = A.length + B.length := List.length_append
                refine (Fintype.prod_equiv (finCongr hlen_eq)
                  (fun j ↦ PowerSeries.coeff 1 ((A ++ B).get j))
                  (fun j ↦ PowerSeries.coeff 1 ((A ++ B).get ((finCongr hlen_eq).symm j)))
                  (fun j ↦ by rw [Equiv.symm_apply_apply])).trans ?_
                rw [Fin.prod_univ_add]
                congr 1
                · refine Finset.prod_congr rfl fun j _ ↦ ?_
                  simp [List.get_eq_getElem, List.getElem_append_left j.2]
                · refine Finset.prod_congr rfl fun j _ ↦ ?_
                  simp [List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right A.length j.1)]
              change (∏ j : Fin (A ++ B).length, PowerSeries.coeff 1 ((A ++ B).get j)) = _
              rw [hsplit_p, ihu hnd'' (fun w hw ↦ hpos' w (List.mem_cons_of_mem u hw)),
                  List.toFinset_cons, Finset.prod_insert (by simpa using hu_not)]
              congr 1
              have heach : ∀ j : Fin A.length, PowerSeries.coeff 1 (A.get j) = up1Poly r i u := fun j ↦ by
                rw [List.eq_of_mem_replicate (List.get_mem A j), coeff_one_upFaceSeries_eq_up1Poly hg]
              simp_rw [heach]; simp [A]
          -- Now split the sum over `Fin (L1 ++ L2).length` into `L1`-indices and `L2`-indices!
          change (∑ t : Fin (L1 ++ L2).length, PowerSeries.coeff n ((L1 ++ L2).get t) *
              ∏ j ∈ (Finset.univ : Finset (Fin (L1 ++ L2).length)).erase t,
                PowerSeries.coeff 1 ((L1 ++ L2).get j)) = _
          have hlen_eq : (L1 ++ L2).length = L1.length + L2.length := List.length_append
          have hreidx := Fintype.sum_equiv (finCongr hlen_eq)
            (fun t : Fin (L1 ++ L2).length ↦ PowerSeries.coeff n ((L1 ++ L2).get t) *
              ∏ j ∈ (Finset.univ : Finset (Fin (L1 ++ L2).length)).erase t,
                PowerSeries.coeff 1 ((L1 ++ L2).get j))
            (fun t : Fin (L1.length + L2.length) ↦
              PowerSeries.coeff n ((L1 ++ L2).get ((finCongr hlen_eq).symm t)) *
              ∏ j ∈ (Finset.univ : Finset (Fin (L1.length + L2.length))).erase t,
                PowerSeries.coeff 1 ((L1 ++ L2).get ((finCongr hlen_eq).symm j)))
            (fun t ↦ by
              have ht_eq : (finCongr hlen_eq).symm (finCongr hlen_eq t) = t := Equiv.symm_apply_apply _ t
              rw [ht_eq]
              congr 1
              refine Finset.prod_bij (fun j _ ↦ finCongr hlen_eq j) ?_ ?_ ?_ ?_
              · intro j hj
                exact Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hj ((finCongr hlen_eq).injective h), Finset.mem_univ _⟩
              · intro j1 _ j2 _ h; exact (finCongr hlen_eq).injective h
              · intro j hj
                refine ⟨(finCongr hlen_eq).symm j,
                  Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hj (by rw [← h]; simp), Finset.mem_univ _⟩,
                  by simp⟩
              · intro j _; rw [Equiv.symm_apply_apply])
          rw [hreidx, Fin.sum_univ_add, List.toFinset_cons, Finset.sum_insert (by simpa using hv_not)]
          congr 1
          · -- First half (`t ∈ Fin L1.length`): gives `s v * coeff n (upFaceSeries P i v) * (up1Poly r i v ^ (s v - 1) * ∏ u ∈ vs.toFinset, ...)`!
            have hterm1 : ∀ t : Fin L1.length,
                PowerSeries.coeff n ((L1 ++ L2).get ((finCongr hlen_eq).symm (Fin.castAdd L2.length t))) *
                  ∏ j ∈ (Finset.univ : Finset (Fin (L1.length + L2.length))).erase (Fin.castAdd L2.length t),
                    PowerSeries.coeff 1 ((L1 ++ L2).get ((finCongr hlen_eq).symm j)) =
                PowerSeries.coeff n (upFaceSeries P i v) *
                  (up1Poly r i v ^ (s v - 1) * ∏ u ∈ vs.toFinset, up1Poly r i u ^ s u) := by
              intro t
              have hgt : (L1 ++ L2).get ((finCongr hlen_eq).symm (Fin.castAdd L2.length t)) = upFaceSeries P i v := by
                simp only [List.get_eq_getElem, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
                rw [List.getElem_append_left t.2]
                exact List.eq_of_mem_replicate (List.getElem_mem t.2)
              rw [hgt]
              congr 1
              -- Split product over `(univ.erase (castAdd t))` into `L1 \ {t}` and `L2`!
              have hsplit_er : (∏ j ∈ (Finset.univ : Finset (Fin (L1.length + L2.length))).erase (Fin.castAdd L2.length t),
                  PowerSeries.coeff 1 ((L1 ++ L2).get ((finCongr hlen_eq).symm j))) =
                  (∏ j ∈ (Finset.univ : Finset (Fin L1.length)).erase t, PowerSeries.coeff 1 (L1.get j)) *
                  (∏ j : Fin L2.length, PowerSeries.coeff 1 (L2.get j)) := by
                rw [← Finset.prod_filter_mul_prod_filter_not _ (fun j : Fin (L1.length + L2.length) ↦ j.1 < L1.length)]
                congr 1
                · refine Finset.prod_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
                  · intro j hj
                    have hne := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj).1
                    exact Finset.mem_erase.mpr ⟨fun h ↦ hne (Fin.ext (by
                      have h' : j.1 = t.1 := congrArg Fin.val h; exact h')), Finset.mem_univ _⟩
                  · intro j1 _ j2 _ h
                    have h' : j1.1 = j2.1 := congrArg (Fin.val : Fin L1.length → ℕ) h
                    exact Fin.ext h'
                  · intro j hj
                    exact ⟨Fin.castAdd L2.length j,
                      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext (by
                        have h' : j.1 = t.1 := congrArg (Fin.val : Fin (L1.length + L2.length) → ℕ) h; exact h')), Finset.mem_univ _⟩, j.2⟩,
                      Fin.ext rfl⟩
                  · intro j hj
                    have hltj := (Finset.mem_filter.mp hj).2
                    simp only [List.get_eq_getElem, finCongr_symm, finCongr_apply, Fin.val_cast]
                    rw [List.getElem_append_left hltj]
                · refine Finset.prod_bij (fun j hj ↦ ⟨j.1 - L1.length, by have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
                  · intro _ _; exact Finset.mem_univ _
                  · intro j1 h1 j2 h2 h
                    have h1ge : L1.length ≤ j1.1 := Nat.le_of_not_lt (Finset.mem_filter.mp h1).2
                    have h2ge : L1.length ≤ j2.1 := Nat.le_of_not_lt (Finset.mem_filter.mp h2).2
                    have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
                  · intro j _
                    refine ⟨Fin.natAdd L1.length j,
                      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h ↦ by
                        have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩, by simp⟩,
                      Fin.ext (by simp)⟩
                  · intro j hj
                    have hge : L1.length ≤ j.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
                    simp only [List.get_eq_getElem, finCongr_symm, finCongr_apply, Fin.val_cast]
                    rw [List.getElem_append_right hge]
              rw [hsplit_er, hprod_L2]
              congr 1
              have heach : ∀ j : Fin L1.length, PowerSeries.coeff 1 (L1.get j) = up1Poly r i v := fun j ↦ by
                rw [List.eq_of_mem_replicate (List.get_mem L1 j), coeff_one_upFaceSeries_eq_up1Poly hg]
              simp_rw [heach]; simp [Finset.card_erase_of_mem, L1]
            simp_rw [hterm1]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have her : (insert v vs.toFinset).erase v = vs.toFinset :=
              Finset.erase_insert (by simpa using hv_not)
            rw [her]; dsimp only [L1]; rw [List.length_replicate]; ring
          · -- Second half (`t ∈ Fin L2.length`): factor out `up1Poly r i v ^ s v` and apply `ih`!
            have hterm2 : ∀ t : Fin L2.length,
                PowerSeries.coeff n ((L1 ++ L2).get ((finCongr hlen_eq).symm (Fin.natAdd L1.length t))) *
                  ∏ j ∈ (Finset.univ : Finset (Fin (L1.length + L2.length))).erase (Fin.natAdd L1.length t),
                    PowerSeries.coeff 1 ((L1 ++ L2).get ((finCongr hlen_eq).symm j)) =
                up1Poly r i v ^ s v * (PowerSeries.coeff n (L2.get t) *
                  ∏ j ∈ (Finset.univ : Finset (Fin L2.length)).erase t, PowerSeries.coeff 1 (L2.get j)) := by
              intro t
              have hgt : (L1 ++ L2).get ((finCongr hlen_eq).symm (Fin.natAdd L1.length t)) = L2.get t := by
                simp only [List.get_eq_getElem, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
                rw [List.getElem_append_right (Nat.le_add_right L1.length t.1)]
                simp
              rw [hgt]
              have hsplit_er : (∏ j ∈ (Finset.univ : Finset (Fin (L1.length + L2.length))).erase (Fin.natAdd L1.length t),
                  PowerSeries.coeff 1 ((L1 ++ L2).get ((finCongr hlen_eq).symm j))) =
                  (∏ j : Fin L1.length, PowerSeries.coeff 1 (L1.get j)) *
                  (∏ j ∈ (Finset.univ : Finset (Fin L2.length)).erase t, PowerSeries.coeff 1 (L2.get j)) := by
                rw [← Finset.prod_filter_mul_prod_filter_not _ (fun j : Fin (L1.length + L2.length) ↦ j.1 < L1.length)]
                congr 1
                · refine Finset.prod_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
                  · intro _ _; exact Finset.mem_univ _
                  · intro j1 _ j2 _ h
                    have h' : j1.1 = j2.1 := congrArg (Fin.val : Fin L1.length → ℕ) h
                    exact Fin.ext h'
                  · intro j _
                    refine ⟨Fin.castAdd L2.length j,
                      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h ↦ by
                        have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩, j.2⟩,
                      Fin.ext rfl⟩
                  · intro j hj
                    have hltj := (Finset.mem_filter.mp hj).2
                    simp only [List.get_eq_getElem, finCongr_symm, finCongr_apply, Fin.val_cast]
                    rw [List.getElem_append_left hltj]
                · refine Finset.prod_bij (fun j hj ↦ ⟨j.1 - L1.length, by have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
                  · intro j hj
                    have hge : L1.length ≤ j.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
                    have hne := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj).1
                    exact Finset.mem_erase.mpr ⟨fun h ↦ hne (Fin.ext (by
                      have h' : j.1 - L1.length = t.1 := congrArg Fin.val h
                      simp only [Fin.val_natAdd]; omega)), Finset.mem_univ _⟩
                  · intro j1 h1 j2 h2 h
                    have h1ge : L1.length ≤ j1.1 := Nat.le_of_not_lt (Finset.mem_filter.mp h1).2
                    have h2ge : L1.length ≤ j2.1 := Nat.le_of_not_lt (Finset.mem_filter.mp h2).2
                    have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
                  · intro j hj
                    have hne := Finset.ne_of_mem_erase hj
                    refine ⟨Fin.natAdd L1.length j,
                      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h ↦ hne (Fin.ext (by
                        have := congrArg Fin.val h; simp at this; omega)), Finset.mem_univ _⟩, by simp⟩,
                      Fin.ext (by simp)⟩
                  · intro j hj
                    have hge : L1.length ≤ j.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
                    simp only [List.get_eq_getElem, finCongr_symm, finCongr_apply, Fin.val_cast]
                    rw [List.getElem_append_right hge]
              rw [hsplit_er, hprod_L1]; ring
            simp_rw [hterm2]
            rw [← Finset.mul_sum, ih hnd' hpos', Finset.mul_sum]
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have huv : u ≠ v := fun h ↦ hv_not (List.mem_toFinset.mp (h ▸ hu))
            have her : (insert v vs.toFinset).erase u = insert v (vs.toFinset.erase u) :=
              Finset.erase_insert_of_ne (Ne.symm huv)
            rw [her, Finset.prod_insert (fun h ↦ hv_not (List.mem_toFinset.mp (Finset.mem_of_mem_erase h)))]
            ring
      have hres := hgen s.support.toList (Finset.nodup_toList _)
        (fun v hv ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_toList.mp hv)))
      simpa [Finset.toList_toFinset] using hres
    rw [hgroup] at hstep
    -- Subtract the non-`W_3` part (which has `degreeOf idx = 0` by `hup_indep_notW3`!)
    rw [← Finset.sum_filter_add_sum_filter_not s.support (fun v ↦ ∃ q : Fin 4, v = lagW3 q)] at hstep
    have hnotW3_deg0 : (∑ v ∈ s.support.filter (fun v ↦ ¬∃ q : Fin 4, v = lagW3 q),
        (s v : MvPolynomial (Fin 26) K) * PowerSeries.coeff n (upFaceSeries P i v) *
          (up1Poly r i v ^ (s v - 1) * ∏ u ∈ s.support.erase v, up1Poly r i u ^ s u)).degreeOf idx = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine (degreeOf_sum_le idx _ _).trans (Finset.sup_le fun v hv ↦ ?_)
      have hvs := (Finset.mem_filter.mp hv).1
      have hnot := (Finset.mem_filter.mp hv).2
      push Not at hnot
      have hvt : v ≠ top4V := fun h ↦ Finsupp.mem_support_iff.mp hvs (h ▸ hstop)
      have h1 : (PowerSeries.coeff n (upFaceSeries P i v)).degreeOf idx = 0 :=
        hup_indep_notW3 i hbi v hvt hnot n
      have h2 : ∀ u ∈ s.support, (up1Poly r i u).degreeOf idx = 0 := fun u hu ↦ by
        have hut : u ≠ top4V := fun h ↦ Finsupp.mem_support_iff.mp hu (h ▸ hstop)
        rw [← coeff_one_upFaceSeries_eq_up1Poly hg]
        exact hup_indep_lt i hbi u hut 1 (by omega)
      have h3 : (up1Poly r i v ^ (s v - 1)).degreeOf idx = 0 :=
        Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans (by rw [h2 v hvs, mul_zero]))
      have h4 : (∏ u ∈ s.support.erase v, up1Poly r i u ^ s u).degreeOf idx = 0 := by
        have hfp : ∀ t : Finset (Vertex 4), (∀ u ∈ t, (up1Poly r i u).degreeOf idx = 0) →
            (∏ u ∈ t, up1Poly r i u ^ s u).degreeOf idx = 0 := by
          intro t; induction t using Finset.induction_on with
          | empty => intro _; simp
          | @insert u t hut iht =>
            intro ht
            rw [Finset.prod_insert hut]
            have hp0 : (up1Poly r i u ^ s u).degreeOf idx = 0 :=
              Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans
                (by rw [ht u (Finset.mem_insert_self u t), mul_zero]))
            exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans
              (by rw [hp0, iht fun w hw ↦ ht w (Finset.mem_insert_of_mem hw)]))
        exact hfp (s.support.erase v) fun u hu ↦ h2 u (Finset.mem_of_mem_erase hu)
      have hnat : ((s v : MvPolynomial (Fin 26) K)).degreeOf idx = 0 := by
        rw [show (s v : MvPolynomial (Fin 26) K) = C (s v : K) by simp, degreeOf_C]
      refine (degreeOf_mul_le idx _ _).trans ?_
      have hl : ((s v : MvPolynomial (Fin 26) K) * PowerSeries.coeff n (upFaceSeries P i v)).degreeOf idx = 0 :=
        Nat.eq_zero_of_le_zero ((degreeOf_mul_le idx _ _).trans (by rw [hnat, h1]))
      have hr : (up1Poly r i v ^ (s v - 1) * ∏ u ∈ s.support.erase v, up1Poly r i u ^ s u).degreeOf idx = 0 :=
        Nat.eq_zero_of_le_zero ((degreeOf_mul_le idx _ _).trans (by rw [h3, h4]))
      rw [hl, hr]
    have hrew : PowerSeries.coeff N (s.prod fun v e ↦ upFaceSeries P i v ^ e) -
        ∑ v ∈ s.support.filter (fun v ↦ ∃ q : Fin 4, v = lagW3 q),
          (s v : MvPolynomial (Fin 26) K) * PowerSeries.coeff n (upFaceSeries P i v) *
            (up1Poly r i v ^ (s v - 1) * ∏ u ∈ s.support.erase v, up1Poly r i u ^ s u) =
        (PowerSeries.coeff N (s.prod fun v e ↦ upFaceSeries P i v ^ e) -
          ((∑ v ∈ s.support.filter (fun v ↦ ∃ q : Fin 4, v = lagW3 q),
              (s v : MvPolynomial (Fin 26) K) * PowerSeries.coeff n (upFaceSeries P i v) *
                (up1Poly r i v ^ (s v - 1) * ∏ u ∈ s.support.erase v, up1Poly r i u ^ s u)) +
            ∑ v ∈ s.support.filter (fun v ↦ ¬∃ q : Fin 4, v = lagW3 q),
              (s v : MvPolynomial (Fin 26) K) * PowerSeries.coeff n (upFaceSeries P i v) *
                (up1Poly r i v ^ (s v - 1) * ∏ u ∈ s.support.erase v, up1Poly r i u ^ s u))) +
        ∑ v ∈ s.support.filter (fun v ↦ ¬∃ q : Fin 4, v = lagW3 q),
          (s v : MvPolynomial (Fin 26) K) * PowerSeries.coeff n (upFaceSeries P i v) *
            (up1Poly r i v ^ (s v - 1) * ∏ u ∈ s.support.erase v, up1Poly r i u ^ s u) := by ring
    rw [hrew]
    exact (degreeOf_add_le idx _ _).trans (max_le (le_of_eq hstep) (le_of_eq hnotW3_deg0))
  -- Combine `heq` (`m < n` cancels identically, `m > n` has `degreeOf idx = 0`, `m = n` matches `order2nSub1Poly`)!
  have hIcc_split : Finset.Icc 1 N =
      insert n (Finset.Icc 1 (n - 1) ∪ Finset.Icc (n + 1) N) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; dsimp only [N]; omega
  have hdisj_lt_gt : Disjoint (Finset.Icc 1 (n - 1)) (Finset.Icc (n + 1) N) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  have hnot_n : n ∉ Finset.Icc 1 (n - 1) ∪ Finset.Icc (n + 1) N := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [hIcc_split, Finset.sum_insert hnot_n, Finset.sum_insert hnot_n,
      Finset.sum_union hdisj_lt_gt, Finset.sum_union hdisj_lt_gt] at heq
  have hlt_cancel : (∑ m ∈ Finset.Icc 1 (n - 1), PowerSeries.coeff N
      (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i₀) (phiPart P m))) =
      ∑ m ∈ Finset.Icc 1 (n - 1), PowerSeries.coeff N
      (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i₁) (phiPart P m)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hmlt : m < n := by have := (Finset.mem_Icc.mp hm).2; omega
    congr 1; exact eval₂_upFaceSeries_eq_of_inSZ (hIH m hm1 hmlt) hagree
  rw [hlt_cancel] at heq
  have hdiff_eq : order2nSub1Poly P r i₀ n - order2nSub1Poly P r i₁ n =
      -(PowerSeries.coeff N (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i₀) (phiPart P n)) -
          order2nSub1Poly P r i₀ n) +
      (PowerSeries.coeff N (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i₁) (phiPart P n)) -
          order2nSub1Poly P r i₁ n) +
      ((∑ m ∈ Finset.Icc (n + 1) N, PowerSeries.coeff N
          (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i₁) (phiPart P m))) -
       (∑ m ∈ Finset.Icc (n + 1) N, PowerSeries.coeff N
          (eval₂ (PowerSeries.C.comp C) (upFaceSeries P i₀) (phiPart P m)))) := by
    linear_combination heq
  rw [hdiff_eq]
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_add_le idx _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_add_le idx _ _).trans (max_le ?_ (le_of_eq (heq_n_diff i₁ hb1)))
    rw [degreeOf_neg]; exact le_of_eq (heq_n_diff i₀ hb0)
  · refine (degreeOf_sub_le idx _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_sum_le idx _ _).trans (Finset.sup_le fun m hm ↦ ?_)
      have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
      have hnm : n < m := by have := (Finset.mem_Icc.mp hm).1; omega
      exact le_of_eq (hgt_zero i₁ hb1 m (Finset.mem_Icc.mpr ⟨hm1, (Finset.mem_Icc.mp hm).2⟩) hnm)
    · refine (degreeOf_sum_le idx _ _).trans (Finset.sup_le fun m hm ↦ ?_)
      have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
      have hnm : n < m := by have := (Finset.mem_Icc.mp hm).1; omega
      exact le_of_eq (hgt_zero i₀ hb0 m (Finset.mem_Icc.mpr ⟨hm1, (Finset.mem_Icc.mp hm).2⟩) hnm)

/-- Instant evaluation corollary of `phiPart_order_2n_sub_1_indep`: for ANY `e : Fin 26 → K`,
evaluating `order2nSub1Poly P r i₀ n - order2nSub1Poly P r i₁ n` at `e` equals evaluating it
at `Function.update e idx 0`! -/
theorem eval_order_2n_sub_1_eq_update_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    {Z : Finset (Fin 4)}
    {n : ℕ} (hn2 : 2 ≤ n)
    (hIH : ∀ m, 1 ≤ m → m < n → ∀ v, ¬inSZ Z v → (phiPart P m).degreeOf v = 0)
    {i₀ i₁ : Fin 5}
    (hagree : ∀ v, inSZ Z v → insertBit (vtxBit v) i₀ true = insertBit (vtxBit v) i₁ true)
    {idx : Fin 26} (hidx : isUsedIdx Z idx = false)
    (hb0 : vtx5 (initBit idx) i₀ = false) (hb1 : vtx5 (initBit idx) i₁ = false)
    (e : Fin 26 → K) :
    eval e (order2nSub1Poly P r i₀ n - order2nSub1Poly P r i₁ n) =
      eval (Function.update e idx 0) (order2nSub1Poly P r i₀ n - order2nSub1Poly P r i₁ n) := by
  have hdeg0 := phiPart_order_2n_sub_1_indep hP hc h0 hg hn2 hIH hagree hidx hb0 hb1
  rw [← eval_killVar idx, killVar_eq_self_of_degreeOf_zero hdeg0]

end ProperZeroEngine

end IntegrableSystems.BHCC.ZeroGradAllDeg