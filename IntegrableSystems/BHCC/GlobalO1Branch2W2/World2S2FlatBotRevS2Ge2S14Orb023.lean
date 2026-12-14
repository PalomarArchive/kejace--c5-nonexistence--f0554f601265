/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2S14Base

/-!
# World II, Subcase S2, `DoublePoleVanishPartialW3` (`r ≥ 2`): `polePath` Engines & `{0, 2, 3}` Closure

- Universal `P₁`-`polePath` Partial-Fractions Engine (Theorem 5.1, BOTH `r = 2` and `r ≥ 3`)
- Unconditional `{0, 2, 3}` `r ≥ 2` Closure (`false_of_w3SuppEq_023_r_ge_2`)
- General `polePath_partialFrac_raw_r_ge_3`, `polePath_eval_pair_r2`, and `codim1_upgrade_polePath_all_r_ge_2`
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-- The bottom vertex `(false, false, false, false, false)` of the 5-cube. -/
def bot5 : Vertex 5 := fun _ ↦ false

/-- Polynomial encoding `lowEta η m v`: `0` at `top4V`, `X (Fin.insertNth m false v)` elsewhere. -/
def lowEtaPoly_s14 (m : Fin 5) (v : Vertex 4) : MvPolynomial (Vertex 5) K :=
  if v = top4V then 0 else X (Fin.insertNth m false v)

theorem eval_lowEtaPoly_s14 (η : Vertex 5 → K) (m : Fin 5) (v : Vertex 4) :
    eval η (lowEtaPoly_s14 m v) = lowEta η m v := by
  unfold lowEtaPoly_s14 lowEta
  by_cases hv : v = top4V
  · rw [ite_eq_left hv, ite_eq_left hv, map_zero]
  · rw [ite_eq_right hv, ite_eq_right hv, eval_X]

theorem missCoord_ins_lagW3_s14 :
    ∀ (i : Fin 5) (q : Fin 4), missCoord (Fin.insertNth i true (lagW3 q)) = i.succAbove q := by
  decide

theorem eval_lowSub_s14 (b : InitialData 4 K) (m : Fin 5) :
    (fun v ↦ eval b (lowSub m v)) = lower4 b m := by
  funext v
  unfold lowSub lower4 ext0
  by_cases hv : v = top4V
  · subst hv
    have : ¬ Cube.weight (Fin.insertNth m false top4V : Vertex 5) < 4 := by revert m; decide
    simp [this]
  · simp [hv, lower4_of_ne_top m hv]

theorem lowerA4_eq_aeval_s14 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (m : Fin 5) :
    lowerA4 (polyFn Q) m = aeval (lowSub m) (pderiv top4V Q) := by
  refine MvPolynomial.funext fun b ↦ ?_
  rw [eval_aeval_s14, eval_lowSub_s14, eval_lowerA4 (multiAffine4_polyFn hMA)]
  unfold slope4 polyFn
  have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 b m) 1
  linear_combination h1

theorem lowerB4_eq_aeval_s14 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (m : Fin 5) :
    lowerB4 (polyFn Q) m = aeval (lowSub m) (killVarBT top4V Q) := by
  refine MvPolynomial.funext fun b ↦ ?_
  rw [eval_aeval_s14, eval_lowSub_s14, eval_lowerB4 (multiAffine4_polyFn hMA), eval_killVarBT]
  have htop : lower4 b m top4V = 0 := by
    have : ¬ Cube.weight (Fin.insertNth m false top4V : Vertex 5) < 4 := by revert m; decide
    simp [lower4, ext0, this]
  rw [← htop, update_eq_self]
  rfl

theorem isMultiAffine_pderiv {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R) (u : Vertex 4) :
    IsMultiAffine (pderiv u R) :=
  fun v ↦ (pderiv_degreeOf_le_bt u v R).trans (hMAR v)

theorem isMultiAffine_topAt {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R) (c : K) :
    IsMultiAffine (topAt c R) := fun v ↦ by
  unfold topAt
  refine (MvPolynomial.degreeOf_add_le v _ _).trans (max_le (degreeOf_killVarBT_le (hMAR v)) ?_)
  exact (MvPolynomial.degreeOf_mul_le v _ _).trans (by
    rw [MvPolynomial.degreeOf_C, zero_add]; exact (pderiv_degreeOf_le_bt top4V v R).trans (hMAR v))

theorem degreeOf_topAt_top4V {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R) (c : K) :
    (topAt c R).degreeOf top4V = 0 := by
  unfold topAt
  refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le top4V _ _).trans (max_le
    (Nat.le_of_eq (degreeOf_killVarBT_self top4V R)) ?_))
  exact (MvPolynomial.degreeOf_mul_le top4V _ _).trans (by
    rw [MvPolynomial.degreeOf_C, zero_add, degreeOf_pderiv_self_eq_zero_bt (hMAR top4V)])

theorem degreeOf_pderiv_self_eq_zero_of_isMultiAffine {R : MvPolynomial (Vertex 4) K}
    (hMAR : IsMultiAffine R) (u : Vertex 4) : (pderiv u R).degreeOf u = 0 :=
  degreeOf_pderiv_self_eq_zero_bt (hMAR u)

theorem aeval_A10InvPoly_A10Poly_s14 [Infinite K] {g : Fin 4 → K} (hg1 : g 1 = 0)
    (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0) {i : Fin 5} (hi : i ∈ S1N1)
    (P : MvPolynomial (Fin 10) K) :
    aeval (A10InvPoly g i) (aeval (A10Poly g i) P) = P := by
  refine MvPolynomial.funext fun w ↦ ?_
  rw [eval_aeval_A10InvPoly, eval_aeval_A10Poly, A10Mat_A10MatInv_n1 hg1 h0 h2 h3 hi]

theorem aeval_A10Poly_A10InvPoly_s14 [Infinite K] {g : Fin 4 → K} (hg1 : g 1 = 0)
    (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0) {i : Fin 5} (hi : i ∈ S1N1)
    (Q : MvPolynomial (Fin 10) K) :
    aeval (A10Poly g i) (aeval (A10InvPoly g i) Q) = Q := by
  refine MvPolynomial.funext fun w ↦ ?_
  rw [eval_aeval_A10Poly, eval_aeval_A10InvPoly, A10MatInv_A10Mat_n1 hg1 h0 h2 h3 hi]

theorem aeval_linPoly10_isHomogeneous_s14 (M : (Fin 10 → K) → (Fin 10 → K))
    {P : MvPolynomial (Fin 10) K} {d : ℕ} (hP : P.IsHomogeneous d) :
    (aeval (linPoly10 M) P).IsHomogeneous d := by
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hsd : s.sum (fun _ e ↦ e) = d := isHomog_sum_eq_s14 hP (MvPolynomial.mem_support_iff.mp hs)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  have hprod : (s.prod fun a e ↦ linPoly10 M a ^ e).IsHomogeneous (s.sum fun _ e ↦ e) := by
    rw [Finsupp.prod, Finsupp.sum]
    refine Finset.induction_on s.support (by simp [MvPolynomial.isHomogeneous_one]) fun a t ha ih ↦ ?_
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hlin : (linPoly10 M a).IsHomogeneous 1 :=
      MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ by
        simpa using (isHomogeneous_C (Fin 10) (M (e10 k) a)).mul (isHomogeneous_X K k)
    simpa [one_mul] using (hlin.pow (s a)).mul ih
  rw [hsd] at hprod
  simpa using (isHomogeneous_C (Fin 10) (P.coeff s)).mul hprod

theorem eval_splitProfX_pderiv_bot4V_eq_zero_s14
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hvanQ : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    {x : Fin 4 → K} (hαR : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0) :
    eval (splitProfX (complementPoly Q) x) (pderiv bot4V (complementPoly Q)) = 0 := by
  have heq : splitProfX (complementPoly Q) x =
      revPoleProf (x 0) (fun _ ↦ x 1) (x 2) (x 3) (x4Val (complementPoly Q) x) := by
    rw [splitProfX_eq_weightFin5]
    funext v
    have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
    · have hw : weightFin5 v = 0 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 1 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 2 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 3 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 4 := Fin.ext h; simp [revPoleProf, hw, h]
  rw [heq]
  exact eval_revPoleProf_pderiv_bot4V_eq_zero hMA hvanQ hαR (x 0) (fun _ ↦ x 1)

theorem leading_cross_of_topAt [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hCR : AllDegCandidate R) (b : InitialData 4 K)
    (hreg : ∀ m : Fin 5, eval (lower4 b m) (pderiv top4V R) ≠ 0)
    (U : Vertex 4 → K) (hU : ∀ i : Fin 5, upLimB b (lowVal R b) i = U)
    (c : K) (k a_ord : ℕ)
    (hk_lt : ∀ n < k, homogPartBT n (shiftPolyBT U (topAt c R)) = 0)
    (ha_lt : ∀ n < a_ord, homogPartBT n (shiftPolyBT U (pderiv top4V R)) = 0)
    (η : Vertex 5 → K) (i j : Fin 5) :
    eval (tauUp R b η i) (homogPartBT k (shiftPolyBT U (topAt c R))) *
      eval (tauUp R b η j) (homogPartBT a_ord (shiftPolyBT U (pderiv top4V R))) =
    eval (tauUp R b η j) (homogPartBT k (shiftPolyBT U (topAt c R))) *
      eval (tauUp R b η i) (homogPartBT a_ord (shiftPolyBT U (pderiv top4V R))) := by
  have hcross : ∀ i' l' : Fin 5, crossPoly4 (polyFn R) i' l' = 0 :=
    fun i' l' ↦ crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hCR.multiAffine) hCR.consistent i' l'
  let f (m : Fin 5) : Vertex 4 → PowerSeries K :=
    poleUpSer (offPath b η) (offQA R b η) (offQB R b η) m
  have hlim : offLim R b η = lowVal R b := by
    funext m; unfold offLim lowVal
    rw [ite_eq_right (show ¬ offInd R b m from hreg m)]
  have hf0 (m : Fin 5) (u : Vertex 4) : PowerSeries.coeff 0 (f m u) = U u := by
    have h := congrFun (coeff_zero_offUpSer R b η m) u
    simp only [f] at h ⊢; rw [h, hlim, hU m]
  have hf1 (m : Fin 5) : (fun u ↦ PowerSeries.coeff 1 (f m u)) = tauUp R b η m :=
    funext fun u ↦ coeff_one_upSer R b hreg η m u
  have hser := off_series_cross hCR.multiAffine hcross b (fun m hm ↦ absurd hm (hreg m)) η
    (fun m hm ↦ absurd hm (hreg m)) i j
  have h := lowestPart_degSlope_order R c U k a_ord hk_lt ha_lt (f i) (f j) (hf0 i) (hf0 j) hser
  rwa [hf1 i, hf1 j] at h

/-! ### Section 5: `P₁`-`polePath` Partial Fractions (Theorem 5.1) & Unconditional `{0, 2, 3}` `r ≥ 2` Closure -/

/-- **Universal Partial-Fraction Residue Extraction (`partialFrac_sum_res_eq_zero`):**
if `K_c + ∑ m ∈ S, res m / (α * t + c_val m) = 0` holds for all `t : K` outside a finite bad set `B`
(with `α ≠ 0`, `[Infinite K]`), then for any target pole value `c₀ : K`, the sum of residues over
all `m ∈ S` with `c_val m = c₀` is **zero**! -/
theorem partialFrac_sum_res_eq_zero [Infinite K] [DecidableEq K] {ι : Type*} [DecidableEq ι]
    {α : K} (hα : α ≠ 0)
    {S : Finset ι} {res c_val : ι → K} {K_c : K}
    {B : Finset K}
    (hvan : ∀ t : K, t ∉ B → (∀ m ∈ S, α * t + c_val m ≠ 0) →
      K_c + ∑ m ∈ S, res m / (α * t + c_val m) = 0)
    (c₀ : K) :
    ∑ m ∈ S.filter (fun m ↦ c_val m = c₀), res m = 0 := by
  let Seq := S.filter (fun m ↦ c_val m = c₀)
  let Sne := S.filter (fun m ↦ c_val m ≠ c₀)
  let L0 : Polynomial K := Polynomial.C α * Polynomial.X + Polynomial.C c₀
  let L (m : ι) : Polynomial K := Polynomial.C α * Polynomial.X + Polynomial.C (c_val m)
  let P : Polynomial K :=
    Polynomial.C K_c * L0 * (∏ m ∈ Sne, L m) +
    Polynomial.C (∑ m ∈ Seq, res m) * (∏ m ∈ Sne, L m) +
    L0 * ∑ m ∈ Sne, Polynomial.C (res m) * (∏ m' ∈ Sne.erase m, L m')
  -- `P.eval t = 0` for all `t ∉ B ∪ {-c₀/α} ∪ {-c_val m / α | m ∈ S}`!
  let B' : Finset K := B ∪ insert (-(c₀ / α)) (S.image fun m ↦ -(c_val m / α))
  have hP_eval (t : K) (ht : t ∉ B') : P.eval t = 0 := by
    have htB : t ∉ B := fun h ↦ ht (Finset.mem_union_left _ h)
    have hL0 : α * t + c₀ ≠ 0 := by
      intro h0; apply ht
      have ht_eq : t = -(c₀ / α) := by
        apply mul_left_cancel₀ hα
        rw [mul_neg, mul_div_cancel₀ _ hα]; linear_combination h0
      rw [ht_eq]
      exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have hLm (m : ι) (hm : m ∈ S) : α * t + c_val m ≠ 0 := by
      intro h0; apply ht
      refine Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m, hm, ?_⟩))
      apply mul_left_cancel₀ hα
      rw [mul_neg, mul_div_cancel₀ _ hα]; linear_combination -h0
    have hzero := hvan t htB hLm
    -- Split `S = Seq ∪ Sne`!
    have hsplit : ∑ m ∈ S, res m / (α * t + c_val m) =
        (∑ m ∈ Seq, res m) / (α * t + c₀) + ∑ m ∈ Sne, res m / (α * t + c_val m) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun m ↦ c_val m = c₀)]
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [(Finset.mem_filter.mp hm).2]
    rw [hsplit] at hzero
    have hprod_ne : (∏ m ∈ Sne, (α * t + c_val m)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m hm ↦ hLm m (Finset.mem_filter.mp hm).1
    have hPe : P.eval t = (α * t + c₀) * (∏ m ∈ Sne, (α * t + c_val m)) *
        (K_c + (∑ m ∈ Seq, res m) / (α * t + c₀) + ∑ m ∈ Sne, res m / (α * t + c_val m)) := by
      simp only [P, L0, L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_finsetSum]
      have hterm : (α * t + c₀) * (∏ m ∈ Sne, (α * t + c_val m)) *
          (∑ m ∈ Sne, res m / (α * t + c_val m)) =
          (α * t + c₀) * ∑ m ∈ Sne, res m * ∏ m' ∈ Sne.erase m, (α * t + c_val m') := by
        rw [mul_assoc, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [← Finset.mul_prod_erase Sne _ hm]
        have hne := hLm m (Finset.mem_filter.mp hm).1
        field_simp [hne]
      have h1 : (α * t + c₀) * (∏ m ∈ Sne, (α * t + c_val m)) * ((∑ m ∈ Seq, res m) / (α * t + c₀)) =
          (∑ m ∈ Seq, res m) * ∏ m ∈ Sne, (α * t + c_val m) := by
        field_simp [hL0]
      conv_rhs => rw [mul_add, mul_add, hterm, h1]
      ring
    rw [hPe, add_assoc, hzero, mul_zero]
  -- Infinitely many roots implies `P = 0`!
  have hP0 : P = 0 := by
    by_contra hne
    have hinf : (Set.univ \ (B' : Set K)).Infinite := Set.infinite_univ.sdiff B'.finite_toSet
    have hsub : (Set.univ \ (B' : Set K)) ⊆ (P.roots.toFinset : Set K) := fun t ht ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hP_eval t ht.2
    exact hinf (P.roots.toFinset.finite_toSet.subset hsub)
  -- Evaluate `P = 0` at `t₀ = -(c₀ / α)`!
  have hev := congrArg (Polynomial.eval (-(c₀ / α))) hP0
  have hL0_zero : L0.eval (-(c₀ / α)) = 0 := by
    simp only [L0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [mul_neg, mul_div_cancel₀ _ hα, neg_add_cancel]
  simp only [P, Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, hL0_zero, mul_zero, zero_mul, zero_add, add_zero] at hev
  have hprod_ne' : (∏ m ∈ Sne, (L m).eval (-(c₀ / α))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_
    simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [mul_neg, mul_div_cancel₀ _ hα]
    exact fun h0 ↦ (Finset.mem_filter.mp hm).2 (by linear_combination h0)
  exact (mul_eq_zero.mp hev).resolve_right hprod_ne'

/-- The `t`-independent linear form `poleC R x_pole m η` appearing in the denominator
`α * η bot5 + poleC R x_pole m η` of `qA m` along `polePath R x_pole η`. -/
def poleCForm (R : MvPolynomial (Vertex 4) K) (x_pole : Fin 4 → K) (m : Fin 5) (η : Vertex 5 → K) : K :=
  ∑ v ∈ Finset.univ.erase bot4V, eval (poleZ x_pole) (pderiv v (pderiv top4V R)) * lowEta η m v

theorem poleCForm_update_bot5 (R : MvPolynomial (Vertex 4) K) (x_pole : Fin 4 → K)
    (m : Fin 5) (η : Vertex 5 → K) (t : K) :
    poleCForm R x_pole m (update η bot5 t) = poleCForm R x_pole m η := by
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hv_ne : v ≠ bot4V := Finset.ne_of_mem_erase hv
  have hne5 : Fin.insertNth m false v ≠ bot5 := by
    intro h; apply hv_ne
    funext i
    have hi := congrFun h (m.succAbove i)
    rw [Fin.insertNth_apply_succAbove] at hi
    simpa [bot5, bot4V] using hi
  dsimp only [lowEta]; rw [update_of_ne hne5]

/-- Chain-rule identity connecting `rename Fin.rev (wronskian2 Q)` directly to the sum of the
four weight-1 pole derivatives `p_{singV q}(R)` at `x_pole = xShift0 R x 0`! -/
theorem eval_rename_rev_wronskian2_eq_sum_poleP {Q : MvPolynomial (Vertex 4) K}
    (hMAQ : IsMultiAffine Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0) :
    let R := complementPoly Q
    let x_pole := xShift0 R x 0
    eval (midTriple x) (rename Fin.rev (wronskian2 Q)) =
      eval (midTriple x) (allDegAlpha R) *
        ∑ q : Fin 4, eval (poleZ x_pole) (pderiv (singV q) (pderiv top4V R)) := by
  set R := complementPoly Q
  set x_pole := xShift0 R x 0
  have hMAR : IsMultiAffine R := isMultiAffine_complementPoly hMAQ
  set α := eval (midTriple x) (allDegAlpha R)
  set γ := eval (midTriple x) (allDegGamma R)
  -- Express `rename Fin.rev (wronskian2 Q)` in terms of `allDegAlpha R` and `allDegGamma R`!
  have hrev_w2 : rename Fin.rev (wronskian2 Q) =
      allDegAlpha R * pderiv 0 (allDegGamma R) - allDegGamma R * pderiv 0 (allDegAlpha R) := by
    unfold wronskian2
    have hpd (F : MvPolynomial (Fin 3) K) :
        rename Fin.rev (pderiv (2 : Fin 3) F) = pderiv (0 : Fin 3) (rename Fin.rev F) := by
      induction F using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i ih =>
        simp only [map_add, map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul]
        rw [ih]
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
        rcases hi with rfl | rfl | rfl <;> simp [Fin.rev]
    rw [map_sub, map_mul, map_mul, hpd, hpd, ← allDegAlpha_complementPoly Q, ← allDegGamma_complementPoly Q]
  -- `pderiv 4 (layerPoly R) = layerPoly (pderiv top4V R)`
  have hp4_layer_gen (F : MvPolynomial (Vertex 4) K) :
      pderiv (4 : Fin 5) (layerPoly F) = layerPoly (pderiv top4V F) := by
    unfold layerPoly
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p v ih =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
      by_cases hv : v = top4V
      · subst hv; simp [weightFin5_top4V]
      · have hw : weightFin5 v ≠ 4 := fun h ↦ hv ((weightFin5_eq_four_iff v).mp h)
        simp [Pi.single_eq_of_ne hv, Pi.single_eq_of_ne hw]
  have hp4_layer : pderiv (4 : Fin 5) (layerPoly R) = layerPoly (pderiv top4V R) := hp4_layer_gen R
  -- Apply `pderiv (midToFin5 0)` to `layerPoly (pderiv top4V R)` and evaluate at `y_pole`!
  let y_pole : Fin 5 → K := ![x_pole 0, x 1, x 2, x 3, 0]
  have hy_mid : (y_pole ∘ midToFin5) = midTriple x := by funext i; fin_cases i <;> rfl
  have hy_poleZ : (fun v : Vertex 4 ↦ y_pole (weightFin5 v)) = poleZ x_pole := by
    funext v; unfold poleZ
    have hle := Cube.CountingCompletion.weight_le v
    have hw : (weightFin5 v : ℕ) = Cube.weight v := by revert v; decide
    generalize hwf : weightFin5 v = k
    fin_cases k <;> simp [y_pole, x_pole, xShift0]
  have hsum_eq :
      ∑ q : Fin 4, eval (poleZ x_pole) (pderiv (singV q) (pderiv top4V R)) =
        eval y_pole (pderiv (midToFin5 0) (layerPoly (pderiv top4V R))) := by
    rw [pderiv_midToFin5_layerPoly, map_sum]
    have hset : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 0) =
        Finset.univ.image singV := by decide
    rw [hset, Finset.sum_image (fun a _ b _ h ↦ (by decide : ∀ p q : Fin 4, singV p = singV q → p = q) a b h)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [eval_allDegLayerGrad, hy_poleZ]
  have hpd_ren (G : MvPolynomial (Fin 3) K) :
      pderiv (midToFin5 0) (rename midToFin5 G) = rename midToFin5 (pderiv 0 G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j ih =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
      fin_cases j <;> simp [midToFin5]
  have hp4_decomp : layerPoly (pderiv top4V R) =
      rename midToFin5 (allDegAlpha R) * X 0 + rename midToFin5 (allDegGamma R) := by
    rw [← hp4_layer, layerPoly_eq_allDegDecomp hMAR]
    have hpd4 (G : MvPolynomial (Fin 3) K) : pderiv (4 : Fin 5) (rename midToFin5 G) = 0 := by
      induction G using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p j ih =>
        simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih, mul_zero, zero_add]
        fin_cases j <;> simp [midToFin5]
    simp only [map_add, Derivation.leibniz, hpd4, pderiv_X, smul_eq_mul]
    simp [Pi.single_eq_of_ne (by decide : (0 : Fin 5) ≠ 4)]
  dsimp only
  have hy0 : y_pole 0 = -(γ / α) := by
    simp only [y_pole, Matrix.cons_val_zero, x_pole, xShift0, update_self, zero_sub, α, γ]
  rw [hrev_w2, hsum_eq, hp4_decomp, map_add, Derivation.leibniz, hpd_ren, hpd_ren, pderiv_X,
    Pi.single_eq_of_ne (by decide : (0 : Fin 5) ≠ midToFin5 0), smul_eq_mul, smul_eq_mul,
    mul_zero, zero_add, map_sub, map_mul, map_mul, map_add, map_mul,
    eval_rename, eval_rename, eval_X, hy_mid, hy0]
  have hα' : MvPolynomial.eval (midTriple x) (allDegAlpha R) ≠ 0 := hα
  dsimp only [α, γ]
  field_simp [hα']; ring

theorem eval₂_aeval_ps_s14 {σ τ : Type*} (g : σ → MvPolynomial τ K)
    (F : MvPolynomial σ K) (a : τ → PowerSeries K) :
    eval₂ PowerSeries.C a (aeval g F) = eval₂ PowerSeries.C (fun s ↦ eval₂ PowerSeries.C a (g s)) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p v ih => simp only [map_mul, aeval_X, eval₂_mul, eval₂_X, ih]

theorem eval₂_eval₂_ps_s14 {σ τ : Type*} (g : σ → MvPolynomial τ K)
    (F : MvPolynomial σ K) (a : τ → PowerSeries K) :
    eval₂ PowerSeries.C a (eval₂ C g F) = eval₂ PowerSeries.C (fun s ↦ eval₂ PowerSeries.C a (g s)) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v ih => simp [ih]

theorem eval_botTopC11_midProf_s14 {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (m : Fin 3 → K) :
    eval (midProf m) (botTopC11 R) = eval m (allDegAlpha R) :=
  (eval_midProf_botTopC11_C10 hMAR m).1

theorem up_bg_s14 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (j : Fin 5) (v : Vertex 4)
    (h : Cube.weight (Fin.insertNth j true v : Vertex 5) < 4) :
    oneStepBg5 Q x ⟨Fin.insertNth j true v, h⟩ = oneStepProfY Q x 0 v := by
  unfold oneStepBg5 oneStepProfY
  have hw : Cube.weight (Fin.insertNth j true v : Vertex 5) = (weightFin5 v : ℕ) + 1 := by
    revert j v; decide
  have e : ∀ (i k : Fin 5), (i : ℕ) = (k : ℕ) + 1 →
      (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) i =
        (![x 1, x 2, x 3, x4Val Q x, 0] : Fin 5 → K) k := by
    intro i k hik; fin_cases i <;> fin_cases k <;> simp_all
  exact e _ _ hw

theorem eq_top_of_wt4_s14 (v : Vertex 4) (h : Cube.weight v + 1 ≥ 5) : v = top4V := by
  revert v; decide

theorem coeff_eval₂_X_eq_eval_homogPartBT_s14 (P : MvPolynomial (Vertex 4) K)
    (w : Vertex 4 → K) (n : ℕ) :
    PowerSeries.coeff n (eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (w v) * PowerSeries.X) P) =
      eval w (homogPartBT n P) := by
  conv_lhs => rw [P.as_sum]
  rw [eval₂_sum, map_sum, eval_eq']
  have hterm (s : Vertex 4 →₀ ℕ) :
      PowerSeries.coeff n (eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (w v) * PowerSeries.X)
        (monomial s (P.coeff s))) =
      if s.sum (fun _ e ↦ e) = n then P.coeff s * ∏ v : Vertex 4, w v ^ s v else 0 := by
    rw [eval₂_monomial]
    have hprod : (s.prod fun v e ↦ (PowerSeries.C (w v) * PowerSeries.X) ^ e) =
        PowerSeries.C (∏ v : Vertex 4, w v ^ s v) * PowerSeries.X ^ (s.sum fun _ e ↦ e) := by
      have h1 : (s.prod fun v e ↦ (PowerSeries.C (w v) * PowerSeries.X) ^ e) =
          (s.prod fun v e ↦ PowerSeries.C (w v ^ e)) * (s.prod fun _ e ↦ PowerSeries.X ^ e) := by
        simp_rw [mul_pow, ← map_pow]; rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, Finset.prod_mul_distrib]
      rw [h1]
      congr 1
      · rw [Finsupp.prod, ← map_prod]; congr 1
        refine (Finset.prod_subset (Finset.subset_univ _) fun v _ hv ↦ ?_)
        rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
      · rw [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
    rw [hprod, ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul_X_pow]
    by_cases heq : s.sum (fun _ e ↦ e) = n
    · rw [ite_eq_left heq, ite_eq_left heq.symm]
    · rw [ite_eq_right heq, ite_eq_right (Ne.symm heq)]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hsupp : (homogPartBT n P).support = P.support.filter (fun s ↦ s.sum (fun _ e ↦ e) = n) := by
    ext s; simp only [MvPolynomial.mem_support_iff, Finset.mem_filter, coeff_homogPartBT]
    by_cases hs : s.sum (fun _ e ↦ e) = n
    · rw [ite_eq_left hs]; simp [hs]
    · rw [ite_eq_right hs]; simp [hs]
  rw [hsupp]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [coeff_homogPartBT, ite_eq_left (Finset.mem_filter.mp hs).2]

/-- **Shared Core `polePath` Expansion (`polePath_core_exp_s14`):**
for any `r ≥ 2`, `c`, `i, j`, `η`, `t` avoiding the 5 `poleCForm` poles, gives:
1. the exact power-series cross-identity for `topAt c R` and `pderiv top4V R` along `d_p`,
2. `coeff 0 (d_i m' v) = 0`,
3. `coeff n (d_p m' v) = coeff n (d_i m' v)` for all `n < r - 1`,
4. `coeff (r - 1) (d_p m' v) - coeff (r - 1) (d_i m' v)` equals `-(Dr(lowEta η m) / (α * (α * t + poleC m)))` on `W₃` and `0` elsewhere! -/
theorem polePath_core_exp_s14 [Infinite K]
    {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R) (hcons : Consistent5 (polyFn R))
    (hΔR : allDegDisc R = 0) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0) (hAx : eval x (allDegA R) ≠ 0)
    {r : ℕ} (hr2 : 2 ≤ r)
    (hDr_van : ∀ n < r, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0)
    (c : K) (i j : Fin 5) (η : Vertex 5 → K) (t : K)
    (ht_good : ∀ m : Fin 5, eval (midTriple x) (allDegAlpha R) * t + poleCForm R (xShift0 R x 0) m η ≠ 0) :
    let α := eval (midTriple x) (allDegAlpha R)
    let x_pole := xShift0 R x 0
    let U := oneStepProfY R x 0
    let Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))
    let ηt : Vertex 5 → K := update η bot5 t
    let a_t := polePath R x_pole ηt
    let qA : Fin 5 → PowerSeries K := fun m ↦
      divX (eval₂ PowerSeries.C (linSer (poleZ x_pole) (lowEta ηt m)) (pderiv top4V R))
    let qB : Fin 5 → PowerSeries K := fun m ↦
      divX (eval₂ PowerSeries.C (linSer (poleZ x_pole) (lowEta ηt m)) (killVarBT top4V R))
    let d_p (m' : Fin 5) (v : Vertex 4) : PowerSeries K :=
      poleUpSer a_t qA qB m' v - PowerSeries.C (U v)
    let d_i (m' : Fin 5) (v : Vertex 4) : PowerSeries K :=
      infUpSer R x (etaSer η) m' 0 v - PowerSeries.C (U v)
    (eval₂ PowerSeries.C (d_p i) (shiftPolyBT U (topAt c R)) *
        eval₂ PowerSeries.C (d_p j) (shiftPolyBT U (pderiv top4V R)) =
      eval₂ PowerSeries.C (d_p j) (shiftPolyBT U (topAt c R)) *
        eval₂ PowerSeries.C (d_p i) (shiftPolyBT U (pderiv top4V R))) ∧
    (∀ m' v, PowerSeries.coeff 0 (d_i m' v) = 0) ∧
    (∀ m' v, ∀ n < r - 1, PowerSeries.coeff n (d_p m' v) = PowerSeries.coeff n (d_i m' v)) ∧
    (∀ m' v, PowerSeries.coeff (r - 1) (d_p m' v) - PowerSeries.coeff (r - 1) (d_i m' v) =
      if Cube.weight v = 3 then
        -(eval (lowEta η (missCoord (Fin.insertNth m' true v))) Dr /
          (α * (α * t + poleCForm R x_pole (missCoord (Fin.insertNth m' true v)) η)))
      else 0) := by
  classical
  set α := eval (midTriple x) (allDegAlpha R)
  set x_pole := xShift0 R x 0
  set U := oneStepProfY R x 0
  set Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))
  set ηt : Vertex 5 → K := update η bot5 t
  set a_t := polePath R x_pole ηt
  set w_m : Fin 5 → Vertex 4 → PowerSeries K := fun m ↦ linSer (poleZ x_pole) (lowEta ηt m)
  set A_m : Fin 5 → PowerSeries K := fun m ↦ eval₂ PowerSeries.C (w_m m) (pderiv top4V R)
  set B_m : Fin 5 → PowerSeries K := fun m ↦ eval₂ PowerSeries.C (w_m m) (killVarBT top4V R)
  set qA : Fin 5 → PowerSeries K := fun m ↦ divX (A_m m)
  set qB : Fin 5 → PowerSeries K := fun m ↦ divX (B_m m)
  have hmid_pole : midTriple x_pole = midTriple x := midTriple_xShift0 R x 0
  have hinf_eq (m' : Fin 5) (v : Vertex 4) :
      infUpSer R x (etaSer ηt) m' 0 v = infUpSer R x (etaSer η) m' 0 v := by
    unfold infUpSer
    by_cases hlt : Cube.weight (Fin.insertNth m' true v : Vertex 5) < 4
    · rw [dite_eq_left hlt, dite_eq_left hlt]
      congr 1; unfold etaSer
      have hne : Fin.insertNth m' true v ≠ bot5 := fun h ↦ by
        have := congrFun h m'; rw [Fin.insertNth_apply_same] at this; exact Bool.noConfusion this
      dsimp only [ηt]; rw [update_of_ne hne]
    · rw [dite_eq_right hlt, dite_eq_right hlt]
      by_cases heq : Cube.weight (Fin.insertNth m' true v : Vertex 5) = 4
      · rw [ite_eq_left heq, ite_eq_left heq]
        unfold infLowerZ
        have hlc_agree (P : MvPolynomial (Vertex 4) K) (hPb : P.degreeOf bot4V = 0) (m : Fin 5) :
            eval₂ PowerSeries.C (lowerCurveSer R x (etaSer ηt) m) P =
            eval₂ PowerSeries.C (lowerCurveSer R x (etaSer η) m) P := by
          conv_lhs => rw [P.as_sum]
          conv_rhs => rw [P.as_sum]
          rw [eval₂_sum, eval₂_sum]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [eval₂_monomial, eval₂_monomial]; congr 1
          refine Finsupp.prod_congr fun u hu ↦ ?_
          have hu_ne : u ≠ bot4V := fun h ↦ by
            subst h
            have hle : s bot4V ≤ 0 := hPb ▸ MvPolynomial.monomial_le_degreeOf bot4V hs
            exact (Finsupp.mem_support_iff.mp hu) (by omega)
          congr 1; unfold lowerCurveSer
          by_cases huv : u ≠ top4V
          · rw [dite_eq_left huv, dite_eq_left huv]; congr 1; unfold etaSer
            have hne5 : Fin.insertNth m false u ≠ bot5 := fun h ↦ hu_ne (funext fun q ↦ by
              have := congrFun h (m.succAbove q)
              rw [Fin.insertNth_apply_succAbove] at this; simpa [bot5, bot4V] using this)
            dsimp only [ηt]; rw [update_of_ne hne5]
          · rw [dite_eq_right huv, dite_eq_right huv]
        have h10_b : (botTopC10 R).degreeOf bot4V = 0 :=
          degreeOf_pderiv_self_eq_zero_bt ((degreeOf_killVarBT_le (hMAR bot4V)))
        have h11_b : (botTopC11 R).degreeOf bot4V = 0 := (botTopC11_deg_bot_top hMAR).1
        rw [hlc_agree (botTopC10 R) h10_b, hlc_agree (botTopC11 R) h11_b]
      · rw [ite_eq_right heq, ite_eq_right heq]
  have hlow_layB : lower4 (layB (x_pole 0) (x_pole 1) (x_pole 2) (x_pole 3)) 0 = poleZ x_pole := by
    funext v
    by_cases hv : v = top4V
    · subst hv
      have hw4 : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) false top4V : Vertex 5) < 4 := by decide
      simp [lower4, ext0, poleZ, weightFin5_top4V, show ¬ Cube.weight (Fin.cons false top4V : Vertex 5) < 4 by decide]
    · rw [layB, lower4_w3PerturbInit_of_ne_top _ _ _ _ _ _ 0 hv]
      simp only [Pi.zero_apply, zero_mul, add_zero]
      unfold topProfile poleZ
      have hw : (weightFin5 v : ℕ) = Cube.weight v :=
        (by decide : ∀ v' : Vertex 4, (weightFin5 v' : ℕ) = Cube.weight v') v
      have hle := Cube.CountingCompletion.weight_le v
      rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
          Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h' | h' | h' | h' | h' <;>
        simp [show weightFin5 v = ⟨Cube.weight v, by omega⟩ from Fin.ext hw, h']
  have hA_pole0 : eval (poleZ x_pole) (pderiv top4V R) = 0 := by
    have h1 := (eval_layB_A_B hMAR x_pole 0).1
    rw [← hlow_layB, h1, eval_allDegA_xShift0 R hαx 0, mul_zero]
  have hB_pole0 : eval (poleZ x_pole) (killVarBT top4V R) = 0 := by
    have h1 := (eval_layB_A_B hMAR x_pole 0).2
    rw [← hlow_layB, h1]
    have hB_def : eval x_pole (allDegB R) =
        eval (midTriple x) (allDegBeta R) * (-(eval (midTriple x) (allDegGamma R) / α)) +
          eval (midTriple x) (allDegDelta R) := by
      unfold allDegB
      have hmx : x_pole ∘ Fin.succ = midTriple x := by funext q; fin_cases q <;> rfl
      simp only [map_add, map_mul, eval_rename, eval_X, hmx]
      have hx0 : x_pole 0 = -(eval (midTriple x) (allDegGamma R) / α) := by
        simp [x_pole, xShift0, α, neg_div]
      rw [hx0]
    rw [hB_def]
    have hdisc := congrArg (MvPolynomial.eval (midTriple x)) hΔR
    simp only [allDegDisc, map_sub, map_mul, map_zero] at hdisc
    have hsum_eq :
        eval (midTriple x) (allDegBeta R) * (-(eval (midTriple x) (allDegGamma R) / α)) +
          eval (midTriple x) (allDegDelta R) =
        (eval (midTriple x) (allDegAlpha R) * eval (midTriple x) (allDegDelta R) -
          eval (midTriple x) (allDegBeta R) * eval (midTriple x) (allDegGamma R)) / α := by
      dsimp only [α]
      rw [eq_div_iff hαx, add_mul, mul_assoc, neg_mul, div_mul_cancel₀ _ hαx]
      ring
    rw [hsum_eq, hdisc, zero_div]
  have hA0 (m : Fin 5) : PowerSeries.coeff 0 (A_m m) = 0 := by rw [coeff_zero_linSer, hA_pole0]
  have hB0 (m : Fin 5) : PowerSeries.coeff 0 (B_m m) = 0 := by rw [coeff_zero_linSer, hB_pole0]
  have hpoleZ_mid (v : Vertex 4) (hvb : v ≠ bot4V) (hvt : v ≠ top4V) :
      poleZ x_pole v = midProf (midTriple x) v := by
    unfold poleZ midProf
    have hw : weightFin5 v = 1 ∨ weightFin5 v = 2 ∨ weightFin5 v = 3 := by
      have h4 : weightFin5 v ≠ 4 := fun h ↦ hvt ((weightFin5_eq_four_iff v).mp h)
      have h0' : weightFin5 v ≠ 0 := fun h ↦ hvb ((by decide : ∀ u : Vertex 4, weightFin5 u = 0 → u = bot4V) v h)
      generalize weightFin5 v = k at h4 h0'
      fin_cases k <;> simp_all
    rcases hw with hw | hw | hw <;> simp [hw, x_pole, xShift0, midTriple]
  have hbot_p : eval (poleZ x_pole) (botTopC11 R) = α := by
    have h11 := eval_botTopC11_midProf_s14 hMAR (midTriple x)
    dsimp only [α]; rw [← h11]
    rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
    congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hvb : v = bot4V
    · subst hvb
      have h0 : s bot4V = 0 := Nat.eq_zero_of_le_zero
        ((botTopC11_deg_bot_top hMAR).1 ▸ MvPolynomial.monomial_le_degreeOf bot4V hs)
      rw [h0, pow_zero, pow_zero]
    · by_cases hvt : v = top4V
      · subst hvt
        have h0 : s top4V = 0 := Nat.eq_zero_of_le_zero
          ((botTopC11_deg_bot_top hMAR).2 ▸ MvPolynomial.monomial_le_degreeOf top4V hs)
        rw [h0, pow_zero, pow_zero]
      · rw [hpoleZ_mid v hvb hvt]
  have hqA0 (m : Fin 5) : PowerSeries.constantCoeff (qA m) = α * t + poleCForm R x_pole m η := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_divX, coeff_one_linSer,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ bot4V)]
    have hlow_bot : lowEta ηt m bot4V = t := by
      have h5 : (Fin.insertNth (α := fun _ ↦ Bool) m false bot4V : Vertex 5) = bot5 :=
        (by decide : ∀ m' : Fin 5, (Fin.insertNth (α := fun _ ↦ Bool) m' false bot4V : Vertex 5) = bot5) m
      dsimp only [lowEta, ηt]; rw [ite_eq_right (by decide : bot4V ≠ top4V), h5, update_self]
    have hbt : pderiv bot4V (pderiv top4V R) = botTopC11 R := rfl
    rw [hbt, hbot_p, hlow_bot]
    congr 1; exact poleCForm_update_bot5 R x_pole m η t
  have hsub_low (m : Fin 5) : (fun v ↦ eval₂ PowerSeries.C a_t (lowSub m v)) = w_m m := by
    funext v; dsimp only [w_m, a_t]; unfold lowSub linSer lowEta polePath
    by_cases hv : v = top4V
    · subst hv; simp [poleZ, weightFin5_top4V]
    · simp only [hv, dite_false, ite_false, eval₂_X]
      congr 2; unfold oneStepBg5 poleZ
      have h4 : (weightFin5 v : ℕ) ≠ 4 := fun h ↦ hv ((weightFin5_eq_four_iff v).mp (Fin.ext h))
      have hw : (⟨Cube.weight (Fin.insertNth m false v : Vertex 5),
          by have := lower4_of_ne_top m hv; omega⟩ : Fin 5) = weightFin5 v :=
        Fin.ext ((by decide : ∀ (m' : Fin 5) (v' : Vertex 4),
          Cube.weight (Fin.insertNth m' false v' : Vertex 5) = (weightFin5 v' : ℕ)) m v)
      simp only [hw]; generalize weightFin5 v = k at h4
      fin_cases k <;> first | rfl | exact absurd rfl h4
  have hcross_p :
      eval₂ PowerSeries.C (fun v ↦ poleUpSer a_t qA qB i v - PowerSeries.C (U v)) (shiftPolyBT U (topAt c R)) *
        eval₂ PowerSeries.C (fun v ↦ poleUpSer a_t qA qB j v - PowerSeries.C (U v)) (shiftPolyBT U (pderiv top4V R)) =
      eval₂ PowerSeries.C (fun v ↦ poleUpSer a_t qA qB j v - PowerSeries.C (U v)) (shiftPolyBT U (topAt c R)) *
        eval₂ PowerSeries.C (fun v ↦ poleUpSer a_t qA qB i v - PowerSeries.C (U v)) (shiftPolyBT U (pderiv top4V R)) := by
    have hcr_raw := poleSeries_cross hMAR
      (fun i' l' ↦ crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMAR) hcons i' l')
      a_t (fun _ ↦ 1) qA qB
      (fun m ↦ by
        rw [lowerA4_eq_aeval_s14 hMAR, eval₂_aeval_ps_s14, pow_one, hsub_low m]
        exact (X_mul_divX (hA0 m)).symm)
      (fun m ↦ by
        rw [lowerB4_eq_aeval_s14 hMAR, eval₂_aeval_ps_s14, pow_one, hsub_low m]
        exact (X_mul_divX (hB0 m)).symm)
      (fun m ↦ by rw [hqA0 m]; exact ht_good m) i j
    have hsh_ev (m' : Fin 5) (P : MvPolynomial (Vertex 4) K) :
        eval₂ PowerSeries.C (fun v ↦ poleUpSer a_t qA qB m' v - PowerSeries.C (U v)) (shiftPolyBT U P) =
          eval₂ PowerSeries.C (poleUpSer a_t qA qB m') P := by
      unfold shiftPolyBT
      rw [eval₂_eval₂_ps_s14]
      congr 1; funext v; simp [eval₂_add, eval₂_X, eval₂_C]
    rw [hsh_ev i, hsh_ev j, hsh_ev j, hsh_ev i]
    unfold topAt
    simp only [eval₂_add, eval₂_mul, eval₂_C]
    linear_combination hcr_raw
  have hdiff_nonw3 (m' : Fin 5) (v : Vertex 4) (hv3 : Cube.weight v ≠ 3) :
      poleUpSer a_t qA qB m' v = infUpSer R x (etaSer η) m' 0 v := by
    rw [← hinf_eq m' v]
    unfold poleUpSer infUpSer
    have hwt : Cube.weight (Fin.insertNth m' true v : Vertex 5) = Cube.weight v + 1 :=
      (by decide : ∀ (m'' : Fin 5) (v' : Vertex 4),
        Cube.weight (Fin.insertNth m'' true v' : Vertex 5) = Cube.weight v' + 1) m' v
    have hle := Cube.CountingCompletion.weight_le v
    by_cases hlt : Cube.weight (Fin.insertNth m' true v : Vertex 5) < 4
    · rw [dite_eq_left hlt, dite_eq_left hlt]
      have hne0 : Cube.weight (Fin.insertNth m' true v : Vertex 5) ≠ 0 := by omega
      dsimp only [a_t, polePath, etaSer]
      rw [oneStepBg5_xShift0_eq R x 0 ⟨Fin.insertNth m' true v, hlt⟩ hne0]
    · have hne4 : Cube.weight (Fin.insertNth m' true v : Vertex 5) ≠ 4 := by omega
      rw [dite_eq_right hlt, dite_eq_right hlt, ite_eq_right hne4, ite_eq_right hne4, map_zero]
  have hdiff_w3 (m : Fin 5) :
      let Z_p := -qB m * (qA m)⁻¹
      let Z_i := infLowerZ R x (etaSer η) m
      (∀ n < r - 1, PowerSeries.coeff n (Z_p - Z_i) = 0) ∧
      PowerSeries.coeff (r - 1) (Z_p - Z_i) =
        -(eval (lowEta η m) Dr / (α * (α * t + poleCForm R x_pole m η))) := by
    set C11_s := eval₂ PowerSeries.C (w_m m) (botTopC11 R)
    set C10_s := eval₂ PowerSeries.C (w_m m) (botTopC10 R)
    set C01_s := eval₂ PowerSeries.C (w_m m) (botTopC01 R)
    set C00_s := eval₂ PowerSeries.C (w_m m) (botTopC00 R)
    have hC11_0 : PowerSeries.constantCoeff C11_s = α := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_linSer, hbot_p]
    have hlc_eq_wm (P : MvPolynomial (Vertex 4) K) (hPb : P.degreeOf bot4V = 0)
        (hPt : P.degreeOf top4V = 0) :
        eval₂ PowerSeries.C (lowerCurveSer R x (etaSer η) m) P = eval₂ PowerSeries.C (w_m m) P := by
      conv_lhs => rw [P.as_sum]
      conv_rhs => rw [P.as_sum]
      rw [eval₂_sum, eval₂_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [eval₂_monomial, eval₂_monomial]; congr 1
      refine Finsupp.prod_congr fun u hu ↦ ?_
      have hub : u ≠ bot4V := fun h ↦ by
        subst h; exact (Finsupp.mem_support_iff.mp hu)
          (Nat.eq_zero_of_le_zero (hPb ▸ MvPolynomial.monomial_le_degreeOf bot4V hs))
      have hut : u ≠ top4V := fun h ↦ by
        subst h; exact (Finsupp.mem_support_iff.mp hu)
          (Nat.eq_zero_of_le_zero (hPt ▸ MvPolynomial.monomial_le_degreeOf top4V hs))
      congr 1; unfold lowerCurveSer w_m linSer lowEta etaSer
      rw [dite_eq_left hut, ite_eq_right hut]
      have hne5 : Fin.insertNth m false u ≠ bot5 := fun h ↦ hub (funext fun q ↦ by
        have := congrFun h (m.succAbove q)
        rw [Fin.insertNth_apply_succAbove] at this; simpa [bot5, bot4V] using this)
      have hbg : oneStepBg5 R x ⟨Fin.insertNth m false u, lower4_of_ne_top m hut⟩ = poleZ x_pole u := by
        unfold oneStepBg5 poleZ
        have hw : (⟨Cube.weight (Fin.insertNth m false u : Vertex 5), by have := lower4_of_ne_top m hut; omega⟩ : Fin 5) =
            weightFin5 u :=
          Fin.ext ((by decide : ∀ (m' : Fin 5) (u' : Vertex 4),
            Cube.weight (Fin.insertNth m' false u' : Vertex 5) = (weightFin5 u' : ℕ)) m u)
        have hw_mid : weightFin5 u = 1 ∨ weightFin5 u = 2 ∨ weightFin5 u = 3 := by
          have h4 : weightFin5 u ≠ 4 := fun h ↦ hut ((weightFin5_eq_four_iff u).mp h)
          have h0' : weightFin5 u ≠ 0 := fun h ↦ hub ((by decide : ∀ v : Vertex 4, weightFin5 v = 0 → v = bot4V) u h)
          generalize weightFin5 u = k at h4 h0'; fin_cases k <;> simp_all
        rw [hw]; rcases hw_mid with hk | hk | hk <;> simp [hk, x_pole, xShift0]
      dsimp only [ηt]; rw [hbg, update_of_ne hne5]
    have h10_bt : (botTopC10 R).degreeOf bot4V = 0 ∧ (botTopC10 R).degreeOf top4V = 0 :=
      ⟨degreeOf_pderiv_self_eq_zero_bt (degreeOf_killVarBT_le (hMAR bot4V)),
       degreeOf_pderiv_eq_zero_of_eq_zero (degreeOf_killVarBT_self top4V R)⟩
    have hZi_eq : infLowerZ R x (etaSer η) m = -C10_s * C11_s⁻¹ := by
      unfold infLowerZ
      rw [hlc_eq_wm (botTopC10 R) h10_bt.1 h10_bt.2,
        hlc_eq_wm (botTopC11 R) (botTopC11_deg_bot_top hMAR).1 (botTopC11_deg_bot_top hMAR).2]
    have hA_split : A_m m = C01_s + w_m m bot4V * C11_s := by
      dsimp only [A_m, C01_s, C11_s]
      have hsp := multiAffine_split_var bot4V (degreeOf_pderiv_le_of_le_one (hMAR bot4V) (u := top4V))
      conv_lhs => rw [hsp]
      simp only [eval₂_add, eval₂_mul, eval₂_X, botTopC01, botTopC11]
    have hB_split : B_m m = C00_s + w_m m bot4V * C10_s := by
      dsimp only [B_m, C00_s, C10_s]
      have hsp := multiAffine_split_var bot4V (degreeOf_killVarBT_le (hMAR bot4V) (u := top4V))
      conv_lhs => rw [hsp]
      simp only [eval₂_add, eval₂_mul, eval₂_X, botTopC00, botTopC10]
    have hdisc_ser : eval₂ PowerSeries.C (w_m m) (botTopDisc R) =
        eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (lowEta η m v) * PowerSeries.X)
          (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) := by
      unfold shiftPolyBT
      rw [eval₂_eval₂_ps_s14]
      have hbt := botTopDisc_deg_bot_top hMAR
      conv_lhs => rw [(botTopDisc R).as_sum]
      conv_rhs => rw [(botTopDisc R).as_sum]
      rw [eval₂_sum, eval₂_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [eval₂_monomial, eval₂_monomial]; congr 1
      refine Finsupp.prod_congr fun u hu ↦ ?_
      have hub : u ≠ bot4V := fun h ↦ by
        subst h; exact (Finsupp.mem_support_iff.mp hu)
          (Nat.eq_zero_of_le_zero (hbt.1 ▸ MvPolynomial.monomial_le_degreeOf bot4V hs))
      have hut : u ≠ top4V := fun h ↦ by
        subst h; exact (Finsupp.mem_support_iff.mp hu)
          (Nat.eq_zero_of_le_zero (hbt.2 ▸ MvPolynomial.monomial_le_degreeOf top4V hs))
      congr 1; simp only [eval₂_add, eval₂_X, eval₂_C]
      have hne5 : Fin.insertNth m false u ≠ bot5 := fun h ↦ hub (funext fun q ↦ by
        have := congrFun h (m.succAbove q)
        rw [Fin.insertNth_apply_succAbove] at this; simpa [bot5, bot4V] using this)
      simp only [w_m, linSer, lowEta, ηt, ite_eq_right hut, hpoleZ_mid u hub hut, update_of_ne hne5, add_comm]
    have hdisc_coeff (n : ℕ) :
        PowerSeries.coeff n (eval₂ PowerSeries.C (w_m m) (botTopDisc R)) =
          eval (lowEta η m) (homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))) := by
      rw [hdisc_ser]; exact coeff_eval₂_X_eq_eval_homogPartBT_s14 _ _ n
    have hdisc0 : PowerSeries.coeff 0 (eval₂ PowerSeries.C (w_m m) (botTopDisc R)) = 0 := by
      rw [hdisc_coeff 0, hDr_van 0 (by omega), map_zero]
    have hX_eq : PowerSeries.X * (C10_s * qA m - C11_s * qB m) =
        PowerSeries.X * (-divX (eval₂ PowerSeries.C (w_m m) (botTopDisc R))) := by
      rw [mul_sub, mul_neg, X_mul_divX hdisc0]
      have h1 : PowerSeries.X * (C10_s * qA m) = C10_s * A_m m := by
        rw [mul_left_comm, X_mul_divX (hA0 m)]
      have h2 : PowerSeries.X * (C11_s * qB m) = C11_s * B_m m := by
        rw [mul_left_comm, X_mul_divX (hB0 m)]
      rw [h1, h2, hA_split, hB_split]
      dsimp only [botTopDisc, C11_s, C10_s, C01_s, C00_s]
      simp only [eval₂_sub, eval₂_mul]; ring
    have hnum_eq : C10_s * qA m - C11_s * qB m = -divX (eval₂ PowerSeries.C (w_m m) (botTopDisc R)) :=
      mul_left_cancel₀ PowerSeries.X_ne_zero hX_eq
    have hZ_diff : -qB m * (qA m)⁻¹ - infLowerZ R x (etaSer η) m =
        -(divX (eval₂ PowerSeries.C (w_m m) (botTopDisc R))) * (C11_s⁻¹ * (qA m)⁻¹) := by
      rw [hZi_eq]
      have hC11_inv := PowerSeries.mul_inv_cancel C11_s (by rw [hC11_0]; exact hαx)
      have hqA_inv := PowerSeries.mul_inv_cancel (qA m) (by rw [hqA0 m]; exact ht_good m)
      calc -qB m * (qA m)⁻¹ - -C10_s * C11_s⁻¹
          = (C11_s * C11_s⁻¹) * (-qB m * (qA m)⁻¹) + (qA m * (qA m)⁻¹) * (C10_s * C11_s⁻¹) := by
            rw [hC11_inv, hqA_inv, one_mul, one_mul]; ring
        _ = (C10_s * qA m - C11_s * qB m) * (C11_s⁻¹ * (qA m)⁻¹) := by ring
        _ = -(divX (eval₂ PowerSeries.C (w_m m) (botTopDisc R))) * (C11_s⁻¹ * (qA m)⁻¹) := by
            rw [hnum_eq]
    have hdiv_lt (n : ℕ) (hn : n < r - 1) :
        PowerSeries.coeff n (divX (eval₂ PowerSeries.C (w_m m) (botTopDisc R))) = 0 := by
      rw [coeff_divX, hdisc_coeff (n + 1), hDr_van (n + 1) (by omega), map_zero]
    have hdiv_r1 : PowerSeries.coeff (r - 1) (divX (eval₂ PowerSeries.C (w_m m) (botTopDisc R))) =
        eval (lowEta η m) Dr := by
      rw [coeff_divX, show r - 1 + 1 = r by omega, hdisc_coeff r]
    have hinv0 : PowerSeries.coeff 0 (C11_s⁻¹ * (qA m)⁻¹) =
        (α * (α * t + poleCForm R x_pole m η))⁻¹ := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        PowerSeries.constantCoeff_inv, PowerSeries.constantCoeff_inv, hC11_0, hqA0 m, mul_inv]
    refine ⟨fun n hn ↦ ?_, ?_⟩
    · rw [hZ_diff, neg_mul, map_neg, PowerSeries.coeff_mul]
      rw [Finset.sum_eq_zero fun p hp ↦ ?_, neg_zero]
      have hp1 : p.1 < r - 1 := by have := Finset.mem_antidiagonal.mp hp; omega
      rw [hdiv_lt p.1 hp1, zero_mul]
    · rw [hZ_diff, neg_mul, map_neg, PowerSeries.coeff_mul]
      rw [Finset.sum_eq_single (r - 1, 0)]
      · rw [hdiv_r1, hinv0, div_eq_mul_inv]
      · intro p hp hne
        have hadd := Finset.mem_antidiagonal.mp hp
        have hp1 : p.1 < r - 1 := by
          by_contra hge; exact hne (Prod.ext (by omega) (by omega))
        rw [hdiv_lt p.1 hp1, zero_mul]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (add_zero _)) hnot
  have hinf0 (m' : Fin 5) (v : Vertex 4) :
      PowerSeries.coeff 0 (infUpSer R x (etaSer η) m' 0 v - PowerSeries.C (U v)) = 0 := by
    have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η M) = 0 := fun M ↦ by simp [etaSer]
    have hinf_c0 : PowerSeries.coeff 0 (infUpSer R x (etaSer η) m' 0 v) = U v := by
      have hgen1 := coeff_genLowerZ_xShift0_le_r hMAR hαx hDr_van one_ne_zero hu0
      unfold infUpSer
      by_cases hlt : Cube.weight (Fin.insertNth m' true v : Vertex 5) < 4
      · rw [dite_eq_left hlt, map_add, PowerSeries.coeff_zero_C, hu0, add_zero]
        exact up_bg_s14 R x m' v hlt
      · rw [dite_eq_right hlt]
        by_cases heq4 : Cube.weight (Fin.insertNth m' true v : Vertex 5) = 4
        · rw [ite_eq_left heq4]
          have h0 := (hgen1 (missCoord (Fin.insertNth m' true v))).1 0 (by omega)
          have hgz0 : PowerSeries.coeff 0 (genLowerZ R (xShift0 R x 1) (etaSer η)
              (missCoord (Fin.insertNth m' true v))) = U v := by
            have h := coeff_zero_genUpSer (P := R) (x := xShift0 R x 1) hMAR hΔR
              (by rwa [midTriple_xShift0])
              (by rw [eval_allDegA_xShift0 R hαx 1, mul_one]; exact hαx) hu0 m' 0 v
            rw [genUpSer, dite_eq_right hlt, ite_eq_left heq4] at h
            rwa [oneStepProfY_xShift0] at h
          rw [← h0, hgz0]
        · rw [ite_eq_right heq4, PowerSeries.coeff_zero_C]
          have hvt : v = top4V := by
            have hle := Cube.CountingCompletion.weight_le v
            have hwt : Cube.weight (Fin.insertNth m' true v : Vertex 5) = Cube.weight v + 1 :=
              (by decide : ∀ (m'' : Fin 5) (v' : Vertex 4),
                Cube.weight (Fin.insertNth m'' true v' : Vertex 5) = Cube.weight v' + 1) m' v
            exact eq_top_of_wt4_s14 v (by omega)
          subst hvt; simp [U, oneStepProfY, weightFin5_top4V]
    rw [map_sub, hinf_c0, PowerSeries.coeff_zero_C, sub_self]
  refine ⟨hcross_p, hinf0, ?_, ?_⟩
  · intro m' v n hn
    by_cases hv3 : Cube.weight v = 3
    · have hlt : ¬ Cube.weight (Fin.insertNth m' true v : Vertex 5) < 4 := by
        have hwt := (by decide : ∀ (m'' : Fin 5) (v' : Vertex 4),
          Cube.weight (Fin.insertNth m'' true v' : Vertex 5) = Cube.weight v' + 1) m' v
        omega
      have heq4 : Cube.weight (Fin.insertNth m' true v : Vertex 5) = 4 := by
        have hwt := (by decide : ∀ (m'' : Fin 5) (v' : Vertex 4),
          Cube.weight (Fin.insertNth m'' true v' : Vertex 5) = Cube.weight v' + 1) m' v
        omega
      dsimp only; unfold poleUpSer infUpSer
      rw [dite_eq_right hlt, dite_eq_right hlt, ite_eq_left heq4, ite_eq_left heq4]
      have h := (hdiff_w3 (missCoord (Fin.insertNth m' true v))).1 n hn
      simp only [map_sub] at h ⊢; linear_combination h
    · dsimp only; rw [hdiff_nonw3 m' v hv3]
  · intro m' v
    by_cases hv3 : Cube.weight v = 3
    · rw [ite_eq_left hv3]
      have hlt : ¬ Cube.weight (Fin.insertNth m' true v : Vertex 5) < 4 := by
        have hwt := (by decide : ∀ (m'' : Fin 5) (v' : Vertex 4),
          Cube.weight (Fin.insertNth m'' true v' : Vertex 5) = Cube.weight v' + 1) m' v
        omega
      have heq4 : Cube.weight (Fin.insertNth m' true v : Vertex 5) = 4 := by
        have hwt := (by decide : ∀ (m'' : Fin 5) (v' : Vertex 4),
          Cube.weight (Fin.insertNth m'' true v' : Vertex 5) = Cube.weight v' + 1) m' v
        omega
      dsimp only; unfold poleUpSer infUpSer
      rw [dite_eq_right hlt, dite_eq_right hlt, ite_eq_left heq4, ite_eq_left heq4]
      have h := (hdiff_w3 (missCoord (Fin.insertNth m' true v))).2
      rw [map_sub] at h
      simp only [map_sub]; linear_combination h
    · rw [ite_eq_right hv3]; dsimp only; rw [hdiff_nonw3 m' v hv3, sub_self]

/-- **Universal `P₁`-`polePath` Partial-Fractions Theorem (Theorem 5.1, BOTH `r = 2` and `r ≥ 3`!):**
Given `R` (`IsMultiAffine R`, `Consistent5 (polyFn R)`, `allDegDisc R = 0`), `x` with `α ≠ 0`,
`b = layB (x 0) (x 1) (x 2) (x 3)`, `U = layU ...`, `r ≥ 2` with `botTopDisc R` vanishing to order
`r` at `midProf (midTriple x)` with leading part `Dr`, and `H = homogPartBT k (shiftPolyBT U (topAt c R))`,
`L = homogPartBT a_ord (shiftPolyBT U (pderiv top4V R))` (`k ≥ 1, a_ord ≥ 1`) factoring as
`H = G * (C αH)`, `L = G * (C αL * Λ)` (or swapped `(C αH * Λ, C αL)`) where `Λ` is homogeneous
linear with `pderiv (lagW3 q) Λ = C (g q)` and `Λ(τ_i η) = Λ(τ_j η)`:
then for EVERY `η : Vertex 5 → K` with `eval (tauUp R b η i) G ≠ 0` and `eval (tauUp R b η j) G ≠ 0`,
there exists `K_c : K` and a finite set `B : Finset K` such that for all `t ∉ B` with
`∀ m : Fin 5, α * t + poleCForm R (xShift0 R x 0) m η ≠ 0`:
`K_c + ∑ q : Fin 4, g q * Dr(lowEta η (i.succAbove q)) / (α * t + poleCForm R (xShift0 R x 0) (i.succAbove q) η)
     - ∑ q : Fin 4, g q * Dr(lowEta η (j.succAbove q)) / (α * t + poleCForm R (xShift0 R x 0) (j.succAbove q) η) = 0`! -/
theorem polePath_partialFrac_of_P1_pair [Infinite K]
    {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R) (hcons : Consistent5 (polyFn R))
    (hΔR : allDegDisc R = 0) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0) (hAx : eval x (allDegA R) ≠ 0)
    (hW0R : wronskian0 R = 0) (hA1R : clearedA1 R = 0) (hB1R : clearedB1 R = 0)
    (hvanQ_pole : ∀ v : Vertex 4, eval (poleW0 R x) (pderiv v R) = 0)
    {r : ℕ} (hr2 : 2 ≤ r)
    (hDr_van : ∀ n < r, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0)
    {c : K} {k a_ord : ℕ} (hk1 : 1 ≤ k) (ha1 : 1 ≤ a_ord)
    (hk_lt : ∀ n < k, homogPartBT n (shiftPolyBT (oneStepProfY R x 0) (topAt c R)) = 0)
    (ha_lt : ∀ n < a_ord, homogPartBT n (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R)) = 0)
    {G Λ : MvPolynomial (Vertex 4) K} {αH αL : K} (hαH : αH ≠ 0) (hαL : αL ≠ 0)
    (hG_MA : ∀ v : Vertex 4, G.degreeOf v ≤ 1) (hG_top : G.degreeOf top4V = 0)
    (hΛ_hom : Λ.IsHomogeneous 1) (hΛ_top : Λ.degreeOf top4V = 0)
    {g : Fin 4 → K} (hΛ_w3 : ∀ q : Fin 4, pderiv (lagW3 q) Λ = C (g q))
    (hHL : (homogPartBT k (shiftPolyBT (oneStepProfY R x 0) (topAt c R)) = G * C αH ∧
            homogPartBT a_ord (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R)) = G * (C αL * Λ)) ∨
           (homogPartBT k (shiftPolyBT (oneStepProfY R x 0) (topAt c R)) = G * (C αH * Λ) ∧
            homogPartBT a_ord (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R)) = G * C αL))
    {i j : Fin 5}
    (hΛ_ij : ∀ η' : Vertex 5 → K,
      eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η' i) Λ =
      eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η' j) Λ)
    (hinf_tau : ∀ (η' : Vertex 5 → K) (m' : Fin 5),
      (fun v ↦ PowerSeries.coeff 1 (infUpSer R x (etaSer η') m' 0 v -
        PowerSeries.C (oneStepProfY R x 0 v))) = tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η' m')
    {η : Vertex 5 → K}
    (hGi : eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η i) G ≠ 0)
    (hGj : eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η j) G ≠ 0) :
    let α := eval (midTriple x) (allDegAlpha R)
    let x_pole := xShift0 R x 0
    let Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))
    ∃ K_c : K, ∃ B : Finset K,
      ∀ t : K, t ∉ B → (∀ m : Fin 5, α * t + poleCForm R x_pole m η ≠ 0) →
        K_c +
          ∑ q : Fin 4, g q * eval (lowEta η (i.succAbove q)) Dr /
            (α * t + poleCForm R x_pole (i.succAbove q) η) -
          ∑ q : Fin 4, g q * eval (lowEta η (j.succAbove q)) Dr /
            (α * t + poleCForm R x_pole (j.succAbove q) η) = 0 := by
  classical
  set α := eval (midTriple x) (allDegAlpha R)
  set x_pole := xShift0 R x 0
  set U := oneStepProfY R x 0
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))
  set H := homogPartBT k (shiftPolyBT U (topAt c R))
  set L := homogPartBT a_ord (shiftPolyBT U (pderiv top4V R))
  let ηt (t : K) : Vertex 5 → K := update η bot5 t
  have hpole_exp (t : K) (ht_good : ∀ m : Fin 5, α * t + poleCForm R x_pole m η ≠ 0) :=
    polePath_core_exp_s14 hMAR hcons hΔR hαx hAx hr2 hDr_van c i j η t ht_good
  -- Helper: `eval (w + δ) Λ = eval w Λ + eval δ Λ` and `eval δ Λ = ∑ q, g q * δ (lagW3 q)` when `δ` is W3-supported!
  have hΛ_add (w δ : Vertex 4 → K) : eval (w + δ) Λ = eval w Λ + eval δ Λ := by
    have hlin : Λ = ∑ v : Vertex 4, C (Λ.coeff (Finsupp.single v 1)) * X v := by
      ext s; rw [MvPolynomial.coeff_sum]
      by_cases hs : s.sum (fun _ e ↦ e) = 1
      · have hex : ∃ v : Vertex 4, s = Finsupp.single v 1 := by
          have hne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs; simp at hs
          obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne
          refine ⟨v, ?_⟩
          ext u
          by_cases huv : u = v
          · subst huv
            have hle := Finset.single_le_sum (f := fun a ↦ s a) (fun _ _ ↦ Nat.zero_le _) hv
            have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
            have hsum_eq : ∑ a ∈ s.support, s a = s.sum (fun _ e ↦ e) := rfl
            rw [Finsupp.single_eq_same]; omega
          · rw [Finsupp.single_eq_of_ne huv]
            by_contra hu0
            have hu_mem : u ∈ s.support := Finsupp.mem_support_iff.mpr hu0
            have hsum_ge : s v + s u ≤ ∑ a ∈ s.support, s a := by
              rw [← Finset.add_sum_erase _ _ hv]
              have hle := Finset.single_le_sum (f := fun a ↦ s a) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_erase.mpr ⟨huv, hu_mem⟩)
              omega
            have hpos1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
            have hpos2 := Nat.pos_of_ne_zero hu0
            have hsum_eq : ∑ a ∈ s.support, s a = s.sum (fun _ e ↦ e) := rfl
            omega
        obtain ⟨v, rfl⟩ := hex
        rw [Finset.sum_eq_single v]
        · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_left rfl, mul_one]
        · intro u _ huv; rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
            ite_eq_right (fun h ↦ huv (Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) h)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ v) h
      · have h0 : Λ.coeff s = 0 := by
          by_contra hne
          exact hs (isHomog_sum_eq_s14 hΛ_hom hne)
        rw [h0]; symm; refine Finset.sum_eq_zero fun v _ ↦ ?_
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        have hne : Finsupp.single v 1 ≠ s := fun h ↦ hs (by rw [← h]; simp)
        rw [ite_eq_right hne, mul_zero]
    conv_lhs => rw [hlin]
    conv_rhs => rw [hlin]
    simp only [map_sum, map_mul, eval_C, eval_X, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hΛ_w3_eval (δ : Vertex 4 → K) (hδ : ∀ v : Vertex 4, Cube.weight v ≠ 3 → δ v = 0) :
      eval δ Λ = ∑ q : Fin 4, g q * δ (lagW3 q) := by
    have hcoeff_q (q : Fin 4) : Λ.coeff (Finsupp.single (lagW3 q) 1) = g q := by
      have h := congrArg (fun P : MvPolynomial (Vertex 4) K ↦ P.coeff 0) (hΛ_w3 q)
      rw [MvPolynomial.coeff_pderiv, zero_add, MvPolynomial.coeff_C, ite_eq_left rfl] at h
      simpa using h
    have hlin : Λ = ∑ v : Vertex 4, C (Λ.coeff (Finsupp.single v 1)) * X v := by
      ext s; rw [MvPolynomial.coeff_sum]
      by_cases hs : s.sum (fun _ e ↦ e) = 1
      · have hex : ∃ v : Vertex 4, s = Finsupp.single v 1 := by
          have hne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs; simp at hs
          obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne
          refine ⟨v, ?_⟩; ext u
          by_cases huv : u = v
          · subst huv
            have hle := Finset.single_le_sum (f := fun a ↦ s a) (fun _ _ ↦ Nat.zero_le _) hv
            have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
            have hsum_eq : ∑ a ∈ s.support, s a = s.sum (fun _ e ↦ e) := rfl
            rw [Finsupp.single_eq_same]; omega
          · rw [Finsupp.single_eq_of_ne huv]
            by_contra hu0
            have hu_mem : u ∈ s.support := Finsupp.mem_support_iff.mpr hu0
            have hsum_ge : s v + s u ≤ ∑ a ∈ s.support, s a := by
              rw [← Finset.add_sum_erase _ _ hv]
              have hle := Finset.single_le_sum (f := fun a ↦ s a) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_erase.mpr ⟨huv, hu_mem⟩)
              omega
            have hpos1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
            have hpos2 := Nat.pos_of_ne_zero hu0
            have hsum_eq : ∑ a ∈ s.support, s a = s.sum (fun _ e ↦ e) := rfl
            omega
        obtain ⟨v, rfl⟩ := hex
        rw [Finset.sum_eq_single v]
        · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_left rfl, mul_one]
        · intro u _ huv; rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
            ite_eq_right (fun h ↦ huv (Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) h)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ v) h
      · have h0 : Λ.coeff s = 0 := by by_contra hne; exact hs (isHomog_sum_eq_s14 hΛ_hom hne)
        rw [h0]; symm; refine Finset.sum_eq_zero fun v _ ↦ ?_
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          ite_eq_right (fun h ↦ hs (by rw [← h]; simp)), mul_zero]
    rw [hlin, map_sum]
    have hfilt : ∑ v : Vertex 4, MvPolynomial.eval δ (C (Λ.coeff (Finsupp.single v 1)) * X v) =
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3),
          Λ.coeff (Finsupp.single v 1) * δ v := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [map_mul, eval_C, eval_X]
      by_cases hv3 : Cube.weight v = 3
      · rw [ite_eq_left hv3]
      · rw [ite_eq_right hv3, hδ v hv3, mul_zero]
    rw [hfilt]
    have hset : Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3) =
        Finset.univ.image lagW3 := by decide
    rw [hset, Finset.sum_image (fun a _ b _ h ↦ lagW3_injective h)]
    refine Finset.sum_congr rfl fun q _ ↦ by rw [hcoeff_q q]
  -- Split `r = 2` vs `3 ≤ r`!
  rcases (show r = 2 ∨ 3 ≤ r by omega) with rfl | hr3
  · -- **`r = 2`:** `coeff (k + a_ord)` cancels `G(v_i(t)) * G(v_j(t)) ≠ 0` outside a finite set `B`!
    let mkPolyG (m' : Fin 5) : Polynomial K :=
      ∑ s ∈ G.support, Polynomial.C (G.coeff s) *
        (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3),
          Polynomial.C (tauUp R b η m' v ^ s v)) *
        (∏ q : Fin 4,
          if s (lagW3 q) = 0 then
            Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)
          else
            Polynomial.C (tauUp R b η m' (lagW3 q)) *
              (Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)) -
            Polynomial.C (MvPolynomial.eval (lowEta η (m'.succAbove q)) Dr / α))
    have hPG_eval (m' : Fin 5) (t : K) (ht_good : ∀ m : Fin 5, α * t + poleCForm R x_pole m η ≠ 0) :
        let v_t : Vertex 4 → K := fun v ↦
          tauUp R b η m' v +
            if Cube.weight v = 3 then
              -(eval (lowEta η (missCoord (Fin.insertNth m' true v))) Dr /
                (α * (α * t + poleCForm R x_pole (missCoord (Fin.insertNth m' true v)) η)))
            else 0
        (mkPolyG m').eval t =
          (∏ q : Fin 4, (α * t + poleCForm R x_pole (m'.succAbove q) η)) * eval v_t G := by
      intro v_t
      rw [eval_eq', Finset.mul_sum]
      simp only [mkPolyG, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hpart : (∏ v : Vertex 4, v_t v ^ s v) =
          (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3), v_t v ^ s v) *
          (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3), v_t v ^ s v) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Vertex 4 ↦ Cube.weight v ≠ 3)]
        simp only [not_not]
      rw [hpart]
      have hnonw3 : ∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3), v_t v ^ s v =
          ∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3), tauUp R b η m' v ^ s v := by
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        dsimp only [v_t]; rw [ite_eq_right (Finset.mem_filter.mp hv).2, add_zero]
      have hw3_set : Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3) =
          Finset.univ.image lagW3 := by decide
      rw [hnonw3, hw3_set, Finset.prod_image (fun a _ b _ h ↦ lagW3_injective h)]
      have hprod_q :
          (∏ q : Fin 4, (α * t + poleCForm R x_pole (m'.succAbove q) η)) *
            (∏ q : Fin 4, v_t (lagW3 q) ^ s (lagW3 q)) =
          ∏ q : Fin 4,
            Polynomial.eval t
              (if s (lagW3 q) = 0 then
                Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)
              else
                Polynomial.C (tauUp R b η m' (lagW3 q)) *
                  (Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)) -
                Polynomial.C (MvPolynomial.eval (lowEta η (m'.succAbove q)) Dr / α)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        have hsle : s (lagW3 q) ≤ 1 := (MvPolynomial.monomial_le_degreeOf (lagW3 q) hs).trans (hG_MA _)
        by_cases hsq : s (lagW3 q) = 0
        · rw [ite_eq_left hsq, hsq, pow_zero, mul_one]; simp
        · have hs1 : s (lagW3 q) = 1 := by omega
          rw [ite_eq_right hsq, hs1, pow_one]
          have hw3q : Cube.weight (lagW3 q) = 3 :=
            (by decide : ∀ q' : Fin 4, Cube.weight (lagW3 q') = 3) q
          have hmiss : missCoord (Fin.insertNth m' true (lagW3 q)) = m'.succAbove q :=
            missCoord_ins_lagW3_s14 m' q
          dsimp only [v_t]; rw [ite_eq_left hw3q, hmiss]
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_C, Polynomial.eval_X]
          have hden := ht_good (m'.succAbove q)
          field_simp [hαx, hden]; ring
      rw [← hprod_q]; ring
    -- `mkPolyG m' ≠ 0` whenever `eval (tauUp R b η m') G ≠ 0` (its `coeff 4` equals `α ^ 4 * eval (tauUp R b η m') G`!)
    have hPG_ne (m' : Fin 5) (hGm : eval (tauUp R b η m') G ≠ 0) : mkPolyG m' ≠ 0 := by
      intro h0
      have hc4 := congrArg (fun P : Polynomial K ↦ P.coeff 4) h0
      rw [Polynomial.coeff_zero] at hc4
      -- Each factor in `∏ q : Fin 4` has degree ≤ 1 with coeff 1 = `α * (tauUp R b η m' (lagW3 q))^(s (lagW3 q))`!
      have hfactor (s : Vertex 4 →₀ ℕ) (hs : s ∈ G.support) :
          (∏ q : Fin 4,
            if s (lagW3 q) = 0 then
              Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)
            else
              Polynomial.C (tauUp R b η m' (lagW3 q)) *
                (Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)) -
              Polynomial.C (MvPolynomial.eval (lowEta η (m'.succAbove q)) Dr / α)).coeff 4 =
          α ^ 4 * ∏ q : Fin 4, tauUp R b η m' (lagW3 q) ^ s (lagW3 q) := by
        let A (q : Fin 4) : K := α * tauUp R b η m' (lagW3 q) ^ s (lagW3 q)
        let B (q : Fin 4) : K :=
          if s (lagW3 q) = 0 then poleCForm R x_pole (m'.succAbove q) η
          else tauUp R b η m' (lagW3 q) * poleCForm R x_pole (m'.succAbove q) η -
            MvPolynomial.eval (lowEta η (m'.succAbove q)) Dr / α
        have heq_f (q : Fin 4) :
            (if s (lagW3 q) = 0 then
              Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)
            else
              Polynomial.C (tauUp R b η m' (lagW3 q)) *
                (Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)) -
              Polynomial.C (MvPolynomial.eval (lowEta η (m'.succAbove q)) Dr / α)) =
            Polynomial.C (A q) * Polynomial.X + Polynomial.C (B q) := by
          have hsle : s (lagW3 q) ≤ 1 := (MvPolynomial.monomial_le_degreeOf (lagW3 q) hs).trans (hG_MA _)
          by_cases hsq : s (lagW3 q) = 0
          · simp [A, B, hsq]
          · have hs1 : s (lagW3 q) = 1 := by omega
            rw [ite_eq_right hsq]; dsimp only [A, B]; rw [ite_eq_right hsq, hs1, pow_one]
            simp only [map_sub, map_mul]; ring
        simp_rw [heq_f]
        have h4 : (∏ q : Fin 4, (Polynomial.C (A q) * Polynomial.X + Polynomial.C (B q))).coeff 4 =
            A 0 * A 1 * A 2 * A 3 := by
          rw [Fin.prod_univ_four]
          have hexp :
              (Polynomial.C (A 0) * Polynomial.X + Polynomial.C (B 0)) *
              (Polynomial.C (A 1) * Polynomial.X + Polynomial.C (B 1)) *
              (Polynomial.C (A 2) * Polynomial.X + Polynomial.C (B 2)) *
              (Polynomial.C (A 3) * Polynomial.X + Polynomial.C (B 3)) =
              Polynomial.C (A 0 * A 1 * A 2 * A 3) * Polynomial.X ^ 4 +
              Polynomial.C (A 0 * A 1 * A 2 * B 3 + A 0 * A 1 * B 2 * A 3 +
                A 0 * B 1 * A 2 * A 3 + B 0 * A 1 * A 2 * A 3) * Polynomial.X ^ 3 +
              Polynomial.C (A 0 * A 1 * B 2 * B 3 + A 0 * B 1 * A 2 * B 3 +
                A 0 * B 1 * B 2 * A 3 + B 0 * A 1 * A 2 * B 3 +
                B 0 * A 1 * B 2 * A 3 + B 0 * B 1 * A 2 * A 3) * Polynomial.X ^ 2 +
              Polynomial.C (A 0 * B 1 * B 2 * B 3 + B 0 * A 1 * B 2 * B 3 +
                B 0 * B 1 * A 2 * B 3 + B 0 * B 1 * B 2 * A 3) * Polynomial.X +
              Polynomial.C (B 0 * B 1 * B 2 * B 3) := by
            simp only [map_add, map_mul]; ring
          rw [hexp]
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
            Polynomial.coeff_C]
          simp
        rw [h4, Fin.prod_univ_four]; dsimp only [A]; ring
      have hc4_eq : (mkPolyG m').coeff 4 = α ^ 4 * eval (tauUp R b η m') G := by
        rw [eval_eq', Finset.mul_sum]
        simp only [mkPolyG, Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [← map_prod, ← map_mul, Polynomial.coeff_C_mul, hfactor s hs]
        have hpart : (∏ v : Vertex 4, tauUp R b η m' v ^ s v) =
            (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3), tauUp R b η m' v ^ s v) *
            (∏ q : Fin 4, tauUp R b η m' (lagW3 q) ^ s (lagW3 q)) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Vertex 4 ↦ Cube.weight v ≠ 3)]
          congr 1
          have hset : Finset.univ.filter (fun v : Vertex 4 ↦ ¬ Cube.weight v ≠ 3) =
              Finset.univ.image lagW3 := by decide
          rw [hset, Finset.prod_image (fun a _ b _ h ↦ lagW3_injective h)]
        rw [hpart]; ring
      rw [hc4_eq] at hc4
      exact mul_ne_zero (pow_ne_zero 4 hαx) hGm hc4
    refine ⟨0, (mkPolyG i).roots.toFinset ∪ (mkPolyG j).roots.toFinset, fun t htB ht_good ↦ ?_⟩
    obtain ⟨hcr, hinf0, hlt1, hdiff1⟩ := hpole_exp t ht_good
    let v_t (m' : Fin 5) : Vertex 4 → K := fun v ↦
      tauUp R b η m' v +
        if Cube.weight v = 3 then
          -(eval (lowEta η (missCoord (Fin.insertNth m' true v))) Dr /
            (α * (α * t + poleCForm R x_pole (missCoord (Fin.insertNth m' true v)) η)))
        else 0
    have hd_c0 (m' : Fin 5) (v : Vertex 4) :
        PowerSeries.coeff 0 (poleUpSer (polePath R x_pole (ηt t))
          (fun m ↦ divX (eval₂ PowerSeries.C (linSer (poleZ x_pole) (lowEta (ηt t) m)) (pderiv top4V R)))
          (fun m ↦ divX (eval₂ PowerSeries.C (linSer (poleZ x_pole) (lowEta (ηt t) m)) (killVarBT top4V R)))
          m' v - PowerSeries.C (U v)) = 0 := by
      rw [hlt1 m' v 0 (by omega), hinf0 m' v]
    have hd_c1 (m' : Fin 5) :
        (fun v ↦ PowerSeries.coeff 1 (poleUpSer (polePath R x_pole (ηt t))
          (fun m ↦ divX (eval₂ PowerSeries.C (linSer (poleZ x_pole) (lowEta (ηt t) m)) (pderiv top4V R)))
          (fun m ↦ divX (eval₂ PowerSeries.C (linSer (poleZ x_pole) (lowEta (ηt t) m)) (killVarBT top4V R)))
          m' v - PowerSeries.C (U v))) = v_t m' := by
      funext v
      have h1 := hdiff1 m' v
      have hinf1 := congrFun (hinf_tau η m') v
      dsimp only [v_t]; linear_combination h1 + hinf1
    have hcka := congrArg (PowerSeries.coeff (k + a_ord)) hcr
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hcka
    have hH_low (m' : Fin 5) := coeff_eval₂_PS_of_minOrder hk_lt (hd_c0 m')
    have hL_low (m' : Fin 5) := coeff_eval₂_PS_of_minOrder ha_lt (hd_c0 m')
    let s_vec (m' : Fin 5) (v : Vertex 4) : PowerSeries K :=
      poleUpSer (polePath R x_pole (ηt t))
        (fun m ↦ divX (eval₂ PowerSeries.C (linSer (poleZ x_pole) (lowEta (ηt t) m)) (pderiv top4V R)))
        (fun m ↦ divX (eval₂ PowerSeries.C (linSer (poleZ x_pole) (lowEta (ηt t) m)) (killVarBT top4V R)))
        m' v - PowerSeries.C (U v)
    have hsum_ka (m1 m2 : Fin 5) :
        ∑ p ∈ Finset.antidiagonal (k + a_ord),
          PowerSeries.coeff p.1 (eval₂ PowerSeries.C (s_vec m1) (shiftPolyBT U (topAt c R))) *
          PowerSeries.coeff p.2 (eval₂ PowerSeries.C (s_vec m2) (shiftPolyBT U (pderiv top4V R))) =
        eval (v_t m1) H * eval (v_t m2) L := by
      rw [Finset.sum_eq_single (k, a_ord)]
      · rw [(hH_low m1).2, (hL_low m2).2, hd_c1 m1, hd_c1 m2]
      · intro p hp hne
        have hadd := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 < k
        · rw [(hH_low m1).1 p.1 hp1, zero_mul]
        · have hp2 : p.2 < a_ord := by
            by_contra hge; exact hne (Prod.ext (by omega) (by omega))
          rw [(hL_low m2).1 p.2 hp2, mul_zero]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : k + a_ord = k + a_ord)) hnot
    -- Extract `eval (v_t i) H * eval (v_t j) L = eval (v_t j) H * eval (v_t i) L`!
    have hev_HL : eval (v_t i) H * eval (v_t j) L = eval (v_t j) H * eval (v_t i) L := by
      have h1 := hsum_ka i j
      have h2 := hsum_ka j i
      rw [h1, h2] at hcka; exact hcka
    have hGvi_ne : eval (v_t i) G ≠ 0 := by
      intro h0
      have hpe := hPG_eval i t ht_good
      dsimp only at hpe; change (mkPolyG i).eval t = _ * eval (v_t i) G at hpe
      rw [h0, mul_zero] at hpe
      exact htB (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (hPG_ne i hGi)).mpr hpe)))
    have hGvj_ne : eval (v_t j) G ≠ 0 := by
      intro h0
      have hpe := hPG_eval j t ht_good
      dsimp only at hpe; change (mkPolyG j).eval t = _ * eval (v_t j) G at hpe
      rw [h0, mul_zero] at hpe
      exact htB (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (hPG_ne j hGj)).mpr hpe)))
    have hΛ_eq : eval (v_t i) Λ = eval (v_t j) Λ := by
      rcases hHL with ⟨hH_eq, hL_eq⟩ | ⟨hH_eq, hL_eq⟩
      · rw [hH_eq, hL_eq] at hev_HL
        simp only [map_mul, eval_C] at hev_HL
        have hmul : (eval (v_t i) G * eval (v_t j) G * (αH * αL)) * (eval (v_t j) Λ - eval (v_t i) Λ) = 0 := by
          linear_combination hev_HL
        have hnz := mul_ne_zero (mul_ne_zero hGvi_ne hGvj_ne) (mul_ne_zero hαH hαL)
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hnz)).symm
      · rw [hH_eq, hL_eq] at hev_HL
        simp only [map_mul, eval_C] at hev_HL
        have hmul : (eval (v_t i) G * eval (v_t j) G * (αH * αL)) * (eval (v_t i) Λ - eval (v_t j) Λ) = 0 := by
          linear_combination hev_HL
        have hnz := mul_ne_zero (mul_ne_zero hGvi_ne hGvj_ne) (mul_ne_zero hαH hαL)
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hnz)
    -- Expand `eval (v_t m') Λ = eval (tauUp R b η m') Λ - α⁻¹ * ∑ q, g q * Dr / (α*t + c)`!
    have hΛ_exp (m' : Fin 5) :
        eval (v_t m') Λ = eval (tauUp R b η m') Λ -
          α⁻¹ * ∑ q : Fin 4, g q * eval (lowEta η (m'.succAbove q)) Dr /
            (α * t + poleCForm R x_pole (m'.succAbove q) η) := by
      let δ : Vertex 4 → K := fun v ↦
        if Cube.weight v = 3 then
          -(eval (lowEta η (missCoord (Fin.insertNth m' true v))) Dr /
            (α * (α * t + poleCForm R x_pole (missCoord (Fin.insertNth m' true v)) η)))
        else 0
      have hv_eq : v_t m' = tauUp R b η m' + δ := rfl
      rw [hv_eq, hΛ_add, hΛ_w3_eval δ (fun v hv ↦ by simp [δ, hv])]
      rw [sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hw3q : Cube.weight (lagW3 q) = 3 :=
        (by decide : ∀ q' : Fin 4, Cube.weight (lagW3 q') = 3) q
      have hmiss := missCoord_ins_lagW3_s14 m' q
      dsimp only [δ]; rw [ite_eq_left hw3q, hmiss]
      have hden := ht_good (m'.succAbove q)
      field_simp [hαx, hden]
    rw [hΛ_exp i, hΛ_exp j, hΛ_ij η] at hΛ_eq
    have hcancel : α⁻¹ *
        (∑ q : Fin 4, g q * eval (lowEta η (i.succAbove q)) Dr / (α * t + poleCForm R x_pole (i.succAbove q) η) -
         ∑ q : Fin 4, g q * eval (lowEta η (j.succAbove q)) Dr / (α * t + poleCForm R x_pole (j.succAbove q) η)) = 0 := by
      linear_combination -hΛ_eq
    rw [zero_add]
    exact (mul_eq_zero.mp hcancel).resolve_left (inv_ne_zero hαx)
  · -- **`3 ≤ r`:** `2 ≤ r - 1`, so `coeff (k + a_ord + r - 2)` isolates the partial fractions with `B = ∅`!
    set d_i : Fin 5 → Vertex 4 → PowerSeries K := fun m' v ↦
      infUpSer R x (etaSer η) m' 0 v - PowerSeries.C (U v)
    set C_inf : K :=
      PowerSeries.coeff (k + a_ord + (r - 1) - 1)
        (eval₂ PowerSeries.C (d_i i) (shiftPolyBT U (topAt c R)) *
          eval₂ PowerSeries.C (d_i j) (shiftPolyBT U (pderiv top4V R))) -
      PowerSeries.coeff (k + a_ord + (r - 1) - 1)
        (eval₂ PowerSeries.C (d_i j) (shiftPolyBT U (topAt c R)) *
          eval₂ PowerSeries.C (d_i i) (shiftPolyBT U (pderiv top4V R)))
    -- Sign factor `σ` from `hHL`:
    let σ : K := if H = G * C αH ∧ L = G * (C αL * Λ) then -(αH * αL) else αH * αL
    have hσ_ne : σ ≠ 0 := by
      dsimp only [σ]; split_ifs
      · exact neg_ne_zero.mpr (mul_ne_zero hαH hαL)
      · exact mul_ne_zero hαH hαL
    have hW_pderiv (m' : Fin 5) (q : Fin 4) :
        eval (tauUp R b η m') (L * pderiv (lagW3 q) H - H * pderiv (lagW3 q) L) =
          σ * (eval (tauUp R b η m') G) ^ 2 * g q := by
      have hcase (h1 : H = G * C αH ∧ L = G * (C αL * Λ)) :
          eval (tauUp R b η m') (L * pderiv (lagW3 q) H - H * pderiv (lagW3 q) L) =
            -(αH * αL) * (eval (tauUp R b η m') G) ^ 2 * g q := by
        rw [h1.1, h1.2, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, pderiv_C, pderiv_C,
          hΛ_w3 q]
        simp only [smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, map_sub, map_add, map_mul, eval_C]
        ring
      have hcase2 (h2 : H = G * (C αH * Λ) ∧ L = G * C αL) :
          eval (tauUp R b η m') (L * pderiv (lagW3 q) H - H * pderiv (lagW3 q) L) =
            (αH * αL) * (eval (tauUp R b η m') G) ^ 2 * g q := by
        rw [h2.1, h2.2, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, pderiv_C, pderiv_C,
          hΛ_w3 q]
        simp only [smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, map_sub, map_add, map_mul, eval_C]
        ring
      dsimp only [σ]; split_ifs with h1
      · exact hcase h1
      · exact hcase2 (hHL.resolve_left h1)
    have hratio_ij (m1 m2 : Fin 5) (hΛ_m : eval (tauUp R b η m1) Λ = eval (tauUp R b η m2) Λ) (q : Fin 4) :
        eval (tauUp R b η m2) L * eval (tauUp R b η m1) (pderiv (lagW3 q) H) -
        eval (tauUp R b η m2) H * eval (tauUp R b η m1) (pderiv (lagW3 q) L) =
          σ * eval (tauUp R b η m1) G * eval (tauUp R b η m2) G * g q := by
      have hcase1 (h1 : H = G * C αH ∧ L = G * (C αL * Λ)) :
          eval (tauUp R b η m2) L * eval (tauUp R b η m1) (pderiv (lagW3 q) H) -
          eval (tauUp R b η m2) H * eval (tauUp R b η m1) (pderiv (lagW3 q) L) =
            -(αH * αL) * eval (tauUp R b η m1) G * eval (tauUp R b η m2) G * g q := by
        rw [h1.1, h1.2, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, pderiv_C, pderiv_C, hΛ_w3 q]
        simp only [smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, map_add, map_mul, eval_C]
        rw [hΛ_m]; ring
      have hcase2 (h2 : H = G * (C αH * Λ) ∧ L = G * C αL) :
          eval (tauUp R b η m2) L * eval (tauUp R b η m1) (pderiv (lagW3 q) H) -
          eval (tauUp R b η m2) H * eval (tauUp R b η m1) (pderiv (lagW3 q) L) =
            (αH * αL) * eval (tauUp R b η m1) G * eval (tauUp R b η m2) G * g q := by
        rw [h2.1, h2.2, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, pderiv_C, pderiv_C, hΛ_w3 q]
        simp only [smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, map_add, map_mul, eval_C]
        rw [hΛ_m]; ring
      dsimp only [σ]; split_ifs with h1
      · exact hcase1 h1
      · exact hcase2 (hHL.resolve_left h1)
    set denom_c : K := -(α⁻¹ * (σ * eval (tauUp R b η i) G * eval (tauUp R b η j) G))
    have hdenom_ne : denom_c ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hαx) (mul_ne_zero (mul_ne_zero hσ_ne hGi) hGj))
    refine ⟨C_inf / denom_c, ∅, fun t _ ht_good ↦ ?_⟩
    obtain ⟨hcr, hinf0, hlt_r1, hdiff_r1⟩ := hpole_exp t ht_good
    set d_p : Fin 5 → Vertex 4 → PowerSeries K := fun m' v ↦
      poleUpSer (polePath R x_pole (ηt t))
        (fun m ↦ divX (eval₂ PowerSeries.C (linSer (poleZ x_pole) (lowEta (ηt t) m)) (pderiv top4V R)))
        (fun m ↦ divX (eval₂ PowerSeries.C (linSer (poleZ x_pole) (lowEta (ηt t) m)) (killVarBT top4V R)))
        m' v - PowerSeries.C (U v)
    have hdp0 (m' : Fin 5) (v : Vertex 4) : PowerSeries.coeff 0 (d_p m' v) = 0 := by
      rw [hlt_r1 m' v 0 (by omega), hinf0 m' v]
    have hdp1 (m' : Fin 5) : (fun v ↦ PowerSeries.coeff 1 (d_p m' v)) = tauUp R b η m' := by
      funext v; rw [hlt_r1 m' v 1 (by omega)]; exact congrFun (hinf_tau η m') v
    have hsum_w3 (m' : Fin 5) (F : MvPolynomial (Vertex 4) K) :
        ∑ v : Vertex 4, eval (tauUp R b η m') (pderiv v F) *
          (PowerSeries.coeff (r - 1) (d_p m' v) - PowerSeries.coeff (r - 1) (d_i m' v)) =
        -(α⁻¹ * ∑ q : Fin 4, eval (tauUp R b η m') (pderiv (lagW3 q) F) *
          eval (lowEta η (m'.succAbove q)) Dr / (α * t + poleCForm R x_pole (m'.succAbove q) η)) := by
      have hfilt :
          ∑ v : Vertex 4, eval (tauUp R b η m') (pderiv v F) *
            (PowerSeries.coeff (r - 1) (d_p m' v) - PowerSeries.coeff (r - 1) (d_i m' v)) =
          ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3),
            eval (tauUp R b η m') (pderiv v F) *
              (-(eval (lowEta η (missCoord (Fin.insertNth m' true v))) Dr /
                (α * (α * t + poleCForm R x_pole (missCoord (Fin.insertNth m' true v)) η)))) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ ↦ ?_
        dsimp only [α, x_pole, Dr]; rw [hdiff_r1 m' v]; split_ifs <;> simp
      rw [hfilt]
      have hset : Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3) = Finset.univ.image lagW3 := by decide
      rw [hset, Finset.sum_image (fun a _ b _ h ↦ lagW3_injective h), Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [missCoord_ins_lagW3_s14 m' q]
      have hden := ht_good (m'.succAbove q)
      field_simp [hαx, hden]
    have hprod_diff (m1 m2 : Fin 5) :
        PowerSeries.coeff (k + a_ord + (r - 1) - 1)
          (eval₂ PowerSeries.C (d_p m1) (shiftPolyBT U (topAt c R)) *
            eval₂ PowerSeries.C (d_p m2) (shiftPolyBT U (pderiv top4V R))) -
        PowerSeries.coeff (k + a_ord + (r - 1) - 1)
          (eval₂ PowerSeries.C (d_i m1) (shiftPolyBT U (topAt c R)) *
            eval₂ PowerSeries.C (d_i m2) (shiftPolyBT U (pderiv top4V R))) =
        -(α⁻¹ * (
          (∑ q : Fin 4, eval (tauUp R b η m1) (pderiv (lagW3 q) H) *
            eval (lowEta η (m1.succAbove q)) Dr / (α * t + poleCForm R x_pole (m1.succAbove q) η)) *
            eval (tauUp R b η m2) L +
          eval (tauUp R b η m1) H *
          (∑ q : Fin 4, eval (tauUp R b η m2) (pderiv (lagW3 q) L) *
            eval (lowEta η (m2.succAbove q)) Dr / (α * t + poleCForm R x_pole (m2.succAbove q) η)))) := by
      have hr1_2 : 2 ≤ r - 1 := by omega
      obtain ⟨hH_lt, hH_top_d⟩ := coeff_eval₂_PS_diff_minOrder (shiftPolyBT U (topAt c R)) hk1 hr1_2 hk_lt
        (hdp0 m1) (hinf0 m1) (hlt_r1 m1)
      obtain ⟨hL_lt, hL_top_d⟩ := coeff_eval₂_PS_diff_minOrder (shiftPolyBT U (pderiv top4V R)) ha1 hr1_2 ha_lt
        (hdp0 m2) (hinf0 m2) (hlt_r1 m2)
      obtain ⟨hHp_low, hHp_k⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hdp0 m1)
      obtain ⟨hHi_low, hHi_k⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hinf0 m1)
      obtain ⟨hLp_low, hLp_a⟩ := coeff_eval₂_PS_of_minOrder ha_lt (hdp0 m2)
      obtain ⟨hLi_low, hLi_a⟩ := coeff_eval₂_PS_of_minOrder ha_lt (hinf0 m2)
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
      have hpair_mem1 : (k + (r - 1) - 1, a_ord) ∈ Finset.antidiagonal (k + a_ord + (r - 1) - 1) :=
        Finset.mem_antidiagonal.mpr (by omega)
      have hpair_mem2 : (k, a_ord + (r - 1) - 1) ∈ Finset.antidiagonal (k + a_ord + (r - 1) - 1) :=
        Finset.mem_antidiagonal.mpr (by omega)
      have hpair_ne : (k + (r - 1) - 1, a_ord) ≠ (k, a_ord + (r - 1) - 1) := fun h ↦ by
        have := congrArg Prod.fst h; dsimp only at this; omega
      have hsub_pair : ({(k + (r - 1) - 1, a_ord), (k, a_ord + (r - 1) - 1)} : Finset (ℕ × ℕ)) ⊆
          Finset.antidiagonal (k + a_ord + (r - 1) - 1) := by
        intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp
        · exact hpair_mem1
        · rw [Finset.mem_singleton.mp hp]; exact hpair_mem2
      rw [← Finset.sum_sdiff hsub_pair]
      have hsdiff0 : ∑ p ∈ Finset.antidiagonal (k + a_ord + (r - 1) - 1) \
            {(k + (r - 1) - 1, a_ord), (k, a_ord + (r - 1) - 1)},
          (PowerSeries.coeff p.1 (eval₂ PowerSeries.C (d_p m1) (shiftPolyBT U (topAt c R))) *
              PowerSeries.coeff p.2 (eval₂ PowerSeries.C (d_p m2) (shiftPolyBT U (pderiv top4V R))) -
            PowerSeries.coeff p.1 (eval₂ PowerSeries.C (d_i m1) (shiftPolyBT U (topAt c R))) *
              PowerSeries.coeff p.2 (eval₂ PowerSeries.C (d_i m2) (shiftPolyBT U (pderiv top4V R)))) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        rcases p with ⟨p₁, p₂⟩; dsimp only at hp ⊢
        by_cases hp1 : p₁ < k
        · rw [hHp_low p₁ hp1, hHi_low p₁ hp1, zero_mul, zero_mul, sub_self]
        · by_cases hp2 : p₂ < a_ord
          · rw [hLp_low p₂ hp2, hLi_low p₂ hp2, mul_zero, mul_zero, sub_self]
          · have hp1_lt : p₁ < k + (r - 1) - 1 := by
              by_contra hge; exact hp.2.1 (Prod.ext (by omega) (by omega))
            have hp2_lt : p₂ < a_ord + (r - 1) - 1 := by
              by_contra hge; exact hp.2.2 (Prod.ext (by omega) (by omega))
            rw [hH_lt p₁ hp1_lt, hL_lt p₂ hp2_lt, sub_self]
      rw [hsdiff0, zero_add, Finset.sum_pair hpair_ne, hLp_a, hLi_a, hHp_k, hHi_k,
        hdp1 m1, hdp1 m2, hinf_tau η m1, hinf_tau η m2, ← sub_mul, ← mul_sub,
        hH_top_d, hL_top_d, hinf_tau η m1, hinf_tau η m2, hsum_w3 m1 H, hsum_w3 m2 L]
      ring
    have hcr_c := congrArg (PowerSeries.coeff (k + a_ord + (r - 1) - 1)) hcr
    have hd1 := hprod_diff i j
    have hd2 := hprod_diff j i
    have hcomb : -C_inf =
        -(α⁻¹ * (
          (∑ q : Fin 4, (eval (tauUp R b η j) L * eval (tauUp R b η i) (pderiv (lagW3 q) H) -
              eval (tauUp R b η j) H * eval (tauUp R b η i) (pderiv (lagW3 q) L)) *
            eval (lowEta η (i.succAbove q)) Dr / (α * t + poleCForm R x_pole (i.succAbove q) η)) -
          (∑ q : Fin 4, (eval (tauUp R b η i) L * eval (tauUp R b η j) (pderiv (lagW3 q) H) -
              eval (tauUp R b η i) H * eval (tauUp R b η j) (pderiv (lagW3 q) L)) *
            eval (lowEta η (j.succAbove q)) Dr / (α * t + poleCForm R x_pole (j.succAbove q) η)))) := by
      have hrew (m1 m2 : Fin 5) :
          (∑ q : Fin 4, eval (tauUp R b η m1) (pderiv (lagW3 q) H) *
            eval (lowEta η (m1.succAbove q)) Dr / (α * t + poleCForm R x_pole (m1.succAbove q) η)) *
            eval (tauUp R b η m2) L -
          eval (tauUp R b η m2) H *
          (∑ q : Fin 4, eval (tauUp R b η m1) (pderiv (lagW3 q) L) *
            eval (lowEta η (m1.succAbove q)) Dr / (α * t + poleCForm R x_pole (m1.succAbove q) η)) =
          ∑ q : Fin 4, (eval (tauUp R b η m2) L * eval (tauUp R b η m1) (pderiv (lagW3 q) H) -
              eval (tauUp R b η m2) H * eval (tauUp R b η m1) (pderiv (lagW3 q) L)) *
            eval (lowEta η (m1.succAbove q)) Dr / (α * t + poleCForm R x_pole (m1.succAbove q) η) := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ by ring
      have hsub := congrArg₂ (· - ·) hd1 hd2
      dsimp only [C_inf]
      linear_combination hsub - hcr_c - α⁻¹ * (hrew i j - hrew j i)
    have hS_i :
        ∑ q : Fin 4, (eval (tauUp R b η j) L * eval (tauUp R b η i) (pderiv (lagW3 q) H) -
            eval (tauUp R b η j) H * eval (tauUp R b η i) (pderiv (lagW3 q) L)) *
          eval (lowEta η (i.succAbove q)) Dr / (α * t + poleCForm R x_pole (i.succAbove q) η) =
        (σ * eval (tauUp R b η i) G * eval (tauUp R b η j) G) *
          ∑ q : Fin 4, g q * eval (lowEta η (i.succAbove q)) Dr /
            (α * t + poleCForm R x_pole (i.succAbove q) η) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hratio_ij i j (hΛ_ij η) q]; ring
    have hS_j :
        ∑ q : Fin 4, (eval (tauUp R b η i) L * eval (tauUp R b η j) (pderiv (lagW3 q) H) -
            eval (tauUp R b η i) H * eval (tauUp R b η j) (pderiv (lagW3 q) L)) *
          eval (lowEta η (j.succAbove q)) Dr / (α * t + poleCForm R x_pole (j.succAbove q) η) =
        (σ * eval (tauUp R b η i) G * eval (tauUp R b η j) G) *
          ∑ q : Fin 4, g q * eval (lowEta η (j.succAbove q)) Dr /
            (α * t + poleCForm R x_pole (j.succAbove q) η) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hratio_ij j i (hΛ_ij η).symm q]; ring
    rw [hS_i, hS_j] at hcomb
    have hfac : denom_c *
        (C_inf / denom_c +
          ∑ q : Fin 4, g q * eval (lowEta η (i.succAbove q)) Dr /
            (α * t + poleCForm R x_pole (i.succAbove q) η) -
          ∑ q : Fin 4, g q * eval (lowEta η (j.succAbove q)) Dr /
            (α * t + poleCForm R x_pole (j.succAbove q) η)) = 0 := by
      rw [mul_sub, mul_add, mul_div_cancel₀ _ hdenom_ne]
      dsimp only [denom_c]
      linear_combination -hcomb
    exact (mul_eq_zero.mp hfac).resolve_left hdenom_ne

/-- **Exact Residue Elimination on `{0, 2, 3}` (`false_of_poleC_023_residue`):**
combining `polePath` eq. (5.1) on `(3, 4)` and `(0, 3)` with `hW2Q_sum : ∑ q, p_{singV q} ≠ 0`
and `hTR3 : ∀ v, v 3 = true → Dr.degreeOf v = 0` yields `False` via `false_of_dr_two_coords_vanish_r_ge_2`! -/
theorem false_of_poleC_023_residue [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hW2Q_sum : ∑ q : Fin 4,
      eval (poleZ (xShift0 (complementPoly Q) x 0))
        (pderiv (singV q) (pderiv top4V (complementPoly Q))) ≠ 0)
    {r : ℕ} (hr2 : 2 ≤ r)
    (hr_eq : r = globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1)
    (hDr_ne : homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc (complementPoly Q))) ≠ 0)
    {g : Fin 4 → K} (hg0 : g 0 ≠ 0) (hg1 : g 1 = 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hTR3 : ∀ v : Vertex 4, v 3 = true →
      (homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc (complementPoly Q)))).degreeOf v = 0)
    {P_eta : MvPolynomial (Vertex 5) K} (hP_eta_ne : P_eta ≠ 0)
    (hpole34 : ∀ η : Vertex 5 → K, eval η P_eta ≠ 0 →
      ∃ K_c : K, ∃ B : Finset K,
        ∀ t : K, t ∉ B →
          (∀ m : Fin 5, eval (midTriple x) (allDegAlpha (complementPoly Q)) * t +
            poleCForm (complementPoly Q) (xShift0 (complementPoly Q) x 0) m η ≠ 0) →
          K_c +
            g 3 * eval (lowEta η 4) (homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc (complementPoly Q)))) /
              (eval (midTriple x) (allDegAlpha (complementPoly Q)) * t +
                poleCForm (complementPoly Q) (xShift0 (complementPoly Q) x 0) 4 η) -
            g 3 * eval (lowEta η 3) (homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc (complementPoly Q)))) /
              (eval (midTriple x) (allDegAlpha (complementPoly Q)) * t +
                poleCForm (complementPoly Q) (xShift0 (complementPoly Q) x 0) 3 η) = 0)
    (hpole03 : ∀ η : Vertex 5 → K, eval η P_eta ≠ 0 →
      ∃ K_c : K, ∃ B : Finset K,
        ∀ t : K, t ∉ B →
          (∀ m : Fin 5, eval (midTriple x) (allDegAlpha (complementPoly Q)) * t +
            poleCForm (complementPoly Q) (xShift0 (complementPoly Q) x 0) m η ≠ 0) →
          K_c +
            (g 0 * eval (lowEta η 1) (homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc (complementPoly Q)))) /
              (eval (midTriple x) (allDegAlpha (complementPoly Q)) * t +
                poleCForm (complementPoly Q) (xShift0 (complementPoly Q) x 0) 1 η) +
             g 2 * eval (lowEta η 3) (homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc (complementPoly Q)))) /
              (eval (midTriple x) (allDegAlpha (complementPoly Q)) * t +
                poleCForm (complementPoly Q) (xShift0 (complementPoly Q) x 0) 3 η)) -
            (g 0 * eval (lowEta η 0) (homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc (complementPoly Q)))) /
              (eval (midTriple x) (allDegAlpha (complementPoly Q)) * t +
                poleCForm (complementPoly Q) (xShift0 (complementPoly Q) x 0) 0 η) +
             g 2 * eval (lowEta η 2) (homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc (complementPoly Q)))) /
              (eval (midTriple x) (allDegAlpha (complementPoly Q)) * t +
                poleCForm (complementPoly Q) (xShift0 (complementPoly Q) x 0) 2 η)) = 0) :
    False := by
  classical
  set R := complementPoly Q
  set x_pole := xShift0 R x 0
  set α := eval (midTriple x) (allDegAlpha R)
  set Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hDr_ne : Dr ≠ 0 := hDr_ne
  have hDr_top : Dr.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r top4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero _ (botTopDisc_deg_bot_top hCR.multiAffine).2))
  -- Express `poleCForm R x_pole m η` as `eval η (cPoly m)`!
  let p_val (v : Vertex 4) : K := eval (poleZ x_pole) (pderiv v (pderiv top4V R))
  let cPoly (m : Fin 5) : MvPolynomial (Vertex 5) K :=
    ∑ v ∈ Finset.univ.erase bot4V, C (p_val v) * lowEtaPoly_s14 m v
  have hcPoly_ev (m : Fin 5) (η : Vertex 5 → K) : eval η (cPoly m) = poleCForm R x_pole m η := by
    simp only [cPoly, poleCForm, p_val, map_sum, map_mul, eval_C, eval_lowEtaPoly_s14]
  -- Helper: if `F : MvPolynomial (Vertex 5) K` vanishes on `{η | eval η Z ≠ 0}` (`Z ≠ 0`), then `F = 0`!
  have hvan_open (F Z : MvPolynomial (Vertex 5) K) (hZ : Z ≠ 0)
      (hF : ∀ η : Vertex 5 → K, eval η Z ≠ 0 → eval η F = 0) : F = 0 := by
    have hFZ : F * Z = 0 := MvPolynomial.funext fun η ↦ by
      rw [map_mul, map_zero]
      by_cases h0 : eval η Z = 0
      · rw [h0, mul_zero]
      · rw [hF η h0, zero_mul]
    exact (mul_eq_zero.mp hFZ).resolve_right hZ
  -- Helper: `aeval (lowEtaPoly_s14 m) Dr ≠ 0`!
  have hDr_low_ne (m : Fin 5) : aeval (lowEtaPoly_s14 (K := K) m) Dr ≠ 0 := by
    intro h0; apply hDr_ne
    refine MvPolynomial.funext fun w ↦ ?_
    let η : Vertex 5 → K := fun u ↦ w (Fin.removeNth m u)
    have hev := congrArg (MvPolynomial.eval η) h0
    rw [map_zero, eval_aeval_s14] at hev
    have hag : eval (fun v ↦ eval η (lowEtaPoly_s14 m v)) Dr = eval w Dr := by
      rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
      congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hvt : v = top4V
      · subst hvt
        have h0' : s top4V = 0 := Nat.eq_zero_of_le_zero (hDr_top ▸ MvPolynomial.monomial_le_degreeOf top4V hs)
        rw [h0', pow_zero, pow_zero]
      · rw [eval_lowEtaPoly_s14]; dsimp only [lowEta, η]
        rw [ite_eq_right hvt, Fin.removeNth_insertNth]
    rwa [hag] at hev
  -- Helper: if `cPoly m₁ = cPoly m₂`, extract `p_val` constraints on weight-1 vertices `singV q`!
  have hcoeff_cPoly (m : Fin 5) (u : Vertex 5) :
      (cPoly m).coeff (Finsupp.single u 1) =
        if u m = false ∧ Fin.removeNth m u ≠ bot4V ∧ Fin.removeNth m u ≠ top4V then
          p_val (Fin.removeNth m u) else 0 := by
    rw [MvPolynomial.coeff_sum]
    by_cases hu : u m = false ∧ Fin.removeNth m u ≠ bot4V ∧ Fin.removeNth m u ≠ top4V
    · rw [ite_eq_left hu]
      rw [Finset.sum_eq_single (Fin.removeNth m u)]
      · have hins : Fin.insertNth m false (Fin.removeNth m u) = u := by
          funext i
          by_cases hi : i = m
          · subst hi; rw [Fin.insertNth_apply_same, hu.1]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
            rw [Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
        dsimp only [lowEtaPoly_s14]
        rw [ite_eq_right hu.2.2, hins, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_left rfl, mul_one]
      · intro v _ hv
        dsimp only [lowEtaPoly_s14]
        by_cases hvt : v = top4V
        · simp [hvt]
        · rw [ite_eq_right hvt]
          have hne : Fin.insertNth m false v ≠ u := fun h ↦ hv (by
            rw [← h, Fin.removeNth_insertNth])
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
            ite_eq_right (fun h ↦ hne (Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) h)), mul_zero]
      · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hu.2.1, Finset.mem_univ _⟩) hnot
    · rw [ite_eq_right hu]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      dsimp only [lowEtaPoly_s14]
      by_cases hvt : v = top4V
      · simp [hvt]
      · rw [ite_eq_right hvt]
        have hne : Fin.insertNth m false v ≠ u := fun h ↦ hu ⟨by
          rw [← h, Fin.insertNth_apply_same], by
          rw [← h, Fin.removeNth_insertNth]; exact Finset.ne_of_mem_erase hv, by
          rw [← h, Fin.removeNth_insertNth]; exact hvt⟩
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          ite_eq_right (fun h ↦ hne (Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) h)), mul_zero]
  -- Step 1: Prove `cPoly 3 = cPoly 4` from `(3, 4)`!
  have hc34 : cPoly 3 = cPoly 4 := by
    by_contra hne
    have hZ : P_eta * (cPoly 3 - cPoly 4) ≠ 0 := mul_ne_zero hP_eta_ne (sub_ne_zero.mpr hne)
    have hDr3_0 : aeval (lowEtaPoly_s14 (K := K) 3) Dr = 0 := by
      refine hvan_open _ _ hZ fun η hη ↦ ?_
      rw [map_mul, map_sub, hcPoly_ev, hcPoly_ev] at hη
      obtain ⟨hηP, hη34⟩ := mul_ne_zero_iff.mp hη
      have h34_ne : poleCForm R x_pole 3 η ≠ poleCForm R x_pole 4 η := sub_ne_zero.mp hη34
      obtain ⟨K_c, B, hvan⟩ := hpole34 η hηP
      -- Apply `partialFrac_sum_res_eq_zero` to `S = {3, 4}` at `c₀ = poleCForm R x_pole 3 η`!
      let res : Fin 5 → K := fun m ↦
        if m = 4 then g 3 * eval (lowEta η 4) Dr
        else if m = 3 then -(g 3 * eval (lowEta η 3) Dr) else 0
      let B_ext : Finset K := B ∪ Finset.univ.image (fun m : Fin 5 ↦ -(poleCForm R x_pole m η / α))
      have hres := partialFrac_sum_res_eq_zero hαx (S := ({3, 4} : Finset (Fin 5))) (res := res)
        (c_val := fun m ↦ poleCForm R x_pole m η) (K_c := K_c) (B := B_ext)
        (fun t htB _ ↦ by
          have htB0 : t ∉ B := fun h ↦ htB (Finset.mem_union_left _ h)
          have htm (m : Fin 5) : α * t + poleCForm R x_pole m η ≠ 0 := fun h0 ↦ htB
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, by
              apply mul_left_cancel₀ hαx; rw [mul_neg, mul_div_cancel₀ _ hαx]; linear_combination -h0⟩))
          have h0 := hvan t htB0 htm
          have hsum34 : ∑ m ∈ ({3, 4} : Finset (Fin 5)), res m / (α * t + poleCForm R x_pole m η) =
              g 3 * eval (lowEta η 4) Dr / (α * t + poleCForm R x_pole 4 η) -
              g 3 * eval (lowEta η 3) Dr / (α * t + poleCForm R x_pole 3 η) := by
            rw [Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4)]
            dsimp only [res]; simp [neg_div, sub_eq_add_neg, add_comm]
          rw [hsum34]; linear_combination h0)
        (poleCForm R x_pole 3 η)
      have hfilt : ({3, 4} : Finset (Fin 5)).filter (fun m ↦ poleCForm R x_pole m η = poleCForm R x_pole 3 η) = {3} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hm⟩
          · rfl
          · exact absurd hm.symm h34_ne
        · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
      rw [hfilt, Finset.sum_singleton] at hres
      dsimp only [res] at hres
      have hres3 : -(g 3 * eval (lowEta η 3) Dr) = 0 := by simpa using hres
      have hDr3 : eval (lowEta η 3) Dr = 0 :=
        (mul_eq_zero.mp (neg_eq_zero.mp hres3)).resolve_left hg3
      rw [eval_aeval_s14]
      simpa only [eval_lowEtaPoly_s14] using hDr3
    exact hDr_low_ne 3 hDr3_0
  -- Concrete `cPoly` coefficient evaluations on weight-1 5-cube vertices!
  have hc_eval_eq (m : Fin 5) (u : Vertex 5) (q : Fin 4)
      (h1 : u m = false ∧ Fin.removeNth m u ≠ bot4V ∧ Fin.removeNth m u ≠ top4V)
      (h2 : Fin.removeNth m u = singV q) :
      (cPoly m).coeff (Finsupp.single u 1) = p_val (singV q) := by
    rw [hcoeff_cPoly, ite_eq_left h1, h2]
  have hc_eval_zero (m : Fin 5) (u : Vertex 5) (h1 : u m = true) :
      (cPoly m).coeff (Finsupp.single u 1) = 0 := by
    rw [hcoeff_cPoly, ite_eq_right (fun h ↦ by rw [h.1] at h1; exact Bool.noConfusion h1)]
  -- Step 2: Check `cPoly 0 ≠ cPoly 3` (since `cPoly 3 = cPoly 4 ∧ cPoly 0 = cPoly 3 ⟹ ∀ q, p_val (singV q) = 0`)!
  have hsing_zero_of_c34_c03 (h03 : cPoly 0 = cPoly 3) : False := by
    apply hW2Q_sum
    have hceq (m1 m2 : Fin 5) (heq : cPoly m1 = cPoly m2) (u : Vertex 5) :
        (cPoly m1).coeff (Finsupp.single u 1) = (cPoly m2).coeff (Finsupp.single u 1) :=
      congrArg (fun F : MvPolynomial (Vertex 5) K ↦ F.coeff (Finsupp.single u 1)) heq
    have hp0 : p_val (singV 0) = 0 := by
      have h := hceq 0 3 h03 ![true, false, false, false, false]
      rw [hc_eval_zero 0 _ (by decide), hc_eval_eq 3 _ 0 (by decide) (by decide)] at h
      exact h.symm
    have hp2 : p_val (singV 2) = 0 := by
      have h := hceq 0 3 h03 ![false, false, false, true, false]
      rw [hc_eval_eq 0 _ 2 (by decide) (by decide), hc_eval_zero 3 _ (by decide)] at h
      exact h
    have hp1 : p_val (singV 1) = 0 := by
      have h := hceq 0 3 h03 ![false, false, true, false, false]
      rw [hc_eval_eq 0 _ 1 (by decide) (by decide), hc_eval_eq 3 _ 2 (by decide) (by decide)] at h
      exact h.trans hp2
    have hp3 : p_val (singV 3) = 0 := by
      have h := hceq 3 4 hc34 ![false, false, false, false, true]
      rw [hc_eval_eq 3 _ 3 (by decide) (by decide), hc_eval_zero 4 _ (by decide)] at h
      exact h
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by revert q; decide
    rcases hq with rfl | rfl | rfl | rfl
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
  have hc03 : cPoly 0 ≠ cPoly 3 := hsing_zero_of_c34_c03
  -- Step 3: Check `cPoly 0 = cPoly 2 ∧ cPoly 1 = cPoly 3` also forces `∑ q, p_val (singV q) = 0`!
  have hsing_zero_of_c34_c02_c13 (h02 : cPoly 0 = cPoly 2) (h13 : cPoly 1 = cPoly 3) : False := by
    apply hW2Q_sum
    have hceq (m1 m2 : Fin 5) (heq : cPoly m1 = cPoly m2) (u : Vertex 5) :
        (cPoly m1).coeff (Finsupp.single u 1) = (cPoly m2).coeff (Finsupp.single u 1) :=
      congrArg (fun F : MvPolynomial (Vertex 5) K ↦ F.coeff (Finsupp.single u 1)) heq
    have hp3 : p_val (singV 3) = 0 := by
      have h := hceq 3 4 hc34 ![false, false, false, false, true]
      rw [hc_eval_eq 3 _ 3 (by decide) (by decide), hc_eval_zero 4 _ (by decide)] at h
      exact h
    have hp0 : p_val (singV 0) = 0 := by
      have h := hceq 0 2 h02 ![true, false, false, false, false]
      rw [hc_eval_zero 0 _ (by decide), hc_eval_eq 2 _ 0 (by decide) (by decide)] at h
      exact h.symm
    have hp1 : p_val (singV 1) = 0 := by
      have h := hceq 0 2 h02 ![false, false, true, false, false]
      rw [hc_eval_eq 0 _ 1 (by decide) (by decide), hc_eval_zero 2 _ (by decide)] at h
      exact h
    have hp2 : p_val (singV 2) = 0 := by
      have h := hceq 1 3 h13 ![false, false, false, true, false]
      rw [hc_eval_eq 1 _ 2 (by decide) (by decide), hc_eval_zero 3 _ (by decide)] at h
      exact h
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by revert q; decide
    rcases hq with rfl | rfl | rfl | rfl
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
  -- Step 4: Residue helper on `S03 = {0, 1, 2, 3}` for `hpole03`!
  let S03 : Finset (Fin 5) := {0, 1, 2, 3}
  let res03 (η : Vertex 5 → K) (m : Fin 5) : K :=
    if m = 1 then g 0 * eval (lowEta η 1) Dr
    else if m = 3 then g 2 * eval (lowEta η 3) Dr
    else if m = 0 then -(g 0 * eval (lowEta η 0) Dr)
    else if m = 2 then -(g 2 * eval (lowEta η 2) Dr)
    else 0
  have hres03_eq (η : Vertex 5 → K) (hηP : eval η P_eta ≠ 0) (c₀ : K) :
      ∑ m ∈ S03.filter (fun m ↦ poleCForm R x_pole m η = c₀), res03 η m = 0 := by
    obtain ⟨K_c, B, hvan⟩ := hpole03 η hηP
    let B_ext : Finset K := B ∪ Finset.univ.image (fun m : Fin 5 ↦ -(poleCForm R x_pole m η / α))
    refine partialFrac_sum_res_eq_zero hαx (S := S03) (res := res03 η)
      (c_val := fun m ↦ poleCForm R x_pole m η) (K_c := K_c) (B := B_ext) (fun t htB _ ↦ ?_) c₀
    have htB0 : t ∉ B := fun h ↦ htB (Finset.mem_union_left _ h)
    have htm (m : Fin 5) : α * t + poleCForm R x_pole m η ≠ 0 := fun h0 ↦ htB
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, by
        apply mul_left_cancel₀ hαx; rw [mul_neg, mul_div_cancel₀ _ hαx]; linear_combination -h0⟩))
    have h0 := hvan t htB0 htm
    have hsum : ∑ m ∈ S03, res03 η m / (α * t + poleCForm R x_pole m η) =
        (g 0 * eval (lowEta η 1) Dr / (α * t + poleCForm R x_pole 1 η) +
         g 2 * eval (lowEta η 3) Dr / (α * t + poleCForm R x_pole 3 η)) -
        (g 0 * eval (lowEta η 0) Dr / (α * t + poleCForm R x_pole 0 η) +
         g 2 * eval (lowEta η 2) Dr / (α * t + poleCForm R x_pole 2 η)) := by
      have hS : S03 = insert 0 (insert 1 (insert 2 {3})) := rfl
      rw [hS, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      dsimp only [res03]; simp only [Fin.reduceEq, ite_false, ite_true, neg_div]
      ring
    rw [hsum]; linear_combination h0
  -- Singleton-pole kill helper: if `m₀ ∈ S03` has `cPoly m₀ ≠ cPoly m` for all `m ∈ S03 \ {m₀}`, then `False`!
  have hkill_singleton (m₀ : Fin 5) (hm₀ : m₀ ∈ S03)
      (hsep : ∀ m ∈ S03, m ≠ m₀ → cPoly m₀ ≠ cPoly m) : False := by
    let Z : MvPolynomial (Vertex 5) K :=
      P_eta * ∏ m ∈ S03.erase m₀, (cPoly m₀ - cPoly m)
    have hZ_ne : Z ≠ 0 := by
      refine mul_ne_zero hP_eta_ne (Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_)
      exact sub_ne_zero.mpr (hsep m (Finset.mem_of_mem_erase hm) (Finset.ne_of_mem_erase hm))
    have hDr0 : aeval (lowEtaPoly_s14 (K := K) m₀) Dr = 0 := by
      refine hvan_open _ _ hZ_ne fun η hη ↦ ?_
      rw [map_mul, map_prod] at hη
      obtain ⟨hηP, hηprod⟩ := mul_ne_zero_iff.mp hη
      have hne_m (m : Fin 5) (hm : m ∈ S03) (hne : m ≠ m₀) :
          poleCForm R x_pole m η ≠ poleCForm R x_pole m₀ η := by
        have hmem : m ∈ S03.erase m₀ := Finset.mem_erase.mpr ⟨hne, hm⟩
        have h1 := Finset.prod_ne_zero_iff.mp hηprod m hmem
        rw [map_sub, hcPoly_ev, hcPoly_ev] at h1
        exact (sub_ne_zero.mp h1).symm
      have hres := hres03_eq η hηP (poleCForm R x_pole m₀ η)
      have hfilt : S03.filter (fun m ↦ poleCForm R x_pole m η = poleCForm R x_pole m₀ η) = {m₀} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hm, heq⟩; by_contra hne; exact hne_m m hm hne heq
        · rintro rfl; exact ⟨hm₀, rfl⟩
      rw [hfilt, Finset.sum_singleton] at hres
      rw [eval_aeval_s14]
      simp only [eval_lowEtaPoly_s14]
      have hm₀_cases : m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 := by
        simpa [S03] using hm₀
      rcases hm₀_cases with rfl | rfl | rfl | rfl
      · dsimp only [res03] at hres; simp only [Fin.reduceEq, ite_false, ite_true] at hres
        exact (mul_eq_zero.mp (neg_eq_zero.mp hres)).resolve_left hg0
      · dsimp only [res03] at hres; simp only [Fin.reduceEq, ite_false, ite_true] at hres
        exact (mul_eq_zero.mp hres).resolve_left hg0
      · dsimp only [res03] at hres; simp only [Fin.reduceEq, ite_false, ite_true] at hres
        exact (mul_eq_zero.mp (neg_eq_zero.mp hres)).resolve_left hg2
      · dsimp only [res03] at hres; simp only [Fin.reduceEq, ite_false, ite_true] at hres
        exact (mul_eq_zero.mp hres).resolve_left hg2
    exact hDr_low_ne m₀ hDr0
  -- Dispatch the cases on `(cPoly 0, cPoly 1, cPoly 2, cPoly 3)`!
  by_cases hc01 : cPoly 0 = cPoly 1
  · by_cases hc02 : cPoly 0 = cPoly 2
    · -- `cPoly 0 = cPoly 1 = cPoly 2 ≠ cPoly 3` → `3` is a singleton pole!
      exact hkill_singleton 3 (by decide) fun m hm hne ↦ by
        have hm' : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by simpa [S03] using hm
        rcases hm' with rfl | rfl | rfl | rfl
        · exact hc03.symm
        · rw [← hc01]; exact hc03.symm
        · rw [← hc02]; exact hc03.symm
        · exact absurd rfl hne
    · -- `cPoly 0 = cPoly 1`, `cPoly 0 ≠ cPoly 2`, `cPoly 0 ≠ cPoly 3`!
      -- Paired residue at `cPoly 0` gives `Dr(lowEta η 1) = Dr(lowEta η 0)` for ALL `η`!
      let Z : MvPolynomial (Vertex 5) K := P_eta * (cPoly 0 - cPoly 2) * (cPoly 0 - cPoly 3)
      have hZ_ne : Z ≠ 0 := mul_ne_zero (mul_ne_zero hP_eta_ne (sub_ne_zero.mpr hc02)) (sub_ne_zero.mpr hc03)
      let Ddiff : MvPolynomial (Vertex 5) K :=
        aeval (lowEtaPoly_s14 1) Dr - aeval (lowEtaPoly_s14 0) Dr
      have hDdiff0 : Ddiff = 0 := by
        refine hvan_open Ddiff Z hZ_ne fun η hη ↦ ?_
        simp only [Z, map_mul, map_sub, hcPoly_ev] at hη
        obtain ⟨h1, h03'⟩ := mul_ne_zero_iff.mp hη
        obtain ⟨hηP, h02'⟩ := mul_ne_zero_iff.mp h1
        have h01_ev : poleCForm R x_pole 1 η = poleCForm R x_pole 0 η := by
          rw [← hcPoly_ev, ← hcPoly_ev, hc01]
        have hres := hres03_eq η hηP (poleCForm R x_pole 0 η)
        have hfilt : S03.filter (fun m ↦ poleCForm R x_pole m η = poleCForm R x_pole 0 η) = {0, 1} := by
          ext m; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hm, heq⟩
            have hm' : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by simpa [S03] using hm
            rcases hm' with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd heq.symm (sub_ne_zero.mp h02')
            · exact absurd heq.symm (sub_ne_zero.mp h03')
          · rintro (rfl | rfl)
            · exact ⟨by decide, rfl⟩
            · exact ⟨by decide, h01_ev⟩
        rw [hfilt, Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1)] at hres
        dsimp only [res03] at hres; simp only [Fin.reduceEq, ite_false, ite_true] at hres
        have hmul : g 0 * (eval (lowEta η 1) Dr - eval (lowEta η 0) Dr) = 0 := by linear_combination hres
        have heq := (mul_eq_zero.mp hmul).resolve_left hg0
        simp only [Ddiff, map_sub, eval_aeval_s14, eval_lowEtaPoly_s14]; exact heq
      -- `Ddiff = 0` gives `∀ v : Vertex 4, v 0 = true → Dr.degreeOf v = 0` via `dr_coord_vanish_of_adj_eq`!
      have h10 : ∀ η : Vertex 5 → K, eval (lowEta η 1) Dr = eval (lowEta η 0) Dr := fun η ↦ by
        have hev := congrArg (MvPolynomial.eval η) hDdiff0
        simp only [Ddiff, map_sub, map_zero, eval_aeval_s14, eval_lowEtaPoly_s14] at hev
        exact sub_eq_zero.mp hev
      have hTR0 : ∀ v : Vertex 4, v 0 = true → Dr.degreeOf v = 0 :=
        dr_coord_vanish_of_adj_eq hDr_top 0 h10
      -- Both `v 0 = true` AND `v 3 = true` vanish in `Dr` → `false_of_dr_two_coords_vanish_r_ge_2`!
      exact false_of_dr_two_coords_vanish_r_ge_2 h (by rw [← hr_eq]; exact hr2) hαx
        (by rw [← hr_eq]; exact hDr_ne) (by decide : (0 : Fin 4) ≠ 3)
        (by rw [← hr_eq]; exact hTR0) (by rw [← hr_eq]; exact hTR3)
  · -- `cPoly 0 ≠ cPoly 1`!
    by_cases hc02 : cPoly 0 = cPoly 2
    · -- `cPoly 0 = cPoly 2`, `cPoly 0 ≠ cPoly 1`, `cPoly 0 ≠ cPoly 3`!
      by_cases hc13 : cPoly 1 = cPoly 3
      · exact hsing_zero_of_c34_c02_c13 hc02 hc13
      · -- `1` is a singleton pole!
        exact hkill_singleton 1 (by decide) fun m hm hne ↦ by
          have hm' : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by simpa [S03] using hm
          rcases hm' with rfl | rfl | rfl | rfl
          · exact Ne.symm hc01
          · exact absurd rfl hne
          · rw [← hc02]; exact Ne.symm hc01
          · exact hc13
    · -- `0` is a singleton pole!
      exact hkill_singleton 0 (by decide) fun m hm hne ↦ by
        have hm' : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by simpa [S03] using hm
        rcases hm' with rfl | rfl | rfl | rfl
        · exact absurd rfl hne
        · exact hc01
        · exact hc02
        · exact hc03

set_option maxHeartbeats 800000 in
/-- Crisp 60-line classification for `a = 0` on `{0, 2, 3}` when `pderiv k₀ P = 0` (using the
exact monomial-determinant 9-vector basis of `H9` from `e10 3`!). -/
private theorem multiaffine_S1N1_semiInv_of_pderiv_eq_zero_s14 [CharZero K]
    {g : Fin 4 → K} (hg1 : g 1 = 0) (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    {P : MvPolynomial (Fin 10) K} {d : ℕ}
    (hP_ne : P ≠ 0) (hPhom : P.IsHomogeneous d) (hMA : ∀ k : Fin 10, P.degreeOf k ≤ 1)
    {c : Fin 5 → K} (hTsemi : ∀ i ∈ S1N1, ∀ j ∈ S1N1, aeval (T10Poly g i j) P = C (c i / c j) * P)
    (k₀ : Fin 10) (hpk0 : pderiv k₀ P = 0) :
    (d = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨ (d = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * P1Poly g) := by
  have hS0 : (0 : Fin 5) ∈ S1N1 := by decide
  have hS3 : (3 : Fin 5) ∈ S1N1 := by decide
  have hS4 : (4 : Fin 5) ∈ S1N1 := by decide
  have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  -- Submodule `V := {v : Fin 10 → K | ∑ a, C (v a) * pderiv a P = 0}`!
  let V : Submodule K (Fin 10 → K) :=
    { carrier := {v | ∑ a : Fin 10, C (v a) * pderiv a P = 0}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv ↦ by
        show ∑ a : Fin 10, C (u a + v a) * pderiv a P = 0
        simp_rw [map_add, add_mul, Finset.sum_add_distrib]; rw [hu, hv, add_zero]
      smul_mem' := fun r {v} hv ↦ by
        show ∑ a : Fin 10, C (r * v a) * pderiv a P = 0
        simp_rw [map_mul, mul_assoc, ← Finset.mul_sum]; rw [hv, mul_zero] }
  have hT_exp {i j : Fin 5} (_hi : i ∈ S1N1) (_hj : j ∈ S1N1) (v : Fin 10 → K) (a : Fin 10) :
      T10 g i j v a = ∑ k : Fin 10, v k * T10 g i j (e10 k) a := by
    have h := eval_aeval_T10Poly g i j (X a) v
    simp only [aeval_X, T10Poly, linPoly10, map_sum, map_mul, eval_C, eval_X] at h
    rw [← h]; refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hT_mem {v : Fin 10 → K} (hv : v ∈ V) {i j : Fin 5} (hi : i ∈ S1N1) (hj : j ∈ S1N1) :
      T10 g i j v ∈ V := by
    show ∑ a : Fin 10, C (T10 g i j v a) * pderiv a P = 0
    -- Chain rule on `aeval (T10Poly g i j) P = C (c i / c j) * P`!
    have hpd_chain_gen (k : Fin 10) (F : MvPolynomial (Fin 10) K) :
        pderiv k (aeval (T10Poly g i j) F) =
          ∑ a : Fin 10, C (T10 g i j (e10 k) a) * aeval (T10Poly g i j) (pderiv a F) := by
      have hT_pd (a : Fin 10) : pderiv k (T10Poly g i j a) = C (T10 g i j (e10 k) a) := by
        unfold T10Poly linPoly10
        rw [map_sum]; simp only [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, mul_zero, add_zero]
        rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; simp [Pi.single_eq_of_ne hbk]
        · intro h; exact absurd (Finset.mem_univ k) h
      induction F using MvPolynomial.induction_on with
      | C α => simp
      | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
      | mul_X p b ih =>
        simp only [map_mul, aeval_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih, hT_pd,
          map_add, mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single b]
          · simp [mul_comm]
          · intro a _ hab; simp [Pi.single_eq_of_ne (Ne.symm hab)]
          · intro h; exact absurd (Finset.mem_univ b) h
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
    have hpd_chain (k : Fin 10) := hpd_chain_gen k P
    have hinv_T (F : MvPolynomial (Fin 10) K) : aeval (T10Poly g j i) (aeval (T10Poly g i j) F) = F := by
      refine MvPolynomial.funext fun w ↦ ?_
      have hev (i' j' : Fin 5) (hi' : i' ∈ S1N1) (hj' : j' ∈ S1N1) (w' : Fin 10 → K) (a : Fin 10) :
          eval w' (T10Poly g i' j' a) = T10 g i' j' w' a := by
        unfold T10Poly linPoly10; rw [map_sum]; simp only [map_mul, eval_C, eval_X]
        rw [hT_exp hi' hj' w' a]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [eval_aeval_s14]
      have h1' : (fun a ↦ eval w (T10Poly g j i a)) = T10 g j i w := funext (hev j i hj hi w)
      rw [h1', eval_aeval_s14]
      have h2' : (fun a ↦ eval (T10 g j i w) (T10Poly g i j a)) = T10 g i j (T10 g j i w) :=
        funext (hev i j hi hj _)
      rw [h2']; unfold T10; rw [A10MatInv_A10Mat_n1 hg1 h0 h2 h3 hj, A10Mat_A10MatInv_n1 hg1 h0 h2 h3 hi]
    have hsum0 : ∑ a : Fin 10, C (T10 g i j v a) * aeval (T10Poly g i j) (pderiv a P) = 0 := by
      have h1 : ∑ k : Fin 10, C (v k) * pderiv k (aeval (T10Poly g i j) P) = 0 := by
        rw [hTsemi i hi j hj]
        have h2 : ∑ k : Fin 10, C (v k) * pderiv k (C (c i / c j) * P) =
            C (c i / c j) * ∑ k : Fin 10, C (v k) * pderiv k P := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add]; ring
        rw [h2, hv, mul_zero]
      rw [← h1]
      simp_rw [hpd_chain, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hT_exp hi hj v a, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [map_mul]; ring
    have h2 := congrArg (aeval (T10Poly g j i)) hsum0
    rw [map_zero, map_sum] at h2
    rw [← h2]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq, hinv_T]
  have he10_same (a : Fin 10) : e10 (K := K) a a = 1 := by fin_cases a <;> rfl
  have he10_ne (a b : Fin 10) (h : b ≠ a) : e10 (K := K) a b = 0 := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl
  -- `e10 k₀ ∈ V`!
  have hk0_mem : e10 k₀ ∈ V := by
    show ∑ a : Fin 10, C (e10 k₀ a) * pderiv a P = 0
    rw [Finset.sum_eq_single k₀]
    · rw [he10_same, map_one, one_mul, hpk0]
    · intro a _ ha; rw [he10_ne k₀ a ha, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  -- First show `e10 3 ∈ V` from ANY `k₀ : Fin 10` (1-2 lines each, pure monomials in `g 0, g 2, g 3`)!
  have he4_to_e3 (he4 : e10 4 ∈ V) : e10 3 ∈ V := by
    have h1 : T10 g 0 3 (T10 g 4 0 (e10 4)) ∈ V := hT_mem (hT_mem he4 hS4 hS0) hS0 hS3
    have heq : T10 g 0 3 (T10 g 4 0 (e10 4)) = (g 3 / g 2) • e10 3 := by
      funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
    rw [heq] at h1
    have h2' := V.smul_mem (g 2 / g 3) h1
    rwa [smul_smul, div_mul_div_cancel₀ h3, div_self h2, one_smul] at h2'
  have he8_to_e4 (he8 : e10 8 ∈ V) : e10 4 ∈ V := by
    have hv1 : T10 g 0 3 (e10 8) - e10 8 ∈ V := V.sub_mem (hT_mem he8 hS0 hS3) he8
    have hv2 : T10 g 4 3 (T10 g 0 3 (e10 8) - e10 8) - (T10 g 0 3 (e10 8) - e10 8) ∈ V :=
      V.sub_mem (hT_mem hv1 hS4 hS3) hv1
    have heq : T10 g 4 3 (T10 g 0 3 (e10 8) - e10 8) - (T10 g 0 3 (e10 8) - e10 8) = (g 2)⁻¹ • e10 4 := by
      funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
    rw [heq] at hv2
    have h2' := V.smul_mem (g 2) hv2
    rwa [smul_smul, mul_inv_cancel₀ h2, one_smul] at h2'
  have he2_to_e4 (he2 : e10 2 ∈ V) : e10 4 ∈ V := by
    have hv : T10 g 3 0 (e10 2) - T10 g 4 0 (e10 2) ∈ V :=
      V.sub_mem (hT_mem he2 hS3 hS0) (hT_mem he2 hS4 hS0)
    have heq : T10 g 3 0 (e10 2) - T10 g 4 0 (e10 2) = e10 4 := by
      funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
    rwa [heq] at hv
  have he3_mem : e10 3 ∈ V := by
    have hk0_cases : k₀ = 0 ∨ k₀ = 1 ∨ k₀ = 2 ∨ k₀ = 3 ∨ k₀ = 4 ∨
        k₀ = 5 ∨ k₀ = 6 ∨ k₀ = 7 ∨ k₀ = 8 ∨ k₀ = 9 :=
      (by decide : ∀ k : Fin 10, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨
        k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) k₀
    rcases hk0_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := hT_mem hk0_mem hS3 hS0
      have heq : T10 g 3 0 (e10 0) = e10 3 := by
        funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
      rwa [heq] at h1
    · refine he4_to_e3 ?_
      have hv := V.sub_mem (hT_mem hk0_mem hS4 hS0) (hT_mem hk0_mem hS3 hS0)
      have heq : T10 g 4 0 (e10 1) - T10 g 3 0 (e10 1) = e10 4 := by
        funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
      rwa [heq] at hv
    · exact he4_to_e3 (he2_to_e4 hk0_mem)
    · exact hk0_mem
    · exact he4_to_e3 hk0_mem
    · refine he4_to_e3 ?_
      have hv1 := hT_mem hk0_mem hS3 hS0
      have hv2 := V.sub_mem (hT_mem hv1 hS4 hS0) (hT_mem hv1 hS3 hS0)
      have heq : T10 g 4 0 (T10 g 3 0 (e10 5)) - T10 g 3 0 (T10 g 3 0 (e10 5)) = (g 3 / g 0) • e10 4 := by
        funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
      rw [heq] at hv2
      have h2' := V.smul_mem (g 0 / g 3) hv2
      rwa [smul_smul, div_mul_div_cancel₀ h3, div_self h0, one_smul] at h2'
    · refine he4_to_e3 (he8_to_e4 ?_)
      have hv := hT_mem hk0_mem hS0 hS3
      have heq : T10 g 0 3 (e10 6) = (g 0 / g 2) • e10 8 := by
        funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
      rw [heq] at hv
      have h2' := V.smul_mem (g 2 / g 0) hv
      rwa [smul_smul, div_mul_div_cancel₀ h0, div_self h2, one_smul] at h2'
    · refine he4_to_e3 ?_
      have hv := V.sub_mem (hT_mem hk0_mem hS4 hS3) hk0_mem
      have heq : T10 g 4 3 (e10 7) - e10 7 = (g 2)⁻¹ • e10 4 := by
        funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
      rw [heq] at hv
      have h2' := V.smul_mem (g 2) hv
      rwa [smul_smul, mul_inv_cancel₀ h2, one_smul] at h2'
    · exact he4_to_e3 (he8_to_e4 hk0_mem)
    · refine he4_to_e3 (he2_to_e4 ?_)
      have hv := V.add_mem (V.sub_mem (hT_mem hk0_mem hS4 hS0) (hT_mem hk0_mem hS3 hS0)) hk0_mem
      have heq : (T10 g 4 0 (e10 9) - T10 g 3 0 (e10 9)) + e10 9 = -(g 0)⁻¹ • e10 2 := by
        funext a; fin_cases a <;> dsimp [T10, A10Mat, A10MatInv, e10] <;> (try rw [hg1]) <;> field_simp [h0, h2, h3] <;> ring
      rw [heq] at hv
      have h2' := V.smul_mem (-g 0) hv
      rwa [smul_smul, neg_mul_neg, mul_inv_cancel₀ h0, one_smul] at h2'
  -- From `e10 3 ∈ V`, our 9 explicit vectors in `V` span ALL of `H9 := ker(uCov10 g)`!
  -- Prove `∀ v : Fin 10 → K, ∑ a, uCov10 g a * v a = 0 → v ∈ V` via duality (every `u ∈ V^⊥` is `λ • uCov10 g`)!
  let v1 := e10 (K := K) 3
  let v2 := T10 g 0 3 v1
  let v3 := T10 g 3 0 v1
  let v4 := T10 g 4 0 v1
  let v5 := T10 g 0 3 v2
  let v6 := T10 g 4 3 v2
  let v7 := T10 g 0 4 v2
  let v8 := T10 g 3 0 v3
  let v9 := T10 g 3 0 v4
  have hv_mem : v1 ∈ V ∧ v2 ∈ V ∧ v3 ∈ V ∧ v4 ∈ V ∧ v5 ∈ V ∧ v6 ∈ V ∧ v7 ∈ V ∧ v8 ∈ V ∧ v9 ∈ V :=
    ⟨he3_mem, hT_mem he3_mem hS0 hS3, hT_mem he3_mem hS3 hS0, hT_mem he3_mem hS4 hS0,
     hT_mem (hT_mem he3_mem hS0 hS3) hS0 hS3, hT_mem (hT_mem he3_mem hS0 hS3) hS4 hS3,
     hT_mem (hT_mem he3_mem hS0 hS3) hS0 hS4, hT_mem (hT_mem he3_mem hS3 hS0) hS3 hS0,
     hT_mem (hT_mem he3_mem hS4 hS0) hS3 hS0⟩
  have hH9_sub : ∀ w : Fin 10 → K, (∑ a : Fin 10, uCov10 g a * w a = 0) → w ∈ V := by
    intro w hw_orth
    by_contra hnot
    have hq_ne : V.mkQ w ≠ 0 := fun h0' ↦ hnot ((Submodule.Quotient.mk_eq_zero V).mp h0')
    let bQ := Module.Basis.ofVectorSpace K ((Fin 10 → K) ⧸ V)
    have hex : ∃ idx, bQ.repr (V.mkQ w) idx ≠ 0 := by
      by_contra hall; push Not at hall; apply hq_ne
      exact bQ.repr.injective ((Finsupp.ext hall).trans (map_zero _).symm)
    obtain ⟨idx, hidx⟩ := hex
    let φ : (Fin 10 → K) →ₗ[K] K := ((Finsupp.lapply idx).comp bQ.repr.toLinearMap).comp V.mkQ
    let u : Fin 10 → K := fun a ↦ φ (e10 a)
    have hφ_eq (x : Fin 10 → K) : φ x = ∑ a : Fin 10, u a * x a := by
      have hx : x = ∑ a : Fin 10, x a • e10 a := by
        funext b; rw [Finset.sum_apply, Finset.sum_eq_single b]
        · simp [he10_same]
        · intro a _ hab; simp [he10_ne a b (Ne.symm hab)]
        · intro h; exact absurd (Finset.mem_univ b) h
      conv_lhs => rw [hx]
      rw [map_sum]; refine Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    have hu_V (x : Fin 10 → K) (hx : x ∈ V) : ∑ a : Fin 10, u a * x a = 0 := by
      rw [← hφ_eq]; dsimp only [φ]
      rw [LinearMap.comp_apply]
      change ((Finsupp.lapply idx).comp bQ.repr.toLinearMap) (Submodule.Quotient.mk x) = 0
      rw [(Submodule.Quotient.mk_eq_zero V).mpr hx, map_zero]
    have hv2_eq : v2 = e10 0 := by
      funext a; fin_cases a <;> simp [v2, v1, T10, A10Mat, A10MatInv, e10, hg1]
    have hv3_eq : v3 = ![0, -(g 2 / g 0), 0, 0, 0, 0, -(g 2 ^ 2 / g 0), 0, 0, 0] := by
      funext a; fin_cases a <;> simp [v3, v1, T10, A10Mat, A10MatInv, e10, hg1] <;> field_simp [h0] <;> ring
    have hv4_eq : v4 = ![0, -(g 2 / g 0), -(g 2 / g 0), 0, 0, 1, -(g 2 ^ 2 / g 0), 0, 0, 0] := by
      funext a; fin_cases a <;> simp [v4, v1, T10, A10Mat, A10MatInv, e10, hg1] <;> field_simp [h0] <;> ring
    -- The 9 equations `u · v_k = 0` (`k = 1..9`) uniquely pin `u = (u 9 / g 3) • uCov10 g`!
    have e1 := hu_V v1 hv_mem.1
    have e2 := hu_V v2 hv_mem.2.1
    have e3 := hu_V v3 hv_mem.2.2.1
    have e4 := hu_V v4 hv_mem.2.2.2.1
    have e5 := hu_V v5 hv_mem.2.2.2.2.1
    have e6 := hu_V v6 hv_mem.2.2.2.2.2.1
    have e7 := hu_V v7 hv_mem.2.2.2.2.2.2.1
    have e8 := hu_V v8 hv_mem.2.2.2.2.2.2.2.1
    have e9 := hu_V v9 hv_mem.2.2.2.2.2.2.2.2
    rw [hv2_eq] at e2
    rw [hv3_eq] at e3
    rw [hv4_eq] at e4
    simp only [v5, v6, v7, v8, v9, hv2_eq, hv3_eq, hv4_eq] at e5 e6 e7 e8 e9
    simp [Fin.sum_univ_def, hfr10, v1, T10, A10Mat, A10MatInv, e10, hg1] at e1 e2 e3 e4 e5 e6 e7 e8 e9
    -- `u = (u 9 / g 3) • uCov10 g`!
    set l : K := u 9 / g 3
    have hu_eq (a : Fin 10) : u a = l * uCov10 g a := by
      have hu3 : u 3 = 0 := by linear_combination e1
      have hu0 : u 0 = 0 := by linear_combination e2
      have hu7 : u 7 = 0 := by
        have h1 : (-(g 2 ^ 2 * g 0)) * u 7 = 0 := by field_simp [h0, h2, h3] at e8; linear_combination e8
        exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 h2) h0))
      have hu2 : u 2 = -(g 0 * u 9) := by
        have h1 : (-(g 0 / g 3)) * (u 2 + g 0 * u 9) = 0 := by
          field_simp [h0, h2, h3] at e7 ⊢; linear_combination e7
        have h2' := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (div_ne_zero h0 h3))
        linear_combination h2'
      have hu4 : u 4 = 0 := by
        have h1 : (-g 0) * u 4 = 0 := by
          field_simp [h0, h2, h3] at e6; linear_combination e6 - g 2 * hu0 + g 0 * hu2
        exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr h0)
      have hu6 : u 6 = g 0 * l := by
        have h1 : (-(g 0 * g 3)) * (g 3 * u 6 + u 2) = 0 := by
          field_simp [h0, h2, h3] at e9
          linear_combination e9 - g 2 * g 3 * hu0 + g 0 * g 2 * hu4 + g 0 * g 2 ^ 2 * hu7
        have h2' := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (mul_ne_zero h0 h3))
        dsimp only [l]; field_simp [h3]; linear_combination h2' - hu2
      have hu1 : u 1 = -(g 0 * g 2 * l) := by
        have h1 : (-(g 2 / g 0)) * (u 1 + g 2 * u 6) = 0 := by
          field_simp [h0, h2, h3] at e3 ⊢; linear_combination e3
        have h2' := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (div_ne_zero h2 h0))
        linear_combination h2' - g 2 * hu6
      have hu8 : u 8 = g 2 * l := by
        have h1 : (-(g 0 / g 2)) * (u 1 + g 0 * u 8) = 0 := by
          field_simp [h0, h2, h3] at e5 ⊢; linear_combination e5
        have h2' := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (div_ne_zero h0 h2))
        have h3' : g 0 * (u 8 - g 2 * l) = 0 := by linear_combination h2' - hu1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h3').resolve_left h0)
      have hu5 : u 5 = -(g 2 * g 3 * l) := by
        have h1 : u 5 - (g 2 / g 0) * u 2 = 0 := by
          field_simp [h0, h2, h3] at e4 e3 ⊢; linear_combination e4 - e3
        have h2' : u 5 = (g 2 / g 0) * u 2 := sub_eq_zero.mp h1
        rw [h2', hu2]; dsimp only [l]; field_simp [h0, h3]
      have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨
          a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 :=
        (by decide : ∀ x : Fin 10, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨
          x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9) a
      rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only [uCov10]
      · rw [hu0, hg1]; ring
      · rw [hu1]; ring
      · rw [hu2]; dsimp only [l]; field_simp [h3]
      · rw [hu3, hg1]; ring
      · rw [hu4, hg1]; ring
      · rw [hu5]; ring
      · rw [hu6]; ring
      · rw [hu7, hg1]; ring
      · rw [hu8]; ring
      · dsimp only [l]; field_simp [h3]
    apply hidx
    change φ w = 0
    rw [hφ_eq w]
    calc ∑ a : Fin 10, u a * w a = l * ∑ a : Fin 10, uCov10 g a * w a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by rw [hu_eq a]; ring
      _ = 0 := by rw [hw_orth, mul_zero]
  -- Now `H9 ≤ V` implies `P = C (eval (e10 6) P / g 0 ^ d) * (P1Poly g) ^ d`!
  have hhom_ev_smul (t : K) (x : Fin 10 → K) : eval (t • x) P = t ^ d * eval x P := by
    rw [eval_eq', eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsd : s.sum (fun _ k ↦ k) = d := isHomog_sum_eq_s14 hPhom (MvPolynomial.mem_support_iff.mp hs)
    have hprod : (∏ a : Fin 10, (t * x a) ^ s a) = t ^ d * ∏ a : Fin 10, x a ^ s a := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hsum : ∑ a : Fin 10, s a = d := by rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hsd
      rw [hsum]
    simp only [Pi.smul_apply, smul_eq_mul, hprod]; ring
  have htrans (w : Fin 10 → K) (hw : ∑ a : Fin 10, uCov10 g a * w a = 0) (x : Fin 10 → K) :
      eval (x + w) P = eval x P := by
    let f : Polynomial K :=
      MvPolynomial.eval₂ Polynomial.C (fun a ↦ Polynomial.C (x a) + Polynomial.C (w a) * Polynomial.X) P
    have hpe (F : MvPolynomial (Fin 10) K) (t : K) :
        (MvPolynomial.eval₂ Polynomial.C
          (fun a ↦ Polynomial.C (x a) + Polynomial.C (w a) * Polynomial.X) F).eval t =
          eval (x + t • w) F := by
      induction F using MvPolynomial.induction_on with
      | C α => simp
      | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
      | mul_X p a ih =>
        simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_X, map_mul, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
        ring
    have hf_ev (t : K) : f.eval t = eval (x + t • w) P := hpe P t
    have hd_ev_gen (F : MvPolynomial (Fin 10) K) (t : K) :
        (MvPolynomial.eval₂ Polynomial.C
          (fun a ↦ Polynomial.C (x a) + Polynomial.C (w a) * Polynomial.X) F).derivative.eval t =
          eval (x + t • w) (∑ a : Fin 10, C (w a) * pderiv a F) := by
      induction F using MvPolynomial.induction_on with
      | C α => simp
      | add p q hp hq =>
        simp only [eval₂_add, Polynomial.derivative_add, Polynomial.eval_add, map_add,
          mul_add, Finset.sum_add_distrib, hp, hq]
      | mul_X p b ih =>
        simp only [eval₂_mul, eval₂_X, Polynomial.derivative_mul, Polynomial.derivative_add,
          Polynomial.derivative_C, Polynomial.derivative_X, zero_add, mul_one, mul_zero,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_zero, zero_mul, ih, hpe, Derivation.leibniz, pderiv_X, smul_eq_mul,
          map_sum, map_add, map_mul, eval_C, eval_X]
        have hsum_split :
            ∑ a : Fin 10, w a * (MvPolynomial.eval (x + t • w) p *
              MvPolynomial.eval (x + t • w) (Pi.single (M := fun _ : Fin 10 ↦ MvPolynomial (Fin 10) K) a 1 b) +
              (x b + t * w b) * MvPolynomial.eval (x + t • w) (pderiv a p)) =
            MvPolynomial.eval (x + t • w) p * w b +
              (x b + t * w b) * ∑ a : Fin 10, w a * MvPolynomial.eval (x + t • w) (pderiv a p) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single b]
            · simp [mul_comm]
            · intro a _ hab; simp [Pi.single_eq_of_ne (Ne.symm hab)]
            · intro h; exact absurd (Finset.mem_univ b) h
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsum_split ⊢
        rw [hsum_split]; ring
    have hf_deriv : f.derivative = 0 := Polynomial.funext fun t ↦ by
      rw [hd_ev_gen P t, hH9_sub w hw, map_zero, Polynomial.eval_zero]
    have hf_const : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_derivative_eq_zero hf_deriv
    have h1 := congrArg (Polynomial.eval 1) hf_const
    rw [hf_ev 1, one_smul, Polynomial.eval_C, Polynomial.coeff_zero_eq_eval_zero, hf_ev 0,
      zero_smul, add_zero] at h1
    exact h1
  have hP_eq : P = C (eval (e10 6) P / g 0 ^ d) * (P1Poly g) ^ d := by
    refine MvPolynomial.funext fun x ↦ ?_
    set lam : K := eval x (P1Poly g) / g 0
    have hw_orth : ∑ a : Fin 10, uCov10 g a * (x a - (lam • e10 6) a) = 0 := by
      have hP1 : eval x (P1Poly g) = ∑ a : Fin 10, uCov10 g a * x a := by
        unfold P1Poly; simp only [map_sum, map_mul, eval_C, eval_X]
      have h6 : uCov10 g 6 = g 0 := rfl
      have hsum : ∑ a : Fin 10, uCov10 g a * (x a - (lam • e10 6) a) =
          (∑ a : Fin 10, uCov10 g a * x a) - lam * uCov10 g 6 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]; congr 1
        rw [Finset.sum_eq_single 6]
        · simp [he10_same]; ring
        · intro a _ ha; simp [he10_ne 6 a ha]
        · intro h; exact absurd (Finset.mem_univ 6) h
      rw [hsum, ← hP1, h6]; dsimp only [lam]; rw [div_mul_cancel₀ _ h0, sub_self]
    have htr := htrans (x - lam • e10 6) hw_orth (lam • e10 6)
    rw [add_sub_cancel] at htr
    rw [htr, hhom_ev_smul lam (e10 6), map_mul, map_pow, eval_C]
    dsimp only [lam]; rw [div_pow]; ring
  have he6_ne : eval (e10 6) P ≠ 0 := fun h0' ↦ hP_ne (by rw [hP_eq, h0', zero_div, map_zero, zero_mul])
  -- Evaluating at `t • e10 6` shows `degreeOf 6 P = d`, so `d ≤ 1` by `hMA 6`!
  have hd_le1 : d ≤ 1 := by
    have hcoeff_d : P.coeff (Finsupp.single 6 d) = eval (e10 6) P := by
      let f : Polynomial K := MvPolynomial.eval₂ Polynomial.C
        (fun a : Fin 10 ↦ if a = 6 then Polynomial.X else 0) P
      have hf_ev_gen (F : MvPolynomial (Fin 10) K) (t : K) :
          (MvPolynomial.eval₂ Polynomial.C
            (fun a : Fin 10 ↦ if a = 6 then Polynomial.X else 0) F).eval t =
            eval (t • e10 6) F := by
        induction F using MvPolynomial.induction_on with
        | C α => simp
        | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
        | mul_X p a ih =>
          simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
          by_cases ha : a = 6
          · subst ha; simp [he10_same]
          · simp [ha, he10_ne 6 a ha]
      have hf_ev (t : K) : f.eval t = t ^ d * eval (e10 6) P := by
        rw [hf_ev_gen P t, hhom_ev_smul t (e10 6)]
      have hf_eq : f = Polynomial.C (eval (e10 6) P) * Polynomial.X ^ d :=
        Polynomial.funext fun t ↦ by rw [hf_ev t, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
      have hf_coeff : f.coeff d = P.coeff (Finsupp.single 6 d) := by
        dsimp only [f]; conv_lhs => rw [P.as_sum]
        rw [eval₂_sum, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single (Finsupp.single 6 d)]
        · rw [eval₂_monomial, Finsupp.prod_single_index (by simp), ite_eq_left rfl,
            Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
        · intro s hs hne
          rw [eval₂_monomial]
          by_cases hother : ∃ a : Fin 10, a ≠ 6 ∧ s a ≠ 0
          · obtain ⟨a, ha6, hsa⟩ := hother
            have hprod0 : (s.prod fun b e ↦ (if b = 6 then (Polynomial.X : Polynomial K) else 0) ^ e) = 0 :=
              Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hsa)
                (by dsimp only; rw [ite_eq_right ha6, zero_pow hsa])
            rw [hprod0, mul_zero, Polynomial.coeff_zero]
          · push Not at hother
            have hs_eq : s = Finsupp.single 6 (s 6) := by
              ext a; by_cases ha : a = 6
              · subst ha; simp
              · rw [Finsupp.single_eq_of_ne ha]; exact hother a ha
            have hsd : s 6 ≠ d := fun heq ↦ hne (by rw [hs_eq, heq])
            rw [hs_eq, Finsupp.prod_single_index (by simp), ite_eq_left rfl,
              Polynomial.coeff_C_mul_X_pow, ite_eq_right hsd.symm]
        · intro hnot
          have h0' : P.coeff (Finsupp.single 6 d) = 0 := MvPolynomial.notMem_support_iff.mp hnot
          rw [h0', eval₂_monomial, map_zero, zero_mul, Polynomial.coeff_zero]
      rw [← hf_coeff, hf_eq, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    have hmem : Finsupp.single (6 : Fin 10) d ∈ P.support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff_d]; exact he6_ne)
    have hle := (MvPolynomial.monomial_le_degreeOf (6 : Fin 10) hmem).trans (hMA 6)
    simpa [Finsupp.single_eq_same] using hle
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · left; refine ⟨rfl, eval (e10 6) P, he6_ne, ?_⟩
    simpa using hP_eq
  · right; refine ⟨rfl, eval (e10 6) P / g 0, div_ne_zero he6_ne h0, ?_⟩
    simpa using hP_eq

private theorem w3Spill_eq_lookup_s14 (a : Fin 6 → K) (u₅ : Vertex 5) (m : Fin 5)
    (c : Fin 4 → Option (Fin 6))
    (hc : ∀ (q : Fin 4) (r : Fin 6), Fin.insertNth (m.succAbove q) false (w2V r) = u₅ ↔ c q = some r) :
    w3Spill a u₅ m = ![0, 0, 0, 0, 0, 0, (c 0).elim 0 a, (c 1).elim 0 a, (c 2).elim 0 a, (c 3).elim 0 a] := by
  have hq (q : Fin 4) : w3SpillQ a u₅ m q = (c q).elim 0 a := by
    unfold w3SpillQ; simp only [decide_eq_true_eq]
    cases hcq : c q with
    | none =>
      refine Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun heq ↦ ?_
      have hnone := (hc q r).mp heq; rw [hcq] at hnone; cases hnone
    | some r₀ =>
      rw [Finset.sum_eq_single r₀]
      · exact ite_eq_left ((hc q r₀).mpr hcq)
      · intro r _ hne
        exact ite_eq_right fun heq ↦ hne (Option.some.inj (hcq.symm.trans ((hc q r).mp heq))).symm
      · intro h; exact absurd (Finset.mem_univ r₀) h
  funext k; fin_cases k <;> simp [w3Spill, hq]

private def ins5_s14 (m : Fin 5) (val : Bool) (v : Vertex 4) : Vertex 5 :=
  match m with
  | 0 => ![val, v 0, v 1, v 2, v 3]
  | 1 => ![v 0, val, v 1, v 2, v 3]
  | 2 => ![v 0, v 1, val, v 2, v 3]
  | 3 => ![v 0, v 1, v 2, val, v 3]
  | 4 => ![v 0, v 1, v 2, v 3, val]

private theorem insertNth_eq_ins5_s14 (m : Fin 5) (val : Bool) (v : Vertex 4) :
    Fin.insertNth (α := fun _ ↦ Bool) m val v = ins5_s14 m val v := by
  revert m val v; decide

private theorem eval_tauUp_uCov15N1_special_s14 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (a : Fin 6 → K) (g : Fin 4 → K)
    (hg1 : g 1 = 0) (h0 : g 0 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0)
    (ha0 : a 0 = 0) (ha3 : a 3 = 0) (ha4 : a 4 = 0)
    (ha5 : a 5 * g 0 = a 2 * g 2) (ha1 : a 1 * g 3 = a 2 * g 2)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (i : Fin 5) (η : Vertex 5 → K) :
    eval (tauUp R b η i) (∑ v : Vertex 4, C (uCov15N1 g a v) * X v) =
      eval (tauUp R b η 0) (∑ v : Vertex 4, C (uCov15N1 g a v) * X v) := by
  have hu_sing (p : Fin 4) : uCov15N1 g a (singV p) = if p = 1 then -(a 2 * g 2) else 0 := by
    have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
    have h5' : a 5 = a 2 * g 2 / g 0 := eq_div_of_mul_eq h0 ha5
    have hs03 := w3Spill_eq_lookup_s14 a ![true, true, false, false, false] 3 ![none, none, some 5, some 5] (by decide)
    have hs00 := w3Spill_eq_lookup_s14 a ![true, true, false, false, false] 0 ![none, some 5, some 5, some 5] (by decide)
    have hs13 := w3Spill_eq_lookup_s14 a ![true, false, true, false, false] 3 ![none, some 5, none, some 4] (by decide)
    have hs10 := w3Spill_eq_lookup_s14 a ![true, false, true, false, false] 0 ![some 5, none, some 4, some 4] (by decide)
    have hs24 := w3Spill_eq_lookup_s14 a ![true, false, false, true, false] 4 ![none, some 4, some 4, none] (by decide)
    have hs20 := w3Spill_eq_lookup_s14 a ![true, false, false, true, false] 0 ![some 4, some 4, none, some 3] (by decide)
    have hs33 := w3Spill_eq_lookup_s14 a ![true, false, false, false, true] 3 ![none, some 3, some 3, none] (by decide)
    have hs30 := w3Spill_eq_lookup_s14 a ![true, false, false, false, true] 0 ![some 3, some 3, some 3, none] (by decide)
    fin_cases p
    · change uCov15N1 g a (singV 0) = 0; unfold uCov15N1
      rw [ite_eq_left rfl, Fin.sum_univ_def, hfr10]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        vw2Vec, hs03, hs00, Option.elim]
      dsimp [uCov10, T10, A10Mat, A10MatInv]
      rw [hg1, h5']; field_simp [h0, h2, h3]; ring
    · change uCov15N1 g a (singV 1) = -(a 2 * g 2); unfold uCov15N1
      rw [ite_eq_right (by decide), ite_eq_left rfl, Fin.sum_univ_def, hfr10]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        vw2Vec, hs13, hs10, Option.elim]
      dsimp [uCov10, T10, A10Mat, A10MatInv]
      rw [hg1, ha4, h5']; field_simp [h0, h2, h3]; ring
    · change uCov15N1 g a (singV 2) = 0; unfold uCov15N1
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, Fin.sum_univ_def, hfr10]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        vw2Vec, hs24, hs20, Option.elim]
      dsimp [uCov10, T10, A10Mat, A10MatInv]
      rw [hg1, ha3, ha4]; field_simp [h0, h2, h3]; ring
    · change uCov15N1 g a (singV 3) = 0; unfold uCov15N1
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left rfl, Fin.sum_univ_def, hfr10]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        vw2Vec, hs33, hs30, Option.elim]
      dsimp [uCov10, T10, A10Mat, A10MatInv]
      rw [hg1, ha3]; field_simp [h0, h2, h3]; ring
  have hev_m (m : Fin 5) :
      eval (tauUp R b η m) (∑ v : Vertex 4, C (uCov15N1 g a v) * X v) =
        -(a 2 * g 2) * tauUp R b η m (singV 1) +
        ∑ k : Fin 10, uCov10 g k * tauUp R b η m (w23V k) := by
    rw [map_sum]; simp only [map_mul, eval_C, eval_X]
    have hpart : (Finset.univ : Finset (Vertex 4)) =
        ({bot4V, top4V} ∪ Finset.univ.image singV) ∪ Finset.univ.image w23V := by decide
    have hd1 : Disjoint ({bot4V, top4V} ∪ Finset.univ.image singV : Finset (Vertex 4))
        (Finset.univ.image w23V) := by decide
    have hd2 : Disjoint ({bot4V, top4V} : Finset (Vertex 4)) (Finset.univ.image singV) := by decide
    rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
    have h01 : ∑ u ∈ ({bot4V, top4V} : Finset (Vertex 4)), uCov15N1 g a u * tauUp R b η m u = 0 := by
      rw [Finset.sum_pair (by decide : bot4V ≠ top4V), uCov15N1_bot, uCov15N1_top]; ring
    have h02 : ∑ u ∈ Finset.univ.image singV, uCov15N1 g a u * tauUp R b η m u =
        -(a 2 * g 2) * tauUp R b η m (singV 1) := by
      rw [Finset.sum_image (fun p _ q _ h ↦ by revert p q h; decide), Fin.sum_univ_four]
      simp [hu_sing]
    rw [h01, h02, zero_add, Finset.sum_image (fun j _ k _ h ↦ w23V_injective h)]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [uCov15N1_apply_w23V]
  rw [hev_m i, hev_m 0]
  have htau_le2 (m : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
      tauUp R b η m v = η (Fin.insertNth m true v) := by
    have hlt4 : Cube.weight (Fin.insertNth m true v : Vertex 5) < 4 := by revert m v hv; decide
    unfold tauUp; rw [ite_eq_left hlt4]
  have h1' : a 1 = a 2 * g 2 / g 3 := eq_div_of_mul_eq h3 ha1
  have h5' : a 5 = a 2 * g 2 / g 0 := eq_div_of_mul_eq h0 ha5
  have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  rw [Fin.sum_univ_def, hfr10, Fin.sum_univ_def, hfr10]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, w23V]
  simp only [htau_le2 _ (singV 1) (by decide), htau_le2 _ (w2V 0) (by decide),
    htau_le2 _ (w2V 1) (by decide), htau_le2 _ (w2V 2) (by decide),
    htau_le2 _ (w2V 3) (by decide), htau_le2 _ (w2V 4) (by decide),
    htau_le2 _ (w2V 5) (by decide), hW23, Fin.sum_univ_six, Fin.sum_univ_four,
    insertNth_eq_ins5_s14]
  dsimp [uCov10]
  rw [hg1, ha0, ha3, ha4, h1', h5']
  fin_cases i
  · rfl
  · simp [ins5_s14, Fin.succAbove, singV, w2V, lagW3, bot4V, top4V]; field_simp [h0, h2, h3]; ring
  · simp [ins5_s14, Fin.succAbove, singV, w2V, lagW3, bot4V, top4V]; field_simp [h0, h2, h3]; ring
  · simp [ins5_s14, Fin.succAbove, singV, w2V, lagW3, bot4V, top4V]; field_simp [h0, h2, h3]; ring
  · simp [ins5_s14, Fin.succAbove, singV, w2V, lagW3, bot4V, top4V]; field_simp [h0, h2, h3]; ring

set_option maxHeartbeats 800000 in
/-- **Unconditional `{0, 2, 3}` `r ≥ 2` Closure (`false_of_w3SuppEq_023_r_ge_2`):**
closes the `{0, 2, 3}` (and by `revDirPoly`, `{0, 1, 3}`) orbit unconditionally at ALL `r ≥ 2`! -/
theorem false_of_w3SuppEq_023_r_ge_2 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q {0, 2, 3})
    (hr2 : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1) :
    False := by
  classical
  set R := complementPoly Q
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hMAR : IsMultiAffine R := hCR.multiAffine
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_aw3 h.hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_aw3 h.hΔ
  set r := globalMinOrderBT hCR
  have hg1 : clearedGradX R (lagW3 1) = 0 := by
    by_contra hne; exact absurd ((hT 1).mp hne) (by decide)
  have hg0 : clearedGradX R (lagW3 0) ≠ 0 := (hT 0).mpr (by decide)
  have hg2 : clearedGradX R (lagW3 2) ≠ 0 := (hT 2).mpr (by decide)
  have hg3 : clearedGradX R (lagW3 3) ≠ 0 := (hT 3).mpr (by decide)
  -- Get `hTR3` on a Zariski-open `P_open` AND `Dr ≠ 0` on `Dp`!
  obtain ⟨_, P_open, hP_open_ne, hP_open_spec⟩ :=
    n1_Dr_data_of_doublePoleVanish h.hQ h.hα h.hΔ h.hW0R h.hA1R h.hB1R h.hW2R h.hvanQ h.hvanR
      hg1 hg0 hg2 hg3
  obtain ⟨Dp, hDp_ne, hDp_spec⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hCR
  -- Pick ONE generic point `x : Fin 4 → K` avoiding `allDegAlpha R`, `allDegA R`, `P_open`,
  -- `rename Fin.rev (wronskian2 Q)`, and `clearedGradX R (lagW3 0, 2, 3)`!
  have hren_ne {F : MvPolynomial (Fin 3) K} (hF : F ≠ 0) : rename Fin.succ F ≠ 0 := fun h0 ↦
    hF (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hW2Q_rev_ne : rename Fin.rev (wronskian2 Q) ≠ 0 := fun h0 ↦
    h.hW2Q (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))
  have hA_ne : allDegA R ≠ 0 := by
    intro h0
    have hev (x' : Fin 4 → K) : eval (midTriple x') (allDegAlpha R) * x' 0 +
        eval (midTriple x') (allDegGamma R) = 0 := by
      have hx' := congrArg (MvPolynomial.eval x') h0
      unfold allDegA at hx'
      have hmx : x' ∘ Fin.succ = midTriple x' := by funext i; fin_cases i <;> rfl
      simpa [eval_rename, hmx] using hx'
    obtain ⟨m, hm⟩ := CubeType.exists_eval_ne_zero_iff.mpr hαR
    have h1 := hev ![1, m 0, m 1, m 2]
    have h2 := hev ![0, m 0, m 1, m 2]
    have hmid1 : midTriple ![1, m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
    have hmid2 : midTriple ![0, m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
    rw [hmid1] at h1; rw [hmid2] at h2
    simp only [Matrix.cons_val_zero] at h1 h2
    exact hm (by linear_combination h1 - h2)
  let P_big : MvPolynomial (Fin 4) K :=
    rename Fin.succ (allDegAlpha R) * allDegA R * rename Fin.succ P_open *
    rename Fin.succ Dp *
    rename Fin.succ (rename Fin.rev (wronskian2 Q)) *
    clearedGradX R (lagW3 0) * clearedGradX R (lagW3 2) * clearedGradX R (lagW3 3)
  have hP_big_ne : P_big ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (hren_ne hαR) hA_ne) (hren_ne hP_open_ne)) (hren_ne hDp_ne)) (hren_ne hW2Q_rev_ne)) hg0) hg2) hg3
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_big_ne
  have hmx : x ∘ Fin.succ = midTriple x := by funext i; fin_cases i <;> rfl
  simp only [P_big, map_mul, eval_rename, hmx, mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨hαx, hAx⟩, hP_m⟩, hDp_m⟩, hW2Q_m⟩, hgx0⟩, hgx2⟩, hgx3⟩ := hx
  have hDr_ne_x : homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) ≠ 0 :=
    hDp_spec (midTriple x) hDp_m
  have hTR3 : ∀ v : Vertex 4, v 3 = true →
      (homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))).degreeOf v = 0 :=
    (hP_open_spec (midTriple x) hP_m).1
  have hW2Q_sum : ∑ q : Fin 4,
      eval (poleZ (xShift0 R x 0)) (pderiv (singV q) (pderiv top4V R)) ≠ 0 := by
    intro hsum0
    have heq := eval_rename_rev_wronskian2_eq_sum_poleP hCQ.multiAffine hαx
    dsimp only at heq
    rw [hsum0, mul_zero, eval_rename] at heq
    exact hW2Q_m heq
  -- Set up `b`, `U`, `a`, `g` at `x`!
  set b : InitialData 4 K := layB (x 0) (x 1) (x 2) (x 3)
  set U : Vertex 4 → K := oneStepProfY R x 0
  set a : Fin 6 → K := fun k ↦ -eval (splitProfX R x) (pderiv (w2V k) R) / eval x (allDegA R)
  set g : Fin 4 → K := fun q ↦ -eval (splitProfX R x) (pderiv (lagW3 q) R) / eval x (allDegA R)
  have hg_1 : g 1 = 0 := by
    have hcg := congrArg (MvPolynomial.eval x) hg1
    rw [map_zero, eval_clearedGradX R (lagW3 1) x hαx] at hcg
    have hsp1 : eval (splitProfX R x) (pderiv (lagW3 1) R) = 0 :=
      (mul_eq_zero.mp hcg).resolve_left (pow_ne_zero _ hαx)
    dsimp only [g]; rw [hsp1, neg_zero, zero_div]
  have hg_0 : g 0 ≠ 0 := by
    rw [eval_clearedGradX R (lagW3 0) x hαx] at hgx0
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hgx0)) hAx
  have hg_2 : g 2 ≠ 0 := by
    rw [eval_clearedGradX R (lagW3 2) x hαx] at hgx2
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hgx2)) hAx
  have hg_3 : g 3 ≠ 0 := by
    rw [eval_clearedGradX R (lagW3 3) x hαx] at hgx3
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hgx3)) hAx
  have hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ k : Fin 6, a k * η (Fin.insertNth (i.succAbove q) false (w2V k)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) :=
    tauUp_layB_lagW3_eq_w23 hCQ.multiAffine h.hΔ h.hvanQ hαx hAx
  have hU_layU : U = layU R (x 0) (x 1) (x 2) (x 3) := by
    have hx_eq : ![x 0, x 1, x 2, x 3] = x := by funext j; fin_cases j <;> rfl
    funext v; unfold U oneStepProfY layU topProfile
    rw [hx_eq]
    have hle := Cube.CountingCompletion.weight_le v
    have hwf : (weightFin5 v : ℕ) = Cube.weight v :=
      (by decide : ∀ v' : Vertex 4, (weightFin5 v' : ℕ) = Cube.weight v') v
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h' | h' | h' | h' | h' <;>
      simp [show weightFin5 v = ⟨Cube.weight v, by omega⟩ from Fin.ext hwf, h']
  have hline (t : K) := eval_update_layU_bot4V_eq_zero hMAR h.hW0R h.hA1R h.hB1R hαx t
  have hA0 : eval U (pderiv top4V R) = 0 := by
    rw [hU_layU]; have := (hline (layU R (x 0) (x 1) (x 2) (x 3) bot4V)).1; rwa [update_eq_self] at this
  have hB0 : eval U (killVarBT top4V R) = 0 := by
    rw [hU_layU]; have := (hline (layU R (x 0) (x 1) (x 2) (x 3) bot4V)).2; rwa [update_eq_self] at this
  have hreg (j : Fin 5) : eval (lower4 b j) (pderiv top4V R) ≠ 0 := by
    rw [(eval_layB_A_B hMAR x j).1]; exact hAx
  have hU_eq (i : Fin 5) : upLimB b (lowVal R b) i = U := by
    rw [hU_layU]; exact upLimB_layB_eq_layU hMAR hΔR hαx hAx i
  -- Off the 1-parameter special locus, `false_of_n1_off_special_locus` kills immediately!
  by_cases hsp : a 0 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 * g 0 = a 2 * g 2 ∧ a 1 * g 3 = a 2 * g 2
  · obtain ⟨ha0, ha3, ha4, ha52, ha12⟩ := hsp
    have hS0 : (0 : Fin 5) ∈ S1N1 := by decide
    have hS3 : (3 : Fin 5) ∈ S1N1 := by decide
    have hS4 : (4 : Fin 5) ∈ S1N1 := by decide
    have hSURJ : ∀ i ∈ S1N1, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
        ∀ v, v ≠ top4V → tauUp R b η i v = w v := fun _ hi ↦
      surj_n1 R b a g hg_1 hg_0 hg_2 hg_3 hW23 hi
    have hDr_van : ∀ n < r, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0 :=
      fun n hn ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hCR hn (midTriple x)
    have hvanQ_pole : ∀ v : Vertex 4, eval (poleW0 R x) (pderiv v R) = 0 :=
      eval_poleW0_pderiv_eq_zero_of_revN1_r2 h.hQ h.hΔ hr2 hαx
    -- `infUpSer` coeff 1 = `tauUp R b η' m'`!
    have hinf_tau (η' : Vertex 5 → K) (m' : Fin 5) :
        (fun v ↦ PowerSeries.coeff 1 (infUpSer R x (etaSer η') m' 0 v - PowerSeries.C (U v))) =
          tauUp R b η' m' := by
      -- Matches `genUpSer R (xShift0 R x 1) (etaSer η') m' 0 v` at coeff 1 since `r ≥ 2`!
      have hAs1 : eval (xShift0 R x 1) (allDegA R) ≠ 0 := by
        rw [eval_allDegA_xShift0 R hαx 1, mul_one]; exact hαx
      have hL0_eq (v : Vertex 4) :
          -eval (poleW0 R x) (pderiv bot4V (pderiv v R)) / eval (midTriple x) (allDegAlpha R) =
            -eval (splitProfX R x) (pderiv v R) / eval x (allDegA R) := by
        set t₀ := x 0 + eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R)
        have hxs : x = xShift0 R x t₀ := by funext i; fin_cases i <;> simp [xShift0, t₀]
        have ht₀ : t₀ ≠ 0 := fun h0 ↦ hAx (by rw [hxs, eval_allDegA_xShift0 R hαx t₀, h0, mul_zero])
        have hAt : eval x (allDegA R) = eval (midTriple x) (allDegAlpha R) * t₀ := by
          conv_lhs => rw [hxs]; exact eval_allDegA_xShift0 R hαx t₀
        have hsp' : eval (splitProfX R x) (pderiv v R) =
            t₀ * eval (poleW0 R x) (pderiv bot4V (pderiv v R)) := by
          have hlin := eval_update_of_degreeOf_le_one
            ((pderiv_degreeOf_le_bt v bot4V R).trans (hMAR bot4V)) (poleW0 R x) (poleW0 R x bot4V + t₀)
          have hlin0 := eval_update_of_degreeOf_le_one
            ((pderiv_degreeOf_le_bt v bot4V R).trans (hMAR bot4V)) (poleW0 R x) (poleW0 R x bot4V)
          have h1 : splitProfX R x = update (poleW0 R x) bot4V (poleW0 R x bot4V + t₀) := by
            conv_lhs => rw [hxs]; exact splitProfX_xShift0 R x t₀
          rw [← h1] at hlin; rw [update_eq_self, hvanQ_pole v] at hlin0
          linear_combination hlin - hlin0
        rw [hAt, hsp']; field_simp [hαx, ht₀]
      have hth1 (m : Fin 5) : theta1 R (xShift0 R x 1) η' m =
          ∑ k : Fin 6, a k * η' (Fin.insertNth m false (w2V k)) +
          ∑ p : Fin 4, g p * η' (Fin.insertNth m false (lagW3 p)) := by
        rw [theta1_xShift0 hMAR hΔR hαx one_ne_zero η' m]
        have hrew : (∑ v : Vertex 4, if v = top4V then (0 : K) else
            (-(eval (poleW0 R x) (pderiv bot4V (pderiv v R))) / eval (midTriple x) (allDegAlpha R) +
              (1 : K)⁻¹ * (-(eval (poleW0 R x) (pderiv v R)) / eval (midTriple x) (allDegAlpha R))) *
              η' (Fin.insertNth m false v)) =
            ∑ v ∈ Finset.univ.erase top4V,
              (-eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)) * η' (Fin.insertNth m false v) := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ top4V), ite_eq_left rfl, add_zero]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase hv), hvanQ_pole v, neg_zero, zero_div, mul_zero, add_zero, hL0_eq v]
        rw [hrew]
        have hpart : (Finset.univ.erase top4V : Finset (Vertex 4)) =
            ({bot4V} ∪ Finset.univ.image singV) ∪ (Finset.univ.image w2V ∪ Finset.univ.image lagW3) := by decide
        have hd1 : Disjoint ({bot4V} ∪ Finset.univ.image singV : Finset (Vertex 4))
            (Finset.univ.image w2V ∪ Finset.univ.image lagW3) := by decide
        have hd2 : Disjoint ({bot4V} : Finset (Vertex 4)) (Finset.univ.image singV) := by decide
        have hd3 : Disjoint (Finset.univ.image w2V : Finset (Vertex 4)) (Finset.univ.image lagW3) := by decide
        rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3]
        have h0_bot : ∑ v ∈ ({bot4V} : Finset (Vertex 4)),
            (-eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)) * η' (Fin.insertNth m false v) = 0 := by
          rw [Finset.sum_singleton, eval_splitProfX_pderiv_bot4V_eq_zero_s14 hCQ.multiAffine h.hvanQ hαx]; ring
        have h0_w1 : ∑ v ∈ Finset.univ.image singV,
            (-eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)) * η' (Fin.insertNth m false v) = 0 := by
          rw [Finset.sum_image (fun a' _ b' _ h' ↦ (by decide : ∀ p q : Fin 4, singV p = singV q → p = q) a' b' h')]
          exact Finset.sum_eq_zero fun p _ ↦ by
            rw [eval_splitProfX_pderiv_singV_eq_zero_of_flatPropBotPoleVanish hCQ.multiAffine h.hvanQ hαx p]; ring
        rw [h0_bot, h0_w1, zero_add, zero_add,
          Finset.sum_image (fun a' _ b' _ h' ↦ (by decide : ∀ p q : Fin 6, w2V p = w2V q → p = q) a' b' h'),
          Finset.sum_image (fun a' _ b' _ h' ↦ lagW3_injective h')]
      have hgen1 : (fun v ↦ PowerSeries.coeff 1 (genUpSer R (xShift0 R x 1) (etaSer η') m' 0 v - PowerSeries.C (U v))) =
          tauUp R b η' m' := by
        funext v; rw [coeff_one_genUpSer_sub]; unfold PoleJetGood.mt
        by_cases hvt : v = top4V
        · subst hvt; rw [ite_eq_left (show top4V = PoleJetGood.top4 from rfl), tauUp_top]
        · rw [ite_eq_right (show v ≠ PoleJetGood.top4 from hvt)]
          by_cases hv3 : Cube.weight v = 3
          · obtain ⟨q, rfl⟩ := (by decide : ∀ v' : Vertex 4, Cube.weight v' = 3 → ∃ q : Fin 4, v' = lagW3 q) v hv3
            have hidx : PoleJetGood.lagIdx (lagW3 q) = q := (by decide : ∀ q' : Fin 4, PoleJetGood.lagIdx (lagW3 q') = q') q
            rw [ite_eq_left hv3, hidx]; dsimp only; rw [hth1, hW23]
          · have hlt4 : Cube.weight (Fin.insertNth m' true v : Vertex 5) < 4 :=
              (by decide : ∀ (i' : Fin 5) (v' : Vertex 4), v' ≠ top4V → Cube.weight v' ≠ 3 →
                Cube.weight (Fin.insertNth i' true v' : Vertex 5) < 4) m' v hvt hv3
            rw [ite_eq_right hv3]; unfold tauUp; rw [ite_eq_left hlt4]; rfl
      rw [← hgen1]; funext v
      have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η' M) = 0 := fun M ↦ by simp [etaSer]
      have hagree : PowerSeries.coeff 1 (infUpSer R x (etaSer η') m' 0 v) =
          PowerSeries.coeff 1 (genUpSer R (xShift0 R x 1) (etaSer η') m' 0 v) := by
        unfold infUpSer genUpSer
        by_cases hlt : Cube.weight (Fin.insertNth m' true v : Vertex 5) < 4
        · have hne0 : Cube.weight (Fin.insertNth m' true v : Vertex 5) ≠ 0 := by
            have := (by decide : ∀ (i' : Fin 5) (v' : Vertex 4), Cube.weight (Fin.insertNth i' true v' : Vertex 5) = Cube.weight v' + 1) m' v
            omega
          rw [dite_eq_left hlt, dite_eq_left hlt, oneStepBg5_xShift0_eq R x 1 ⟨_, hlt⟩ hne0]
        · rw [dite_eq_right hlt, dite_eq_right hlt]
          by_cases heq4 : Cube.weight (Fin.insertNth m' true v : Vertex 5) = 4
          · rw [ite_eq_left heq4, ite_eq_left heq4]
            exact ((coeff_genLowerZ_xShift0_le_r hMAR hαx hDr_van one_ne_zero hu0 _).1 1 (by omega)).symm
          · rw [ite_eq_right heq4, ite_eq_right heq4]
      simp only [map_sub, hagree]
    -- Define `Λ := ∑ v, C (uCov15N1 g a v) * X v`!
    let Λ : MvPolynomial (Vertex 4) K := ∑ v : Vertex 4, C (uCov15N1 g a v) * X v
    have hΛ_hom : Λ.IsHomogeneous 1 :=
      MvPolynomial.IsHomogeneous.sum _ _ _ fun v _ ↦ by
        simpa using (isHomogeneous_C (Vertex 4) (uCov15N1 g a v)).mul (isHomogeneous_X K v)
    have hΛ_top : Λ.degreeOf top4V = 0 := by
      refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le top4V _ _).trans (Finset.sup_le fun v _ ↦ ?_))
      by_cases hv : v = top4V
      · subst hv; rw [uCov15N1_top, map_zero, zero_mul, MvPolynomial.degreeOf_zero]
      · exact (MvPolynomial.degreeOf_mul_le top4V _ _).trans (by
          rw [MvPolynomial.degreeOf_C, zero_add, MvPolynomial.degreeOf_X, ite_eq_right (Ne.symm hv)])
    have hΛ_w3 (q : Fin 4) : pderiv (lagW3 q) Λ = C (g q) := by
      dsimp only [Λ]; rw [map_sum, Finset.sum_eq_single (lagW3 q)]
      · rw [Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_eq_same, smul_eq_mul, smul_eq_mul,
          mul_zero, add_zero, mul_one,
          show lagW3 q = w23V ⟨q.1 + 6, by omega⟩ from by fin_cases q <;> rfl,
          uCov15N1_apply_w23V]
        fin_cases q <;> simp [uCov10, hg_1]
      · intro v _ hv
        rw [Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_eq_of_ne hv, smul_eq_mul, smul_eq_mul,
          mul_zero, mul_zero, add_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hΛ_inv (i : Fin 5) (η : Vertex 5 → K) : eval (tauUp R b η i) Λ = eval (tauUp R b η 0) Λ :=
      eval_tauUp_uCov15N1_special_s14 R b a g hg_1 hg_0 hg_2 hg_3 ha0 ha3 ha4 ha52 ha12 hW23 i η
    -- Minimal order `a_ord` and leading part `L` of `shiftPolyBT U (pderiv top4V R)`
    have hexA : ∃ n : ℕ, homogPartBT n (shiftPolyBT U (pderiv top4V R)) ≠ 0 :=
      exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (pderiv_top4V_ne_zero_aw3 hCR))
    set a_ord : ℕ := Nat.find hexA
    have hL_ne : homogPartBT a_ord (shiftPolyBT U (pderiv top4V R)) ≠ 0 := Nat.find_spec hexA
    have ha_lt : ∀ n < a_ord, homogPartBT n (shiftPolyBT U (pderiv top4V R)) = 0 := fun n hn ↦ by
      by_contra hne; exact Nat.find_min hexA hn hne
    have ha1 : 1 ≤ a_ord := by
      by_contra h0; have : a_ord = 0 := by omega
      rw [this] at hL_ne; exact hL_ne (homogPart_zero_shift_eq_zero _ U hA0)
    set L := homogPartBT a_ord (shiftPolyBT U (pderiv top4V R))
    have hLhom : L.IsHomogeneous a_ord := homogPartBT_isHomogeneous a_ord _
    have hL_MA (v : Vertex 4) : L.degreeOf v ≤ 1 :=
      (degreeOf_homogPartBT_le a_ord v _).trans
        (degreeOf_shiftPolyBT_le_aw3 U ((pderiv_degreeOf_le_bt top4V v R).trans (hMAR v)))
    have hL_top : L.degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le a_ord top4V _).trans_eq
        (degreeOf_shiftPolyBT_eq_zero U (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V))))
    -- Core step at any shift `c`: either we get `False` via `polePath` + `false_of_poleC_023_residue`,
    -- or `H = C μ * L`!
    have hcore (c : K) (k : ℕ) (hk_ne : homogPartBT k (shiftPolyBT U (topAt c R)) ≠ 0)
        (hk_lt : ∀ n < k, homogPartBT n (shiftPolyBT U (topAt c R)) = 0) :
        False ∨ ∃ μ : K, μ ≠ 0 ∧ homogPartBT k (shiftPolyBT U (topAt c R)) = C μ * L := by
      set H := homogPartBT k (shiftPolyBT U (topAt c R))
      have hk1 : 1 ≤ k := by
        by_contra h0; have : k = 0 := by omega
        dsimp only [H] at hk_ne
        rw [this] at hk_ne
        have htop0 : eval U (topAt c R) = 0 := by simp [topAt, hB0, hA0]
        exact hk_ne (homogPart_zero_shift_eq_zero _ U htop0)
      have hHhom : H.IsHomogeneous k := homogPartBT_isHomogeneous k _
      have hH_MA (v : Vertex 4) : H.degreeOf v ≤ 1 := by
        refine (degreeOf_homogPartBT_le k v _).trans (degreeOf_shiftPolyBT_le_aw3 U ?_)
        unfold topAt
        refine (MvPolynomial.degreeOf_add_le v _ _).trans (max_le (degreeOf_killVarBT_le (hMAR v)) ?_)
        exact (MvPolynomial.degreeOf_mul_le v _ _).trans (by
          rw [MvPolynomial.degreeOf_C, zero_add]; exact (pderiv_degreeOf_le_bt top4V v R).trans (hMAR v))
      have hH_top : H.degreeOf top4V = 0 := by
        refine Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V _).trans_eq
          (degreeOf_shiftPolyBT_eq_zero U ?_))
        unfold topAt
        refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le top4V _ _).trans (max_le
          (Nat.le_of_eq (degreeOf_killVarBT_self top4V R)) ?_))
        exact (MvPolynomial.degreeOf_mul_le top4V _ _).trans (by
          rw [MvPolynomial.degreeOf_C, zero_add, degreeOf_pderiv_self_eq_zero_bt (hMAR top4V)])
      -- Pairwise leading cross identity `H(τ_i) * L(τ_j) = H(τ_j) * L(τ_i)` for ALL `i, j : Fin 5`!
      have hpair_all (i j : Fin 5) (η : Vertex 5 → K) :
          eval (tauUp R b η i) H * eval (tauUp R b η j) L =
            eval (tauUp R b η j) H * eval (tauUp R b η i) L := by
        have hcr := leading_cross_of_topAt hCR b hreg U hU_eq c k a_ord hk_lt ha_lt η i j
        exact hcr
      -- Factor `G = gcd(H, L)`:
      let _ : GCDMonoid (MvPolynomial (Vertex 4) K) := UniqueFactorizationMonoid.toGCDMonoid _
      obtain ⟨H', L', hH_eq, hL_eq, hgcd_u⟩ := extract_gcd H L
      set G := gcd H L
      have hrel : IsRelPrime H' L' := gcd_isUnit_iff_isRelPrime.mp hgcd_u
      have hG_ne : G ≠ 0 := fun h0 ↦ hL_ne (by rw [hL_eq, h0, zero_mul])
      have hH'_ne : H' ≠ 0 := fun h0 ↦ hk_ne (by rw [hH_eq, h0, mul_zero])
      have hL'_ne : L' ≠ 0 := fun h0 ↦ hL_ne (by rw [hL_eq, h0, mul_zero])
      obtain ⟨dG, dH', _, hGhom, hH'hom⟩ :=
        isHomogeneous_of_mul_isHomogeneous hG_ne hH'_ne (hH_eq ▸ hHhom)
      obtain ⟨dG2, dL', _, hGhom2, hL'hom⟩ :=
        isHomogeneous_of_mul_isHomogeneous hG_ne hL'_ne (hL_eq ▸ hLhom)
      have hG_MA (v : Vertex 4) : G.degreeOf v ≤ 1 := by
        have h1 := hL_MA v; rw [hL_eq, degreeOf_mul_eq_aw3 v hG_ne hL'_ne] at h1; omega
      have hH'_MA (v : Vertex 4) : H'.degreeOf v ≤ 1 := by
        have h1 := hH_MA v; rw [hH_eq, degreeOf_mul_eq_aw3 v hG_ne hH'_ne] at h1; omega
      have hL'_MA (v : Vertex 4) : L'.degreeOf v ≤ 1 := by
        have h1 := hL_MA v; rw [hL_eq, degreeOf_mul_eq_aw3 v hG_ne hL'_ne] at h1; omega
      have hG_top : G.degreeOf top4V = 0 := by
        have h1 := hL_top; rw [hL_eq, degreeOf_mul_eq_aw3 top4V hG_ne hL'_ne] at h1; omega
      have hH'_top : H'.degreeOf top4V = 0 := by
        have h1 := hH_top; rw [hH_eq, degreeOf_mul_eq_aw3 top4V hG_ne hH'_ne] at h1; omega
      have hL'_top : L'.degreeOf top4V = 0 := by
        have h1 := hL_top; rw [hL_eq, degreeOf_mul_eq_aw3 top4V hG_ne hL'_ne] at h1; omega
      have hG_poly_ne (m' : Fin 5) (hm' : m' ∈ S1N1) : aeval (tauUpPoly R b m') G ≠ 0 := by
        obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG_ne
        obtain ⟨η, hη⟩ := hSURJ m' hm' w
        intro h0; have hev := congrArg (MvPolynomial.eval η) h0
        rw [map_zero, eval_aeval_s14] at hev
        have hτ : (fun v ↦ eval η (tauUpPoly R b m' v)) = tauUp R b η m' := funext fun v ↦ eval_tauUpPoly R b η m' v
        rw [hτ] at hev
        have hagree : eval (tauUp R b η m') G = eval w G := by
          rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
          congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
          by_cases hv : v = top4V
          · subst hv; have h0' : s top4V = 0 := Nat.eq_zero_of_le_zero (hG_top ▸ MvPolynomial.monomial_le_degreeOf top4V hs)
            rw [h0', pow_zero, pow_zero]
          · rw [hη v hv]
        rw [hagree] at hev; exact hw hev
      -- Helper closing `False` once `(H', L') = (C αH, C αL * Λ)` or `(C αH * Λ, C αL)`!
      have hclose_of_Λ {αH αL : K} (hαH : αH ≠ 0) (hαL : αL ≠ 0)
          (hpair_Λ : (H' = C αH ∧ L' = C αL * Λ) ∨ (H' = C αH * Λ ∧ L' = C αL)) : False := by
        have hHL : (H = G * C αH ∧ L = G * (C αL * Λ)) ∨ (H = G * (C αH * Λ) ∧ L = G * C αL) := by
          rcases hpair_Λ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by rw [hH_eq, h1], by rw [hL_eq, h2]⟩
          · exact Or.inr ⟨by rw [hH_eq, h1], by rw [hL_eq, h2]⟩
        let P_eta : MvPolynomial (Vertex 5) K :=
          aeval (tauUpPoly R b 0) G * aeval (tauUpPoly R b 3) G * aeval (tauUpPoly R b 4) G
        have hP_eta_ne : P_eta ≠ 0 :=
          mul_ne_zero (mul_ne_zero (hG_poly_ne 0 hS0) (hG_poly_ne 3 hS3)) (hG_poly_ne 4 hS4)
        have hG_ev (m' : Fin 5) (η : Vertex 5 → K) :
            eval η (aeval (tauUpPoly R b m') G) = eval (tauUp R b η m') G := by
          rw [eval_aeval_s14]; exact congrArg (fun f ↦ eval f G) (funext fun v ↦ eval_tauUpPoly R b η m' v)
        refine false_of_poleC_023_residue h hαx hW2Q_sum hr2 rfl hDr_ne_x hg_0 hg_1 hg_2 hg_3 hTR3 hP_eta_ne
          (fun η hη ↦ ?_) (fun η hη ↦ ?_)
        · simp only [P_eta, map_mul, hG_ev, mul_ne_zero_iff] at hη
          obtain ⟨K_c, B, hvan⟩ := polePath_partialFrac_of_P1_pair hMAR hCR.consistent hΔR hαx hAx
            h.hW0R h.hA1R h.hB1R hvanQ_pole hr2 hDr_van hk1 ha1 hk_lt ha_lt hαH hαL hG_MA hG_top
            hΛ_hom hΛ_top hΛ_w3 hHL (i := 3) (j := 4)
            (fun η' ↦ by rw [hΛ_inv 3 η', hΛ_inv 4 η']) hinf_tau hη.1.2 hη.2
          refine ⟨K_c, B, fun t htB ht_good ↦ ?_⟩
          have h0 := hvan t htB ht_good
          simp only [Fin.sum_univ_four, hg_1, zero_mul, zero_div] at h0
          have hs30 : (3 : Fin 5).succAbove 0 = 0 := by decide
          have hs32 : (3 : Fin 5).succAbove 2 = 2 := by decide
          have hs33 : (3 : Fin 5).succAbove 3 = 4 := by decide
          have hs40 : (4 : Fin 5).succAbove 0 = 0 := by decide
          have hs42 : (4 : Fin 5).succAbove 2 = 2 := by decide
          have hs43 : (4 : Fin 5).succAbove 3 = 3 := by decide
          rw [hs30, hs32, hs33, hs40, hs42, hs43] at h0
          linear_combination h0
        · simp only [P_eta, map_mul, hG_ev, mul_ne_zero_iff] at hη
          obtain ⟨K_c, B, hvan⟩ := polePath_partialFrac_of_P1_pair hMAR hCR.consistent hΔR hαx hAx
            h.hW0R h.hA1R h.hB1R hvanQ_pole hr2 hDr_van hk1 ha1 hk_lt ha_lt hαH hαL hG_MA hG_top
            hΛ_hom hΛ_top hΛ_w3 hHL (i := 0) (j := 3)
            (fun η' ↦ by rw [hΛ_inv 0 η', hΛ_inv 3 η']) hinf_tau hη.1.1 hη.1.2
          refine ⟨K_c, B, fun t htB ht_good ↦ ?_⟩
          have h0 := hvan t htB ht_good
          simp only [Fin.sum_univ_four, hg_1, zero_mul, zero_div] at h0
          have hs00 : (0 : Fin 5).succAbove 0 = 1 := by decide
          have hs02 : (0 : Fin 5).succAbove 2 = 3 := by decide
          have hs03 : (0 : Fin 5).succAbove 3 = 4 := by decide
          have hs30 : (3 : Fin 5).succAbove 0 = 0 := by decide
          have hs32 : (3 : Fin 5).succAbove 2 = 2 := by decide
          have hs33 : (3 : Fin 5).succAbove 3 = 4 := by decide
          rw [hs00, hs02, hs03, hs30, hs32, hs33] at h0
          linear_combination h0
      -- Classify `(H', L')` in BOTH subcases (`a ≠ 0` vs `a = 0`)!
      have hpair_S1N1 (i : Fin 5) (hi : i ∈ S1N1) (j : Fin 5) (hj : j ∈ S1N1) (η : Vertex 5 → K) :
          eval (tauUp R b η i) H' * eval (tauUp R b η j) L' =
            eval (tauUp R b η j) H' * eval (tauUp R b η i) L' := by
        have hpoly0 : (aeval (tauUpPoly R b i) G * aeval (tauUpPoly R b j) G) *
            (aeval (tauUpPoly R b i) H' * aeval (tauUpPoly R b j) L' -
              aeval (tauUpPoly R b j) H' * aeval (tauUpPoly R b i) L') = 0 := by
          refine MvPolynomial.funext fun η' ↦ ?_
          simp only [map_mul, map_sub, map_zero, eval_aeval_s14]
          have hτ (m' : Fin 5) : (fun v ↦ eval η' (tauUpPoly R b m' v)) = tauUp R b η' m' :=
            funext fun v ↦ eval_tauUpPoly R b η' m' v
          simp only [hτ]
          have h1 := hpair_all i j η'
          rw [hH_eq, hL_eq, map_mul, map_mul, map_mul, map_mul] at h1
          linear_combination h1
        have hdiff0 := (mul_eq_zero.mp hpoly0).resolve_left (mul_ne_zero (hG_poly_ne i hi) (hG_poly_ne j hj))
        have hev := congrArg (MvPolynomial.eval η) hdiff0
        simp only [map_sub, map_mul, map_zero, eval_aeval_s14] at hev
        have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly R b m' v)) = tauUp R b η m' :=
          funext fun v ↦ eval_tauUpPoly R b η m' v
        simp only [hτ] at hev
        exact sub_eq_zero.mp hev
      have hL'_S1N1_ne (j : Fin 5) (hj : j ∈ S1N1) : aeval (tauUpPoly R b j) L' ≠ 0 := by
        obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hL'_ne
        obtain ⟨η, hη⟩ := hSURJ j hj w
        intro h0; have hev := congrArg (MvPolynomial.eval η) h0
        rw [map_zero, eval_aeval_s14] at hev
        have hτ : (fun v ↦ eval η (tauUpPoly R b j v)) = tauUp R b η j := funext fun v ↦ eval_tauUpPoly R b η j v
        rw [hτ] at hev
        have hagree : eval (tauUp R b η j) L' = eval w L' := by
          rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
          congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
          by_cases hv : v = top4V
          · subst hv; have h0' : s top4V = 0 := Nat.eq_zero_of_le_zero (hL'_top ▸ MvPolynomial.monomial_le_degreeOf top4V hs)
            rw [h0', pow_zero, pow_zero]
          · rw [hη v hv]
        rw [hagree] at hev; exact hw hev
      have htrans_S1N1 := transInv_of_hpair_asym (S_out := S1N1) (S_in := S1N1) (R := R) (b := b)
        hSURJ hH'_top hL'_top hL'_ne hrel hL'_S1N1_ne hpair_S1N1
      rw [← kerImgClosure_eq_asym] at htrans_S1N1
      by_cases ha_ne : ∃ k' : Fin 6, a k' ≠ 0
      · -- `a ≠ 0` on the special locus: `uCov15N1_codim1` pins `H', L'` to `{C α, C α * Λ}`!
        have hcodim := uCov15N1_codim1 R b a g hg_1 hg_0 hg_2 hg_3 hW23 ha_ne
        have hpoly_Λ (P : MvPolynomial (Vertex 4) K) (dP : ℕ) (hP_ne : P ≠ 0) (hPhom : P.IsHomogeneous dP)
            (hPMA : ∀ v, P.degreeOf v ≤ 1) (hPtop : P.degreeOf top4V = 0)
            (hP_tr : ∀ v ∈ kerImgClosure S1N1 R b, ∀ w, eval (w + v) P = eval w P) :
            (dP = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨ (dP = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * Λ) := by
          let e0 : Vertex 4 → K := Pi.single (lagW3 0) 1
          have hP_smul (t : K) (x : Vertex 4 → K) : eval (t • x) P = t ^ dP * eval x P := by
            rw [eval_eq', eval_eq', Finset.mul_sum]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hsd : s.sum (fun _ k ↦ k) = dP := isHomog_sum_eq_s14 hPhom (MvPolynomial.mem_support_iff.mp hs)
            have hprod : (∏ v : Vertex 4, (t * x v) ^ s v) = t ^ dP * ∏ v : Vertex 4, x v ^ s v := by
              simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
              have hsum : ∑ v : Vertex 4, s v = dP := by rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hsd
              rw [hsum]
            simp only [Pi.smul_apply, smul_eq_mul, hprod]; ring
          have hΛ_e0 : eval e0 Λ = g 0 := by
            dsimp only [Λ]; rw [map_sum, Finset.sum_eq_single (lagW3 0)]
            · simp [e0, show lagW3 0 = w23V 6 from rfl, uCov15N1_apply_w23V, uCov10]
            · intro v _ hv; simp [e0, Pi.single_eq_of_ne hv]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          have hP_eq : P = C (eval e0 P / g 0 ^ dP) * Λ ^ dP := by
            refine MvPolynomial.funext fun w ↦ ?_
            set lam : K := eval w Λ / g 0
            let u : Vertex 4 → K := update (w - lam • e0) top4V 0
            have hu_top : u top4V = 0 := update_self _ _ _
            have hu_orth : ∑ v : Vertex 4, uCov15N1 g a v * u v = 0 := by
              have hΛw : eval w Λ = ∑ v : Vertex 4, uCov15N1 g a v * w v := by
                dsimp only [Λ]; rw [map_sum]; refine Finset.sum_congr rfl fun v _ ↦ by simp
              have hsum : ∑ v : Vertex 4, uCov15N1 g a v * u v =
                  (∑ v : Vertex 4, uCov15N1 g a v * w v) - lam * g 0 := by
                have hrep (v : Vertex 4) : uCov15N1 g a v * u v =
                    uCov15N1 g a v * w v - lam * (uCov15N1 g a v * e0 v) := by
                  by_cases hv : v = top4V
                  · subst hv; rw [uCov15N1_top]; ring
                  · dsimp only [u]; rw [update_of_ne hv]; simp [Pi.sub_apply, Pi.smul_apply]; ring
                simp_rw [hrep, Finset.sum_sub_distrib, ← Finset.mul_sum]
                congr 1; congr 1
                rw [Finset.sum_eq_single (lagW3 0)]
                · simp [e0, show lagW3 0 = w23V 6 from rfl, uCov15N1_apply_w23V, uCov10]
                · intro v _ hv; simp [e0, Pi.single_eq_of_ne hv]
                · intro hnot; exact absurd (Finset.mem_univ _) hnot
              rw [hsum, ← hΛw]; dsimp only [lam]; rw [div_mul_cancel₀ _ hg_0, sub_self]
            have htr := hP_tr u (hcodim u hu_top hu_orth) (lam • e0)
            have hagree : eval (lam • e0 + u) P = eval w P := by
              rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
              congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
              by_cases hv : v = top4V
              · subst hv; have h0' : s top4V = 0 := Nat.eq_zero_of_le_zero (hPtop ▸ MvPolynomial.monomial_le_degreeOf top4V hs)
                rw [h0', pow_zero, pow_zero]
              · dsimp only [u]; simp [update_of_ne hv]
            rw [hagree, hP_smul lam e0] at htr
            rw [htr, map_mul, map_pow, eval_C]
            dsimp only [lam]; rw [div_pow]; ring
          have he0_ne : eval e0 P ≠ 0 := fun h0' ↦ hP_ne (by rw [hP_eq, h0', zero_div, map_zero, zero_mul])
          have hd_le1 : dP ≤ 1 := by
            let f : Polynomial K := MvPolynomial.eval₂ Polynomial.C
              (fun v : Vertex 4 ↦ if v = lagW3 0 then Polynomial.X else 0) P
            have hf_ev (t : K) : f.eval t = t ^ dP * eval e0 P := by
              have h1_gen (F' : MvPolynomial (Vertex 4) K) :
                  (MvPolynomial.eval₂ Polynomial.C
                    (fun v : Vertex 4 ↦ if v = lagW3 0 then Polynomial.X else 0) F').eval t = eval (t • e0) F' := by
                induction F' using MvPolynomial.induction_on with
                | C α => simp
                | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
                | mul_X p v ih =>
                  simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
                  by_cases hv : v = lagW3 0
                  · subst hv; simp [e0]
                  · simp [hv, e0, Pi.single_eq_of_ne hv]
              rw [h1_gen P, hP_smul t e0]
            have hf_eq : f = Polynomial.C (eval e0 P) * Polynomial.X ^ dP :=
              Polynomial.funext fun t ↦ by rw [hf_ev t, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
            have hf_coeff : f.coeff dP = P.coeff (Finsupp.single (lagW3 0) dP) := by
              dsimp only [f]; conv_lhs => rw [P.as_sum]
              rw [eval₂_sum, Polynomial.finsetSum_coeff]
              rw [Finset.sum_eq_single (Finsupp.single (lagW3 0) dP)]
              · rw [eval₂_monomial, Finsupp.prod_single_index (by simp), ite_eq_left rfl,
                  Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
              · intro s hs hne; rw [eval₂_monomial]
                by_cases hother : ∃ v : Vertex 4, v ≠ lagW3 0 ∧ s v ≠ 0
                · obtain ⟨v, hv0, hsv⟩ := hother
                  have hprod0 : (s.prod fun u e ↦ (if u = lagW3 0 then (Polynomial.X : Polynomial K) else 0) ^ e) = 0 :=
                    Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hsv) (by dsimp only; rw [ite_eq_right hv0, zero_pow hsv])
                  rw [hprod0, mul_zero, Polynomial.coeff_zero]
                · push Not at hother
                  have hs_eq : s = Finsupp.single (lagW3 0) (s (lagW3 0)) := by
                    ext v; by_cases hv : v = lagW3 0
                    · subst hv; simp
                    · rw [Finsupp.single_eq_of_ne hv]; exact hother v hv
                  have hsd : s (lagW3 0) ≠ dP := fun heq ↦ hne (by rw [hs_eq, heq])
                  rw [hs_eq, Finsupp.prod_single_index (by simp), ite_eq_left rfl,
                    Polynomial.coeff_C_mul_X_pow, ite_eq_right hsd.symm]
              · intro hnot
                rw [MvPolynomial.notMem_support_iff.mp hnot, eval₂_monomial, map_zero, zero_mul, Polynomial.coeff_zero]
            have hmem : Finsupp.single (lagW3 0) dP ∈ P.support :=
              MvPolynomial.mem_support_iff.mpr (by rw [← hf_coeff, hf_eq, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]; exact he0_ne)
            simpa [Finsupp.single_eq_same] using (MvPolynomial.monomial_le_degreeOf (lagW3 0) hmem).trans (hPMA _)
          rcases (show dP = 0 ∨ dP = 1 by omega) with rfl | rfl
          · exact Or.inl ⟨rfl, eval e0 P, he0_ne, by simpa using hP_eq⟩
          · exact Or.inr ⟨rfl, eval e0 P / g 0, div_ne_zero he0_ne hg_0, by simpa using hP_eq⟩
        rcases hpoly_Λ H' dH' hH'_ne hH'hom hH'_MA hH'_top (fun v hv w ↦ (htrans_S1N1 v hv w).1) with
            ⟨_, αH, hαH, hH'C⟩ | ⟨_, αH, hαH, hH'Λ⟩ <;>
        rcases hpoly_Λ L' dL' hL'_ne hL'hom hL'_MA hL'_top (fun v hv w ↦ (htrans_S1N1 v hv w).2) with
            ⟨_, αL, hαL, hL'C⟩ | ⟨_, αL, hαL, hL'Λ⟩
        · right; refine ⟨αH / αL, div_ne_zero hαH hαL, ?_⟩
          rw [hH_eq, hL_eq, hH'C, hL'C, ← mul_assoc, mul_comm (C (αH / αL)) G, mul_assoc, ← map_mul, div_mul_cancel₀ _ hαL]
        · exact Or.inl (hclose_of_Λ hαH hαL (Or.inl ⟨hH'C, hL'Λ⟩))
        · exact Or.inl (hclose_of_Λ hαH hαL (Or.inr ⟨hH'Λ, hL'C⟩))
        · exfalso
          have hu : IsUnit Λ := hrel ⟨C αH, by rw [hH'Λ, mul_comm]⟩ ⟨C αL, by rw [hL'Λ, mul_comm]⟩
          obtain ⟨w, hw⟩ := hu.exists_right_inv
          have hev := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) hw
          simp [Λ] at hev
      · -- `a = 0`: `bot4V` and `singV 0..3` are killed by `kerImgClosure S1N1 R b`, reducing to `Fin 10`!
        push Not at ha_ne
        have hW23_0 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
            tauUp R b η i (lagW3 q) =
              ∑ r' : Fin 6, (0 : K) * η (Fin.insertNth (i.succAbove q) false (w2V r')) +
              ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) := by
          intro η i q; rw [hW23 η i q]; simp_rw [ha_ne]
        have hbot_ker : (Pi.single bot4V (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N1 R b :=
          bot4V_mem_kerImgClosure_n1 R b (fun _ ↦ 0) g hW23_0
        have hsing_ker (p : Fin 4) : (Pi.single (singV p) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N1 R b := by
          have hsp0 : ∀ u₅ i' j', vw2Vec g (fun _ : Fin 6 ↦ (0 : K)) u₅ j' i' = 0 := by
            have hw0 (u₅ : Vertex 5) (m' : Fin 5) : w3Spill (fun _ : Fin 6 ↦ (0 : K)) u₅ m' = 0 := by
              funext k'; fin_cases k' <;> simp [w3Spill, w3SpillQ]
            have hA0 (m' : Fin 5) : A10Mat g m' 0 = 0 := by
              funext k'; fin_cases m' <;> fin_cases k' <;> simp [A10Mat]
            have hAi0 (m' : Fin 5) : A10MatInv g m' 0 = 0 := by
              funext k'; fin_cases m' <;> fin_cases k' <;> simp [A10MatInv]
            intro u₅ i' j'; unfold vw2Vec T10; rw [hw0, hw0, hAi0, hA0, sub_self]
          fin_cases p
          · have h1 := w1Lift_mem_kerImgClosure_n1 R b (fun _ ↦ (0 : K)) g hg_1 hg_0 hg_2 hg_3 hW23_0
              hS4 hS3 (u₅ := ![true, false, false, false, true]) (by decide) (by decide) (by decide)
            rw [hsp0, embed10_zero, add_zero] at h1
            rwa [show Fin.removeNth (4 : Fin 5) ![true, false, false, false, true] = singV 0 by decide] at h1
          · have h1 := w1Lift_mem_kerImgClosure_n1 R b (fun _ ↦ (0 : K)) g hg_1 hg_0 hg_2 hg_3 hW23_0
              hS4 hS3 (u₅ := ![false, true, false, false, true]) (by decide) (by decide) (by decide)
            rw [hsp0, embed10_zero, add_zero] at h1
            rwa [show Fin.removeNth (4 : Fin 5) ![false, true, false, false, true] = singV 1 by decide] at h1
          · have h1 := w1Lift_mem_kerImgClosure_n1 R b (fun _ ↦ (0 : K)) g hg_1 hg_0 hg_2 hg_3 hW23_0
              hS4 hS3 (u₅ := ![false, false, true, false, true]) (by decide) (by decide) (by decide)
            rw [hsp0, embed10_zero, add_zero] at h1
            rwa [show Fin.removeNth (4 : Fin 5) ![false, false, true, false, true] = singV 2 by decide] at h1
          · have h1 := w1Lift_mem_kerImgClosure_n1 R b (fun _ ↦ (0 : K)) g hg_1 hg_0 hg_2 hg_3 hW23_0
              hS3 hS0 (u₅ := ![false, false, false, true, true]) (by decide) (by decide) (by decide)
            rw [hsp0, embed10_zero, add_zero] at h1
            rwa [show Fin.removeNth (3 : Fin 5) ![false, false, false, true, true] = singV 3 by decide] at h1
        have hdeg0_ker (v : Vertex 4) (hv : (Pi.single v (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1N1 R b) :
            H'.degreeOf v = 0 ∧ L'.degreeOf v = 0 := by
          have hkill (P : MvPolynomial (Vertex 4) K) (hPMA : P.degreeOf v ≤ 1)
              (hPtr : ∀ w, eval (w + (-w v) • (Pi.single v (1 : K) : Vertex 4 → K)) P = eval w P) :
              P.degreeOf v = 0 := by
            have heq : killVarBT v P = P := MvPolynomial.funext fun w ↦ by
              rw [eval_killVarBT]
              have hupd : w + (-w v) • (Pi.single v (1 : K) : Vertex 4 → K) = update w v 0 := by
                funext u; by_cases hu : u = v
                · subst hu; simp [update_self]
                · simp [hu, Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hu]
              rw [← hupd]; exact hPtr w
            rw [← heq]; exact degreeOf_killVarBT_self v P
          exact ⟨hkill H' (hH'_MA v) fun w ↦ (htrans_S1N1 _ (Submodule.smul_mem _ (-w v) hv) w).1,
                 hkill L' (hL'_MA v) fun w ↦ (htrans_S1N1 _ (Submodule.smul_mem _ (-w v) hv) w).2⟩
        obtain ⟨hH'_bot, hL'_bot⟩ := hdeg0_ker bot4V hbot_ker
        have hH'_w1 (p : Fin 4) : H'.degreeOf (singV p) = 0 := (hdeg0_ker (singV p) (hsing_ker p)).1
        have hL'_w1 (p : Fin 4) : L'.degreeOf (singV p) = 0 := (hdeg0_ker (singV p) (hsing_ker p)).2
        set P_H := restrictW23 H'
        set P_L := restrictW23 L'
        have hH'_ren : rename w23V P_H = H' := rename_w23V_restrictW23 hH'_bot hH'_top hH'_w1
        have hL'_ren : rename w23V P_L = L' := rename_w23V_restrictW23 hL'_bot hL'_top hL'_w1
        have hPH_ne : P_H ≠ 0 := fun h0 ↦ hH'_ne (by rw [← hH'_ren, h0, map_zero])
        have hPL_ne : P_L ≠ 0 := fun h0 ↦ hL'_ne (by rw [← hL'_ren, h0, map_zero])
        have hPH_hom : P_H.IsHomogeneous dH' := isHomogeneous_of_rename_w23V (by rw [hH'_ren]; exact hH'hom)
        have hPL_hom : P_L.IsHomogeneous dL' := isHomogeneous_of_rename_w23V (by rw [hL'_ren]; exact hL'hom)
        have hPH_MA (k' : Fin 10) : P_H.degreeOf k' ≤ 1 := by rw [← degreeOf_rename_w23V, hH'_ren]; exact hH'_MA (w23V k')
        have hPL_MA (k' : Fin 10) : P_L.degreeOf k' ≤ 1 := by rw [← degreeOf_rename_w23V, hL'_ren]; exact hL'_MA (w23V k')
        have hrel10 : IsRelPrime P_H P_L := by
          intro D hDH hDL
          have hD_H' : rename w23V D ∣ H' := by obtain ⟨M, hM⟩ := hDH; exact ⟨rename w23V M, by rw [← map_mul, ← hM, hH'_ren]⟩
          have hD_L' : rename w23V D ∣ L' := by obtain ⟨M, hM⟩ := hDL; exact ⟨rename w23V M, by rw [← map_mul, ← hM, hL'_ren]⟩
          obtain ⟨W, hW⟩ := (hrel hD_H' hD_L').exists_right_inv
          refine isUnit_iff_exists_inv.mpr ⟨restrictW23 W, ?_⟩
          have h1 := congrArg restrictW23 hW
          unfold restrictW23 at h1 ⊢
          rw [map_mul, map_one] at h1
          exact (restrictW23_rename_w23V D ▸ h1)
        have hP1_eq_Λ : rename w23V (P1Poly g) = Λ := by
          refine MvPolynomial.funext fun w ↦ ?_
          rw [eval_rename]; dsimp only [Λ]; rw [map_sum]
          have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
          have hset : (Finset.univ : Finset (Vertex 4)) =
              ({top4V, bot4V} ∪ Finset.univ.image singV) ∪ Finset.univ.image w23V := by decide
          have hd1 : Disjoint ({top4V, bot4V} ∪ Finset.univ.image singV : Finset (Vertex 4))
              (Finset.univ.image w23V) := by decide
          have hd2 : Disjoint ({top4V, bot4V} : Finset (Vertex 4)) (Finset.univ.image singV) := by decide
          rw [hset, Finset.sum_union hd1, Finset.sum_union hd2]
          have h0_tb : ∑ v ∈ ({top4V, bot4V} : Finset (Vertex 4)), MvPolynomial.eval w (C (uCov15N1 g a v) * X v) = 0 := by
            rw [Finset.sum_pair (by decide : top4V ≠ bot4V)]
            simp [uCov15N1_top, uCov15N1_bot]
          have h0_s : ∑ v ∈ Finset.univ.image singV, MvPolynomial.eval w (C (uCov15N1 g a v) * X v) = 0 := by
            have ha_fun : a = fun _ ↦ 0 := funext ha_ne
            have hsp0 : ∀ u₅ i, w3Spill (fun _ : Fin 6 ↦ (0 : K)) u₅ i = 0 := fun u₅ i ↦ by
              ext k; fin_cases k <;> simp [w3Spill, w3SpillQ]
            have hvw0 : ∀ u₅ j i k, vw2Vec g (fun _ : Fin 6 ↦ (0 : K)) u₅ j i k = 0 := fun u₅ j i k ↦ by
              have hinv0 : A10MatInv g j 0 = 0 := by
                ext r; fin_cases j <;> fin_cases r <;> simp [A10MatInv]
              have hmat0 : A10Mat g i 0 = 0 := by
                ext r; fin_cases i <;> fin_cases r <;> simp [A10Mat]
              simp [vw2Vec, hsp0, T10, hinv0, hmat0]
            rw [Finset.sum_image (fun x' _ y' _ h' ↦ (by decide : ∀ p q : Fin 4, singV p = singV q → p = q) x' y' h'), ha_fun]
            refine Finset.sum_eq_zero fun p _ ↦ ?_
            fin_cases p <;> simp [uCov15N1, hvw0]
          rw [h0_tb, h0_s, zero_add, zero_add, Finset.sum_image (fun x' _ y' _ h' ↦ w23V_injective h')]
          unfold P1Poly; rw [map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [map_mul, eval_C, eval_X, Function.comp_apply, uCov15N1_apply_w23V]
        -- Factor `aeval (A10Poly g i) P_H` / `P_L` whenever `aeval (tauUpPoly R b i) G ≠ 0`!
        have hA_ev (m' : Fin 5) (P : MvPolynomial (Fin 10) K) (z : Fin 10 → K) :
            eval (tauUp R b (embedEdge z) m') (rename w23V P) = eval z (aeval (A10Poly g m') P) := by
          rw [eval_rename, eval_aeval_A10Poly]
          exact congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun k' ↦ by
            have hτ := tauUp_embedEdge_eq R b (fun _ ↦ 0) g hW23_0 z m'
            have hk := congrFun hτ (w23V k')
            exact hk.trans (embed10_apply_w23V _ k'))
        have hfac_of_G (i : Fin 5) (hGi : aeval (tauUpPoly R b i) G ≠ 0) :
            ∃ ci : K, aeval (A10Poly g i) P_H = C ci * aeval (A10Poly g 0) P_H ∧
                      aeval (A10Poly g i) P_L = C ci * aeval (A10Poly g 0) P_L := by
          have hcr : aeval (A10Poly g i) P_H * aeval (A10Poly g 0) P_L =
              aeval (A10Poly g 0) P_H * aeval (A10Poly g i) P_L := by
            have hpoly0 : (aeval (tauUpPoly R b i) G * aeval (tauUpPoly R b 0) G) *
                (aeval (tauUpPoly R b i) H' * aeval (tauUpPoly R b 0) L' -
                  aeval (tauUpPoly R b 0) H' * aeval (tauUpPoly R b i) L') = 0 := by
              refine MvPolynomial.funext fun η' ↦ ?_
              simp only [map_mul, map_sub, map_zero, eval_aeval_s14]
              have hτ (m' : Fin 5) : (fun v ↦ eval η' (tauUpPoly R b m' v)) = tauUp R b η' m' :=
                funext fun v ↦ eval_tauUpPoly R b η' m' v
              simp only [hτ]
              have h1 := hpair_all i 0 η'
              rw [hH_eq, hL_eq, map_mul, map_mul, map_mul, map_mul] at h1
              linear_combination h1
            have hdiff0 := (mul_eq_zero.mp hpoly0).resolve_left (mul_ne_zero hGi (hG_poly_ne 0 hS0))
            refine MvPolynomial.funext fun z ↦ ?_
            have hev := congrArg (MvPolynomial.eval (embedEdge z)) hdiff0
            simp only [map_sub, map_mul, map_zero, eval_aeval_s14] at hev
            have hτ (m' : Fin 5) : (fun v ↦ eval (embedEdge z) (tauUpPoly R b m' v)) = tauUp R b (embedEdge z) m' :=
              funext fun v ↦ eval_tauUpPoly R b (embedEdge z) m' v
            simp only [hτ, ← hH'_ren, ← hL'_ren, hA_ev] at hev
            simp only [map_mul]; exact sub_eq_zero.mp hev
          -- `aeval (A10Poly g 0) P_H` and `aeval (A10Poly g 0) P_L` are coprime (invertible `A10Mat g 0`)!
          have hrel0 : IsRelPrime (aeval (A10Poly g 0) P_H) (aeval (A10Poly g 0) P_L) := by
            intro D hDH hDL
            have hinv0 (P : MvPolynomial (Fin 10) K) : aeval (A10InvPoly g 0) (aeval (A10Poly g 0) P) = P :=
              aeval_A10InvPoly_A10Poly_s14 hg_1 hg_0 hg_2 hg_3 hS0 P
            have hD1 : aeval (A10InvPoly g 0) D ∣ P_H := by
              obtain ⟨M, hM⟩ := hDH; exact ⟨aeval (A10InvPoly g 0) M, by rw [← map_mul, ← hM, hinv0]⟩
            have hD2 : aeval (A10InvPoly g 0) D ∣ P_L := by
              obtain ⟨M, hM⟩ := hDL; exact ⟨aeval (A10InvPoly g 0) M, by rw [← map_mul, ← hM, hinv0]⟩
            obtain ⟨W, hW⟩ := (hrel10 hD1 hD2).exists_right_inv
            refine isUnit_iff_exists_inv.mpr ⟨aeval (A10Poly g 0) W, ?_⟩
            have h1 := congrArg (aeval (A10Poly g 0)) hW
            rw [map_mul, map_one, aeval_A10Poly_A10InvPoly_s14 hg_1 hg_0 hg_2 hg_3 hS0 D] at h1
            exact h1
          have hA0L_ne : aeval (A10Poly g 0) P_L ≠ 0 := fun h0 ↦ hPL_ne (by
            rw [← aeval_A10InvPoly_A10Poly_s14 hg_1 hg_0 hg_2 hg_3 hS0 P_L, h0, map_zero])
          have hdvd : aeval (A10Poly g 0) P_L ∣ aeval (A10Poly g i) P_L :=
            hrel0.symm.dvd_of_dvd_mul_left ⟨aeval (A10Poly g i) P_H, by rw [← hcr, mul_comm]⟩
          obtain ⟨M, hM⟩ := hdvd
          have hM_hom : M.IsHomogeneous 0 := by
            by_cases hM0 : M = 0
            · rw [hM0]; exact MvPolynomial.isHomogeneous_zero _ _ 0
            · obtain ⟨d1, d2, hsum, h1, h2⟩ := isHomogeneous_of_mul_isHomogeneous hA0L_ne hM0
                (by rw [← hM]; exact aeval_linPoly10_isHomogeneous_s14 (A10Mat g i) hPL_hom)
              obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hA0L_ne
              have hd1a := isHomog_sum_eq_s14 h1 (MvPolynomial.mem_support_iff.mp hs)
              have hd1b := isHomog_sum_eq_s14 (aeval_linPoly10_isHomogeneous_s14 (A10Mat g 0) hPL_hom) (MvPolynomial.mem_support_iff.mp hs)
              have hd20 : d2 = 0 := by omega
              rwa [hd20] at h2
          set m₀ : K := M.coeff 0
          have hM_C : M = C m₀ := by
            ext s; rw [coeff_C]
            by_cases hs : s = 0
            · subst hs; simp [m₀]
            · rw [ite_eq_right (Ne.symm hs)]; by_contra hne
              have hsd := isHomog_sum_eq_s14 hM_hom hne
              obtain ⟨k', hk'⟩ := Finsupp.support_nonempty_iff.mpr hs
              have hle := Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hk'
              have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk')
              have hsum_eq : ∑ j ∈ s.support, s j = s.sum (fun _ e ↦ e) := rfl
              omega
          refine ⟨m₀, ?_, by rw [hM, hM_C, mul_comm]⟩
          rw [hM, hM_C] at hcr
          exact mul_right_cancel₀ hA0L_ne (by linear_combination hcr)
        have hclass_both :
            ((dH' = 0 ∧ ∃ α : K, α ≠ 0 ∧ P_H = C α) ∨ (dH' = 1 ∧ ∃ α : K, α ≠ 0 ∧ P_H = C α * P1Poly g)) ∧
            ((dL' = 0 ∧ ∃ α : K, α ≠ 0 ∧ P_L = C α) ∨ (dL' = 1 ∧ ∃ α : K, α ≠ 0 ∧ P_L = C α * P1Poly g)) := by
          by_cases hG12 : aeval (tauUpPoly R b 1) G ≠ 0 ∧ aeval (tauUpPoly R b 2) G ≠ 0
          · have hG_all (i : Fin 5) : aeval (tauUpPoly R b i) G ≠ 0 := by
              fin_cases i
              · exact hG_poly_ne 0 hS0
              · exact hG12.1
              · exact hG12.2
              · exact hG_poly_ne 3 hS3
              · exact hG_poly_ne 4 hS4
            choose c_fac hcH hcL using fun i : Fin 5 ↦ hfac_of_G i (hG_all i)
            have hc_ne (i : Fin 5) (hi : i ∈ S1N1) : c_fac i ≠ 0 := fun h0' ↦ hPL_ne (by
              have h0L : aeval (A10Poly g i) P_L = 0 := by rw [hcL i, h0', map_zero, zero_mul]
              rw [← aeval_A10InvPoly_A10Poly_s14 hg_1 hg_0 hg_2 hg_3 hi P_L, h0L, map_zero])
            exact ⟨multiaffine_gamma_semiInv_classify_n1 hg_1 hg_0 hg_2 hg_3 hPH_ne hPH_hom hPH_MA
                (hc_ne 0 hS0) (hc_ne 3 hS3) (hc_ne 4 hS4) hcH,
              multiaffine_gamma_semiInv_classify_n1 hg_1 hg_0 hg_2 hg_3 hPL_ne hPL_hom hPL_MA
                (hc_ne 0 hS0) (hc_ne 3 hS3) (hc_ne 4 hS4) hcL⟩
          · -- `G(τ_1) = 0 ∨ G(τ_2) = 0` → `G` depends on some `w23V k₀`, so `pderiv k₀ P_H = 0, pderiv k₀ P_L = 0`!
            have hG_dep : ∃ k₀ : Fin 10, 1 ≤ G.degreeOf (w23V k₀) := by
              by_contra hall0; push Not at hall0
              obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 5, aeval (tauUpPoly R b i₀) G = 0 := by
                by_cases h1 : aeval (tauUpPoly R b 1) G = 0
                · exact ⟨1, h1⟩
                · exact ⟨2, by by_contra h2; exact hG12 ⟨h1, h2⟩⟩
              obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG_ne
              let η : Vertex 5 → K := fun u₅ ↦ if u₅ i₀ = true then w (Fin.removeNth i₀ u₅) else 0
              have hagree (v : Vertex 4) (hv : Cube.weight v ≤ 1) : tauUp R b η i₀ v = w v := by
                have hlt4 : Cube.weight (Fin.insertNth i₀ true v : Vertex 5) < 4 :=
                  (by decide : ∀ (i' : Fin 5) (v' : Vertex 4), Cube.weight v' ≤ 1 →
                    Cube.weight (Fin.insertNth i' true v' : Vertex 5) < 4) i₀ v hv
                unfold tauUp; rw [ite_eq_left hlt4]
                dsimp only [η]; rw [ite_eq_left (Fin.insertNth_apply_same (α := fun _ ↦ Bool) i₀ true v),
                  Fin.removeNth_insertNth]
              have hev := congrArg (MvPolynomial.eval η) hi₀
              rw [map_zero, eval_aeval_s14] at hev
              have hτ : (fun v ↦ eval η (tauUpPoly R b i₀ v)) = tauUp R b η i₀ :=
                funext fun v ↦ eval_tauUpPoly R b η i₀ v
              rw [hτ] at hev
              have hG_eq : eval (tauUp R b η i₀) G = eval w G := by
                rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
                congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
                by_cases hv : Cube.weight v ≤ 1
                · rw [hagree v hv]
                · have hdeg0 : G.degreeOf v = 0 := by
                    by_cases hvt : v = top4V
                    · exact hvt ▸ hG_top
                    · obtain ⟨k', rfl⟩ : ∃ k' : Fin 10, w23V k' = v := by
                        have hmem : v ∈ Finset.univ.image w23V := by
                          have hall := (by decide : ∀ u : Vertex 4, ¬ Cube.weight u ≤ 1 → u ≠ top4V →
                            u ∈ Finset.univ.image w23V) v hv hvt
                          exact hall
                        obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp hmem
                        exact ⟨k', hk'⟩
                      have := hall0 k'; omega
                  have h0' : s v = 0 := Nat.eq_zero_of_le_zero (hdeg0 ▸ MvPolynomial.monomial_le_degreeOf v hs)
                  rw [h0', pow_zero, pow_zero]
              rw [hG_eq] at hev; exact hw hev
            obtain ⟨k₀, hk₀⟩ := hG_dep
            have hpH0 : pderiv k₀ P_H = 0 := by
              have h1 := hH_MA (w23V k₀); rw [hH_eq, degreeOf_mul_eq_aw3 _ hG_ne hH'_ne] at h1
              have h0' : P_H.degreeOf k₀ = 0 := by rw [← degreeOf_rename_w23V, hH'_ren]; omega
              exact pderiv_eq_zero_of_degreeOf_eq_zero h0'
            have hpL0 : pderiv k₀ P_L = 0 := by
              have h1 := hL_MA (w23V k₀); rw [hL_eq, degreeOf_mul_eq_aw3 _ hG_ne hL'_ne] at h1
              have h0' : P_L.degreeOf k₀ = 0 := by rw [← degreeOf_rename_w23V, hL'_ren]; omega
              exact pderiv_eq_zero_of_degreeOf_eq_zero h0'
            let c_fac : Fin 5 → K := fun i ↦
              if hi : i ∈ S1N1 then Classical.choose (hfac_of_G i (hG_poly_ne i hi)) else 0
            have hcS (i : Fin 5) (hi : i ∈ S1N1) :
                aeval (A10Poly g i) P_H = C (c_fac i) * aeval (A10Poly g 0) P_H ∧
                aeval (A10Poly g i) P_L = C (c_fac i) * aeval (A10Poly g 0) P_L := by
              dsimp only [c_fac]; rw [dite_eq_left hi]; exact Classical.choose_spec (hfac_of_G i (hG_poly_ne i hi))
            have hc_ne (i : Fin 5) (hi : i ∈ S1N1) : c_fac i ≠ 0 := fun h0' ↦ hPL_ne (by
              have h0L : aeval (A10Poly g i) P_L = 0 := by rw [(hcS i hi).2, h0', map_zero, zero_mul]
              rw [← aeval_A10InvPoly_A10Poly_s14 hg_1 hg_0 hg_2 hg_3 hi P_L, h0L, map_zero])
            have hTsemi_of (P : MvPolynomial (Fin 10) K)
                (hA : ∀ i ∈ S1N1, aeval (A10Poly g i) P = C (c_fac i) * aeval (A10Poly g 0) P)
                (i : Fin 5) (hi : i ∈ S1N1) (j : Fin 5) (hj : j ∈ S1N1) :
                aeval (T10Poly g i j) P = C (c_fac i / c_fac j) * P := by
              refine MvPolynomial.funext fun w ↦ ?_
              have h1 := congrArg (MvPolynomial.eval (A10MatInv g j w)) (hA i hi)
              have h2 := congrArg (MvPolynomial.eval (A10MatInv g j w)) (hA j hj)
              rw [eval_aeval_A10Poly, map_mul, eval_C, eval_aeval_A10Poly] at h1 h2
              rw [A10Mat_A10MatInv_n1 hg_1 hg_0 hg_2 hg_3 hj] at h2
              have hevT : eval w (aeval (T10Poly g i j) P) = eval (T10 g i j w) P :=
                eval_aeval_T10Poly g i j P w
              rw [hevT, map_mul, eval_C]; unfold T10; rw [h1]
              have hcj := hc_ne j hj
              field_simp [hcj]; linear_combination -c_fac i * h2
            exact ⟨multiaffine_S1N1_semiInv_of_pderiv_eq_zero_s14 hg_1 hg_0 hg_2 hg_3 hPH_ne hPH_hom hPH_MA
                (hTsemi_of P_H fun i hi ↦ (hcS i hi).1) k₀ hpH0,
              multiaffine_S1N1_semiInv_of_pderiv_eq_zero_s14 hg_1 hg_0 hg_2 hg_3 hPL_ne hPL_hom hPL_MA
                (hTsemi_of P_L fun i hi ↦ (hcS i hi).2) k₀ hpL0⟩
        rcases hclass_both with ⟨⟨_, αH, hαH, hPH_eq⟩ | ⟨_, αH, hαH, hPH_eq⟩,
            ⟨_, αL, hαL, hPL_eq⟩ | ⟨_, αL, hαL, hPL_eq⟩⟩
        · right; refine ⟨αH / αL, div_ne_zero hαH hαL, ?_⟩
          have hH'C : H' = C αH := by rw [← hH'_ren, hPH_eq, rename_C]
          have hL'C : L' = C αL := by rw [← hL'_ren, hPL_eq, rename_C]
          rw [hH_eq, hL_eq, hH'C, hL'C, ← mul_assoc, mul_comm (C (αH / αL)) G, mul_assoc, ← map_mul, div_mul_cancel₀ _ hαL]
        · exact Or.inl (hclose_of_Λ hαH hαL (Or.inl ⟨by rw [← hH'_ren, hPH_eq, rename_C],
            by rw [← hL'_ren, hPL_eq, map_mul, rename_C, hP1_eq_Λ]⟩))
        · exact Or.inl (hclose_of_Λ hαH hαL (Or.inr ⟨by rw [← hH'_ren, hPH_eq, map_mul, rename_C, hP1_eq_Λ],
            by rw [← hL'_ren, hPL_eq, rename_C]⟩))
        · exfalso
          have hu : IsUnit (P1Poly g) := hrel10 ⟨C αH, by rw [hPH_eq, mul_comm]⟩ ⟨C αL, by rw [hPL_eq, mul_comm]⟩
          obtain ⟨w, hw⟩ := hu.exists_right_inv
          have hev := congrArg (MvPolynomial.eval (0 : Fin 10 → K)) hw
          simp [P1Poly] at hev
    -- Run `hcore` at `c = 0`; if proportional (`H = C μ * L`), shift to `c = -μ` (`k₁ > a_ord`)!
    have hex_k0 : ∃ k : ℕ, homogPartBT k (shiftPolyBT U (topAt 0 R)) ≠ 0 :=
      exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (fun h0 ↦ false_of_topAt_eq_zero hCR 0 h0))
    set k₀ : ℕ := Nat.find hex_k0
    have hk0_ne : homogPartBT k₀ (shiftPolyBT U (topAt 0 R)) ≠ 0 := Nat.find_spec hex_k0
    have hk0_lt : ∀ n < k₀, homogPartBT n (shiftPolyBT U (topAt 0 R)) = 0 := fun n hn ↦ by
      by_contra hne; exact Nat.find_min hex_k0 hn hne
    rcases hcore 0 k₀ hk0_ne hk0_lt with hF | ⟨μ, hμ_ne, hprop⟩
    · exact hF
    · have hsh_eq : shiftPolyBT U (topAt (-μ) R) =
          shiftPolyBT U (topAt 0 R) - C μ * shiftPolyBT U (pderiv top4V R) := by
        have htop_eq : topAt (-μ) R = topAt 0 R - C μ * pderiv top4V R := by
          unfold topAt; simp [map_neg]; ring
        rw [htop_eq]; unfold shiftPolyBT; simp only [eval₂_sub, eval₂_mul, eval₂_C]
      have hex_k1 : ∃ k : ℕ, homogPartBT k (shiftPolyBT U (topAt (-μ) R)) ≠ 0 :=
        exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (fun h0 ↦ false_of_topAt_eq_zero hCR (-μ) h0))
      set k₁ : ℕ := Nat.find hex_k1
      have hk1_ne : homogPartBT k₁ (shiftPolyBT U (topAt (-μ) R)) ≠ 0 := Nat.find_spec hex_k1
      have hk1_lt : ∀ n < k₁, homogPartBT n (shiftPolyBT U (topAt (-μ) R)) = 0 := fun n hn ↦ by
        by_contra hne; exact Nat.find_min hex_k1 hn hne
      have hk0_eq_a : k₀ = a_ord := by
        obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hk0_ne
        have h1 := isHomog_sum_eq_s14 (homogPartBT_isHomogeneous k₀ _) (MvPolynomial.mem_support_iff.mp hs)
        have h2' : (C μ * L).IsHomogeneous a_ord := by
          simpa using (isHomogeneous_C (Vertex 4) μ).mul (homogPartBT_isHomogeneous a_ord _)
        have h2 := isHomog_sum_eq_s14 (hprop ▸ h2') (MvPolynomial.mem_support_iff.mp hs)
        omega
      have hk1_gt : a_ord < k₁ := by
        by_contra hle; push Not at hle
        have hhom_sub (n : ℕ) : homogPartBT n (shiftPolyBT U (topAt (-μ) R)) =
            homogPartBT n (shiftPolyBT U (topAt 0 R)) - C μ * homogPartBT n (shiftPolyBT U (pderiv top4V R)) := by
          rw [hsh_eq]; ext s
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul,
            coeff_homogPartBT, coeff_homogPartBT, coeff_homogPartBT,
            MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul]
          split_ifs <;> ring
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hk1_ne (by rw [hhom_sub, hk0_lt k₁ (by omega), ha_lt k₁ hlt, mul_zero, sub_self])
        · rw [heq, hhom_sub] at hk1_ne
          have hL' : homogPartBT a_ord (shiftPolyBT U (pderiv top4V R)) = L := rfl
          rw [hL', ← hk0_eq_a, hprop, sub_self] at hk1_ne; exact hk1_ne rfl
      rcases hcore (-μ) k₁ hk1_ne hk1_lt with hF | ⟨μ', _, hprop'⟩
      · exact hF
      · obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hk1_ne
        have h1 := isHomog_sum_eq_s14 (homogPartBT_isHomogeneous k₁ _) (MvPolynomial.mem_support_iff.mp hs)
        have h2' : (C μ' * L).IsHomogeneous a_ord := by
          simpa using (isHomogeneous_C (Vertex 4) μ').mul (homogPartBT_isHomogeneous a_ord _)
        have h2 := isHomog_sum_eq_s14 (hprop' ▸ h2') (MvPolynomial.mem_support_iff.mp hs)
        omega
  · exact false_of_n1_off_special_locus hCR b hreg U hU_eq hA0 hB0 a g
      hg_1 hg_0 hg_2 hg_3 hW23 hsp


/-- **General `r ≥ 3` `polePath` Partial-Fraction Cross-Identity (`polePath_partialFrac_raw_r_ge_3`):**
holds for **ANY** `H = homogPartBT k (shiftPolyBT U (topAt c R))`,
`L = homogPartBT a_ord (shiftPolyBT U (pderiv top4V R))`, ANY `i, j : Fin 5`, ANY `η : Vertex 5 → K`,
with **ZERO** `P1` or `G(τ_i) ≠ 0` assumption!
Gives `C_inf : K` such that for all `t` avoiding the 5 `poleC` poles:
`C_inf + ∑ q, (L(τ_j) ∂_q H(τ_i) - H(τ_j) ∂_q L(τ_i)) * Dr(lowEta η (i.succAbove q)) / (α * t + poleC(i.succAbove q))
       - ∑ q, (L(τ_i) ∂_q H(τ_j) - H(τ_i) ∂_q L(τ_j)) * Dr(lowEta η (j.succAbove q)) / (α * t + poleC(j.succAbove q)) = 0`! -/
theorem polePath_partialFrac_raw_r_ge_3 [Infinite K]
    {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R) (hcons : Consistent5 (polyFn R))
    (hΔR : allDegDisc R = 0) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0) (hAx : eval x (allDegA R) ≠ 0)
    (hW0R : wronskian0 R = 0) (hA1R : clearedA1 R = 0) (hB1R : clearedB1 R = 0)
    (hvanQ_pole : ∀ v : Vertex 4, eval (poleW0 R x) (pderiv v R) = 0)
    {r : ℕ} (hr3 : 3 ≤ r)
    (hDr_van : ∀ n < r, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0)
    {c : K} {k a_ord : ℕ} (hk1 : 1 ≤ k) (ha1 : 1 ≤ a_ord)
    (hk_lt : ∀ n < k, homogPartBT n (shiftPolyBT (oneStepProfY R x 0) (topAt c R)) = 0)
    (ha_lt : ∀ n < a_ord, homogPartBT n (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R)) = 0)
    (hinf_tau : ∀ (η' : Vertex 5 → K) (m' : Fin 5),
      (fun v ↦ PowerSeries.coeff 1 (infUpSer R x (etaSer η') m' 0 v -
        PowerSeries.C (oneStepProfY R x 0 v))) = tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η' m')
    (i j : Fin 5) (η : Vertex 5 → K) :
    let α := eval (midTriple x) (allDegAlpha R)
    let x_pole := xShift0 R x 0
    let U := oneStepProfY R x 0
    let b := layB (x 0) (x 1) (x 2) (x 3)
    let Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))
    let H := homogPartBT k (shiftPolyBT U (topAt c R))
    let L := homogPartBT a_ord (shiftPolyBT U (pderiv top4V R))
    ∃ C_inf : K, ∀ t : K, (∀ m : Fin 5, α * t + poleCForm R x_pole m η ≠ 0) →
      C_inf +
        ∑ q : Fin 4, (eval (tauUp R b η j) L * eval (tauUp R b η i) (pderiv (lagW3 q) H) -
            eval (tauUp R b η j) H * eval (tauUp R b η i) (pderiv (lagW3 q) L)) *
          eval (lowEta η (i.succAbove q)) Dr / (α * t + poleCForm R x_pole (i.succAbove q) η) -
        ∑ q : Fin 4, (eval (tauUp R b η i) L * eval (tauUp R b η j) (pderiv (lagW3 q) H) -
            eval (tauUp R b η i) H * eval (tauUp R b η j) (pderiv (lagW3 q) L)) *
          eval (lowEta η (j.succAbove q)) Dr / (α * t + poleCForm R x_pole (j.succAbove q) η) = 0 := by
  classical
  set α := eval (midTriple x) (allDegAlpha R)
  set x_pole := xShift0 R x 0
  set U := oneStepProfY R x 0
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))
  set H := homogPartBT k (shiftPolyBT U (topAt c R))
  set L := homogPartBT a_ord (shiftPolyBT U (pderiv top4V R))
  let d_i (m' : Fin 5) (v : Vertex 4) : PowerSeries K :=
    infUpSer R x (etaSer η) m' 0 v - PowerSeries.C (U v)
  let C_inf : K :=
    α * (PowerSeries.coeff (k + a_ord + (r - 1) - 1)
          (eval₂ PowerSeries.C (d_i i) (shiftPolyBT U (topAt c R)) *
            eval₂ PowerSeries.C (d_i j) (shiftPolyBT U (pderiv top4V R))) -
        PowerSeries.coeff (k + a_ord + (r - 1) - 1)
          (eval₂ PowerSeries.C (d_i j) (shiftPolyBT U (topAt c R)) *
            eval₂ PowerSeries.C (d_i i) (shiftPolyBT U (pderiv top4V R))))
  refine ⟨-C_inf, fun t ht_good ↦ ?_⟩
  obtain ⟨hcr, hinf0, hlt_r1, hdiff_r1⟩ :=
    polePath_core_exp_s14 hMAR hcons hΔR hαx hAx (by omega : 2 ≤ r) hDr_van c i j η t ht_good
  let ηt : Vertex 5 → K := update η bot5 t
  let d_p (m' : Fin 5) (v : Vertex 4) : PowerSeries K :=
    poleUpSer (polePath R x_pole ηt)
      (fun m ↦ divX (eval₂ PowerSeries.C (linSer (poleZ x_pole) (lowEta ηt m)) (pderiv top4V R)))
      (fun m ↦ divX (eval₂ PowerSeries.C (linSer (poleZ x_pole) (lowEta ηt m)) (killVarBT top4V R)))
      m' v - PowerSeries.C (U v)
  have hdp0 (m' : Fin 5) (v : Vertex 4) : PowerSeries.coeff 0 (d_p m' v) = 0 := by
    rw [hlt_r1 m' v 0 (by omega), hinf0 m' v]
  have hdp1 (m' : Fin 5) : (fun v ↦ PowerSeries.coeff 1 (d_p m' v)) = tauUp R b η m' := by
    funext v; rw [hlt_r1 m' v 1 (by omega)]; exact congrFun (hinf_tau η m') v
  have hsum_w3 (m' : Fin 5) (F : MvPolynomial (Vertex 4) K) :
      ∑ v : Vertex 4, eval (tauUp R b η m') (pderiv v F) *
        (PowerSeries.coeff (r - 1) (d_p m' v) - PowerSeries.coeff (r - 1) (d_i m' v)) =
      -(α⁻¹ * ∑ q : Fin 4, eval (tauUp R b η m') (pderiv (lagW3 q) F) *
        eval (lowEta η (m'.succAbove q)) Dr / (α * t + poleCForm R x_pole (m'.succAbove q) η)) := by
    have hfilt :
        ∑ v : Vertex 4, eval (tauUp R b η m') (pderiv v F) *
          (PowerSeries.coeff (r - 1) (d_p m' v) - PowerSeries.coeff (r - 1) (d_i m' v)) =
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3),
          eval (tauUp R b η m') (pderiv v F) *
            (-(eval (lowEta η (missCoord (Fin.insertNth m' true v))) Dr /
              (α * (α * t + poleCForm R x_pole (missCoord (Fin.insertNth m' true v)) η)))) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [α, x_pole, Dr]; rw [hdiff_r1 m' v]; split_ifs <;> simp
    rw [hfilt]
    have hset : Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3) = Finset.univ.image lagW3 := by decide
    rw [hset, Finset.sum_image (fun a _ b _ h ↦ lagW3_injective h), Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [missCoord_ins_lagW3_s14 m' q]
    have hden := ht_good (m'.succAbove q)
    field_simp [hαx, hden]
  have hprod_diff (m1 m2 : Fin 5) :
      PowerSeries.coeff (k + a_ord + (r - 1) - 1)
        (eval₂ PowerSeries.C (d_p m1) (shiftPolyBT U (topAt c R)) *
          eval₂ PowerSeries.C (d_p m2) (shiftPolyBT U (pderiv top4V R))) -
      PowerSeries.coeff (k + a_ord + (r - 1) - 1)
        (eval₂ PowerSeries.C (d_i m1) (shiftPolyBT U (topAt c R)) *
          eval₂ PowerSeries.C (d_i m2) (shiftPolyBT U (pderiv top4V R))) =
      -(α⁻¹ * (
        (∑ q : Fin 4, eval (tauUp R b η m1) (pderiv (lagW3 q) H) *
          eval (lowEta η (m1.succAbove q)) Dr / (α * t + poleCForm R x_pole (m1.succAbove q) η)) *
          eval (tauUp R b η m2) L +
        eval (tauUp R b η m1) H *
        (∑ q : Fin 4, eval (tauUp R b η m2) (pderiv (lagW3 q) L) *
          eval (lowEta η (m2.succAbove q)) Dr / (α * t + poleCForm R x_pole (m2.succAbove q) η)))) := by
    have hr1_2 : 2 ≤ r - 1 := by omega
    obtain ⟨hH_lt, hH_top_d⟩ := coeff_eval₂_PS_diff_minOrder (shiftPolyBT U (topAt c R)) hk1 hr1_2 hk_lt
      (hdp0 m1) (hinf0 m1) (hlt_r1 m1)
    obtain ⟨hL_lt, hL_top_d⟩ := coeff_eval₂_PS_diff_minOrder (shiftPolyBT U (pderiv top4V R)) ha1 hr1_2 ha_lt
      (hdp0 m2) (hinf0 m2) (hlt_r1 m2)
    obtain ⟨hHp_low, hHp_k⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hdp0 m1)
    obtain ⟨hHi_low, hHi_k⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hinf0 m1)
    obtain ⟨hLp_low, hLp_a⟩ := coeff_eval₂_PS_of_minOrder ha_lt (hdp0 m2)
    obtain ⟨hLi_low, hLi_a⟩ := coeff_eval₂_PS_of_minOrder ha_lt (hinf0 m2)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
    have hpair_mem1 : (k + (r - 1) - 1, a_ord) ∈ Finset.antidiagonal (k + a_ord + (r - 1) - 1) :=
      Finset.mem_antidiagonal.mpr (by omega)
    have hpair_mem2 : (k, a_ord + (r - 1) - 1) ∈ Finset.antidiagonal (k + a_ord + (r - 1) - 1) :=
      Finset.mem_antidiagonal.mpr (by omega)
    have hpair_ne : (k + (r - 1) - 1, a_ord) ≠ (k, a_ord + (r - 1) - 1) := fun h ↦ by
      have := congrArg Prod.fst h; dsimp only at this; omega
    have hsub_pair : ({(k + (r - 1) - 1, a_ord), (k, a_ord + (r - 1) - 1)} : Finset (ℕ × ℕ)) ⊆
        Finset.antidiagonal (k + a_ord + (r - 1) - 1) := by
      intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hpair_mem1
      · rw [Finset.mem_singleton.mp hp]; exact hpair_mem2
    rw [← Finset.sum_sdiff hsub_pair]
    have hsdiff0 : ∑ p ∈ Finset.antidiagonal (k + a_ord + (r - 1) - 1) \
          {(k + (r - 1) - 1, a_ord), (k, a_ord + (r - 1) - 1)},
        (PowerSeries.coeff p.1 (eval₂ PowerSeries.C (d_p m1) (shiftPolyBT U (topAt c R))) *
            PowerSeries.coeff p.2 (eval₂ PowerSeries.C (d_p m2) (shiftPolyBT U (pderiv top4V R))) -
          PowerSeries.coeff p.1 (eval₂ PowerSeries.C (d_i m1) (shiftPolyBT U (topAt c R))) *
            PowerSeries.coeff p.2 (eval₂ PowerSeries.C (d_i m2) (shiftPolyBT U (pderiv top4V R)))) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      rcases p with ⟨p₁, p₂⟩; dsimp only at hp ⊢
      by_cases hp1 : p₁ < k
      · rw [hHp_low p₁ hp1, hHi_low p₁ hp1, zero_mul, zero_mul, sub_self]
      · by_cases hp2 : p₂ < a_ord
        · rw [hLp_low p₂ hp2, hLi_low p₂ hp2, mul_zero, mul_zero, sub_self]
        · have hp1_lt : p₁ < k + (r - 1) - 1 := by
            by_contra hge; exact hp.2.1 (Prod.ext (by omega) (by omega))
          have hp2_lt : p₂ < a_ord + (r - 1) - 1 := by
            by_contra hge; exact hp.2.2 (Prod.ext (by omega) (by omega))
          rw [hH_lt p₁ hp1_lt, hL_lt p₂ hp2_lt, sub_self]
    rw [hsdiff0, zero_add, Finset.sum_pair hpair_ne, hLp_a, hLi_a, hHp_k, hHi_k,
      hdp1 m1, hdp1 m2, hinf_tau η m1, hinf_tau η m2, ← sub_mul, ← mul_sub,
      hH_top_d, hL_top_d, hinf_tau η m1, hinf_tau η m2, hsum_w3 m1 H, hsum_w3 m2 L]
    ring
  have hcr_c := congrArg (PowerSeries.coeff (k + a_ord + (r - 1) - 1)) hcr
  have hcomb : -(α⁻¹ * C_inf) =
      -(α⁻¹ * (
        (∑ q : Fin 4, (eval (tauUp R b η j) L * eval (tauUp R b η i) (pderiv (lagW3 q) H) -
            eval (tauUp R b η j) H * eval (tauUp R b η i) (pderiv (lagW3 q) L)) *
          eval (lowEta η (i.succAbove q)) Dr / (α * t + poleCForm R x_pole (i.succAbove q) η)) -
        (∑ q : Fin 4, (eval (tauUp R b η i) L * eval (tauUp R b η j) (pderiv (lagW3 q) H) -
            eval (tauUp R b η i) H * eval (tauUp R b η j) (pderiv (lagW3 q) L)) *
          eval (lowEta η (j.succAbove q)) Dr / (α * t + poleCForm R x_pole (j.succAbove q) η)))) := by
    have hd1 := hprod_diff i j; have hd2 := hprod_diff j i
    have hsub :
        (∑ q : Fin 4, eval (tauUp R b η i) (pderiv (lagW3 q) H) *
            eval (lowEta η (i.succAbove q)) Dr / (α * t + poleCForm R x_pole (i.succAbove q) η)) *
          eval (tauUp R b η j) L +
        eval (tauUp R b η i) H *
          (∑ q : Fin 4, eval (tauUp R b η j) (pderiv (lagW3 q) L) *
            eval (lowEta η (j.succAbove q)) Dr / (α * t + poleCForm R x_pole (j.succAbove q) η)) -
        ((∑ q : Fin 4, eval (tauUp R b η j) (pderiv (lagW3 q) H) *
            eval (lowEta η (j.succAbove q)) Dr / (α * t + poleCForm R x_pole (j.succAbove q) η)) *
          eval (tauUp R b η i) L +
        eval (tauUp R b η j) H *
          (∑ q : Fin 4, eval (tauUp R b η i) (pderiv (lagW3 q) L) *
            eval (lowEta η (i.succAbove q)) Dr / (α * t + poleCForm R x_pole (i.succAbove q) η))) =
        (∑ q : Fin 4, (eval (tauUp R b η j) L * eval (tauUp R b η i) (pderiv (lagW3 q) H) -
            eval (tauUp R b η j) H * eval (tauUp R b η i) (pderiv (lagW3 q) L)) *
          eval (lowEta η (i.succAbove q)) Dr / (α * t + poleCForm R x_pole (i.succAbove q) η)) -
        (∑ q : Fin 4, (eval (tauUp R b η i) L * eval (tauUp R b η j) (pderiv (lagW3 q) H) -
            eval (tauUp R b η i) H * eval (tauUp R b η j) (pderiv (lagW3 q) L)) *
          eval (lowEta η (j.succAbove q)) Dr / (α * t + poleCForm R x_pole (j.succAbove q) η)) := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      have hsub1 : ∀ q : Fin 4,
          (eval (tauUp R b η j) L * eval (tauUp R b η i) (pderiv (lagW3 q) H) -
              eval (tauUp R b η j) H * eval (tauUp R b η i) (pderiv (lagW3 q) L)) *
            eval (lowEta η (i.succAbove q)) Dr / (α * t + poleCForm R x_pole (i.succAbove q) η) -
          (eval (tauUp R b η i) L * eval (tauUp R b η j) (pderiv (lagW3 q) H) -
              eval (tauUp R b η i) H * eval (tauUp R b η j) (pderiv (lagW3 q) L)) *
            eval (lowEta η (j.succAbove q)) Dr / (α * t + poleCForm R x_pole (j.succAbove q) η) =
          eval (tauUp R b η i) (pderiv (lagW3 q) H) * eval (lowEta η (i.succAbove q)) Dr /
              (α * t + poleCForm R x_pole (i.succAbove q) η) * eval (tauUp R b η j) L +
            eval (tauUp R b η i) H * (eval (tauUp R b η j) (pderiv (lagW3 q) L) *
              eval (lowEta η (j.succAbove q)) Dr / (α * t + poleCForm R x_pole (j.succAbove q) η)) -
            (eval (tauUp R b η j) (pderiv (lagW3 q) H) * eval (lowEta η (j.succAbove q)) Dr /
              (α * t + poleCForm R x_pole (j.succAbove q) η) * eval (tauUp R b η i) L +
            eval (tauUp R b η j) H * (eval (tauUp R b η i) (pderiv (lagW3 q) L) *
              eval (lowEta η (i.succAbove q)) Dr / (α * t + poleCForm R x_pole (i.succAbove q) η))) := fun q ↦ by ring
      refine Finset.sum_congr rfl fun q _ ↦ (hsub1 q).symm
    have hCi : α⁻¹ * C_inf =
        PowerSeries.coeff (k + a_ord + (r - 1) - 1)
          (eval₂ PowerSeries.C (d_i i) (shiftPolyBT U (topAt c R)) *
            eval₂ PowerSeries.C (d_i j) (shiftPolyBT U (pderiv top4V R))) -
        PowerSeries.coeff (k + a_ord + (r - 1) - 1)
          (eval₂ PowerSeries.C (d_i j) (shiftPolyBT U (topAt c R)) *
            eval₂ PowerSeries.C (d_i i) (shiftPolyBT U (pderiv top4V R))) := by
      dsimp only [C_inf]; field_simp [hαx]
    rw [hCi, ← hsub]; linear_combination hd1 - hd2 - hcr_c
  have hmul := congrArg (fun z ↦ (-α) * z) hcomb
  simp only [neg_mul, mul_neg, neg_neg, ← mul_assoc, mul_inv_cancel₀ hαx, one_mul] at hmul
  linear_combination -hmul

/-- General `r = 2` `polePath` evaluation identity for ANY `(H, L)` and ANY face pair `(i, j)`:
at `ε^{k + a_ord}`, `eval (v_t i t) H * eval (v_t j t) L = eval (v_t j t) H * eval (v_t i t) L`
for all `t ∈ K` outside the 5 poles `α * t + poleCForm m η = 0`. -/
theorem polePath_eval_pair_r2 [Infinite K]
    {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R) (hcons : Consistent5 (polyFn R))
    (hΔR : allDegDisc R = 0) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0) (hAx : eval x (allDegA R) ≠ 0)
    (hW0R : wronskian0 R = 0) (hA1R : clearedA1 R = 0) (hB1R : clearedB1 R = 0)
    (hvanQ_pole : ∀ v : Vertex 4, eval (poleW0 R x) (pderiv v R) = 0)
    (hDr_van : ∀ n < 2, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0)
    {c : K} {k a_ord : ℕ}
    (hk_lt : ∀ n < k, homogPartBT n (shiftPolyBT (oneStepProfY R x 0) (topAt c R)) = 0)
    (ha_lt : ∀ n < a_ord, homogPartBT n (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R)) = 0)
    (hinf_tau : ∀ (η' : Vertex 5 → K) (m' : Fin 5),
      (fun v ↦ PowerSeries.coeff 1 (infUpSer R x (etaSer η') m' 0 v -
        PowerSeries.C (oneStepProfY R x 0 v))) = tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η' m')
    (i j : Fin 5) (η : Vertex 5 → K) (t : K)
    (ht_good : ∀ m : Fin 5, eval (midTriple x) (allDegAlpha R) * t + poleCForm R (xShift0 R x 0) m η ≠ 0) :
    let α := eval (midTriple x) (allDegAlpha R)
    let x_pole := xShift0 R x 0
    let U := oneStepProfY R x 0
    let b := layB (x 0) (x 1) (x 2) (x 3)
    let Dr := homogPartBT 2 (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))
    let H := homogPartBT k (shiftPolyBT U (topAt c R))
    let L := homogPartBT a_ord (shiftPolyBT U (pderiv top4V R))
    let v_t (m' : Fin 5) : Vertex 4 → K := fun v ↦
      tauUp R b η m' v +
        if Cube.weight v = 3 then
          -(eval (lowEta η (missCoord (Fin.insertNth m' true v))) Dr /
            (α * (α * t + poleCForm R x_pole (missCoord (Fin.insertNth m' true v)) η)))
        else 0
    eval (v_t i) H * eval (v_t j) L = eval (v_t j) H * eval (v_t i) L := by
  classical
  set α := eval (midTriple x) (allDegAlpha R)
  set x_pole := xShift0 R x 0
  set U := oneStepProfY R x 0
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set Dr := homogPartBT 2 (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))
  set H := homogPartBT k (shiftPolyBT U (topAt c R))
  set L := homogPartBT a_ord (shiftPolyBT U (pderiv top4V R))
  obtain ⟨hcr, hinf0, hlt1, hdiff1⟩ :=
    polePath_core_exp_s14 hMAR hcons hΔR hαx hAx (le_refl 2) hDr_van c i j η t ht_good
  let ηt : Vertex 5 → K := update η bot5 t
  let d_p (m' : Fin 5) (v : Vertex 4) : PowerSeries K :=
    poleUpSer (polePath R x_pole ηt)
      (fun m ↦ divX (eval₂ PowerSeries.C (linSer (poleZ x_pole) (lowEta ηt m)) (pderiv top4V R)))
      (fun m ↦ divX (eval₂ PowerSeries.C (linSer (poleZ x_pole) (lowEta ηt m)) (killVarBT top4V R)))
      m' v - PowerSeries.C (U v)
  let v_t (m' : Fin 5) : Vertex 4 → K := fun v ↦
    tauUp R b η m' v +
      if Cube.weight v = 3 then
        -(eval (lowEta η (missCoord (Fin.insertNth m' true v))) Dr /
          (α * (α * t + poleCForm R x_pole (missCoord (Fin.insertNth m' true v)) η)))
      else 0
  have hd_c0 (m' : Fin 5) (v : Vertex 4) : PowerSeries.coeff 0 (d_p m' v) = 0 := by
    rw [hlt1 m' v 0 (by omega), hinf0 m' v]
  have hd_c1 (m' : Fin 5) : (fun v ↦ PowerSeries.coeff 1 (d_p m' v)) = v_t m' := by
    funext v
    have h1 := hdiff1 m' v
    have hinf1 := congrFun (hinf_tau η m') v
    dsimp only [v_t]; linear_combination h1 + hinf1
  have hcka := congrArg (PowerSeries.coeff (k + a_ord)) hcr
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hcka
  have hH_low (m' : Fin 5) := coeff_eval₂_PS_of_minOrder hk_lt (hd_c0 m')
  have hL_low (m' : Fin 5) := coeff_eval₂_PS_of_minOrder ha_lt (hd_c0 m')
  have hsum_ka (m1 m2 : Fin 5) :
      ∑ p ∈ Finset.antidiagonal (k + a_ord),
        PowerSeries.coeff p.1 (eval₂ PowerSeries.C (d_p m1) (shiftPolyBT U (topAt c R))) *
        PowerSeries.coeff p.2 (eval₂ PowerSeries.C (d_p m2) (shiftPolyBT U (pderiv top4V R))) =
      eval (v_t m1) H * eval (v_t m2) L := by
    rw [Finset.sum_eq_single (k, a_ord)]
    · rw [(hH_low m1).2, (hL_low m2).2, hd_c1 m1, hd_c1 m2]
    · intro p hp hne
      have hadd := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 < k
      · rw [(hH_low m1).1 p.1 hp1, zero_mul]
      · have hp2 : p.2 < a_ord := by
          by_contra hge; exact hne (Prod.ext (by omega) (by omega))
        rw [(hL_low m2).1 p.2 hp2, mul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : k + a_ord = k + a_ord)) hnot
  dsimp only
  change eval (v_t i) H * eval (v_t j) L = eval (v_t j) H * eval (v_t i) L
  rw [← hsum_ka i j, ← hsum_ka j i]
  exact hcka

/-- Helper: if `P : MvPolynomial (Vertex 4) K` has `P.degreeOf top4V = 0` and vanishes on the
hyperplane `ker(ell)` (`ell : Fin 15 → K`, nonzero at some `s₀`), then `ellPoly ∣ P`! -/
theorem codim1_dvd_of_eval_zero_on_ker [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (hP_top : P.degreeOf top4V = 0)
    (ell : Fin 15 → K) (hs0 : ∃ s₀ : Fin 15, ell s₀ ≠ 0)
    (hP_ker : ∀ w : Vertex 4 → K, (∑ s : Fin 15, ell s * w (v4Low s) = 0) → eval w P = 0) :
    (∑ s : Fin 15, C (ell s) * X (v4Low s)) ∣ P := by
  classical
  obtain ⟨s₀, hs₀⟩ := hs0
  set v₀ : Vertex 4 := v4Low s₀
  set ellPoly : MvPolynomial (Vertex 4) K := ∑ s : Fin 15, C (ell s) * X (v4Low s)
  let rest : MvPolynomial (Vertex 4) K :=
    -(C (ell s₀)⁻¹ * ∑ s ∈ Finset.univ.erase s₀, C (ell s) * X (v4Low s))
  have hell_split : ellPoly = C (ell s₀) * (X v₀ - rest) := by
    dsimp only [ellPoly, rest, v₀]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
    rw [mul_sub, mul_neg, sub_neg_eq_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hs₀, map_one, one_mul]
  -- Evaluate `P` with `X v₀ ↦ rest` via `aeval`: it vanishes on ALL `w : Vertex 4 → K`, hence is `0`!
  let subMap : Vertex 4 → MvPolynomial (Vertex 4) K := fun v ↦ if v = v₀ then rest else X v
  have haeval0 : aeval subMap P = 0 := by
    refine MvPolynomial.funext fun w ↦ ?_
    rw [map_zero, eval_aeval_s14]
    have hker : ∑ s : Fin 15, ell s * (fun v ↦ eval w (subMap v)) (v4Low s) = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
      have h0 : eval w (subMap (v4Low s₀)) =
          -(ell s₀)⁻¹ * ∑ s ∈ Finset.univ.erase s₀, ell s * w (v4Low s) := by
        simp only [subMap, v₀, ↓reduceIte, rest, map_neg, map_mul, eval_C, map_sum, eval_X, neg_mul]
      have hother (s : Fin 15) (hs : s ∈ Finset.univ.erase s₀) :
          eval w (subMap (v4Low s)) = w (v4Low s) := by
        have hne : v4Low s ≠ v₀ := fun h' ↦ (Finset.mem_erase.mp hs).1 (v4Low_injective h')
        simp [subMap, hne]
      dsimp only
      have hsum_other : ∑ s ∈ Finset.univ.erase s₀, ell s * eval w (subMap (v4Low s)) =
          ∑ s ∈ Finset.univ.erase s₀, ell s * w (v4Low s) :=
        Finset.sum_congr rfl fun s hs ↦ by rw [hother s hs]
      rw [h0, hsum_other]
      field_simp [hs₀]; ring
    exact hP_ker _ hker
  -- By polynomial division by monic `(X v₀ - rest)` in `MvPolynomial (Vertex 4) K`, `(X v₀ - rest) ∣ P - aeval subMap P = P`!
  have hdvd_lin_gen (F : MvPolynomial (Vertex 4) K) : (X v₀ - rest) ∣ F - aeval subMap F := by
    induction F using MvPolynomial.induction_on with
    | C a => simp [sub_self]
    | add p q hp hq =>
      rw [map_add, show p + q - (aeval subMap p + aeval subMap q) =
        (p - aeval subMap p) + (q - aeval subMap q) by ring]
      exact dvd_add hp hq
    | mul_X p v ih =>
      rw [map_mul, aeval_X, show p * X v - aeval subMap p * subMap v =
        (p - aeval subMap p) * X v + aeval subMap p * (X v - subMap v) by ring]
      refine dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right ?_ _)
      by_cases hv : v = v₀
      · subst hv; simp [subMap]
      · simp [subMap, hv]
  have hdvd_lin : (X v₀ - rest) ∣ P - aeval subMap P := hdvd_lin_gen P
  rw [haeval0, sub_zero] at hdvd_lin
  obtain ⟨Q, hQ⟩ := hdvd_lin
  refine ⟨C (ell s₀)⁻¹ * Q, ?_⟩
  rw [hell_split, mul_assoc, mul_left_comm (X v₀ - rest), ← mul_assoc,
    ← map_mul, mul_inv_cancel₀ hs₀, map_one, one_mul, ← hQ]

/-- Helper (Theorem 3a): if multiaffine `G ≠ 0` (`G.degreeOf top4V = 0`) vanishes on `ker(ell)`
(`ell : Fin 15 → K` nonzero at `s₀`), then `G = ellPoly * G₀` with `∃ w ∈ ker(ell), eval w G₀ ≠ 0`! -/
theorem codim1_squarefree_of_multiaffine [Infinite K]
    {G : MvPolynomial (Vertex 4) K} (hG_ne : G ≠ 0) (hG_MA : ∀ v, G.degreeOf v ≤ 1)
    (hG_top : G.degreeOf top4V = 0)
    (ell : Fin 15 → K) (hs0 : ∃ s₀ : Fin 15, ell s₀ ≠ 0)
    (hG_ker : ∀ w : Vertex 4 → K, (∑ s : Fin 15, ell s * w (v4Low s) = 0) → eval w G = 0) :
    ∃ G₀ : MvPolynomial (Vertex 4) K,
      G = (∑ s : Fin 15, C (ell s) * X (v4Low s)) * G₀ ∧
      ∃ w : Vertex 4 → K, (∑ s : Fin 15, ell s * w (v4Low s) = 0) ∧ eval w G₀ ≠ 0 := by
  classical
  obtain ⟨s₀, hs₀⟩ := hs0
  obtain ⟨G₀, hG_fac⟩ := codim1_dvd_of_eval_zero_on_ker hG_top ell ⟨s₀, hs₀⟩ hG_ker
  refine ⟨G₀, hG_fac, ?_⟩
  by_contra hno; push Not at hno
  have hG0_ne : G₀ ≠ 0 := fun h0 ↦ hG_ne (by rw [hG_fac, h0, mul_zero])
  have hell_ne : (∑ s : Fin 15, C (ell s) * X (v4Low s) : MvPolynomial (Vertex 4) K) ≠ 0 := fun h0 ↦ by
    have := congrArg (MvPolynomial.eval (Pi.single (v4Low s₀) (1 : K))) h0
    simp only [map_sum, map_mul, eval_C, eval_X, map_zero, Pi.single_apply] at this
    rw [Finset.sum_eq_single s₀] at this
    · simp at this; exact hs₀ this
    · intro s _ hs; rw [ite_eq_right (fun h' ↦ hs (v4Low_injective h')), mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hG0_top : G₀.degreeOf top4V = 0 := by
    have h1 := hG_top; rw [hG_fac, degreeOf_mul_eq_aw3 _ hell_ne hG0_ne] at h1; omega
  obtain ⟨Q, hQ⟩ := codim1_dvd_of_eval_zero_on_ker hG0_top ell ⟨s₀, hs₀⟩ hno
  -- Lift `ell : Fin 15 → K` to `c_rel : Vertex 4 → K` (`top4V ↦ 0`) and apply `linForm_sq_not_dvd_of_multiAffine`!
  let c_rel : Vertex 4 → K := fun v ↦ (v4LowIdx v).elim 0 ell
  have hsum_eq : (∑ v : Vertex 4, C (c_rel v) * X v) = ∑ s : Fin 15, C (ell s) * X (v4Low s) := by
    rw [show (Finset.univ : Finset (Vertex 4)) = insert top4V (Finset.univ.image v4Low) by decide,
      Finset.sum_insert (by decide : top4V ∉ Finset.univ.image v4Low),
      Finset.sum_image (fun a _ b _ h' ↦ v4Low_injective h')]
    simp only [c_rel, show v4LowIdx top4V = none by decide, Option.elim_none, map_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [show v4LowIdx (v4Low s) = some s from (by decide : ∀ s' : Fin 15, v4LowIdx (v4Low s') = some s') s]
  have hc_v0 : c_rel (v4Low s₀) ≠ 0 := by
    simpa [c_rel, show v4LowIdx (v4Low s₀) = some s₀ from (by decide : ∀ s' : Fin 15, v4LowIdx (v4Low s') = some s') s₀] using hs₀
  exact linForm_sq_not_dvd_of_multiAffine hc_v0 hG_ne hG_MA ⟨Q, by rw [hsum_eq, hG_fac, hQ, sq, mul_assoc]⟩

/-- **Universal Codim-1 `polePath` Upgrade (`codim1_upgrade_polePath_all_r_ge_2`, BOTH `r = 2` AND `r ≥ 3`!):**
Given a codim-1 face `m` with defining linear form `ell : Fin 15 → K` (`Im(τ_m) = ker(ell)`),
a surjective face `i` (`G(τ_i) ≠ 0`), and a `W₃`-vertex `q₁ : Fin 4` with:
- `ell ⟨q₁.1 + 11, _⟩ ≠ 0`, and
- `poleC(m.succAbove q₁) ≠ poleC(m.succAbove q)` (as polynomials in `η`) for all `q ≠ q₁` with `ell ⟨q.1 + 11, _⟩ ≠ 0`,
then `G(τ_m) = 0` is IMPOSSIBLE unless `W_{i, m}(H', L') = 0`, hence
`∀ η, eval (tauUp R b η i) H' * eval (tauUp R b η m) L' = eval (tauUp R b η m) H' * eval (tauUp R b η i) L'`! -/
theorem codim1_upgrade_polePath_all_r_ge_2 [Infinite K]
    {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R) (hcons : Consistent5 (polyFn R))
    (hΔR : allDegDisc R = 0) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0) (hAx : eval x (allDegA R) ≠ 0)
    (hW0R : wronskian0 R = 0) (hA1R : clearedA1 R = 0) (hB1R : clearedB1 R = 0)
    (hvanQ_pole : ∀ v : Vertex 4, eval (poleW0 R x) (pderiv v R) = 0)
    {r : ℕ} (hr2 : 2 ≤ r)
    (hDr_ne : homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) ≠ 0)
    (hDr_van : ∀ n < r, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0)
    {c : K} {k a_ord : ℕ} (hk1 : 1 ≤ k) (ha1 : 1 ≤ a_ord)
    (hk_lt : ∀ n < k, homogPartBT n (shiftPolyBT (oneStepProfY R x 0) (topAt c R)) = 0)
    (ha_lt : ∀ n < a_ord, homogPartBT n (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R)) = 0)
    (hinf_tau : ∀ (η' : Vertex 5 → K) (m' : Fin 5),
      (fun v ↦ PowerSeries.coeff 1 (infUpSer R x (etaSer η') m' 0 v -
        PowerSeries.C (oneStepProfY R x 0 v))) = tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η' m')
    {G H' L' : MvPolynomial (Vertex 4) K}
    (hG_ne : G ≠ 0) (hG_MA : ∀ v, G.degreeOf v ≤ 1) (hG_top : G.degreeOf top4V = 0)
    (hH'_MA : ∀ v, H'.degreeOf v ≤ 1) (hL'_MA : ∀ v, L'.degreeOf v ≤ 1)
    (hH_eq : homogPartBT k (shiftPolyBT (oneStepProfY R x 0) (topAt c R)) = G * H')
    (hL_eq : homogPartBT a_ord (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R)) = G * L')
    (hpair_all : ∀ (i' j' : Fin 5) (η : Vertex 5 → K),
      eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η i') (homogPartBT k (shiftPolyBT (oneStepProfY R x 0) (topAt c R))) *
      eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η j') (homogPartBT a_ord (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R))) =
      eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η j') (homogPartBT k (shiftPolyBT (oneStepProfY R x 0) (topAt c R))) *
      eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η i') (homogPartBT a_ord (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R))))
    {i m : Fin 5}
    (hGi_ne : aeval (tauUpPoly R (layB (x 0) (x 1) (x 2) (x 3)) i) G ≠ 0)
    (ell : Fin 15 → K)
    (hell_van : ∀ η : Vertex 5 → K, ∑ s : Fin 15, ell s * tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η m (v4Low s) = 0)
    (hell_im : ∀ w : Vertex 4 → K, (∑ s : Fin 15, ell s * w (v4Low s) = 0) →
      ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η m v = w v)
    (q₁ : Fin 4) (hq1_ne : ell ⟨q₁.1 + 11, by omega⟩ ≠ 0)
    (hpole_iso : ∀ q : Fin 4, q ≠ q₁ → ell ⟨q.1 + 11, by omega⟩ ≠ 0 →
      (∑ v : Vertex 4, C (MvPolynomial.eval (poleZ (xShift0 R x 0)) (pderiv v (pderiv top4V R))) *
        (if v = top4V ∨ v = bot4V then 0 else X (Fin.insertNth (α := fun _ ↦ Bool) (m.succAbove q₁) false v))) -
      (∑ v : Vertex 4, C (MvPolynomial.eval (poleZ (xShift0 R x 0)) (pderiv v (pderiv top4V R))) *
        (if v = top4V ∨ v = bot4V then 0 else X (Fin.insertNth (α := fun _ ↦ Bool) (m.succAbove q) false v))) ≠ 0) :
    ∀ η : Vertex 5 → K,
      eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η i) H' *
      eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η m) L' =
      eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η m) H' *
      eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η i) L' := by
  classical
  set α := eval (midTriple x) (allDegAlpha R)
  set x_pole := xShift0 R x 0
  set U := oneStepProfY R x 0
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))
  set H := homogPartBT k (shiftPolyBT U (topAt c R))
  set L := homogPartBT a_ord (shiftPolyBT U (pderiv top4V R))
  let W_im : MvPolynomial (Vertex 5) K :=
    aeval (tauUpPoly R b i) H' * aeval (tauUpPoly R b m) L' -
    aeval (tauUpPoly R b m) H' * aeval (tauUpPoly R b i) L'
  -- Suffices to show `W_im = 0`!
  suffices hW0 : W_im = 0 by
    intro η
    have hev := congrArg (MvPolynomial.eval η) hW0
    simp only [W_im, map_sub, map_mul, map_zero, eval_aeval_s14] at hev
    have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly R b m' v)) = tauUp R b η m' :=
      funext fun v ↦ eval_tauUpPoly R b η m' v
    simp only [hτ] at hev; exact sub_eq_zero.mp hev
  by_contra hW_ne
  -- From `hpair_all i m`, `(G(τ_i) * G(τ_m)) * W_im = 0`, so `G(τ_m) = 0`!
  have hGm0 : aeval (tauUpPoly R b m) G = 0 := by
    have hprod0 : (aeval (tauUpPoly R b i) G * aeval (tauUpPoly R b m) G) * W_im = 0 := by
      refine MvPolynomial.funext fun η ↦ ?_
      simp only [W_im, map_mul, map_sub, map_zero, eval_aeval_s14]
      have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly R b m' v)) = tauUp R b η m' :=
        funext fun v ↦ eval_tauUpPoly R b η m' v
      simp only [hτ]; have h1 := hpair_all i m η
      rw [hH_eq, hL_eq, map_mul, map_mul, map_mul, map_mul] at h1; linear_combination h1
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right hW_ne)).resolve_left hGi_ne
  -- By Theorem 3a (`codim1_squarefree_of_multiaffine`), `G = ℓ_m * G₀` with `G₀(τ_m) ≠ 0`!
  let ellPoly : MvPolynomial (Vertex 4) K := ∑ s : Fin 15, C (ell s) * X (v4Low s)
  have hG_ker : ∀ w : Vertex 4 → K, (∑ s : Fin 15, ell s * w (v4Low s) = 0) → eval w G = 0 := by
    intro w hw
    obtain ⟨η, hη⟩ := hell_im w hw
    have hev := congrArg (MvPolynomial.eval η) hGm0
    rw [map_zero, eval_aeval_s14] at hev
    have hτ : (fun v ↦ eval η (tauUpPoly R b m v)) = tauUp R b η m := funext fun v ↦ eval_tauUpPoly R b η m v
    rw [hτ] at hev
    have hag : eval (tauUp R b η m) G = eval w G := by
      rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hvt : v = top4V
      · subst hvt; have := MvPolynomial.monomial_le_degreeOf top4V hs; rw [hG_top] at this
        have : s top4V = 0 := by omega
        rw [this, pow_zero, pow_zero]
      · rw [hη v hvt]
    rwa [← hag]
  obtain ⟨G₀, hG_fac, hG0_ker_ne⟩ := codim1_squarefree_of_multiaffine hG_ne hG_MA hG_top ell
    ⟨⟨q₁.1 + 11, by omega⟩, hq1_ne⟩ hG_ker
  have hG0_ne : G₀ ≠ 0 := fun h0 ↦ hG_ne (by rw [hG_fac, h0, mul_zero])
  have hG0_top : G₀.degreeOf top4V = 0 := by
    have h1 := hG_top; rw [hG_fac, degreeOf_mul_eq_aw3 _ (by
      intro h0
      have := congrArg (MvPolynomial.eval (Pi.single (lagW3 q₁) (1 : K))) h0
      simp only [map_sum, map_mul, eval_C, eval_X, map_zero, Pi.single_apply] at this
      rw [Finset.sum_eq_single ⟨q₁.1 + 11, by omega⟩] at this
      · simp [v4Low_lagW3] at this; exact hq1_ne this
      · intro s _ hs; rw [ite_eq_right (fun h' ↦ hs (v4Low_injective (h'.trans (v4Low_lagW3 q₁).symm))), mul_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h') hG0_ne] at h1
    omega
  have hG0_MA : ∀ v, G₀.degreeOf v ≤ 1 := fun v ↦ by
    have h1 := hG_MA v; rw [hG_fac, degreeOf_mul_eq_aw3 _ (by
      intro h0
      have := congrArg (MvPolynomial.eval (Pi.single (lagW3 q₁) (1 : K))) h0
      simp only [map_sum, map_mul, eval_C, eval_X, map_zero, Pi.single_apply] at this
      rw [Finset.sum_eq_single ⟨q₁.1 + 11, by omega⟩] at this
      · simp [v4Low_lagW3] at this; exact hq1_ne this
      · intro s _ hs; rw [ite_eq_right (fun h' ↦ hs (v4Low_injective (h'.trans (v4Low_lagW3 q₁).symm))), mul_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h') hG0_ne] at h1
    omega
  have hG0m_ne : aeval (tauUpPoly R b m) G₀ ≠ 0 := by
    intro h0
    obtain ⟨w, hw_ker, hw_ne⟩ := hG0_ker_ne
    obtain ⟨η, hη⟩ := hell_im w hw_ker
    have hev := congrArg (MvPolynomial.eval η) h0
    rw [map_zero, eval_aeval_s14] at hev
    have hτ : (fun v ↦ eval η (tauUpPoly R b m v)) = tauUp R b η m := funext fun v ↦ eval_tauUpPoly R b η m v
    rw [hτ] at hev
    have hag : eval (tauUp R b η m) G₀ = eval w G₀ := by
      rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hvt : v = top4V
      · subst hvt; have := MvPolynomial.monomial_le_degreeOf top4V hs; rw [hG0_top] at this
        have : s top4V = 0 := by omega
        rw [this, pow_zero, pow_zero]
      · rw [hη v hvt]
    rw [hag] at hev; exact hw_ne hev
  -- Pick ONE generic `η` where `G(τ_i) ≠ 0`, `G₀(τ_m) ≠ 0`, `W_im ≠ 0`, `Dr(face (m.succAbove q₁)) ≠ 0`,
  -- AND `poleC(m.succAbove q₁) ≠ poleC(m.succAbove q)` for every `q ≠ q₁` with `ell (q+11) ≠ 0`!
  have hDr_top : Dr.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r top4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero _ (botTopDisc_deg_bot_top hMAR).2))
  have hDr_face_ne :
      aeval (fun v : Vertex 4 ↦ if v = top4V then (0 : MvPolynomial (Vertex 5) K)
        else X (Fin.insertNth (α := fun _ ↦ Bool) (m.succAbove q₁) false v)) Dr ≠ 0 := by
    intro h0; obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hDr_ne
    let η' : Vertex 5 → K := fun u ↦ if u (m.succAbove q₁) = false then w (Fin.removeNth (m.succAbove q₁) u) else 0
    have hev := congrArg (MvPolynomial.eval η') h0; rw [map_zero, eval_aeval_s14] at hev
    have hag : eval (fun v : Vertex 4 ↦ eval η' (if v = top4V then (0 : MvPolynomial (Vertex 5) K) else X (Fin.insertNth (α := fun _ ↦ Bool) (m.succAbove q₁) false v))) Dr = eval w Dr := by
      rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hvt : v = top4V
      · subst hvt; have := MvPolynomial.monomial_le_degreeOf top4V hs; rw [hDr_top] at this
        have : s top4V = 0 := by omega
        rw [this, pow_zero, pow_zero]
      · rw [ite_eq_right hvt, eval_X]; dsimp only [η']
        rw [ite_eq_left (Fin.insertNth_apply_same (α := fun _ ↦ Bool) (m.succAbove q₁) false v), Fin.removeNth_insertNth]
    rw [hag] at hev; exact hw hev
  let poleCPoly (m' : Fin 5) : MvPolynomial (Vertex 5) K :=
    ∑ v : Vertex 4, C (eval (poleZ x_pole) (pderiv v (pderiv top4V R))) *
      (if v = top4V ∨ v = bot4V then 0 else X (Fin.insertNth m' false v))
  have heval_poleCPoly (m' : Fin 5) (η : Vertex 5 → K) :
      eval η (poleCPoly m') = poleCForm R x_pole m' η := by
    dsimp only [poleCPoly]; unfold poleCForm
    rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ bot4V)]
    have hbot0 : eval η (C (eval (poleZ x_pole) (pderiv bot4V (pderiv top4V R))) *
        (if bot4V = top4V ∨ bot4V = bot4V then 0 else X (Fin.insertNth m' false bot4V))) = 0 := by
      simp
    rw [hbot0, zero_add]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvb : v ≠ bot4V := Finset.ne_of_mem_erase hv
    rw [map_mul, eval_C]; unfold lowEta
    by_cases hvt : v = top4V
    · simp [hvt]
    · simp [hvt, hvb]
  let S_other : Finset (Fin 4) := Finset.univ.filter (fun q : Fin 4 ↦ q ≠ q₁ ∧ ell ⟨q.1 + 11, by omega⟩ ≠ 0)
  let P_iso : MvPolynomial (Vertex 5) K :=
    ∏ q ∈ S_other, (poleCPoly (m.succAbove q₁) - poleCPoly (m.succAbove q))
  have hP_iso_ne : P_iso ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun q hq ↦ ?_
    have hq' := (Finset.mem_filter.mp hq).2
    exact hpole_iso q hq'.1 hq'.2
  let P_η : MvPolynomial (Vertex 5) K :=
    aeval (tauUpPoly R b i) G * aeval (tauUpPoly R b m) G₀ * W_im *
    aeval (fun v : Vertex 4 ↦ if v = top4V then 0 else X (Fin.insertNth (m.succAbove q₁) false v)) Dr * P_iso
  have hP_η_ne : P_η ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hGi_ne hG0m_ne) hW_ne) hDr_face_ne) hP_iso_ne
  obtain ⟨η, hη⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_η_ne
  simp only [P_η, W_im, map_mul, map_sub, eval_aeval_s14, mul_ne_zero_iff] at hη
  have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly R b m' v)) = tauUp R b η m' :=
    funext fun v ↦ eval_tauUpPoly R b η m' v
  simp only [hτ] at hη
  obtain ⟨⟨⟨⟨hGi_η, hG0m_η⟩, hW_η⟩, hDr_η⟩, hPiso_η⟩ := hη
  have hDr_η' : eval (lowEta η (m.succAbove q₁)) Dr ≠ 0 := by
    convert hDr_η using 1; refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_)
    unfold lowEta; split_ifs <;> simp
  have hpole_ne_η (q : Fin 4) (hq_ne : q ≠ q₁) (hq_ell : ell ⟨q.1 + 11, by omega⟩ ≠ 0) :
      poleCForm R x_pole (m.succAbove q₁) η ≠ poleCForm R x_pole (m.succAbove q) η := by
    intro heq; apply hPiso_η
    simp only [P_iso, map_prod, map_sub, heval_poleCPoly]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq_ne, hq_ell⟩) (sub_eq_zero.mpr heq)
  let p_f (q : Fin 4) : K := poleCForm R x_pole (m.succAbove q) η
  -- Split `r = 2` vs `3 ≤ r`!
  rcases (show r = 2 ∨ 3 ≤ r by omega) with rfl | hr3
  · -- **`r = 2`:** `mkPolyF` clears denominators for `G(τ_i)`, `G₀(τ_m)`, `W_im`, leaving `ellPoly(v_t m) = 0`!
    let mkPolyF (F : MvPolynomial (Vertex 4) K) (m' : Fin 5) : Polynomial K :=
      ∑ s ∈ F.support, Polynomial.C (F.coeff s) *
        (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3),
          Polynomial.C (tauUp R b η m' v ^ s v)) *
        (∏ q : Fin 4,
          if s (lagW3 q) = 0 then
            Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)
          else
            Polynomial.C (tauUp R b η m' (lagW3 q)) *
              (Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)) -
            Polynomial.C (MvPolynomial.eval (lowEta η (m'.succAbove q)) Dr / α))
    have hPF_eval (F : MvPolynomial (Vertex 4) K) (hF_MA : ∀ v, F.degreeOf v ≤ 1) (m' : Fin 5) (t : K)
        (ht_good : ∀ m'' : Fin 5, α * t + poleCForm R x_pole m'' η ≠ 0) :
        let v_t : Vertex 4 → K := fun v ↦
          tauUp R b η m' v +
            if Cube.weight v = 3 then
              -(eval (lowEta η (missCoord (Fin.insertNth m' true v))) Dr /
                (α * (α * t + poleCForm R x_pole (missCoord (Fin.insertNth m' true v)) η)))
            else 0
        (mkPolyF F m').eval t =
          (∏ q : Fin 4, (α * t + poleCForm R x_pole (m'.succAbove q) η)) * eval v_t F := by
      intro v_t
      rw [eval_eq', Finset.mul_sum]; simp only [mkPolyF, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hpart : (∏ v : Vertex 4, v_t v ^ s v) =
          (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3), v_t v ^ s v) *
          (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3), v_t v ^ s v) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Vertex 4 ↦ Cube.weight v ≠ 3)]
        simp only [not_not]
      rw [hpart]
      have hnonw3 : ∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3), v_t v ^ s v =
          ∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3), tauUp R b η m' v ^ s v := by
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        dsimp only [v_t]; rw [ite_eq_right (Finset.mem_filter.mp hv).2, add_zero]
      have hw3_set : Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3) = Finset.univ.image lagW3 := by decide
      rw [hnonw3, hw3_set, Finset.prod_image (fun a _ b _ h ↦ lagW3_injective h)]
      have hprod_q :
          (∏ q : Fin 4, (α * t + poleCForm R x_pole (m'.succAbove q) η)) *
            (∏ q : Fin 4, v_t (lagW3 q) ^ s (lagW3 q)) =
          ∏ q : Fin 4, Polynomial.eval t
            (if s (lagW3 q) = 0 then
              Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)
            else
              Polynomial.C (tauUp R b η m' (lagW3 q)) *
                (Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)) -
              Polynomial.C (MvPolynomial.eval (lowEta η (m'.succAbove q)) Dr / α)) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun q _ ↦ ?_
        have hsle : s (lagW3 q) ≤ 1 := (MvPolynomial.monomial_le_degreeOf (lagW3 q) hs).trans (hF_MA _)
        by_cases hsq : s (lagW3 q) = 0
        · rw [ite_eq_left hsq, hsq, pow_zero, mul_one]; simp
        · have hs1 : s (lagW3 q) = 1 := by omega
          rw [ite_eq_right hsq, hs1, pow_one]
          have hw3q : Cube.weight (lagW3 q) = 3 :=
            (by decide : ∀ q' : Fin 4, Cube.weight (lagW3 q') = 3) q
          have hmiss : missCoord (Fin.insertNth m' true (lagW3 q)) = m'.succAbove q := missCoord_ins_lagW3_s14 m' q
          dsimp only [v_t]; rw [ite_eq_left hw3q, hmiss]
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
          have hden := ht_good (m'.succAbove q); field_simp [hαx, hden]; ring
      rw [← hprod_q]; ring
    have hPF_deg_c4 (F : MvPolynomial (Vertex 4) K) (hF_MA : ∀ v, F.degreeOf v ≤ 1) (m' : Fin 5) :
        (mkPolyF F m').natDegree ≤ 4 ∧ (mkPolyF F m').coeff 4 = α ^ 4 * eval (tauUp R b η m') F := by
      have hfac (s : Vertex 4 →₀ ℕ) (hs : s ∈ F.support) :
          let Qs : Polynomial K := ∏ q : Fin 4,
            if s (lagW3 q) = 0 then
              Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)
            else
              Polynomial.C (tauUp R b η m' (lagW3 q)) *
                (Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)) -
              Polynomial.C (MvPolynomial.eval (lowEta η (m'.succAbove q)) Dr / α)
          Qs.natDegree ≤ 4 ∧ Qs.coeff 4 = α ^ 4 * ∏ q : Fin 4, tauUp R b η m' (lagW3 q) ^ s (lagW3 q) := by
        intro Qs
        let A (q : Fin 4) : K := α * tauUp R b η m' (lagW3 q) ^ s (lagW3 q)
        let B (q : Fin 4) : K :=
          if s (lagW3 q) = 0 then poleCForm R x_pole (m'.succAbove q) η
          else tauUp R b η m' (lagW3 q) * poleCForm R x_pole (m'.succAbove q) η - MvPolynomial.eval (lowEta η (m'.succAbove q)) Dr / α
        have heq_f (q : Fin 4) :
            (if s (lagW3 q) = 0 then
              Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)
            else
              Polynomial.C (tauUp R b η m' (lagW3 q)) *
                (Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)) -
              Polynomial.C (MvPolynomial.eval (lowEta η (m'.succAbove q)) Dr / α)) =
            Polynomial.C (A q) * Polynomial.X + Polynomial.C (B q) := by
          have hsle : s (lagW3 q) ≤ 1 := (MvPolynomial.monomial_le_degreeOf (lagW3 q) hs).trans (hF_MA _)
          by_cases hsq : s (lagW3 q) = 0
          · rw [ite_eq_left hsq]; simp only [A, B, hsq, pow_zero, mul_one, ↓reduceIte]
          · have hs1 : s (lagW3 q) = 1 := by omega
            rw [ite_eq_right hsq]; dsimp only [A, B]; rw [ite_eq_right hsq, hs1, pow_one]
            simp only [map_sub, map_mul]; ring
        have hQs : Qs = Polynomial.C (A 0 * A 1 * A 2 * A 3) * Polynomial.X ^ 4 +
            Polynomial.C (A 0 * A 1 * A 2 * B 3 + A 0 * A 1 * B 2 * A 3 + A 0 * B 1 * A 2 * A 3 + B 0 * A 1 * A 2 * A 3) * Polynomial.X ^ 3 +
            Polynomial.C (A 0 * A 1 * B 2 * B 3 + A 0 * B 1 * A 2 * B 3 + A 0 * B 1 * B 2 * A 3 +
              B 0 * A 1 * A 2 * B 3 + B 0 * A 1 * B 2 * A 3 + B 0 * B 1 * A 2 * A 3) * Polynomial.X ^ 2 +
            Polynomial.C (A 0 * B 1 * B 2 * B 3 + B 0 * A 1 * B 2 * B 3 + B 0 * B 1 * A 2 * B 3 + B 0 * B 1 * B 2 * A 3) * Polynomial.X +
            Polynomial.C (B 0 * B 1 * B 2 * B 3) := by
          dsimp only [Qs]; simp_rw [heq_f]; rw [Fin.prod_univ_four]; simp only [map_add, map_mul]; ring
        constructor
        · rw [hQs]
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le
            ((Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le
              ((Polynomial.natDegree_C_mul_X_pow_le _ 4).trans (by omega))
              ((Polynomial.natDegree_C_mul_X_pow_le _ 3).trans (by omega))))
              ((Polynomial.natDegree_C_mul_X_pow_le _ 2).trans (by omega))))
            ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (by omega)))))
            (by rw [Polynomial.natDegree_C]; omega))
        · rw [hQs]
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
          simp only [↓reduceIte, show (4 : ℕ) ≠ 3 by decide, show (4 : ℕ) ≠ 2 by decide,
            show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 0 by decide, add_zero]
          rw [Fin.prod_univ_four]; dsimp only [A]; ring
      constructor
      · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [← map_prod, ← map_mul]
        exact (Polynomial.natDegree_C_mul_le _ _).trans (hfac s hs).1
      · rw [eval_eq', Finset.mul_sum]; simp only [mkPolyF, Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [← map_prod, ← map_mul, Polynomial.coeff_C_mul, (hfac s hs).2]
        have hpart : (∏ v : Vertex 4, tauUp R b η m' v ^ s v) =
            (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3), tauUp R b η m' v ^ s v) *
            (∏ q : Fin 4, tauUp R b η m' (lagW3 q) ^ s (lagW3 q)) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Vertex 4 ↦ Cube.weight v ≠ 3)]
          congr 1
          have hset : Finset.univ.filter (fun v : Vertex 4 ↦ ¬ Cube.weight v ≠ 3) = Finset.univ.image lagW3 := by decide
          rw [hset, Finset.prod_image (fun a _ b _ h ↦ lagW3_injective h)]
        rw [hpart]; ring
    have hPGi_ne : mkPolyF G i ≠ 0 := fun h0 ↦ by
      have h4 := (hPF_deg_c4 G hG_MA i).2; rw [h0, Polynomial.coeff_zero] at h4
      exact mul_ne_zero (pow_ne_zero 4 hαx) hGi_η h4.symm
    have hPG0m_ne : mkPolyF G₀ m ≠ 0 := fun h0 ↦ by
      have h4 := (hPF_deg_c4 G₀ hG0_MA m).2; rw [h0, Polynomial.coeff_zero] at h4
      exact mul_ne_zero (pow_ne_zero 4 hαx) hG0m_η h4.symm
    let mkPolyW : Polynomial K := mkPolyF H' i * mkPolyF L' m - mkPolyF H' m * mkPolyF L' i
    have hPW_ne : mkPolyW ≠ 0 := fun h0 ↦ by
      have hc8 := congrArg (fun P : Polynomial K ↦ P.coeff 8) h0
      rw [Polynomial.coeff_zero] at hc8
      have hprod_c8 (F1 F2 : MvPolynomial (Vertex 4) K) (h1 : ∀ v, F1.degreeOf v ≤ 1) (h2 : ∀ v, F2.degreeOf v ≤ 1)
          (m1 m2 : Fin 5) : (mkPolyF F1 m1 * mkPolyF F2 m2).coeff 8 =
            α ^ 8 * (eval (tauUp R b η m1) F1 * eval (tauUp R b η m2) F2) := by
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (4, 4)]
        · rw [(hPF_deg_c4 F1 h1 m1).2, (hPF_deg_c4 F2 h2 m2).2]; ring
        · intro p hp hne
          have hadd := Finset.mem_antidiagonal.mp hp
          by_cases hp1 : 4 < p.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hPF_deg_c4 F1 h1 m1).1 hp1), zero_mul]
          · have hp2 : 4 < p.2 := by by_contra hle; exact hne (Prod.ext (by omega) (by omega))
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hPF_deg_c4 F2 h2 m2).1 hp2), mul_zero]
        · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : 4 + 4 = 8)) hnot
      simp only [mkPolyW, Polynomial.coeff_sub, hprod_c8 H' L' hH'_MA hL'_MA i m, hprod_c8 H' L' hH'_MA hL'_MA m i] at hc8
      have h8 : α ^ 8 * (eval (tauUp R b η i) H' * eval (tauUp R b η m) L' -
          eval (tauUp R b η m) H' * eval (tauUp R b η i) L') = 0 := by linear_combination hc8
      exact mul_ne_zero (pow_ne_zero 8 hαx) hW_η h8
    -- Outside the finite set `B_all`, `ellPoly(v_t m) = 0`, so `∑ q, ell(q+11) * Dr(m.succAbove q) / (α*t + p_f q) = 0`!
    let B_all : Finset K :=
      (mkPolyF G i).roots.toFinset ∪ (mkPolyF G₀ m).roots.toFinset ∪ mkPolyW.roots.toFinset ∪
      (Finset.univ : Finset (Fin 5)).image (fun m'' ↦ -poleCForm R x_pole m'' η / α)
    have hpf_r2 : ∀ t : K, t ∉ B_all → (∀ q ∈ (Finset.univ : Finset (Fin 4)), α * t + p_f q ≠ 0) →
        (0 : K) + ∑ q ∈ (Finset.univ : Finset (Fin 4)),
          (ell ⟨q.1 + 11, by omega⟩ * eval (lowEta η (m.succAbove q)) Dr) / (α * t + p_f q) = 0 := by
      intro t htB _
      have ht_good : ∀ m'' : Fin 5, α * t + poleCForm R x_pole m'' η ≠ 0 := fun m'' hm0 ↦
        htB (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m'', Finset.mem_univ m'', by field_simp [hαx]; linear_combination -hm0⟩))
      have hev_HL := polePath_eval_pair_r2 hMAR hcons hΔR hαx hAx hW0R hA1R hB1R hvanQ_pole hDr_van
        hk_lt ha_lt hinf_tau i m η t ht_good
      dsimp only at hev_HL
      let v_t (m' : Fin 5) : Vertex 4 → K := fun v ↦
        tauUp R b η m' v +
          if Cube.weight v = 3 then
            -(eval (lowEta η (missCoord (Fin.insertNth m' true v))) Dr /
              (α * (α * t + poleCForm R x_pole (missCoord (Fin.insertNth m' true v)) η)))
          else 0
      have hGvi : eval (v_t i) G ≠ 0 := fun h0 ↦ by
        have hpe := hPF_eval G hG_MA i t ht_good; dsimp only at hpe; change (mkPolyF G i).eval t = _ * eval (v_t i) G at hpe
        rw [h0, mul_zero] at hpe
        exact htB (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPGi_ne).mpr hpe)))))
      have hG0vm : eval (v_t m) G₀ ≠ 0 := fun h0 ↦ by
        have hpe := hPF_eval G₀ hG0_MA m t ht_good; dsimp only at hpe; change (mkPolyF G₀ m).eval t = _ * eval (v_t m) G₀ at hpe
        rw [h0, mul_zero] at hpe
        exact htB (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPG0m_ne).mpr hpe)))))
      have hWvt : eval (v_t i) H' * eval (v_t m) L' - eval (v_t m) H' * eval (v_t i) L' ≠ 0 := fun h0 ↦ by
        have hpe : mkPolyW.eval t = 0 := by
          simp only [mkPolyW, Polynomial.eval_sub, Polynomial.eval_mul,
            hPF_eval H' hH'_MA i t ht_good, hPF_eval L' hL'_MA m t ht_good,
            hPF_eval H' hH'_MA m t ht_good, hPF_eval L' hL'_MA i t ht_good]
          linear_combination (∏ q : Fin 4, (α * t + poleCForm R x_pole (i.succAbove q) η)) *
            (∏ q : Fin 4, (α * t + poleCForm R x_pole (m.succAbove q) η)) * h0
        exact htB (Finset.mem_union_left _ (Finset.mem_union_right _
          (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPW_ne).mpr hpe))))
      have hell_vt : eval (v_t m) ellPoly = 0 := by
        change eval (v_t i) H * eval (v_t m) L = eval (v_t m) H * eval (v_t i) L at hev_HL
        rw [hH_eq, hL_eq, hG_fac] at hev_HL
        simp only [map_mul] at hev_HL
        have hprod : (eval (v_t i) (ellPoly * G₀) * eval (v_t m) G₀ *
            (eval (v_t i) H' * eval (v_t m) L' - eval (v_t m) H' * eval (v_t i) L')) *
            eval (v_t m) ellPoly = 0 := by
          simp only [map_mul]; linear_combination hev_HL
        have hGvi' : eval (v_t i) (ellPoly * G₀) ≠ 0 := by rwa [← hG_fac]
        exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (mul_ne_zero hGvi' hG0vm) hWvt)
      -- Expand `eval (v_t m) ellPoly = 0 - α⁻¹ * ∑ q, ell(q+11) * Dr(m.succAbove q) / (α*t + p_f q)`!
      have hell_exp : eval (v_t m) ellPoly =
          -(α⁻¹ * ∑ q : Fin 4, (ell ⟨q.1 + 11, by omega⟩ * eval (lowEta η (m.succAbove q)) Dr) / (α * t + p_f q)) := by
        have hsum_split : eval (v_t m) ellPoly =
            (∑ s : Fin 15, ell s * tauUp R b η m (v4Low s)) +
            ∑ s : Fin 15, ell s * (if Cube.weight (v4Low s) = 3 then
              -(eval (lowEta η (missCoord (Fin.insertNth m true (v4Low s)))) Dr /
                (α * (α * t + poleCForm R x_pole (missCoord (Fin.insertNth m true (v4Low s))) η))) else 0) := by
          dsimp only [ellPoly]; rw [map_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [map_mul, eval_C, eval_X]; dsimp only [v_t]; rw [mul_add]
        rw [hsum_split, hell_van η, zero_add]
        have hsplit : ∑ s : Fin 15, ell s * (if Cube.weight (v4Low s) = 3 then
              -(eval (lowEta η (missCoord (Fin.insertNth m true (v4Low s)))) Dr /
                (α * (α * t + poleCForm R x_pole (missCoord (Fin.insertNth m true (v4Low s))) η))) else 0) =
            ∑ q : Fin 4, ell ⟨q.1 + 11, by omega⟩ *
              -(eval (lowEta η (m.succAbove q)) Dr / (α * (α * t + p_f q))) := by
          let emb4 : Fin 4 → Fin 15 := fun q ↦ ⟨q.1 + 11, by omega⟩
          have hemb_inj : Function.Injective emb4 := fun a b h ↦ Fin.ext (by
            have := congrArg Fin.val h; dsimp only [emb4] at this; omega)
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb4))]
          · rw [Finset.sum_image (fun a _ b _ h ↦ hemb_inj h)]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            dsimp only [emb4, p_f]
            rw [v4Low_lagW3 q, ite_eq_left ((by decide : ∀ q' : Fin 4, Cube.weight (lagW3 q') = 3) q),
              missCoord_ins_lagW3_s14 m q]
          · intro s _ hs_not
            have hlt11 : s.1 < 11 := by
              by_contra hge; apply hs_not
              exact Finset.mem_image.mpr ⟨⟨s.1 - 11, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only [emb4]; omega)⟩
            have hne3 : Cube.weight (v4Low s) ≠ 3 :=
              (by decide : ∀ s' : Fin 15, s'.1 < 11 → Cube.weight (v4Low s') ≠ 3) s hlt11
            rw [ite_eq_right hne3, mul_zero]
        rw [hsplit, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_; field_simp [hαx]
      rw [hell_exp, neg_eq_zero] at hell_vt
      rw [zero_add]; exact (mul_eq_zero.mp hell_vt).resolve_left (inv_ne_zero hαx)
    have hres_sum0 := partialFrac_sum_res_eq_zero hαx
      (S := (Finset.univ : Finset (Fin 4)))
      (res := fun q ↦ ell ⟨q.1 + 11, by omega⟩ * eval (lowEta η (m.succAbove q)) Dr)
      (c_val := p_f) (K_c := 0) (B := B_all) hpf_r2 (p_f q₁)
    have hfilt : (Finset.univ : Finset (Fin 4)).filter (fun q ↦ p_f q = p_f q₁) ⊆
        insert q₁ ((Finset.univ : Finset (Fin 4)).filter (fun q ↦ ell ⟨q.1 + 11, by omega⟩ = 0)) := by
      intro q hq
      have heq := (Finset.mem_filter.mp hq).2
      by_cases hqq : q = q₁
      · exact Finset.mem_insert_self _ _ |> fun h' ↦ hqq ▸ h'
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩)
        by_contra hne; exact hpole_ne_η q hqq hne heq.symm
    have hsum_single : ∑ q ∈ (Finset.univ : Finset (Fin 4)).filter (fun q ↦ p_f q = p_f q₁),
        ell ⟨q.1 + 11, by omega⟩ * eval (lowEta η (m.succAbove q)) Dr =
        ell ⟨q₁.1 + 11, by omega⟩ * eval (lowEta η (m.succAbove q₁)) Dr := by
      rw [Finset.sum_eq_single q₁]
      · intro q hq hne
        have hq0 : ell ⟨q.1 + 11, by omega⟩ = 0 := by
          by_contra hnz; exact hpole_ne_η q hne hnz (Finset.mem_filter.mp hq).2.symm
        rw [hq0, zero_mul]
      · intro h'; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ q₁, (rfl : p_f q₁ = p_f q₁)⟩) h'
    rw [hsum_single] at hres_sum0
    exact mul_ne_zero hq1_ne hDr_η' hres_sum0
  · -- **`3 ≤ r`:** `polePath_partialFrac_raw_r_ge_3` + `partialFrac_sum_res_eq_zero`!
    obtain ⟨C_inf, hpf⟩ := polePath_partialFrac_raw_r_ge_3 hMAR hcons hΔR hαx hAx
      hW0R hA1R hB1R hvanQ_pole hr3 hDr_van hk1 ha1 hk_lt ha_lt hinf_tau m i η
    have hGm_η : eval (tauUp R b η m) G = 0 := by
      have := congrArg (MvPolynomial.eval η) hGm0; rw [map_zero, eval_aeval_s14, hτ] at this; exact this
    have hHm_η : eval (tauUp R b η m) H = 0 := by rw [hH_eq, map_mul, hGm_η, zero_mul]
    have hLm_η : eval (tauUp R b η m) L = 0 := by rw [hL_eq, map_mul, hGm_η, zero_mul]
    have hpd_ell (q : Fin 4) : pderiv (lagW3 q) ellPoly = C (ell ⟨q.1 + 11, by omega⟩) := by
      simp only [ellPoly, map_sum, pderiv_C_mul, pderiv_X]
      rw [Finset.sum_eq_single ⟨q.1 + 11, by omega⟩]
      · simp [v4Low_lagW3]
      · intro s _ hs
        rw [Pi.single_eq_of_ne (fun h' ↦ hs (v4Low_injective (h'.trans (v4Low_lagW3 q).symm))), mul_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hpd_Gm (q : Fin 4) : eval (tauUp R b η m) (pderiv (lagW3 q) G) =
        ell ⟨q.1 + 11, by omega⟩ * eval (tauUp R b η m) G₀ := by
      have hell_m0 : eval (tauUp R b η m) ellPoly = 0 := by
        simp only [ellPoly, map_sum, map_mul, eval_C, eval_X]; exact hell_van η
      rw [hG_fac, pderiv_mul, map_add, map_mul, map_mul, hell_m0, zero_mul, add_zero]
      have hpd_ell' : pderiv (lagW3 q) (∑ s : Fin 15, C (ell s) * X (v4Low s)) = C (ell ⟨q.1 + 11, by omega⟩) := hpd_ell q
      rw [hpd_ell', eval_C]
    let res (q : Fin 4) : K :=
      (eval (tauUp R b η i) G * (eval (tauUp R b η i) L' * eval (tauUp R b η m) H' -
        eval (tauUp R b η i) H' * eval (tauUp R b η m) L') * eval (tauUp R b η m) G₀) *
      ell ⟨q.1 + 11, by omega⟩ * eval (lowEta η (m.succAbove q)) Dr
    have hpf_clean (t : K) (ht : ∀ m'' : Fin 5, α * t + poleCForm R x_pole m'' η ≠ 0) :
        C_inf + ∑ q ∈ (Finset.univ : Finset (Fin 4)), res q / (α * t + p_f q) = 0 := by
      have h1 := hpf t ht
      change C_inf +
          ∑ q : Fin 4,
            (eval (tauUp R b η i) L * eval (tauUp R b η m) (pderiv (lagW3 q) H) -
              eval (tauUp R b η i) H * eval (tauUp R b η m) (pderiv (lagW3 q) L)) *
              eval (lowEta η (m.succAbove q)) Dr / (α * t + p_f q) -
          ∑ q : Fin 4,
            (eval (tauUp R b η m) L * eval (tauUp R b η i) (pderiv (lagW3 q) H) -
              eval (tauUp R b η m) H * eval (tauUp R b η i) (pderiv (lagW3 q) L)) *
              eval (lowEta η (i.succAbove q)) Dr / (α * t + poleCForm R x_pole (i.succAbove q) η) = 0 at h1
      simp only [hHm_η, hLm_η, zero_mul, sub_self, zero_div, Finset.sum_const_zero, sub_zero] at h1
      have hterm (q : Fin 4) :
          (eval (tauUp R b η i) L * eval (tauUp R b η m) (pderiv (lagW3 q) H) -
           eval (tauUp R b η i) H * eval (tauUp R b η m) (pderiv (lagW3 q) L)) *
          eval (lowEta η (m.succAbove q)) Dr = res q := by
        rw [hH_eq, hL_eq, pderiv_mul, pderiv_mul, map_add, map_add, map_mul, map_mul,
          map_mul, map_mul, map_mul, map_mul, hGm_η, hpd_Gm q]; dsimp only [res]; ring
      simp_rw [hterm] at h1; exact h1
    have hres_sum0 := partialFrac_sum_res_eq_zero hαx
      (S := (Finset.univ : Finset (Fin 4))) (res := res) (c_val := p_f) (K_c := C_inf)
      (B := (Finset.univ : Finset (Fin 5)).image (fun m'' ↦ -poleCForm R x_pole m'' η / α))
      (fun t ht _ ↦ hpf_clean t fun m'' hm ↦ ht (Finset.mem_image.mpr ⟨m'', Finset.mem_univ m'', by field_simp [hαx]; linear_combination -hm⟩))
      (p_f q₁)
    have hsum_single : ∑ q ∈ (Finset.univ : Finset (Fin 4)).filter (fun q ↦ p_f q = p_f q₁), res q = res q₁ := by
      rw [Finset.sum_eq_single q₁]
      · intro q hq hne
        have hq0 : ell ⟨q.1 + 11, by omega⟩ = 0 := by
          by_contra hnz; exact hpole_ne_η q hne hnz (Finset.mem_filter.mp hq).2.symm
        dsimp only [res]; rw [hq0, mul_zero, zero_mul]
      · intro h'; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ q₁, (rfl : p_f q₁ = p_f q₁)⟩) h'
    rw [hsum_single] at hres_sum0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hGi_η
      (by intro h0; exact hW_η (by linear_combination -h0))) hG0m_η) hq1_ne) hDr_η' hres_sum0


end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
