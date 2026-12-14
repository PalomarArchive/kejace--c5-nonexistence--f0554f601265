module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCodim1Single

/-!
# World II, Subcase S2: Arbitrary-Codimension Same-Lift `E_∞(S)` Exclusion & Non-Layered Perturbed-`b` Obstruction (`World2S2ZSameLift`)

Provides three pure-kernel breakthroughs extending `World2S2ZClosure` and `World2S2ZCodim1Single`:

1. **Subset-of-faces `full_on` & `codim1_full_on` (`false_of_kerImgClosure_full_on`,
   `false_of_kerImgClosure_codim1_full_on`):**
   Weakens the common-upper-point hypothesis `hU` from `∀ i : Fin 5` to **`∀ i ∈ S`**, unlocking
   non-layered basepoints `b` where only the faces in `S` land at the common degenerate point `U`.
2. **Arbitrary-codimension Same-Lift Coordinate Subspace Kill (`false_of_kerImgClosure_sameLift`):**
   Over ANY infinite field `K` (no `[CharZero K]` needed!), if an `AllDegCandidate Q` has regular
   lower faces, common upper degenerate zero `U` on `S`, `hSURJ_S`, and `kerImgClosure S Q b`
   contains `{w | w top4V = 0 ∧ ∀ u ∈ U_same, w u = 0}` for ANY `U_same : Finset (Vertex 4)`
   off `top4V` with `U_same.card < 15` (i.e. `∃ v₀ ≠ top4V, v₀ ∉ U_same`) whose vertices each lift
   to the same 5-cube vertex across `S`, then `False`.
   - Proof: pick `Y₀` off `U_same ∪ {top4V}` so `sliceT U_same Y₀ L ≠ 0`, and let `D(X)` be its
     lowest nonzero `t`-coefficient (homogeneous of degree `δ = a - m` in `U_same`). Inductively
     build `F_n = D^n * Rs - M_n * Ps` vanishing to order `< n * δ + n + a` using exact all-order
     power-series equality `f η i u = f η j u` (`u ∈ U_same`). At `n = 31`, the bi-degree bound
     `31 * δ + 30 < 31 * δ + 31 + 2 * a` forces `Polynomial.C Rs * sliceT y₀ Ps = sliceT y₀ Rs *
     Polynomial.C Ps`, yielding `R * p' = r' * P` with `p' ≠ 0` supported in `U_same`. Coprimality
     of `(pderiv top4V Q, killVarBT top4V Q)` (from `hC.irreducible`) forces `Q.degreeOf v₀ = 0`,
     contradicting `hC.fullSupport v₀`.
   - Subsumes `World2S2ZCodim1Single` (`|U_same| = 1`) and eliminates all `dim E_∞(S) = 12`
     supports (`{23, 023, 123}` on `S = {2, 3, 4}`, `{12, 012, 123}` on `S = {1, 2, 3}`,
     `{01, 012, 013}` on `S = {0, 1, 2}`), reducing surviving layered `G`-supports from 988 to
     498 out of 12,287.
3. **Non-Layered Perturbed-`b` S2Z Obstruction (`layBPerturb`, `s2_perturbed_setup`,
   `S2ZClosureBlockedPerturbed`, `s2ZClosureBlockedPerturbed_of_S2`):**
   Whenever `G_{v_m} = 0` for all `m` with `w₀.1 m = false` (where `v_m k = w₀.1 (Fin.succAbove m k)`),
   shifting `b' = layBPerturb x₀ x₁ x₂ x₃ w₀ s` preserves `lowVal Q b' m = φ(x₂, x₃)` on ALL 5
   lower faces (by multiaffinity of `topAt φ Q`) and preserves `upLimB b' (lowVal Q b') i = layU`
   on ALL untouched upper faces `i` with `w₀.1 i = false`, while shifting the lower gradients on
   `m` with `w₀.1 m = false` by `s · ∇(∂_{v_m}(topAt φ Q))(W_low)`.
   Defines strictly narrower S2 residuals `HypWorldIIS2FifthSingPerturbed` and
   `HypWorldIIS2FifthFlatPropBotPerturbed` with kernel-checked reductions to `Strong`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-! ### 1. Subset-of-faces `full_on` & `codim1_full_on` (`hU : ∀ i ∈ S`) -/

private theorem eval_homogPart_pderiv_top_update_sl [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (U w : Vertex 4 → K) (a : ℕ) :
    eval w (homogPartBT a (shiftPolyBT U (pderiv top4V Q))) =
      eval (update w top4V 0) (homogPartBT a (shiftPolyBT U (pderiv top4V Q))) := by
  have h1 := eval_homogPart_topAt_update hMA 1 U w a
  have h0 := eval_homogPart_topAt_update hMA 0 U w a
  rw [homogPart_topAt_eq Q U 1 a, map_add, map_mul, eval_C, one_mul,
    map_add, map_mul, eval_C, one_mul] at h1
  linear_combination h1 - h0

private theorem pderiv_top_ne_zero_sl {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q) :
    pderiv top4V Q ≠ 0 := by
  intro h0
  have hmem : top4V ∈ Q.vars := hC.fullSupport top4V
  rw [MvPolynomial.mem_vars_iff_mem_support] at hmem
  obtain ⟨m, hm_supp, hm_pos⟩ := hmem
  have hm1 : m top4V = 1 :=
    le_antisymm ((MvPolynomial.monomial_le_degreeOf top4V hm_supp).trans (hC.multiAffine top4V))
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm_pos))
  have hcoeff : (pderiv top4V Q).coeff (m - Finsupp.single top4V 1) = Q.coeff m := by
    rw [MvPolynomial.coeff_pderiv]
    have hadd : m - Finsupp.single top4V 1 + Finsupp.single top4V 1 = m := by
      ext v; by_cases hv : v = top4V
      · subst hv; simp [hm1]
      · simp [hv]
    rw [hadd]; simp [hm1]
  rw [h0] at hcoeff
  simp only [AddMonoidAlgebra.coeff_zero] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hm_supp) hcoeff.symm

/-- **Subset-of-faces Theorem S2Z-Closure (full `E_∞(S)`):** only requires `upLimB b (lowVal Q b) i = U`
for `i ∈ S`. -/
theorem topAt_eq_zero_of_kerImgClosure_full_on [Infinite K] [CharZero K]
    {S : Finset (Fin 5)} {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (hA_ne : pderiv top4V Q ≠ 0)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (U : Vertex 4 → K) (hU : ∀ i ∈ S, upLimB b (lowVal Q b) i = U)
    (hA : eval U (pderiv top4V Q) = 0) (hB : eval U (killVarBT top4V Q) = 0)
    (hSURJ_S : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (hFull : ∀ w : Vertex 4 → K, w top4V = 0 → w ∈ kerImgClosure S Q b) :
    ∃ c : K, topAt c Q = 0 := by
  classical
  have hexA : ∃ m : ℕ, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) ≠ 0 :=
    exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U hA_ne)
  set a : ℕ := Nat.find hexA
  have hLa_ne : homogPartBT a (shiftPolyBT U (pderiv top4V Q)) ≠ 0 := Nat.find_spec hexA
  have hAmin : ∀ m < a, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0 := by
    intro m hm; by_contra hne; exact Nat.find_min hexA hm hne
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0] at hLa_ne
    exact hLa_ne (homogPart_zero_shift_eq_zero _ U hA)
  set L := homogPartBT a (shiftPolyBT U (pderiv top4V Q)) with hL
  set H : K → ℕ → MvPolynomial (Vertex 4) K := fun c k ↦ homogPartBT k (shiftPolyBT U (topAt c Q))
    with hH
  set f : (Vertex 5 → K) → Fin 5 → Vertex 4 → PowerSeries K :=
    fun η i ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i with hf
  have hlim : ∀ η, offLim Q b η = lowVal Q b := by
    intro η; funext m; unfold offLim lowVal; rw [ite_eq_right (show ¬ offInd Q b m from hreg m)]
  have hf0 : ∀ η, ∀ i ∈ S, ∀ v, PowerSeries.coeff 0 (f η i v) = U v := by
    intro η i hi v
    have h := congrFun (coeff_zero_offUpSer Q b η i) v
    simp only [hf] at h ⊢
    rw [h, hlim, hU i hi]
  have hf1 : ∀ η i, (fun v ↦ PowerSeries.coeff 1 (f η i v)) = tauUp Q b η i := by
    intro η i; funext v; exact coeff_one_upSer Q b hreg η i v
  have hser : ∀ η i l, eval₂ PowerSeries.C (f η i) (killVarBT top4V Q) *
        eval₂ PowerSeries.C (f η l) (pderiv top4V Q) =
      eval₂ PowerSeries.C (f η l) (killVarBT top4V Q) *
        eval₂ PowerSeries.C (f η i) (pderiv top4V Q) := by
    intro η i l
    exact off_series_cross hMA hcross b (fun m hm ↦ absurd hm (hreg m)) η
      (fun m hm ↦ absurd hm (hreg m)) i l
  have hH0 : ∀ c, H c 0 = 0 := by
    intro c
    apply homogPart_zero_shift_eq_zero
    simp only [topAt, map_add, map_mul, eval_C, hA, hB, mul_zero, add_zero]
  obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hLa_ne
  set w₀' : Vertex 4 → K := update w₀ top4V 0
  have hw₀' : eval w₀' L ≠ 0 := by
    rwa [← eval_homogPart_pderiv_top_update_sl hMA U w₀ a]
  have hstep : ∀ c k, (∀ m < k, H c m = 0) → ∃ ρ : K, H c k = C ρ * L := by
    intro c k hk
    have hpair : ∀ i ∈ S, ∀ j ∈ S, ∀ η : Vertex 5 → K,
        eval (tauUp Q b η i) (H c k) * eval (tauUp Q b η j) L =
          eval (tauUp Q b η j) (H c k) * eval (tauUp Q b η i) L := by
      intro i hi j hj η
      have h := lowestPart_degSlope_order Q c U k a hk hAmin (f η i) (f η j)
        (hf0 η i hi) (hf0 η j hj) (hser η i j)
      rw [hf1, hf1] at h
      exact h
    refine ⟨eval w₀' (H c k) / eval w₀' L, MvPolynomial.funext fun w ↦ ?_⟩
    rw [map_mul, eval_C]
    set w' : Vertex 4 → K := update w top4V 0
    have he_mem : w' - w₀' ∈ kerImgClosure S Q b := by
      refine hFull (w' - w₀') ?_
      simp [w', w₀']
    have hinv := invariant_of_mem_kerImgClosure b hLa_ne
      (fun u ↦ eval_homogPart_topAt_update hMA c U u k)
      (fun u ↦ eval_homogPart_pderiv_top_update_sl hMA U u a)
      hSURJ_S hpair he_mem w₀'
    have hsum : w₀' + (w' - w₀') = w' := by funext v; simp
    rw [hsum] at hinv
    rw [eval_homogPart_topAt_update hMA c U w k, eval_homogPart_pderiv_top_update_sl hMA U w a]
    change eval w' (H c k) = eval w₀' (H c k) / eval w₀' L * eval w' L
    field_simp [hw₀']
    linear_combination hinv
  have hkill_ne (c : K) (k : ℕ) (hkne : k ≠ a) (hmin : ∀ m < k, H c m = 0) : H c k = 0 := by
    obtain ⟨ρ, hρ⟩ := hstep c k hmin
    have h2 : eval (fun v ↦ 2 * w₀' v) (H c k) = ρ * eval (fun v ↦ 2 * w₀' v) L := by
      have := congrArg (MvPolynomial.eval (fun v ↦ 2 * w₀' v)) hρ
      rwa [map_mul, eval_C] at this
    rw [hH, hL, eval_smul_homogPartBT, eval_smul_homogPartBT] at h2
    have h1 := congrArg (MvPolynomial.eval w₀') hρ
    rw [map_mul, eval_C, hH, hL] at h1
    rw [h1] at h2
    have hpow_ne : ((2 : K) ^ k - (2 : K) ^ a) ≠ 0 := by
      intro h0
      have heq_nat : (2 : ℕ) ^ k = (2 : ℕ) ^ a := by exact_mod_cast (sub_eq_zero.mp h0)
      exact hkne (Nat.pow_right_injective (by norm_num) heq_nat)
    have hρ0 : ρ = 0 := by
      have h3 : ρ * eval w₀' L * ((2 : K) ^ k - (2 : K) ^ a) = 0 := by
        rw [hL]; linear_combination h2
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hpow_ne)).resolve_right hw₀'
    rw [hρ, hρ0, map_zero, zero_mul]
  have hbelow : ∀ m < a, H 0 m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hma
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact hH0 0
      · exact hkill_ne 0 m (by omega) (fun r hr ↦ ih r hr (by omega))
  obtain ⟨ρ, hρ⟩ := hstep 0 a hbelow
  set c' : K := -ρ with hc'
  have hHa : H c' a = 0 := by
    have h0 := hρ
    simp only [hH, hL] at h0 ⊢
    rw [homogPart_topAt_eq Q U c' a, h0, hc']
    simp only [map_neg]; ring
  have hle_a : ∀ m ≤ a, H c' m = 0 := by
    intro m hm
    rcases lt_or_eq_of_le hm with hlt | rfl
    · have hb := hbelow m hlt
      simp only [hH] at hb ⊢
      rw [homogPart_topAt_eq Q U c' m, hb, hAmin m hlt, mul_zero, add_zero]
    · exact hHa
  have hall : ∀ k, H c' k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases le_or_gt k a with hle | hgt
      · exact hle_a k hle
      · exact hkill_ne c' k (by omega) ih
  exact ⟨c', eq_zero_of_homogPart_shift _ U hall⟩

theorem false_of_kerImgClosure_full_on [Infinite K] [CharZero K]
    {S : Finset (Fin 5)} {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (U : Vertex 4 → K) (hU : ∀ i ∈ S, upLimB b (lowVal Q b) i = U)
    (hA : eval U (pderiv top4V Q) = 0) (hB : eval U (killVarBT top4V Q) = 0)
    (hSURJ_S : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (hFull : ∀ w : Vertex 4 → K, w top4V = 0 → w ∈ kerImgClosure S Q b) : False := by
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hC.multiAffine) hC.consistent i l
  obtain ⟨c, hc⟩ := topAt_eq_zero_of_kerImgClosure_full_on hC.multiAffine hcross
    (pderiv_top_ne_zero_sl hC) b hreg U hU hA hB hSURJ_S hFull
  exact false_of_topAt_eq_zero hC c hc

private def uniSliceV_sl (u : Vertex 4) (w : Vertex 4 → K) (F : MvPolynomial (Vertex 4) K) :
    Polynomial K :=
  aeval (fun r ↦ if r = u then Polynomial.X else Polynomial.C (w r)) F

private theorem eval_uniSliceV_sl (u : Vertex 4) (w : Vertex 4 → K) (F : MvPolynomial (Vertex 4) K)
    (t : K) : (uniSliceV_sl u w F).eval t = eval (update w u t) F := by
  classical
  unfold uniSliceV_sl
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p r ih =>
    simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]
    by_cases h : r = u
    · subst h; simp
    · simp [h]

private theorem degreeOf_shiftPolyBT_le_sl {F : MvPolynomial (Vertex 4) K} (U : Vertex 4 → K)
    {u : Vertex 4} (hF : F.degreeOf u ≤ 1) : (shiftPolyBT U F).degreeOf u ≤ 1 := by
  classical
  unfold shiftPolyBT
  conv_lhs => rw [F.as_sum]
  rw [eval₂_sum]
  refine (degreeOf_sum_le u _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [eval₂_monomial]
  refine (degreeOf_mul_le u _ _).trans ?_
  rw [degreeOf_C, zero_add, Finsupp.prod]
  refine (degreeOf_prod_le u _ _).trans ?_
  have hterm : ∀ w ∈ s.support, ((X w + C (U w) : MvPolynomial (Vertex 4) K) ^ s w).degreeOf u ≤
      if w = u then s u else 0 := by
    intro w _
    refine (degreeOf_pow_le u _ _).trans ?_
    have h1 : (X w + C (U w) : MvPolynomial (Vertex 4) K).degreeOf u ≤
        if w = u then 1 else 0 := by
      refine (degreeOf_add_le u _ _).trans (max_le ?_ (by rw [degreeOf_C]; omega))
      rw [degreeOf_X]
      by_cases hwu : w = u
      · subst hwu; simp
      · simp [hwu, Ne.symm hwu]
    by_cases hwu : w = u
    · subst hwu
      simp only [ite_true] at h1 ⊢
      exact (Nat.mul_le_mul_left _ h1).trans (by simp)
    · simp only [hwu, ite_false] at h1 ⊢
      have h0 : (X w + C (U w) : MvPolynomial (Vertex 4) K).degreeOf u = 0 :=
        Nat.eq_zero_of_le_zero h1
      rw [h0, mul_zero]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs
  · exact (monomial_le_degreeOf u hs).trans hF
  · exact Nat.zero_le 1

private theorem degreeOf_homogPartBT_le_sl {F : MvPolynomial (Vertex 4) K} (k : ℕ) {u : Vertex 4}
    (hF : F.degreeOf u ≤ 1) : (homogPartBT k F).degreeOf u ≤ 1 := by
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hsupp : m ∈ F.support := by
    rw [mem_support_iff, coeff_homogPartBT] at hm
    split_ifs at hm with h
    · exact mem_support_iff.mpr hm
    · exact absurd rfl hm
  exact (monomial_le_degreeOf u hsupp).trans hF

private theorem uniSliceV_eq_affine_sl [Infinite K] {F : MvPolynomial (Vertex 4) K} {u : Vertex 4}
    (hF : F.degreeOf u ≤ 1) (w : Vertex 4 → K) :
    uniSliceV_sl u w F =
      Polynomial.C (eval (update w u 0) F) + Polynomial.C (eval w (pderiv u F)) * Polynomial.X := by
  refine Polynomial.funext fun t ↦ ?_
  rw [eval_uniSliceV_sl, eval_update_of_degreeOf_le_one hF w t]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

private theorem natDegree_uniSliceV_le_one_sl [Infinite K] {F : MvPolynomial (Vertex 4) K}
    {u : Vertex 4} (hF : F.degreeOf u ≤ 1) (w : Vertex 4 → K) :
    (uniSliceV_sl u w F).natDegree ≤ 1 := by
  rw [uniSliceV_eq_affine_sl hF w]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

private theorem natDegree_uniSliceV_eq_one_sl [Infinite K] {F : MvPolynomial (Vertex 4) K}
    {u : Vertex 4} (hF : F.degreeOf u ≤ 1) {w : Vertex 4 → K} (hp : eval w (pderiv u F) ≠ 0) :
    (uniSliceV_sl u w F).natDegree = 1 := by
  refine le_antisymm (natDegree_uniSliceV_le_one_sl hF w) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [uniSliceV_eq_affine_sl hF w]
  simpa using hp

private theorem pderiv_ne_zero_of_mem_vars_sl {F : MvPolynomial (Vertex 4) K} {u : Vertex 4}
    (hF : F.degreeOf u ≤ 1) (hu : u ∈ F.vars) : pderiv u F ≠ 0 := by
  intro h0
  rw [MvPolynomial.mem_vars_iff_mem_support] at hu
  obtain ⟨m, hm_supp, hm_pos⟩ := hu
  have hm1 : m u = 1 :=
    le_antisymm ((MvPolynomial.monomial_le_degreeOf u hm_supp).trans hF)
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm_pos))
  have hcoeff : (pderiv u F).coeff (m - Finsupp.single u 1) = F.coeff m := by
    rw [MvPolynomial.coeff_pderiv]
    have hadd : m - Finsupp.single u 1 + Finsupp.single u 1 = m := by
      ext r; by_cases hr : r = u
      · subst hr; simp [hm1]
      · simp [hr]
    rw [hadd]; simp [hm1]
  rw [h0] at hcoeff
  simp only [AddMonoidAlgebra.coeff_zero] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hm_supp) hcoeff.symm

private theorem degreeOf_linFormV_le_one_sl (v : Vertex 4 → K) (u : Vertex 4) :
    (linFormV v).degreeOf u ≤ 1 := by
  classical
  unfold linFormV
  refine (degreeOf_sum_le u _ _).trans (Finset.sup_le fun r _ ↦ ?_)
  refine (degreeOf_mul_le u _ _).trans ?_
  rw [degreeOf_C, zero_add, degreeOf_X]
  split_ifs <;> omega

private theorem pderiv_linFormV_sl (v : Vertex 4 → K) (u : Vertex 4) :
    pderiv u (linFormV v) = C (v u) := by
  classical
  unfold linFormV
  rw [map_sum, Finset.sum_eq_single u]
  · simp [Derivation.leibniz]
  · intro r _ hru
    simp [Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne hru]
  · intro h; exact absurd (Finset.mem_univ u) h

private theorem eq_zero_of_mul_linFormV_pow_sl [Infinite K] {v : Vertex 4 → K}
    {F G : MvPolynomial (Vertex 4) K} {u : Vertex 4} {m : ℕ} (hm : 1 ≤ m)
    (hF1 : F.degreeOf u ≤ 1) (hG1 : G.degreeOf u ≤ 1)
    (hu : u ∈ F.vars) (hvu : v u ≠ 0) {ρ : K}
    (heq : G = C ρ * (linFormV v) ^ m * F) : ρ = 0 := by
  by_contra hρ
  obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr (pderiv_ne_zero_of_mem_vars_sl hF1 hu)
  have hslice : uniSliceV_sl u w G =
      Polynomial.C ρ * (uniSliceV_sl u w (linFormV v)) ^ m * uniSliceV_sl u w F := by
    rw [heq]; unfold uniSliceV_sl; simp only [map_mul, map_pow, aeval_C]; rfl
  have hdegF : (uniSliceV_sl u w F).natDegree = 1 := natDegree_uniSliceV_eq_one_sl hF1 hw
  have hdegL : (uniSliceV_sl u w (linFormV v)).natDegree = 1 := by
    refine natDegree_uniSliceV_eq_one_sl (degreeOf_linFormV_le_one_sl v u) ?_
    rw [pderiv_linFormV_sl, eval_C]; exact hvu
  have hFne : uniSliceV_sl u w F ≠ 0 :=
    fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdegF; omega
  have hLne : uniSliceV_sl u w (linFormV v) ≠ 0 :=
    fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdegL; omega
  have hCne : (Polynomial.C ρ : Polynomial K) ≠ 0 := Polynomial.C_ne_zero.mpr hρ
  have hpow_ne : (uniSliceV_sl u w (linFormV v)) ^ m ≠ 0 := pow_ne_zero m hLne
  have hdeg_rhs : (Polynomial.C ρ * (uniSliceV_sl u w (linFormV v)) ^ m *
      uniSliceV_sl u w F).natDegree = m + 1 := by
    rw [Polynomial.natDegree_mul (mul_ne_zero hCne hpow_ne) hFne,
      Polynomial.natDegree_mul hCne hpow_ne, Polynomial.natDegree_C, zero_add,
      Polynomial.natDegree_pow, hdegL, hdegF, mul_one]
  have hdeg_lhs : (uniSliceV_sl u w G).natDegree ≤ 1 := natDegree_uniSliceV_le_one_sl hG1 w
  rw [hslice, hdeg_rhs] at hdeg_lhs
  omega

/-- **Subset-of-faces Theorem S2Z-Closure (codimension-1 `E_∞(S)` + multiaffinity kill):** only
requires `upLimB b (lowVal Q b) i = U` for `i ∈ S`. -/
theorem topAt_eq_zero_of_kerImgClosure_codim1_on [Infinite K] [CharZero K]
    {S : Finset (Fin 5)} {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (hA_ne : pderiv top4V Q ≠ 0)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (U : Vertex 4 → K) (hU : ∀ i ∈ S, upLimB b (lowVal Q b) i = U)
    (hA : eval U (pderiv top4V Q) = 0) (hB : eval U (killVarBT top4V Q) = 0)
    (hSURJ_S : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (v : Vertex 4 → K) (hv_top : v top4V = 0)
    (hCodim1 : ∀ w : Vertex 4 → K, w top4V = 0 → (∑ r : Vertex 4, v r * w r = 0) →
      w ∈ kerImgClosure S Q b)
    (hv_L : ∀ a, homogPartBT a (shiftPolyBT U (pderiv top4V Q)) ≠ 0 →
      (∀ m < a, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0) →
      ∃ u ∈ (homogPartBT a (shiftPolyBT U (pderiv top4V Q))).vars, v u ≠ 0)
    (hv_low : ∀ k, 1 ≤ k →
      (∀ m ≤ k, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0) →
      homogPartBT k (shiftPolyBT U (topAt 0 Q)) ≠ 0 →
      ∃ u ∈ (homogPartBT k (shiftPolyBT U (topAt 0 Q))).vars, v u ≠ 0) :
    ∃ c : K, topAt c Q = 0 := by
  classical
  have hexA : ∃ m : ℕ, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) ≠ 0 :=
    exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U hA_ne)
  set a : ℕ := Nat.find hexA
  have hLa_ne : homogPartBT a (shiftPolyBT U (pderiv top4V Q)) ≠ 0 := Nat.find_spec hexA
  have hAmin : ∀ m < a, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0 := by
    intro m hm; by_contra hne; exact Nat.find_min hexA hm hne
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0] at hLa_ne
    exact hLa_ne (homogPart_zero_shift_eq_zero _ U hA)
  set L := homogPartBT a (shiftPolyBT U (pderiv top4V Q)) with hL
  set H : K → ℕ → MvPolynomial (Vertex 4) K := fun c k ↦ homogPartBT k (shiftPolyBT U (topAt c Q))
    with hH
  have hL_deg (u : Vertex 4) : L.degreeOf u ≤ 1 :=
    degreeOf_homogPartBT_le_sl a
      (degreeOf_shiftPolyBT_le_sl U ((pderiv_degreeOf_le_bt top4V u Q).trans (hMA u)))
  have hv_La : ∃ u ∈ L.vars, v u ≠ 0 := hv_L a hLa_ne hAmin
  have hH_deg (c : K) (k : ℕ) (u : Vertex 4) : (H c k).degreeOf u ≤ 1 :=
    degreeOf_homogPartBT_le_sl k (degreeOf_shiftPolyBT_le_sl U (degreeOf_topAt_le hMA c u))
  set f : (Vertex 5 → K) → Fin 5 → Vertex 4 → PowerSeries K :=
    fun η i ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i with hf
  have hlim : ∀ η, offLim Q b η = lowVal Q b := by
    intro η; funext m; unfold offLim lowVal; rw [ite_eq_right (show ¬ offInd Q b m from hreg m)]
  have hf0 : ∀ η, ∀ i ∈ S, ∀ u, PowerSeries.coeff 0 (f η i u) = U u := by
    intro η i hi u
    have h := congrFun (coeff_zero_offUpSer Q b η i) u
    simp only [hf] at h ⊢
    rw [h, hlim, hU i hi]
  have hf1 : ∀ η i, (fun u ↦ PowerSeries.coeff 1 (f η i u)) = tauUp Q b η i := by
    intro η i; funext u; exact coeff_one_upSer Q b hreg η i u
  have hser : ∀ η i l, eval₂ PowerSeries.C (f η i) (killVarBT top4V Q) *
        eval₂ PowerSeries.C (f η l) (pderiv top4V Q) =
      eval₂ PowerSeries.C (f η l) (killVarBT top4V Q) *
        eval₂ PowerSeries.C (f η i) (pderiv top4V Q) := by
    intro η i l
    exact off_series_cross hMA hcross b (fun m hm ↦ absurd hm (hreg m)) η
      (fun m hm ↦ absurd hm (hreg m)) i l
  have hH0 : ∀ c, H c 0 = 0 := by
    intro c
    apply homogPart_zero_shift_eq_zero
    simp only [topAt, map_add, map_mul, eval_C, hA, hB, mul_zero, add_zero]
  have hlin_ne : linFormV v ≠ 0 := by
    obtain ⟨uL, _, hvuL⟩ := hv_La
    intro h0
    have hev := congrArg (MvPolynomial.eval (Pi.single uL (1 : K))) h0
    rw [map_zero, eval_linFormV, Finset.sum_eq_single uL] at hev
    · simp at hev; exact hvuL hev
    · intro r _ hru; simp [Pi.single_eq_of_ne hru]
    · intro h; exact absurd (Finset.mem_univ uL) h
  obtain ⟨w₁_raw, hw₁_raw⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hlin_ne hLa_ne)
  rw [map_mul, eval_linFormV] at hw₁_raw
  have hvw_ne : (∑ r : Vertex 4, v r * w₁_raw r) ≠ 0 := (mul_ne_zero_iff.mp hw₁_raw).1
  have hLw_ne : eval w₁_raw L ≠ 0 := (mul_ne_zero_iff.mp hw₁_raw).2
  set s₀ : K := (∑ r : Vertex 4, v r * w₁_raw r)⁻¹
  set w₁ : Vertex 4 → K := update (fun r ↦ s₀ * w₁_raw r) top4V 0
  have hw₁_top : w₁ top4V = 0 := by simp [w₁]
  have hw₁_v : ∑ r : Vertex 4, v r * w₁ r = 1 := by
    have hterm : ∀ r : Vertex 4, v r * w₁ r = s₀ * (v r * w₁_raw r) := by
      intro r
      by_cases hr : r = top4V
      · subst hr; simp [hv_top]
      · simp [w₁, update_of_ne hr]; ring
    simp only [hterm, ← Finset.mul_sum, s₀]
    exact inv_mul_cancel₀ hvw_ne
  have hw₁_L : eval w₁ L ≠ 0 := by
    rw [show eval w₁ L = eval (fun r ↦ s₀ * w₁_raw r) L from
      (eval_homogPart_pderiv_top_update_sl hMA U (fun r ↦ s₀ * w₁_raw r) a).symm,
      hL, eval_smul_homogPartBT]
    exact mul_ne_zero (pow_ne_zero a (inv_ne_zero hvw_ne)) hLw_ne
  have hscale : ∀ c k, (∀ m < k, H c m = 0) →
      ∃ ρ : K, (linFormV v) ^ a * H c k = C ρ * (linFormV v) ^ k * L := by
    intro c k hk
    have hpair : ∀ i ∈ S, ∀ j ∈ S, ∀ η : Vertex 5 → K,
        eval (tauUp Q b η i) (H c k) * eval (tauUp Q b η j) L =
          eval (tauUp Q b η j) (H c k) * eval (tauUp Q b η i) L := by
      intro i hi j hj η
      have h := lowestPart_degSlope_order Q c U k a hk hAmin (f η i) (f η j)
        (hf0 η i hi) (hf0 η j hj) (hser η i j)
      rw [hf1, hf1] at h
      exact h
    refine ⟨eval w₁ (H c k) / eval w₁ L, MvPolynomial.funext fun w ↦ ?_⟩
    simp only [map_mul, map_pow, eval_C, eval_linFormV]
    set t : K := ∑ r : Vertex 4, v r * w r
    set w' : Vertex 4 → K := update w top4V 0
    set e : Vertex 4 → K := fun r ↦ w' r - t * w₁ r
    have he_top : e top4V = 0 := by simp [e, w', hw₁_top]
    have he_v : ∑ r : Vertex 4, v r * e r = 0 := by
      have hterm : ∀ r : Vertex 4, v r * e r = v r * w r - t * (v r * w₁ r) := by
        intro r
        by_cases hr : r = top4V
        · subst hr; simp [hv_top]
        · simp [e, w', update_of_ne hr]; ring
      simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hw₁_v, mul_one, t, sub_self]
    have he_mem : e ∈ kerImgClosure S Q b := hCodim1 e he_top he_v
    have hinv := invariant_of_mem_kerImgClosure b hLa_ne
      (fun u ↦ eval_homogPart_topAt_update hMA c U u k)
      (fun u ↦ eval_homogPart_pderiv_top_update_sl hMA U u a)
      hSURJ_S hpair he_mem (fun r ↦ t * w₁ r)
    have hsum : (fun r ↦ t * w₁ r) + e = w' := by funext r; simp [e]
    rw [hsum] at hinv
    have hHtw : eval (fun r ↦ t * w₁ r) (H c k) = t ^ k * eval w₁ (H c k) := by
      rw [hH, eval_smul_homogPartBT]
    have hLtw : eval (fun r ↦ t * w₁ r) L = t ^ a * eval w₁ L := by
      rw [hL, eval_smul_homogPartBT]
    rw [hHtw, hLtw] at hinv
    rw [eval_homogPart_topAt_update hMA c U w k, eval_homogPart_pderiv_top_update_sl hMA U w a]
    change t ^ a * eval w' (H c k) = eval w₁ (H c k) / eval w₁ L * t ^ k * eval w' L
    field_simp [hw₁_L]
    linear_combination hinv
  have hbelow : ∀ m < a, H 0 m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hma
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact hH0 0
      · by_contra hne
        obtain ⟨u, hu, hvu⟩ := hv_low m hpos (fun r hr ↦ hAmin r (by omega)) hne
        obtain ⟨ρ, hρ⟩ := hscale 0 m (fun r hr ↦ ih r hr (by omega))
        have hpow : (linFormV v) ^ a = (linFormV v) ^ m * (linFormV v) ^ (a - m) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hma)]
        rw [hpow, mul_assoc] at hρ
        have hcancel : (linFormV v) ^ (a - m) * H 0 m = C ρ * L := by
          refine mul_left_cancel₀ (pow_ne_zero m hlin_ne) ?_
          linear_combination hρ
        have hρ0 : ρ ≠ 0 := by
          intro h0
          rw [h0, map_zero, zero_mul] at hcancel
          exact hne ((mul_eq_zero.mp hcancel).resolve_left (pow_ne_zero (a - m) hlin_ne))
        have hL_eq : L = C (ρ⁻¹) * (linFormV v) ^ (a - m) * H 0 m := by
          have h1 := congrArg (fun p ↦ C ρ⁻¹ * p) hcancel.symm
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hρ0, map_one, one_mul] at h1
          linear_combination h1
        have hinv0 := eq_zero_of_mul_linFormV_pow_sl (show 1 ≤ a - m by omega)
          (hH_deg 0 m u) (hL_deg u) hu hvu hL_eq
        exact inv_ne_zero hρ0 hinv0
  obtain ⟨ρ, hρ⟩ := hscale 0 a hbelow
  have hHa_eq : H 0 a = C ρ * L := by
    refine mul_left_cancel₀ (pow_ne_zero a hlin_ne) ?_
    linear_combination hρ
  set c' : K := -ρ with hc'
  have hHa : H c' a = 0 := by
    have h0 := hHa_eq
    simp only [hH, hL] at h0 ⊢
    rw [homogPart_topAt_eq Q U c' a, h0, hc']
    simp only [map_neg]; ring
  have hle_a : ∀ m ≤ a, H c' m = 0 := by
    intro m hm
    rcases lt_or_eq_of_le hm with hlt | rfl
    · have hb := hbelow m hlt
      simp only [hH] at hb ⊢
      rw [homogPart_topAt_eq Q U c' m, hb, hAmin m hlt, mul_zero, add_zero]
    · exact hHa
  have hall : ∀ k, H c' k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases le_or_gt k a with hle | hgt
      · exact hle_a k hle
      · obtain ⟨ρk, hρk⟩ := hscale c' k ih
        have hpow : (linFormV v) ^ k = (linFormV v) ^ a * (linFormV v) ^ (k - a) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
        rw [hpow] at hρk
        have hcancel : H c' k = C ρk * (linFormV v) ^ (k - a) * L := by
          refine mul_left_cancel₀ (pow_ne_zero a hlin_ne) ?_
          linear_combination hρk
        obtain ⟨uL, huL, hvuL⟩ := hv_La
        have hρk0 := eq_zero_of_mul_linFormV_pow_sl (show 1 ≤ k - a by omega)
          (hL_deg uL) (hH_deg c' k uL) huL hvuL hcancel
        rw [hcancel, hρk0, map_zero, zero_mul, zero_mul]
  exact ⟨c', eq_zero_of_homogPart_shift _ U hall⟩

theorem false_of_kerImgClosure_codim1_full_on [Infinite K] [CharZero K]
    {S : Finset (Fin 5)} {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (U : Vertex 4 → K) (hU : ∀ i ∈ S, upLimB b (lowVal Q b) i = U)
    (hA : eval U (pderiv top4V Q) = 0) (hB : eval U (killVarBT top4V Q) = 0)
    (hSURJ_S : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (v : Vertex 4 → K) (hv_top : v top4V = 0)
    (hv_ne : ∀ u : Vertex 4, u ≠ top4V → v u ≠ 0)
    (hCodim1 : ∀ w : Vertex 4 → K, w top4V = 0 → (∑ r : Vertex 4, v r * w r = 0) →
      w ∈ kerImgClosure S Q b) : False := by
  classical
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hC.multiAffine) hC.consistent i l
  have hA_ne := pderiv_top_ne_zero_sl hC
  have hMA := hC.multiAffine
  have hvar_of_homog {F : MvPolynomial (Vertex 4) K} {k : ℕ} (hk : 1 ≤ k)
      (hF1 : (homogPartBT k F).degreeOf top4V ≤ 1)
      (hFne : homogPartBT k F ≠ 0)
      (hFtop : ∀ w, eval w (homogPartBT k F) = eval (update w top4V 0) (homogPartBT k F)) :
      ∃ u ∈ (homogPartBT k F).vars, v u ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hFne
    have hsum_k : m.sum (fun _ e ↦ e) = k := by
      rw [mem_support_iff, coeff_homogPartBT] at hm
      split_ifs at hm with h
      · exact h
      · exact absurd rfl hm
    have hm_ne : m ≠ 0 := by
      intro h0; rw [h0, Finsupp.sum_zero_index] at hsum_k; omega
    obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hm_ne
    have hu_var : u ∈ (homogPartBT k F).vars := by
      rw [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨m, hm, hu⟩
    have hu_ne_top : u ≠ top4V := by
      intro htop
      subst htop
      obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr
        (pderiv_ne_zero_of_mem_vars_sl hF1 hu_var)
      have h1 := eval_update_of_degreeOf_le_one hF1 w 1
      have h2 := hFtop (update w top4V 1)
      rw [update_idem] at h2
      rw [h2] at h1
      exact hw (by linear_combination -h1)
    exact ⟨u, hu_var, hv_ne u hu_ne_top⟩
  have hv_L : ∀ a, homogPartBT a (shiftPolyBT U (pderiv top4V Q)) ≠ 0 →
      (∀ m < a, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0) →
      ∃ u ∈ (homogPartBT a (shiftPolyBT U (pderiv top4V Q))).vars, v u ≠ 0 := by
    intro a ha _
    have ha_pos : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0] at ha
      exact ha (homogPart_zero_shift_eq_zero _ U hA)
    have hL1 : (homogPartBT a (shiftPolyBT U (pderiv top4V Q))).degreeOf top4V ≤ 1 :=
      degreeOf_homogPartBT_le_sl a
        (degreeOf_shiftPolyBT_le_sl U ((pderiv_degreeOf_le_bt top4V top4V Q).trans (hMA top4V)))
    exact hvar_of_homog ha_pos hL1 ha (fun w ↦ eval_homogPart_pderiv_top_update_sl hMA U w a)
  have hv_low : ∀ k, 1 ≤ k →
      (∀ m ≤ k, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0) →
      homogPartBT k (shiftPolyBT U (topAt 0 Q)) ≠ 0 →
      ∃ u ∈ (homogPartBT k (shiftPolyBT U (topAt 0 Q))).vars, v u ≠ 0 := by
    intro k hk _ hne
    have hk1 : (homogPartBT k (shiftPolyBT U (topAt 0 Q))).degreeOf top4V ≤ 1 :=
      degreeOf_homogPartBT_le_sl k (degreeOf_shiftPolyBT_le_sl U (degreeOf_topAt_le hMA 0 top4V))
    exact hvar_of_homog hk hk1 hne (fun w ↦ eval_homogPart_topAt_update hMA 0 U w k)
  obtain ⟨c, hc⟩ := topAt_eq_zero_of_kerImgClosure_codim1_on hMA hcross hA_ne b hreg U hU hA hB
    hSURJ_S v hv_top hCodim1 hv_L hv_low
  exact false_of_topAt_eq_zero hC c hc

/-! ### 2. Arbitrary-codimension Same-Lift Coordinate Subspace Kill (`sliceT` engine) -/

/-- Ring homomorphism sending `X u ↦ C (X u)` for `u ∈ U_same` and `X v ↦ C (C (Y₀ v)) * t` for
`v ∉ U_same`, landing in `Polynomial (MvPolynomial (Vertex 4) K)`. -/
private def sliceT (U_same : Finset (Vertex 4)) (Y₀ : Vertex 4 → K) :
    MvPolynomial (Vertex 4) K →+* Polynomial (MvPolynomial (Vertex 4) K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun v ↦ if v ∈ U_same then Polynomial.C (X v) else Polynomial.C (C (Y₀ v)) * Polynomial.X)

private theorem eval_map_sliceT (U_same : Finset (Vertex 4)) (Y₀ : Vertex 4 → K)
    (G : MvPolynomial (Vertex 4) K) (w : Vertex 4 → K) (t : K) :
    ((sliceT U_same Y₀ G).map (MvPolynomial.eval w)).eval t =
      MvPolynomial.eval (fun v ↦ if v ∈ U_same then w v else t * Y₀ v) G := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simp [sliceT]
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p v ih =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, ih, eval_X]
    refine congrArg (MvPolynomial.eval (fun v ↦ if v ∈ U_same then w v else t * Y₀ v) p * ·) ?_
    simp only [sliceT, eval₂Hom_X']
    by_cases hv : v ∈ U_same
    · simp only [hv, ↓reduceIte, Polynomial.map_C, Polynomial.eval_C, eval_X]
    · simp only [hv, ↓reduceIte, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, eval_C, eval_X]
      ring

private theorem sliceT_eq_C_of_supp (U_same : Finset (Vertex 4)) (Y₀ : Vertex 4 → K)
    {g : MvPolynomial (Vertex 4) K} (hg : ∀ v ∉ U_same, g.degreeOf v = 0) :
    sliceT U_same Y₀ g = Polynomial.C g := by
  classical
  conv_lhs => rw [g.as_sum]
  rw [map_sum]
  conv_rhs => rw [g.as_sum, map_sum]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [monomial_eq, map_mul, map_mul, Finsupp.prod, map_prod, map_prod]
  simp only [sliceT, eval₂Hom_C, RingHom.comp_apply]
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hv_mem : v ∈ U_same := by
    by_contra hnot
    have hle := (monomial_le_degreeOf v hμ).trans_eq (hg v hnot)
    exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
  simp [hv_mem]

private theorem sliceT_monomial (U_same : Finset (Vertex 4)) (Y₀ : Vertex 4 → K)
    (μ : Vertex 4 →₀ ℕ) (a : K) :
    ∃ (μ_in : Vertex 4 →₀ ℕ) (c : K) (j : ℕ),
      sliceT U_same Y₀ (monomial μ a) = Polynomial.C (monomial μ_in c) * Polynomial.X ^ j ∧
      (∀ v ∉ U_same, μ_in v = 0) ∧
      μ_in.sum (fun _ e ↦ e) + j = μ.sum (fun _ e ↦ e) := by
  classical
  let μ_in : Vertex 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun v ↦ if v ∈ U_same then μ v else 0)
  let μ_out : Vertex 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun v ↦ if v ∉ U_same then μ v else 0)
  have hμin_app (v : Vertex 4) : μ_in v = if v ∈ U_same then μ v else 0 := rfl
  have hμout_app (v : Vertex 4) : μ_out v = if v ∉ U_same then μ v else 0 := rfl
  have hadd : μ_in + μ_out = μ := by
    ext v; rw [Finsupp.add_apply, hμin_app, hμout_app]; by_cases hv : v ∈ U_same <;> simp [hv]
  let c : K := a * μ_out.prod (fun v e ↦ (Y₀ v) ^ e)
  let j : ℕ := μ_out.sum (fun _ e ↦ e)
  refine ⟨μ_in, c, j, ?_, ?_, ?_⟩
  · rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
    have hterm : ∀ v ∈ μ.support,
        sliceT U_same Y₀ ((X v : MvPolynomial (Vertex 4) K) ^ μ v) =
          (if v ∈ U_same then Polynomial.C ((X v : MvPolynomial (Vertex 4) K) ^ μ v)
            else Polynomial.C (C ((Y₀ v) ^ μ v)) * Polynomial.X ^ μ v) := by
      intro v _
      rw [map_pow]
      simp only [sliceT, eval₂Hom_X']
      split_ifs
      · rw [map_pow]
      · rw [mul_pow, map_pow, map_pow]
    rw [Finset.prod_congr rfl hterm]
    have hsplit : ∏ v ∈ μ.support,
        (if v ∈ U_same then Polynomial.C ((X v : MvPolynomial (Vertex 4) K) ^ μ v)
          else Polynomial.C (C ((Y₀ v) ^ μ v)) * Polynomial.X ^ μ v) =
        (∏ v ∈ μ.support.filter (· ∈ U_same),
            Polynomial.C ((X v : MvPolynomial (Vertex 4) K) ^ μ v)) *
        (∏ v ∈ μ.support.filter (· ∉ U_same),
            (Polynomial.C (C ((Y₀ v) ^ μ v)) * Polynomial.X ^ μ v)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not μ.support (· ∈ U_same)]
      congr 1
      · refine Finset.prod_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
      · refine Finset.prod_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
    rw [hsplit, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← map_prod, ← map_prod,
      ← map_prod]
    simp only [sliceT, eval₂Hom_C, RingHom.comp_apply]
    have hpin : (∏ v ∈ μ.support.filter (· ∈ U_same), (X v : MvPolynomial (Vertex 4) K) ^ μ v) =
        μ_in.prod (fun v e ↦ (X v : MvPolynomial (Vertex 4) K) ^ e) := by
      rw [Finsupp.prod]
      refine Finset.prod_congr ?_ fun v hv ↦ ?_
      · ext v; simp only [Finset.mem_filter, Finsupp.mem_support_iff, hμin_app]
        by_cases h : v ∈ U_same <;> simp [h]
      · rw [Finsupp.mem_support_iff, hμin_app] at hv
        by_cases h : v ∈ U_same
        · simp [hμin_app, h]
        · simp [h] at hv
    have hpout : (∏ v ∈ μ.support.filter (· ∉ U_same), (Y₀ v) ^ μ v) =
        μ_out.prod (fun v e ↦ (Y₀ v) ^ e) := by
      rw [Finsupp.prod]
      refine Finset.prod_congr ?_ fun v hv ↦ ?_
      · ext v; simp only [Finset.mem_filter, Finsupp.mem_support_iff, hμout_app]
        by_cases h : v ∈ U_same <;> simp [h]
      · rw [Finsupp.mem_support_iff, hμout_app] at hv
        by_cases h : v ∈ U_same
        · simp [h] at hv
        · simp [hμout_app, h]
    have hsumout : ∑ v ∈ μ.support.filter (· ∉ U_same), μ v = j := by
      change _ = ∑ v ∈ μ_out.support, μ_out v
      refine Finset.sum_congr ?_ fun v hv ↦ ?_
      · ext v; simp only [Finset.mem_filter, Finsupp.mem_support_iff, hμout_app]
        by_cases h : v ∈ U_same <;> simp [h]
      · rw [Finsupp.mem_support_iff, hμout_app] at hv
        by_cases h : v ∈ U_same
        · simp [h] at hv
        · simp [hμout_app, h]
    rw [hpin, hpout, hsumout, monomial_eq]
    dsimp only [c]
    rw [map_mul, map_mul, map_mul]
    ring
  · intro v hv; simp [hμin_app, hv]
  · have hs := congrArg (fun d : Vertex 4 →₀ ℕ ↦ d.sum (fun _ e ↦ e)) hadd
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at hs
    exact hs

private theorem coeff_sliceT_deg0 (U_same : Finset (Vertex 4)) (Y₀ : Vertex 4 → K)
    (G : MvPolynomial (Vertex 4) K) (j : ℕ) {v : Vertex 4} (hv : v ∉ U_same) :
    ((sliceT U_same Y₀ G).coeff j).degreeOf v = 0 := by
  classical
  rw [G.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le v _ _).trans (Finset.sup_le fun μ _ ↦ ?_))
  obtain ⟨μ_in, c, j₀, hmon, hμin, _⟩ := sliceT_monomial U_same Y₀ μ (G.coeff μ)
  rw [hmon, Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · rw [degreeOf_eq_sup]
    refine Finset.sup_le fun d hd ↦ ?_
    have hdeq : d = μ_in := by
      rw [mem_support_iff, coeff_monomial] at hd
      split_ifs at hd with h
      · exact h.symm
      · exact absurd rfl hd
    rw [hdeq, hμin v hv]
  · simp

private theorem coeff_sliceT_homog (U_same : Finset (Vertex 4)) (Y₀ : Vertex 4 → K)
    {G : MvPolynomial (Vertex 4) K} {k : ℕ}
    (hG : ∀ μ ∈ G.support, μ.sum (fun _ e ↦ e) = k) (j : ℕ) :
    ∀ μ ∈ ((sliceT U_same Y₀ G).coeff j).support, μ.sum (fun _ e ↦ e) + j = k := by
  classical
  intro μ hμ
  rw [G.as_sum, map_sum, Polynomial.finsetSum_coeff, mem_support_iff, coeff_sum] at hμ
  obtain ⟨d, hd, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  obtain ⟨d_in, c, j₀, hmon, _, hsum⟩ := sliceT_monomial U_same Y₀ d (G.coeff d)
  rw [hmon, Polynomial.coeff_C_mul_X_pow] at hterm
  split_ifs at hterm with hj
  · subst hj
    rw [coeff_monomial] at hterm
    split_ifs at hterm with hdeq
    · rw [← hdeq, hsum, hG d hd]
    · exact absurd rfl hterm
  · simp at hterm

private theorem coeff_sliceT_minOrder (U_same : Finset (Vertex 4)) (Y₀ : Vertex 4 → K)
    {G : MvPolynomial (Vertex 4) K} {K₀ : ℕ}
    (hG : ∀ r < K₀, homogPartBT r G = 0) (j : ℕ) :
    ∀ μ ∈ ((sliceT U_same Y₀ G).coeff j).support, K₀ ≤ μ.sum (fun _ e ↦ e) + j := by
  classical
  intro μ hμ
  rw [G.as_sum, map_sum, Polynomial.finsetSum_coeff, mem_support_iff, coeff_sum] at hμ
  obtain ⟨d, hd, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  obtain ⟨d_in, c, j₀, hmon, _, hsum⟩ := sliceT_monomial U_same Y₀ d (G.coeff d)
  rw [hmon, Polynomial.coeff_C_mul_X_pow] at hterm
  split_ifs at hterm with hj
  · subst hj
    rw [coeff_monomial] at hterm
    split_ifs at hterm with hdeq
    · rw [← hdeq, hsum]
      by_contra hlt
      push Not at hlt
      have h0 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff d) (hG _ hlt)
      rw [coeff_homogPartBT, ite_eq_left rfl, MvPolynomial.coeff_zero] at h0
      exact (mem_support_iff.mp hd) h0
    · exact absurd rfl hterm
  · simp at hterm

private theorem coeff_sliceT_maxDeg (U_same : Finset (Vertex 4)) (Y₀ : Vertex 4 → K)
    {G : MvPolynomial (Vertex 4) K} {B₀ : ℕ}
    (hG : ∀ μ ∈ G.support, μ.sum (fun _ e ↦ e) ≤ B₀) (j : ℕ) :
    ∀ μ ∈ ((sliceT U_same Y₀ G).coeff j).support, μ.sum (fun _ e ↦ e) + j ≤ B₀ := by
  classical
  intro μ hμ
  rw [G.as_sum, map_sum, Polynomial.finsetSum_coeff, mem_support_iff, coeff_sum] at hμ
  obtain ⟨d, hd, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  obtain ⟨d_in, c, j₀, hmon, _, hsum⟩ := sliceT_monomial U_same Y₀ d (G.coeff d)
  rw [hmon, Polynomial.coeff_C_mul_X_pow] at hterm
  split_ifs at hterm with hj
  · subst hj
    rw [coeff_monomial] at hterm
    split_ifs at hterm with hdeq
    · rw [← hdeq, hsum]; exact hG d hd
    · exact absurd rfl hterm
  · simp at hterm

private theorem homogPartBT_mul_of_homog {g p : MvPolynomial (Vertex 4) K} {d : ℕ}
    (hg : ∀ μ ∈ g.support, μ.sum (fun _ e ↦ e) = d) (r : ℕ) :
    homogPartBT r (g * p) = if d ≤ r then g * homogPartBT (r - d) p else 0 := by
  classical
  ext μ
  rw [coeff_homogPartBT]
  by_cases hdr : d ≤ r
  · rw [ite_eq_left hdr]
    by_cases hdeg : μ.sum (fun _ e ↦ e) = r
    · rw [ite_eq_left hdeg, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hadd : x.1 + x.2 = μ := Finset.mem_antidiagonal.mp hx
      by_cases hx1 : x.1 ∈ g.support
      · have hs1 := hg x.1 hx1
        have hsum_add := congrArg (fun m : Vertex 4 →₀ ℕ ↦ m.sum (fun _ e ↦ e)) hadd
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hs1, hdeg] at hsum_add
        rw [coeff_homogPartBT, if_pos (by omega)]
      · rw [notMem_support_iff.mp hx1, zero_mul, zero_mul]
    · rw [ite_eq_right hdeg, coeff_mul]
      symm
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hadd : x.1 + x.2 = μ := Finset.mem_antidiagonal.mp hx
      by_cases hx1 : x.1 ∈ g.support
      · have hs1 := hg x.1 hx1
        have hsum_add := congrArg (fun m : Vertex 4 →₀ ℕ ↦ m.sum (fun _ e ↦ e)) hadd
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hs1] at hsum_add
        rw [coeff_homogPartBT, if_neg (by omega), mul_zero]
      · rw [notMem_support_iff.mp hx1, zero_mul]
  · rw [ite_eq_right hdr, MvPolynomial.coeff_zero]
    by_cases hdeg : μ.sum (fun _ e ↦ e) = r
    · rw [ite_eq_left hdeg, coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hadd : x.1 + x.2 = μ := Finset.mem_antidiagonal.mp hx
      by_cases hx1 : x.1 ∈ g.support
      · have hs1 := hg x.1 hx1
        have hsum_add := congrArg (fun m : Vertex 4 →₀ ℕ ↦ m.sum (fun _ e ↦ e)) hadd
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hs1, hdeg] at hsum_add
        omega
      · rw [notMem_support_iff.mp hx1, zero_mul]
    · rw [ite_eq_right hdeg]; rfl

private theorem poly_biDeg_mul_le {P₁ P₂ : Polynomial (MvPolynomial (Vertex 4) K)} {B₁ B₂ : ℕ}
    (h1 : ∀ j, ∀ μ ∈ (P₁.coeff j).support, μ.sum (fun _ e ↦ e) + j ≤ B₁)
    (h2 : ∀ j, ∀ μ ∈ (P₂.coeff j).support, μ.sum (fun _ e ↦ e) + j ≤ B₂) (j : ℕ) :
    ∀ μ ∈ ((P₁ * P₂).coeff j).support, μ.sum (fun _ e ↦ e) + j ≤ B₁ + B₂ := by
  classical
  intro μ hμ
  rw [Polynomial.coeff_mul, mem_support_iff, coeff_sum] at hμ
  obtain ⟨ab, hab, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  rw [coeff_mul] at hterm
  obtain ⟨cd, hcd, hterm2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hterm
  have hc1 := h1 ab.1 cd.1 (mem_support_iff.mpr (left_ne_zero_of_mul hterm2))
  have hc2 := h2 ab.2 cd.2 (mem_support_iff.mpr (right_ne_zero_of_mul hterm2))
  have hsum_ab : ab.1 + ab.2 = j := Finset.mem_antidiagonal.mp hab
  have hadd_cd : cd.1 + cd.2 = μ := Finset.mem_antidiagonal.mp hcd
  have hsum_cd := congrArg (fun m : Vertex 4 →₀ ℕ ↦ m.sum (fun _ e ↦ e)) hadd_cd
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at hsum_cd
  omega

private theorem poly_biDeg_mul_ge {P₁ P₂ : Polynomial (MvPolynomial (Vertex 4) K)} {K₁ K₂ : ℕ}
    (h1 : ∀ j, ∀ μ ∈ (P₁.coeff j).support, K₁ ≤ μ.sum (fun _ e ↦ e) + j)
    (h2 : ∀ j, ∀ μ ∈ (P₂.coeff j).support, K₂ ≤ μ.sum (fun _ e ↦ e) + j) (j : ℕ) :
    ∀ μ ∈ ((P₁ * P₂).coeff j).support, K₁ + K₂ ≤ μ.sum (fun _ e ↦ e) + j := by
  classical
  intro μ hμ
  rw [Polynomial.coeff_mul, mem_support_iff, coeff_sum] at hμ
  obtain ⟨ab, hab, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  rw [coeff_mul] at hterm
  obtain ⟨cd, hcd, hterm2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hterm
  have hc1 := h1 ab.1 cd.1 (mem_support_iff.mpr (left_ne_zero_of_mul hterm2))
  have hc2 := h2 ab.2 cd.2 (mem_support_iff.mpr (right_ne_zero_of_mul hterm2))
  have hsum_ab : ab.1 + ab.2 = j := Finset.mem_antidiagonal.mp hab
  have hadd_cd : cd.1 + cd.2 = μ := Finset.mem_antidiagonal.mp hcd
  have hsum_cd := congrArg (fun m : Vertex 4 →₀ ℕ ↦ m.sum (fun _ e ↦ e)) hadd_cd
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at hsum_cd
  omega

private theorem poly_biDeg_sub_le {P₁ P₂ : Polynomial (MvPolynomial (Vertex 4) K)} {B : ℕ}
    (h1 : ∀ j, ∀ μ ∈ (P₁.coeff j).support, μ.sum (fun _ e ↦ e) + j ≤ B)
    (h2 : ∀ j, ∀ μ ∈ (P₂.coeff j).support, μ.sum (fun _ e ↦ e) + j ≤ B) (j : ℕ) :
    ∀ μ ∈ ((P₁ - P₂).coeff j).support, μ.sum (fun _ e ↦ e) + j ≤ B := by
  intro μ hμ
  rw [Polynomial.coeff_sub, mem_support_iff, coeff_sub] at hμ
  by_cases h10 : (P₁.coeff j).coeff μ = 0
  · rw [h10, zero_sub, neg_ne_zero] at hμ
    exact h2 j μ (mem_support_iff.mpr hμ)
  · exact h1 j μ (mem_support_iff.mpr h10)

private theorem poly_biDeg_sub_ge {P₁ P₂ : Polynomial (MvPolynomial (Vertex 4) K)} {K₀ : ℕ}
    (h1 : ∀ j, ∀ μ ∈ (P₁.coeff j).support, K₀ ≤ μ.sum (fun _ e ↦ e) + j)
    (h2 : ∀ j, ∀ μ ∈ (P₂.coeff j).support, K₀ ≤ μ.sum (fun _ e ↦ e) + j) (j : ℕ) :
    ∀ μ ∈ ((P₁ - P₂).coeff j).support, K₀ ≤ μ.sum (fun _ e ↦ e) + j := by
  intro μ hμ
  rw [Polynomial.coeff_sub, mem_support_iff, coeff_sub] at hμ
  by_cases h10 : (P₁.coeff j).coeff μ = 0
  · rw [h10, zero_sub, neg_ne_zero] at hμ
    exact h2 j μ (mem_support_iff.mpr hμ)
  · exact h1 j μ (mem_support_iff.mpr h10)

private theorem pow_homog_sl {D : MvPolynomial (Vertex 4) K} {δ : ℕ}
    (hD : ∀ μ ∈ D.support, μ.sum (fun _ e ↦ e) = δ) :
    ∀ n : ℕ, ∀ μ ∈ (D ^ n).support, μ.sum (fun _ e ↦ e) = n * δ := by
  intro n
  induction n with
  | zero =>
    intro μ hμ
    rw [pow_zero] at hμ
    have h0 : μ = 0 := by
      rw [mem_support_iff, coeff_one] at hμ
      split_ifs at hμ with h
      · exact h.symm
      · exact absurd rfl hμ
    rw [h0, Finsupp.sum_zero_index, zero_mul]
  | succ n ih =>
    intro μ hμ
    rw [pow_succ, mem_support_iff, coeff_mul] at hμ
    obtain ⟨ab, hab, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
    have h1 := ih ab.1 (mem_support_iff.mpr (left_ne_zero_of_mul hterm))
    have h2 := hD ab.2 (mem_support_iff.mpr (right_ne_zero_of_mul hterm))
    have hadd : ab.1 + ab.2 = μ := Finset.mem_antidiagonal.mp hab
    have hsum := congrArg (fun m : Vertex 4 →₀ ℕ ↦ m.sum (fun _ e ↦ e)) hadd
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), h1, h2] at hsum
    rw [← hsum, Nat.succ_mul]

private theorem sum_le_15_of_multiaffine_off_top {F : MvPolynomial (Vertex 4) K}
    (hFt : F.degreeOf top4V = 0) (hMA : ∀ v, F.degreeOf v ≤ 1)
    {μ : Vertex 4 →₀ ℕ} (hμ : μ ∈ F.support) : μ.sum (fun _ e ↦ e) ≤ 15 := by
  classical
  have hμt : μ top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hμ).trans_eq hFt)
  have hsub : μ.support ⊆ Finset.univ.erase top4V := by
    intro v hv
    have hv0 : μ v ≠ 0 := Finsupp.mem_support_iff.mp hv
    exact Finset.mem_erase.mpr ⟨fun h ↦ hv0 (h ▸ hμt), Finset.mem_univ v⟩
  have hle1 : ∀ v ∈ μ.support, μ v ≤ 1 := fun v _ ↦ (monomial_le_degreeOf v hμ).trans (hMA v)
  calc μ.sum (fun _ e ↦ e)
      = ∑ v ∈ μ.support, μ v := rfl
    _ ≤ ∑ _v ∈ μ.support, 1 := Finset.sum_le_sum hle1
    _ = μ.support.card := by simp
    _ ≤ (Finset.univ.erase top4V).card := Finset.card_le_card hsub
    _ = 15 := by
      have hcard16 : (Finset.univ : Finset (Vertex 4)).card = 16 := by decide
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard16]

private theorem shiftPolyBT_add_sl (U : Vertex 4 → K) (F G : MvPolynomial (Vertex 4) K) :
    shiftPolyBT U (F + G) = shiftPolyBT U F + shiftPolyBT U G := eval₂_add _ _

private theorem shiftPolyBT_sub_sl (U : Vertex 4 → K) (F G : MvPolynomial (Vertex 4) K) :
    shiftPolyBT U (F - G) = shiftPolyBT U F - shiftPolyBT U G := by
  unfold shiftPolyBT; exact eval₂_sub _ _ _

private theorem shiftPolyBT_mul_sl (U : Vertex 4 → K) (F G : MvPolynomial (Vertex 4) K) :
    shiftPolyBT U (F * G) = shiftPolyBT U F * shiftPolyBT U G := eval₂_mul _ _

private theorem shiftPolyBT_pow_sl (U : Vertex 4 → K) (F : MvPolynomial (Vertex 4) K) (n : ℕ) :
    shiftPolyBT U (F ^ n) = (shiftPolyBT U F) ^ n := by
  induction n with
  | zero => unfold shiftPolyBT; simp
  | succ n ih => rw [pow_succ, pow_succ, shiftPolyBT_mul_sl, ih]

private theorem shiftPolyBT_neg_cancel_sl (U : Vertex 4 → K) (F : MvPolynomial (Vertex 4) K) :
    shiftPolyBT (-U) (shiftPolyBT U F) = F := by
  induction F using MvPolynomial.induction_on with
  | C a => unfold shiftPolyBT; simp
  | add p q hp hq => rw [shiftPolyBT_add_sl, shiftPolyBT_add_sl, hp, hq]
  | mul_X p v ih =>
    rw [shiftPolyBT_mul_sl, shiftPolyBT_mul_sl, ih]
    congr 1; unfold shiftPolyBT; rw [eval₂_X, eval₂_add, eval₂_X, eval₂_C]; simp

private theorem eval_homogPartBT_update_of_deg0_sl {F : MvPolynomial (Vertex 4) K}
    (hF : F.degreeOf top4V = 0) (U w : Vertex 4 → K) (k : ℕ) :
    eval w (homogPartBT k (shiftPolyBT U F)) =
      eval (update w top4V 0) (homogPartBT k (shiftPolyBT U F)) := by
  have hdeg0 : (homogPartBT k (shiftPolyBT U F)).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero U hF))
  have hsupp : ∀ μ ∈ (homogPartBT k (shiftPolyBT U F)).support, μ top4V = 0 := fun μ hμ ↦
    Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hμ).trans_eq hdeg0)
  exact (eval_update_of_support (homogPartBT k (shiftPolyBT U F)) top4V hsupp w 0).symm

private theorem eval_update_of_deg0_sl {F : MvPolynomial (Vertex 4) K}
    (hF : F.degreeOf top4V = 0) (w : Vertex 4 → K) :
    eval w F = eval (update w top4V 0) F := by
  have hsupp : ∀ μ ∈ F.support, μ top4V = 0 := fun μ hμ ↦
    Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hμ).trans_eq hF)
  exact (eval_update_of_support F top4V hsupp w 0).symm

private theorem eval₂_eq_of_supp_sameLift {U_same : Finset (Vertex 4)}
    {f₁ f₂ : Vertex 4 → PowerSeries K} (hf : ∀ u ∈ U_same, f₁ u = f₂ u)
    {g : MvPolynomial (Vertex 4) K} (hg : ∀ v ∉ U_same, g.degreeOf v = 0) :
    eval₂ PowerSeries.C f₁ g = eval₂ PowerSeries.C f₂ g := by
  classical
  rw [g.as_sum, eval₂_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [eval₂_monomial, eval₂_monomial]
  congr 1
  rw [Finsupp.prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hv_mem : v ∈ U_same := by
    by_contra hnot
    have hle := (monomial_le_degreeOf v hμ).trans_eq (hg v hnot)
    exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
  rw [hf v hv_mem]

private theorem lowestPart_cross_pair_sl (R P : MvPolynomial (Vertex 4) K) (U : Vertex 4 → K)
    (k a : ℕ)
    (hk : ∀ m < k, homogPartBT m (shiftPolyBT U R) = 0)
    (ha : ∀ m < a, homogPartBT m (shiftPolyBT U P) = 0)
    (f g : Vertex 4 → PowerSeries K)
    (hf0 : ∀ v, PowerSeries.coeff 0 (f v) = U v) (hg0 : ∀ v, PowerSeries.coeff 0 (g v) = U v)
    (hcross : eval₂ PowerSeries.C f R * eval₂ PowerSeries.C g P =
      eval₂ PowerSeries.C g R * eval₂ PowerSeries.C f P) :
    eval (fun v ↦ PowerSeries.coeff 1 (f v)) (homogPartBT k (shiftPolyBT U R)) *
        eval (fun v ↦ PowerSeries.coeff 1 (g v)) (homogPartBT a (shiftPolyBT U P)) =
      eval (fun v ↦ PowerSeries.coeff 1 (g v)) (homogPartBT k (shiftPolyBT U R)) *
        eval (fun v ↦ PowerSeries.coeff 1 (f v)) (homogPartBT a (shiftPolyBT U P)) := by
  have hkey : ∀ (f g : Vertex 4 → PowerSeries K), (∀ v, PowerSeries.coeff 0 (f v) = U v) →
      (∀ v, PowerSeries.coeff 0 (g v) = U v) →
      PowerSeries.coeff (k + a) (eval₂ PowerSeries.C f R * eval₂ PowerSeries.C g P) =
        eval (fun v ↦ PowerSeries.coeff 1 (f v)) (homogPartBT k (shiftPolyBT U R)) *
          eval (fun v ↦ PowerSeries.coeff 1 (g v)) (homogPartBT a (shiftPolyBT U P)) := by
    intro f g hf0 hg0
    have hsh (F : MvPolynomial (Vertex 4) K) (h : Vertex 4 → PowerSeries K)
        (hh : ∀ v, PowerSeries.coeff 0 (h v) = U v) :
        eval₂ PowerSeries.C h F =
          eval₂ PowerSeries.C (fun v ↦ h v - PowerSeries.C (U v)) (shiftPolyBT U F) := by
      rw [← eval₂_PS_eq_shiftPolyBT]; congr 1; funext v; ring
    rw [hsh R f hf0, hsh P g hg0]
    have hd0 (h : Vertex 4 → PowerSeries K) (hh : ∀ v, PowerSeries.coeff 0 (h v) = U v) :
        ∀ v, PowerSeries.coeff 0 (h v - PowerSeries.C (U v)) = 0 := by
      intro v; rw [map_sub, PowerSeries.coeff_C, ite_eq_left rfl, hh, sub_self]
    have hd1 (h : Vertex 4 → PowerSeries K) :
        (fun v ↦ PowerSeries.coeff 1 (h v - PowerSeries.C (U v))) =
          fun v ↦ PowerSeries.coeff 1 (h v) := by
      funext v; rw [map_sub, PowerSeries.coeff_C, ite_eq_right one_ne_zero, sub_zero]
    obtain ⟨hlowR, hkR⟩ := coeff_eval₂_PS_of_minOrder hk (hd0 f hf0)
    obtain ⟨hlowP, haP⟩ := coeff_eval₂_PS_of_minOrder ha (hd0 g hg0)
    rw [hd1] at hkR haP
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k, a)]
    · rw [hkR, haP]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      rcases Nat.lt_or_ge i k with hi | hi
      · rw [hlowR i hi, zero_mul]
      · have hj : j < a := by
          by_contra hge; apply hne; simp only [Prod.mk.injEq]; omega
        rw [hlowP j hj, mul_zero]
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : k + a = k + a)) h
  have h1 := congrArg (PowerSeries.coeff (k + a)) hcross
  rw [hkey f g hf0 hg0, hkey g f hg0 hf0] at h1
  linear_combination h1

set_option maxRecDepth 2000 in
/-- **Core arbitrary-codimension same-lift proportionality theorem.**
If `U_same ⊆ Vertex 4 \ {top4V}` has every vertex lifted to the same 5-cube vertex across `S`
and `kerImgClosure S Q b` contains `{w | w top4V = 0 ∧ ∀ u ∈ U_same, w u = 0}`, then for any
multiaffine pair `(P, R)` off `top4V` with `ord_U(P) ≤ ord_U(R)` satisfying the cross identity on
`S`, there exist `p, r` supported in `U_same` with `p ≠ 0` and `R * p = r * P`. -/
private theorem exists_rel_of_sameLift [Infinite K]
    {S : Finset (Fin 5)} {Q : MvPolynomial (Vertex 4) K}
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (U : Vertex 4 → K) (hU : ∀ i ∈ S, upLimB b (lowVal Q b) i = U)
    (hSURJ_S : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (U_same : Finset (Vertex 4)) (hUs_top : ∀ u ∈ U_same, u ≠ top4V)
    (hUs_same : ∀ u ∈ U_same, ∀ i ∈ S, ∀ j ∈ S,
      (Fin.insertNth i true u : Vertex 5) = (Fin.insertNth j true u : Vertex 5))
    (hSub : ∀ w : Vertex 4 → K, w top4V = 0 → (∀ u ∈ U_same, w u = 0) → w ∈ kerImgClosure S Q b)
    {P R : MvPolynomial (Vertex 4) K}
    (hP_ne : P ≠ 0) (hP_U : eval U P = 0)
    (hP_top : P.degreeOf top4V = 0) (hR_top : R.degreeOf top4V = 0)
    (hP_ma : ∀ v, P.degreeOf v ≤ 1) (hR_ma : ∀ v, R.degreeOf v ≤ 1)
    (hord : ∀ m, (∀ j < m, homogPartBT j (shiftPolyBT U P) = 0) →
      homogPartBT m (shiftPolyBT U P) ≠ 0 →
      ∀ j < m, homogPartBT j (shiftPolyBT U R) = 0)
    (hcross : ∀ η i l,
      eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i) R *
        eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) l) P =
      eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) l) R *
        eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i) P) :
    ∃ p r : MvPolynomial (Vertex 4) K,
      p ≠ 0 ∧ (∀ v ∉ U_same, p.degreeOf v = 0) ∧ (∀ v ∉ U_same, r.degreeOf v = 0) ∧
      R * p = r * P := by
  classical
  have htop_notMem : top4V ∉ U_same := fun h ↦ hUs_top top4V h rfl
  set Ps := shiftPolyBT U P with hPs
  set Rs := shiftPolyBT U R with hRs
  have hPs_ne : Ps ≠ 0 := shiftPolyBT_ne_zero U hP_ne
  have hPs_top : Ps.degreeOf top4V = 0 := degreeOf_shiftPolyBT_eq_zero U hP_top
  have hRs_top : Rs.degreeOf top4V = 0 := degreeOf_shiftPolyBT_eq_zero U hR_top
  have hPs_ma : ∀ v, Ps.degreeOf v ≤ 1 := fun v ↦ degreeOf_shiftPolyBT_le_sl U (hP_ma v)
  have hRs_ma : ∀ v, Rs.degreeOf v ≤ 1 := fun v ↦ degreeOf_shiftPolyBT_le_sl U (hR_ma v)
  have hexP : ∃ k : ℕ, homogPartBT k Ps ≠ 0 := exists_homogPartBT_ne_zero hPs_ne
  set a : ℕ := Nat.find hexP
  have hLa_ne : homogPartBT a Ps ≠ 0 := Nat.find_spec hexP
  have hPmin : ∀ k < a, homogPartBT k Ps = 0 := fun k hk ↦ by
    by_contra hne; exact Nat.find_min hexP hk hne
  have hRmin0 : ∀ k < a, homogPartBT k Rs = 0 := hord a hPmin hLa_ne
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0] at hLa_ne
    exact hLa_ne (homogPart_zero_shift_eq_zero _ U hP_U)
  set L := homogPartBT a Ps with hL
  have hL_homog : ∀ μ ∈ L.support, μ.sum (fun _ e ↦ e) = a := fun μ hμ ↦ by
    rw [hL, mem_support_iff, coeff_homogPartBT] at hμ
    split_ifs at hμ with h
    · exact h
    · exact absurd rfl hμ
  -- Power series setup on `S`
  set f : (Vertex 5 → K) → Fin 5 → Vertex 4 → PowerSeries K :=
    fun η i ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i with hf
  have hlim : ∀ η, offLim Q b η = lowVal Q b := by
    intro η; funext m; unfold offLim lowVal; rw [ite_eq_right (show ¬ offInd Q b m from hreg m)]
  have hf0 : ∀ η, ∀ i ∈ S, ∀ v, PowerSeries.coeff 0 (f η i v) = U v := by
    intro η i hi v
    have h := congrFun (coeff_zero_offUpSer Q b η i) v
    simp only [hf] at h ⊢
    rw [h, hlim, hU i hi]
  have hf1 : ∀ η i, (fun v ↦ PowerSeries.coeff 1 (f η i v)) = tauUp Q b η i := by
    intro η i; funext v; exact coeff_one_upSer Q b hreg η i v
  have hf_same : ∀ η, ∀ u ∈ U_same, ∀ i ∈ S, ∀ j ∈ S, f η i u = f η j u := by
    intro η u hu i hi j hj
    dsimp only [f]; unfold poleUpSer; rw [hUs_same u hu i hi j hj]
  -- Pick `Y₀` off `U_same ∪ {top4V}` so `sliceT U_same Y₀ L ≠ 0`, and extract lowest nonzero coeff `D`
  obtain ⟨z₀, hz₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hLa_ne
  let Y₀ : Vertex 4 → K := fun v ↦ if v ∈ U_same ∨ v = top4V then 0 else z₀ v
  have hY₀_top : Y₀ top4V = 0 := by simp [Y₀]
  have hsliceL_ne : sliceT U_same Y₀ L ≠ 0 := by
    intro h0
    have hev := congrArg (fun q : Polynomial (MvPolynomial (Vertex 4) K) ↦
      (q.map (MvPolynomial.eval z₀)).eval 1) h0
    rw [eval_map_sliceT, Polynomial.map_zero, Polynomial.eval_zero] at hev
    have hfun : (fun v ↦ if v ∈ U_same then z₀ v else 1 * Y₀ v) = update z₀ top4V 0 := by
      funext v
      by_cases hv_top : v = top4V
      · subst hv_top; simp [htop_notMem, hY₀_top]
      · by_cases hv_u : v ∈ U_same
        · simp [hv_u, hv_top]
        · simp [hv_u, hv_top, Y₀]
    rw [hfun, ← eval_homogPartBT_update_of_deg0_sl hP_top U z₀ a] at hev
    exact hz₀ hev
  have hex_m : ∃ j : ℕ, (sliceT U_same Y₀ L).coeff j ≠ 0 := by
    by_contra hall; push Not at hall
    exact hsliceL_ne (Polynomial.ext fun j ↦ by rw [hall j, Polynomial.coeff_zero])
  set m : ℕ := Nat.find hex_m
  set D : MvPolynomial (Vertex 4) K := (sliceT U_same Y₀ L).coeff m with hD
  have hD_ne : D ≠ 0 := Nat.find_spec hex_m
  have hD_supp : ∀ v ∉ U_same, D.degreeOf v = 0 := fun v hv ↦ coeff_sliceT_deg0 U_same Y₀ L m hv
  have hD_homog_add : ∀ μ ∈ D.support, μ.sum (fun _ e ↦ e) + m = a :=
    coeff_sliceT_homog U_same Y₀ hL_homog m
  have hm_le_a : m ≤ a := by
    obtain ⟨μ₀, hμ₀⟩ := MvPolynomial.support_nonempty.mpr hD_ne
    have := hD_homog_add μ₀ hμ₀; omega
  set δ : ℕ := a - m with hδ
  have hD_homog : ∀ μ ∈ D.support, μ.sum (fun _ e ↦ e) = δ := fun μ hμ ↦ by
    have := hD_homog_add μ hμ; omega
  -- Key step: any `F` off `top4V` whose `-U`-shift satisfies the cross identity on `S` and which
  -- vanishes below `k` (`m ≤ k`) satisfies `D * homogPartBT k F = N * L` with `N` supported in
  -- `U_same` and homogeneous of degree `k - m`.
  have hstep : ∀ (F : MvPolynomial (Vertex 4) K) (k : ℕ),
      m ≤ k →
      F.degreeOf top4V = 0 →
      (∀ η, ∀ i ∈ S, ∀ j ∈ S,
        eval₂ PowerSeries.C (f η i) (shiftPolyBT (-U) F) * eval₂ PowerSeries.C (f η j) P =
          eval₂ PowerSeries.C (f η j) (shiftPolyBT (-U) F) * eval₂ PowerSeries.C (f η i) P) →
      (∀ r < k, homogPartBT r F = 0) →
      ∃ N : MvPolynomial (Vertex 4) K,
        (∀ v ∉ U_same, N.degreeOf v = 0) ∧
        (∀ μ ∈ N.support, μ.sum (fun _ e ↦ e) = k - m) ∧
        D * homogPartBT k F = N * L := by
    intro F k hmk hF_top hF_cross hF_min
    set H := homogPartBT k F with hH
    have hshiftF : shiftPolyBT U (shiftPolyBT (-U) F) = F := by
      have := shiftPolyBT_neg_cancel_sl (-U) F
      simpa using this
    have hF'_top : (shiftPolyBT (-U) F).degreeOf top4V = 0 := degreeOf_shiftPolyBT_eq_zero (-U) hF_top
    have hH_top : ∀ w, eval w H = eval (update w top4V 0) H := fun w ↦ by
      rw [hH, ← hshiftF]; exact eval_homogPartBT_update_of_deg0_sl hF'_top U w k
    have hpair : ∀ i ∈ S, ∀ j ∈ S, ∀ η : Vertex 5 → K,
        eval (tauUp Q b η i) H * eval (tauUp Q b η j) L =
          eval (tauUp Q b η j) H * eval (tauUp Q b η i) L := by
      intro i hi j hj η
      have h := lowestPart_cross_pair_sl (shiftPolyBT (-U) F) P U k a
        (by simpa [hshiftF] using hF_min) hPmin (f η i) (f η j)
        (hf0 η i hi) (hf0 η j hj) (hF_cross η i hi j hj)
      rw [hshiftF, hf1, hf1] at h
      exact h
    -- Polynomial identity `Polynomial.C H * sliceT U_same Y₀ L = sliceT U_same Y₀ H * Polynomial.C L`
    have hpoly_eq : Polynomial.C H * sliceT U_same Y₀ L =
        sliceT U_same Y₀ H * Polynomial.C L := by
      refine Polynomial.ext fun j ↦ MvPolynomial.funext fun x ↦ ?_
      have hpoly_x : (Polynomial.C H * sliceT U_same Y₀ L).map (MvPolynomial.eval x) =
          (sliceT U_same Y₀ H * Polynomial.C L).map (MvPolynomial.eval x) := by
        refine Polynomial.funext fun t ↦ ?_
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
          eval_map_sliceT]
        let w : Vertex 4 → K := fun v ↦ if v ∈ U_same then x v else t * Y₀ v
        let e : Vertex 4 → K := fun v ↦ if v ∈ U_same ∨ v = top4V then 0 else x v - t * Y₀ v
        have he_top : e top4V = 0 := by simp [e]
        have he_u : ∀ u ∈ U_same, e u = 0 := fun u hu ↦ by simp [e, hu]
        have hinv := invariant_of_mem_kerImgClosure b hLa_ne hH_top
          (fun w₀ ↦ eval_homogPartBT_update_of_deg0_sl hP_top U w₀ a)
          hSURJ_S hpair (hSub e he_top he_u) w
        have hsum : w + e = update x top4V 0 := by
          funext v
          by_cases hv_top : v = top4V
          · subst hv_top; simp [w, e, htop_notMem, hY₀_top]
          · by_cases hv_u : v ∈ U_same
            · simp [w, e, hv_u, hv_top]
            · simp [w, e, hv_u, hv_top]
        rw [hsum, ← hH_top x, ← eval_homogPartBT_update_of_deg0_sl hP_top U x a] at hinv
        exact hinv
      have hcj := congrArg (fun q : Polynomial K ↦ q.coeff j) hpoly_x
      simpa only [Polynomial.coeff_map] using hcj
    set N : MvPolynomial (Vertex 4) K := (sliceT U_same Y₀ H).coeff m with hN
    have hH_homog : ∀ μ ∈ H.support, μ.sum (fun _ e ↦ e) = k := fun μ hμ ↦ by
      rw [hH, mem_support_iff, coeff_homogPartBT] at hμ
      split_ifs at hμ with h
      · exact h
      · exact absurd rfl hμ
    refine ⟨N, fun v hv ↦ coeff_sliceT_deg0 U_same Y₀ H m hv, fun μ hμ ↦ ?_, ?_⟩
    · have hadd := coeff_sliceT_homog U_same Y₀ hH_homog m μ hμ
      omega
    · have hcm := congrArg (fun q : Polynomial (MvPolynomial (Vertex 4) K) ↦ q.coeff m) hpoly_eq
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C] at hcm
      change D * H = N * L
      rw [mul_comm]; exact hcm
  -- Inductive construction of `F_n = D^n * Rs - M_n * Ps` vanishing below `n * δ + n + a`
  have hind : ∀ n : ℕ, ∃ F M : MvPolynomial (Vertex 4) K,
      F.degreeOf top4V = 0 ∧
      (∀ v ∉ U_same, M.degreeOf v = 0) ∧
      F = D ^ n * Rs - M * Ps ∧
      (∀ r < n * δ + n + a, homogPartBT r F = 0) := by
    intro n
    induction n with
    | zero =>
      refine ⟨Rs, 0, hRs_top, fun _ _ ↦ by simp, by simp, fun r hr ↦ ?_⟩
      exact hRmin0 r (by omega)
    | succ n ih =>
      obtain ⟨F, M, hF_top, hM_supp, hF_eq, hF_min⟩ := ih
      have hDn_supp : ∀ v ∉ U_same, (D ^ n).degreeOf v = 0 := fun v hv ↦
        Nat.eq_zero_of_le_zero ((degreeOf_pow_le v D n).trans (by rw [hD_supp v hv, mul_zero]))
      have hF_cross : ∀ η, ∀ i ∈ S, ∀ j ∈ S,
          eval₂ PowerSeries.C (f η i) (shiftPolyBT (-U) F) * eval₂ PowerSeries.C (f η j) P =
            eval₂ PowerSeries.C (f η j) (shiftPolyBT (-U) F) * eval₂ PowerSeries.C (f η i) P := by
        intro η i hi j hj
        have hF_sh : shiftPolyBT (-U) F =
            shiftPolyBT (-U) (D ^ n) * R - shiftPolyBT (-U) M * P := by
          rw [hF_eq, shiftPolyBT_sub_sl, shiftPolyBT_mul_sl, shiftPolyBT_mul_sl,
            shiftPolyBT_neg_cancel_sl, shiftPolyBT_neg_cancel_sl]
        have hDn_sh_supp : ∀ v ∉ U_same, (shiftPolyBT (-U) (D ^ n)).degreeOf v = 0 := fun v hv ↦
          degreeOf_shiftPolyBT_eq_zero (-U) (hDn_supp v hv)
        have hM_sh_supp : ∀ v ∉ U_same, (shiftPolyBT (-U) M).degreeOf v = 0 := fun v hv ↦
          degreeOf_shiftPolyBT_eq_zero (-U) (hM_supp v hv)
        have hEq1 : eval₂ PowerSeries.C (f η i) (shiftPolyBT (-U) (D ^ n)) =
            eval₂ PowerSeries.C (f η j) (shiftPolyBT (-U) (D ^ n)) :=
          eval₂_eq_of_supp_sameLift (fun u hu ↦ hf_same η u hu i hi j hj) hDn_sh_supp
        have hEq2 : eval₂ PowerSeries.C (f η i) (shiftPolyBT (-U) M) =
            eval₂ PowerSeries.C (f η j) (shiftPolyBT (-U) M) :=
          eval₂_eq_of_supp_sameLift (fun u hu ↦ hf_same η u hu i hi j hj) hM_sh_supp
        rw [hF_sh, eval₂_sub, eval₂_sub, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_mul, hEq1, hEq2]
        have hcr := hcross η i j
        change eval₂ PowerSeries.C (f η i) R * eval₂ PowerSeries.C (f η j) P =
          eval₂ PowerSeries.C (f η j) R * eval₂ PowerSeries.C (f η i) P at hcr
        linear_combination eval₂ PowerSeries.C (f η j) (shiftPolyBT (-U) (D ^ n)) * hcr
      set k := n * δ + n + a with hk_def
      obtain ⟨N, hN_supp, hN_homog, hDN⟩ := hstep F k (by omega) hF_top hF_cross hF_min
      refine ⟨D * F - N * Ps, D * M + N, ?_, ?_, ?_, ?_⟩
      · have hD_top : D.degreeOf top4V = 0 := hD_supp top4V htop_notMem
        have hN_top : N.degreeOf top4V = 0 := hN_supp top4V htop_notMem
        refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_))
        · exact (degreeOf_mul_le top4V _ _).trans (by rw [hD_top, hF_top])
        · exact (degreeOf_mul_le top4V _ _).trans (by rw [hN_top, hPs_top])
      · intro v hv
        refine Nat.eq_zero_of_le_zero ((degreeOf_add_le v _ _).trans (max_le ?_ ?_))
        · exact (degreeOf_mul_le v _ _).trans (by rw [hD_supp v hv, hM_supp v hv])
        · exact le_of_eq (hN_supp v hv)
      · rw [hF_eq, pow_succ]; ring
      · intro r hr
        have hr_le : r ≤ δ + k := by
          have : (n + 1) * δ + (n + 1) + a = δ + k + 1 := by simp only [hk_def]; ring
          omega
        rw [homogPartBT_sub, homogPartBT_mul_of_homog hD_homog r,
          homogPartBT_mul_of_homog hN_homog r]
        have hN_deg_eq : k - m = δ + k - a := by omega
        by_cases hr_eq : r = δ + k
        · subst hr_eq
          rw [if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
          have hsub_eq : δ + k - (k - m) = a := by omega
          rw [hsub_eq, ← hL, hDN, sub_self]
        · have hr_lt : r < δ + k := by omega
          have h1 : (if δ ≤ r then D * homogPartBT (r - δ) F else 0) = 0 := by
            split_ifs with h
            · rw [hF_min (r - δ) (by omega), mul_zero]
            · rfl
          have h2 : (if k - m ≤ r then N * homogPartBT (r - (k - m)) Ps else 0) = 0 := by
            split_ifs with h
            · rw [hPmin (r - (k - m)) (by omega), mul_zero]
            · rfl
          rw [h1, h2, sub_zero]
  -- Extract `n = 31` and kill `Polynomial.C Rs * sliceT y₀ Ps - sliceT y₀ Rs * Polynomial.C Ps`
  obtain ⟨F₃₁, M₃₁, _, hM₃₁_supp, hF₃₁_eq, hF₃₁_min⟩ := hind 31
  obtain ⟨z₁, hz₁⟩ := CubeType.exists_eval_ne_zero_iff.mpr hPs_ne
  let y₀ : Vertex 4 → K := fun v ↦ if v ∈ U_same ∨ v = top4V then 0 else z₁ v
  have hy₀_top : y₀ top4V = 0 := by simp [y₀]
  have hD31_supp : ∀ v ∉ U_same, (D ^ 31).degreeOf v = 0 := fun v hv ↦
    Nat.eq_zero_of_le_zero ((degreeOf_pow_le v D 31).trans (by rw [hD_supp v hv, mul_zero]))
  have hslice_F₃₁ : sliceT U_same y₀ F₃₁ =
      Polynomial.C (D ^ 31) * sliceT U_same y₀ Rs -
        Polynomial.C M₃₁ * sliceT U_same y₀ Ps := by
    rw [hF₃₁_eq, map_sub, map_mul, map_mul, sliceT_eq_C_of_supp U_same y₀ hD31_supp,
      sliceT_eq_C_of_supp U_same y₀ hM₃₁_supp]
  set W : Polynomial (MvPolynomial (Vertex 4) K) :=
    Polynomial.C Rs * sliceT U_same y₀ Ps - sliceT U_same y₀ Rs * Polynomial.C Ps with hW
  have hDW_eq : Polynomial.C (D ^ 31) * W =
      Polynomial.C F₃₁ * sliceT U_same y₀ Ps - sliceT U_same y₀ F₃₁ * Polynomial.C Ps := by
    rw [hW, hslice_F₃₁, hF₃₁_eq, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_mul]
    ring
  -- Upper bi-degree bound `≤ 31 * δ + 30` on LHS `Polynomial.C (D ^ 31) * W`
  have hC_bi : ∀ (p : MvPolynomial (Vertex 4) K) (B₀ : ℕ),
      (∀ μ ∈ p.support, μ.sum (fun _ e ↦ e) ≤ B₀) →
      ∀ j, ∀ μ ∈ ((Polynomial.C p).coeff j).support, μ.sum (fun _ e ↦ e) + j ≤ B₀ := by
    intro p B₀ hp j μ hμ
    rw [Polynomial.coeff_C] at hμ
    split_ifs at hμ with hj
    · subst hj; rw [add_zero]; exact hp μ hμ
    · simp at hμ
  have hD31_bi : ∀ j, ∀ μ ∈ ((Polynomial.C (D ^ 31)).coeff j).support,
      μ.sum (fun _ e ↦ e) + j ≤ 31 * δ :=
    hC_bi (D ^ 31) (31 * δ) fun μ hμ ↦ le_of_eq (pow_homog_sl hD_homog 31 μ hμ)
  have hRs_bi : ∀ j, ∀ μ ∈ ((Polynomial.C Rs).coeff j).support, μ.sum (fun _ e ↦ e) + j ≤ 15 := by
    intro j μ hμ
    rw [Polynomial.coeff_C] at hμ
    split_ifs at hμ with hj
    · subst hj; rw [add_zero]; exact sum_le_15_of_multiaffine_off_top hRs_top hRs_ma hμ
    · simp at hμ
  have hPs_bi : ∀ j, ∀ μ ∈ ((Polynomial.C Ps).coeff j).support, μ.sum (fun _ e ↦ e) + j ≤ 15 := by
    intro j μ hμ
    rw [Polynomial.coeff_C] at hμ
    split_ifs at hμ with hj
    · subst hj; rw [add_zero]; exact sum_le_15_of_multiaffine_off_top hPs_top hPs_ma hμ
    · simp at hμ
  have hsPs_bi : ∀ j, ∀ μ ∈ ((sliceT U_same y₀ Ps).coeff j).support,
      μ.sum (fun _ e ↦ e) + j ≤ 15 :=
    coeff_sliceT_maxDeg U_same y₀ (fun _ hμ ↦ sum_le_15_of_multiaffine_off_top hPs_top hPs_ma hμ)
  have hsRs_bi : ∀ j, ∀ μ ∈ ((sliceT U_same y₀ Rs).coeff j).support,
      μ.sum (fun _ e ↦ e) + j ≤ 15 :=
    coeff_sliceT_maxDeg U_same y₀ (fun _ hμ ↦ sum_le_15_of_multiaffine_off_top hRs_top hRs_ma hμ)
  have hLHS_le : ∀ j, ∀ μ ∈ ((Polynomial.C (D ^ 31) * W).coeff j).support,
      μ.sum (fun _ e ↦ e) + j ≤ 31 * δ + 30 :=
    poly_biDeg_mul_le hD31_bi (poly_biDeg_sub_le (poly_biDeg_mul_le hRs_bi hsPs_bi)
      (poly_biDeg_mul_le hsRs_bi hPs_bi))
  -- Lower bi-degree bound `≥ 31 * δ + 31 + 2 * a` on RHS
  have hF₃₁_ge : ∀ j, ∀ μ ∈ ((Polynomial.C F₃₁).coeff j).support,
      31 * δ + 31 + a ≤ μ.sum (fun _ e ↦ e) + j := by
    intro j μ hμ
    rw [Polynomial.coeff_C] at hμ
    split_ifs at hμ with hj
    · subst hj; rw [add_zero]
      by_contra hlt; push Not at hlt
      have h0 := congrArg (fun q : MvPolynomial (Vertex 4) K ↦ q.coeff μ) (hF₃₁_min _ hlt)
      rw [coeff_homogPartBT, ite_eq_left rfl, MvPolynomial.coeff_zero] at h0
      exact (mem_support_iff.mp hμ) h0
    · simp at hμ
  have hPs_ge : ∀ j, ∀ μ ∈ ((Polynomial.C Ps).coeff j).support,
      a ≤ μ.sum (fun _ e ↦ e) + j := by
    intro j μ hμ
    rw [Polynomial.coeff_C] at hμ
    split_ifs at hμ with hj
    · subst hj; rw [add_zero]
      by_contra hlt; push Not at hlt
      have h0 := congrArg (fun q : MvPolynomial (Vertex 4) K ↦ q.coeff μ) (hPmin _ hlt)
      rw [coeff_homogPartBT, ite_eq_left rfl, MvPolynomial.coeff_zero] at h0
      exact (mem_support_iff.mp hμ) h0
    · simp at hμ
  have hsF₃₁_ge : ∀ j, ∀ μ ∈ ((sliceT U_same y₀ F₃₁).coeff j).support,
      31 * δ + 31 + a ≤ μ.sum (fun _ e ↦ e) + j :=
    coeff_sliceT_minOrder U_same y₀ hF₃₁_min
  have hsPs_ge : ∀ j, ∀ μ ∈ ((sliceT U_same y₀ Ps).coeff j).support,
      a ≤ μ.sum (fun _ e ↦ e) + j :=
    coeff_sliceT_minOrder U_same y₀ hPmin
  have hRHS_ge : ∀ j, ∀ μ ∈ ((Polynomial.C (D ^ 31) * W).coeff j).support,
      31 * δ + 31 + a + a ≤ μ.sum (fun _ e ↦ e) + j := by
    rw [hDW_eq]
    exact poly_biDeg_sub_ge (poly_biDeg_mul_ge hF₃₁_ge hsPs_ge)
      (poly_biDeg_mul_ge hsF₃₁_ge hPs_ge)
  have hDW_zero : Polynomial.C (D ^ 31) * W = 0 := by
    apply Polynomial.ext; intro j; apply MvPolynomial.ext; intro μ
    rw [Polynomial.coeff_zero, MvPolynomial.coeff_zero]
    by_contra hne
    have hmem : μ ∈ ((Polynomial.C (D ^ 31) * W).coeff j).support := mem_support_iff.mpr hne
    have h1 := hLHS_le j μ hmem
    have h2 := hRHS_ge j μ hmem
    omega
  have hW_zero : W = 0 :=
    (mul_eq_zero.mp hDW_zero).resolve_left (Polynomial.C_ne_zero.mpr (pow_ne_zero 31 hD_ne))
  -- Evaluate `W = 0` at `t = 1` and shift back by `-U`
  have hW1 := congrArg (Polynomial.eval (1 : MvPolynomial (Vertex 4) K)) hW_zero
  simp only [W, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero,
    sub_eq_zero] at hW1
  set p_s : MvPolynomial (Vertex 4) K := (sliceT U_same y₀ Ps).eval 1 with hp_s
  set r_s : MvPolynomial (Vertex 4) K := (sliceT U_same y₀ Rs).eval 1 with hr_s
  have hp_s_ne : p_s ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval z₁) h0
    rw [hp_s, map_zero] at hev
    have hmap : ∀ q : Polynomial (MvPolynomial (Vertex 4) K),
        MvPolynomial.eval z₁ (q.eval 1) = (q.map (MvPolynomial.eval z₁)).eval 1 := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ h1 h2 => simp only [Polynomial.eval_add, Polynomial.map_add, map_add, h1, h2]
      | monomial n a => simp only [Polynomial.eval_monomial, Polynomial.map_monomial, map_mul, map_pow, map_one, one_pow, mul_one]
    rw [hmap, eval_map_sliceT] at hev
    have hfun : (fun v ↦ if v ∈ U_same then z₁ v else 1 * y₀ v) = update z₁ top4V 0 := by
      funext v
      by_cases hv_top : v = top4V
      · subst hv_top; simp [htop_notMem, hy₀_top]
      · by_cases hv_u : v ∈ U_same
        · simp [hv_u, hv_top]
        · simp [hv_u, hv_top, y₀]
    rw [hfun, ← eval_update_of_deg0_sl hPs_top z₁] at hev
    exact hz₁ hev
  have heval1_deg0 : ∀ (G : MvPolynomial (Vertex 4) K), ∀ v ∉ U_same,
      ((sliceT U_same y₀ G).eval 1).degreeOf v = 0 := by
    intro G v hv
    rw [Polynomial.eval_eq_sum_range]
    refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le v _ _).trans (Finset.sup_le fun j _ ↦ ?_))
    rw [one_pow, mul_one]
    exact le_of_eq (coeff_sliceT_deg0 U_same y₀ G j hv)
  have hback := congrArg (shiftPolyBT (-U)) hW1
  rw [shiftPolyBT_mul_sl, shiftPolyBT_mul_sl, shiftPolyBT_neg_cancel_sl,
    shiftPolyBT_neg_cancel_sl] at hback
  refine ⟨shiftPolyBT (-U) p_s, shiftPolyBT (-U) r_s,
    shiftPolyBT_ne_zero (-U) hp_s_ne,
    fun v hv ↦ degreeOf_shiftPolyBT_eq_zero (-U) (heval1_deg0 Ps v hv),
    fun v hv ↦ degreeOf_shiftPolyBT_eq_zero (-U) (heval1_deg0 Rs v hv),
    hback⟩

/-- **Theorem S2Z-Closure (Arbitrary-Codimension Same-Lift Coordinate Subspace Kill):**
Over ANY infinite field `K` (no `[CharZero K]` needed!), if an `AllDegCandidate Q` has regular
lower faces, common upper degenerate zero `U` on `S`, `hSURJ_S`, and `kerImgClosure S Q b` contains
`{w | w top4V = 0 ∧ ∀ u ∈ U_same, w u = 0}` for ANY `U_same : Finset (Vertex 4)` off `top4V`
missing at least one non-top vertex `v₀` (`U_same.card < 15`) whose vertices each map to the same
5-cube vertex across `S`, then `False`. -/
theorem false_of_kerImgClosure_sameLift [Infinite K]
    {S : Finset (Fin 5)} {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (U : Vertex 4 → K) (hU : ∀ i ∈ S, upLimB b (lowVal Q b) i = U)
    (hA : eval U (pderiv top4V Q) = 0) (hB : eval U (killVarBT top4V Q) = 0)
    (hSURJ_S : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (U_same : Finset (Vertex 4)) (hUs_top : ∀ u ∈ U_same, u ≠ top4V)
    (v₀ : Vertex 4) (hv₀_top : v₀ ≠ top4V) (hv₀_notMem : v₀ ∉ U_same)
    (hUs_same : ∀ u ∈ U_same, ∀ i ∈ S, ∀ j ∈ S,
      (Fin.insertNth i true u : Vertex 5) = (Fin.insertNth j true u : Vertex 5))
    (hSub : ∀ w : Vertex 4 → K, w top4V = 0 → (∀ u ∈ U_same, w u = 0) → w ∈ kerImgClosure S Q b) :
    False := by
  classical
  have hMA := hC.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC.consistent i l
  set A := pderiv top4V Q
  set B := killVarBT top4V Q
  have hA_ne : A ≠ 0 := pderiv_top_ne_zero_sl hC
  by_cases hB0 : B = 0
  · refine false_of_topAt_eq_zero hC 0 ?_
    unfold topAt; simp only [map_zero, zero_mul, add_zero]; exact hB0
  have hA_top : A.degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hB_top : B.degreeOf top4V = 0 := degreeOf_killVarBT_self top4V Q
  have hA_ma : ∀ v, A.degreeOf v ≤ 1 := fun v ↦ (pderiv_degreeOf_le_bt top4V v Q).trans (hMA v)
  have hB_ma : ∀ v, B.degreeOf v ≤ 1 := fun v ↦ (degreeOf_killVarBT_le top4V v Q).trans (hMA v)
  have hQ_decomp : Q = B + X top4V * A := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
  have hQ_deg_top : Q.degreeOf top4V = 1 :=
    le_antisymm (hMA top4V) (Nat.pos_of_ne_zero
      (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp (hC.fullSupport top4V)))
  -- `A` and `B` are coprime in the UFD `MvPolynomial (Vertex 4) K`
  have hcop : IsRelPrime A B := by
    intro g hgA hgB
    have hgQ : g ∣ Q := by
      rw [hQ_decomp]
      exact dvd_add hgB (dvd_mul_of_dvd_right hgA _)
    obtain ⟨q, hq⟩ := hgQ
    rcases hC.irreducible.isUnit_or_isUnit hq with hgu | hqu
    · exact hgu
    · -- `q` is a unit, so `Q ∣ g ∣ A`, contradicting `A.degreeOf top4V = 0 < 1 = Q.degreeOf top4V`
      obtain ⟨r, hr⟩ := hgA
      have hr_ne : r ≠ 0 := fun h0 ↦ hA_ne (by rw [hr, h0, mul_zero])
      have hg_ne : g ≠ 0 := fun h0 ↦ hA_ne (by rw [hr, h0, zero_mul])
      have hq_ne : q ≠ 0 := hqu.ne_zero
      have hQ_ne : Q ≠ 0 := fun h0 ↦ hA_ne (by dsimp only [A]; rw [h0, map_zero])
      have hdegA : A.degreeOf top4V = g.degreeOf top4V + r.degreeOf top4V := by
        rw [hr, MvPolynomial.degreeOf_mul_eq hg_ne hr_ne]
      have hdegQ : Q.degreeOf top4V = g.degreeOf top4V + q.degreeOf top4V := by
        rw [hq, MvPolynomial.degreeOf_mul_eq hg_ne hq_ne]
      obtain ⟨c, -, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hqu
      have hq_deg0 : q.degreeOf top4V = 0 := by rw [hc, degreeOf_C]
      omega
  -- Common finish from `B * p = r * A` (or `A * p = r * B`) with `p ≠ 0` and `p, r` supported in `U_same`
  have hkill_rel : ∀ (p r : MvPolynomial (Vertex 4) K), p ≠ 0 →
      (∀ v ∉ U_same, p.degreeOf v = 0) → (∀ v ∉ U_same, r.degreeOf v = 0) →
      B * p = r * A → False := by
    intro p r hp_ne hp_supp hr_supp hrel
    have hA_dvd_p : A ∣ p := hcop.dvd_of_dvd_mul_left ⟨r, by linear_combination hrel⟩
    obtain ⟨s₁, hs₁⟩ := hA_dvd_p
    have hs₁_ne : s₁ ≠ 0 := fun h0 ↦ hp_ne (by rw [hs₁, h0, mul_zero])
    have hA_degv₀ : A.degreeOf v₀ = 0 := by
      have h := hp_supp v₀ hv₀_notMem
      rw [hs₁, MvPolynomial.degreeOf_mul_eq hA_ne hs₁_ne] at h
      omega
    have hr_ne : r ≠ 0 := fun h0 ↦ mul_ne_zero hB0 hp_ne (by rw [hrel, h0, zero_mul])
    have hB_dvd_r : B ∣ r := hcop.symm.dvd_of_dvd_mul_right ⟨p, by linear_combination hrel.symm⟩
    obtain ⟨s₂, hs₂⟩ := hB_dvd_r
    have hs₂_ne : s₂ ≠ 0 := fun h0 ↦ hr_ne (by rw [hs₂, h0, mul_zero])
    have hB_degv₀ : B.degreeOf v₀ = 0 := by
      have h := hr_supp v₀ hv₀_notMem
      rw [hs₂, MvPolynomial.degreeOf_mul_eq hB0 hs₂_ne] at h
      omega
    have hQ_degv₀ : Q.degreeOf v₀ = 0 := by
      rw [hQ_decomp]
      refine Nat.eq_zero_of_le_zero ((degreeOf_add_le v₀ _ _).trans (max_le (le_of_eq hB_degv₀) ?_))
      refine (degreeOf_mul_le v₀ _ _).trans ?_
      simp [degreeOf_X, hv₀_top, Ne.symm hv₀_top, hA_degv₀]
    exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp (hC.fullSupport v₀)) hQ_degv₀
  have hser : ∀ η i l,
      eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i) B *
        eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) l) A =
      eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) l) B *
        eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i) A :=
    fun η i l ↦ off_series_cross hMA hcross b (fun m hm ↦ absurd hm (hreg m)) η
      (fun m hm ↦ absurd hm (hreg m)) i l
  have hexA := exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U hA_ne)
  have hexB := exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U hB0)
  set aA := Nat.find hexA
  set aB := Nat.find hexB
  have hAmin : ∀ m < aA, homogPartBT m (shiftPolyBT U A) = 0 := fun m hm ↦ by
    by_contra hne; exact Nat.find_min hexA hm hne
  have hBmin : ∀ m < aB, homogPartBT m (shiftPolyBT U B) = 0 := fun m hm ↦ by
    by_contra hne; exact Nat.find_min hexB hm hne
  rcases le_total aA aB with hAB | hBA
  · have hord : ∀ m, (∀ j < m, homogPartBT j (shiftPolyBT U A) = 0) →
        homogPartBT m (shiftPolyBT U A) ≠ 0 →
        ∀ j < m, homogPartBT j (shiftPolyBT U B) = 0 := by
      intro m hlt hne j hj
      have hm_eq : m = aA := by
        rcases lt_trichotomy m aA with h1 | h2 | h3
        · exact absurd (hAmin m h1) hne
        · exact h2
        · exact absurd (hlt aA h3) (Nat.find_spec hexA)
      exact hBmin j (by omega)
    obtain ⟨p, r, hp_ne, hp_supp, hr_supp, hrel⟩ :=
      exists_rel_of_sameLift b hreg U hU hSURJ_S U_same hUs_top hUs_same hSub
        hA_ne hA hA_top hB_top hA_ma hB_ma hord hser
    exact hkill_rel p r hp_ne hp_supp hr_supp hrel
  · have hord : ∀ m, (∀ j < m, homogPartBT j (shiftPolyBT U B) = 0) →
        homogPartBT m (shiftPolyBT U B) ≠ 0 →
        ∀ j < m, homogPartBT j (shiftPolyBT U A) = 0 := by
      intro m hlt hne j hj
      have hm_eq : m = aB := by
        rcases lt_trichotomy m aB with h1 | h2 | h3
        · exact absurd (hBmin m h1) hne
        · exact h2
        · exact absurd (hlt aB h3) (Nat.find_spec hexB)
      exact hAmin j (by omega)
    have hser_swap : ∀ η i l,
        eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i) A *
          eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) l) B =
        eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) l) A *
          eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i) B :=
      fun η i l ↦ by linear_combination -(hser η i l)
    obtain ⟨p, r, hp_ne, hp_supp, hr_supp, hrel⟩ :=
      exists_rel_of_sameLift b hreg U hU hSURJ_S U_same hUs_top hUs_same hSub
        hB0 hB hB_top hA_top hB_ma hA_ma hord hser_swap
    have hr_ne : r ≠ 0 := fun h0 ↦ mul_ne_zero hA_ne hp_ne (by rw [hrel, h0, zero_mul])
    exact hkill_rel r p hr_ne hr_supp hp_supp (by linear_combination -hrel)

/-! ### 3. Non-Layered Perturbed-`b` S2Z Obstruction (`layBPerturb`) -/

/-- Single-vertex perturbation of the layered 5-cube initial data `layB x₀ x₁ x₂ x₃` at any
initial vertex `w₀ : InitialVertex 4` by shift `s : K`. -/
def layBPerturb (x₀ x₁ x₂ x₃ : K) (w₀ : InitialVertex 4) (s : K) : InitialData 4 K :=
  update (layB x₀ x₁ x₂ x₃) w₀ (layB x₀ x₁ x₂ x₃ w₀ + s)

/-- The 4-cube vertex corresponding to a 5-cube vertex `w` inside lower face `m` (used when
`w m = false`). -/
def lowFaceVert (m : Fin 5) (w : Vertex 5) : Vertex 4 :=
  fun k ↦ w (Fin.succAbove m k)

private theorem insertNth_lowFaceVert (m : Fin 5) {w : Vertex 5} (hw : w m = false) :
    (Fin.insertNth m false (lowFaceVert m w) : Vertex 5) = w := by
  funext k
  by_cases hkm : k = m
  · subst hkm; simp [hw]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkm
    simp [lowFaceVert]

private theorem lower4_top_sl (σ : InitialData 4 K) (j : Fin 5) : lower4 σ j top4V = 0 := by
  have hw4 : Cube.weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by revert j; decide
  simp [lower4, ext0, hw4]

private theorem lower4_layB_sl (x₀ x₁ x₂ x₃ : K) (m : Fin 5) :
    lower4 (layB x₀ x₁ x₂ x₃) m = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv; rw [lower4_top_sl, topProfile_top4V]
  · rw [layB, lower4_w3PerturbInit_of_ne_top _ _ _ _ _ _ m hv]; simp

private theorem lower4_layBPerturb_of_true (x₀ x₁ x₂ x₃ : K) (w₀ : InitialVertex 4) (s : K)
    {m : Fin 5} (hm : w₀.1 m = true) :
    lower4 (layBPerturb x₀ x₁ x₂ x₃ w₀ s) m = lower4 (layB x₀ x₁ x₂ x₃) m := by
  funext v
  simp only [lower4, ext0, layBPerturb]
  split_ifs with hlt
  · refine update_of_ne ?_ _ _
    intro heq
    have hbit := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
    simp [hm] at hbit
  · rfl

private theorem lower4_layBPerturb_of_false (x₀ x₁ x₂ x₃ : K) (w₀ : InitialVertex 4) (s : K)
    {m : Fin 5} (hm : w₀.1 m = false) :
    lower4 (layBPerturb x₀ x₁ x₂ x₃ w₀ s) m =
      update (lower4 (layB x₀ x₁ x₂ x₃) m) (lowFaceVert m w₀.1)
        (lower4 (layB x₀ x₁ x₂ x₃) m (lowFaceVert m w₀.1) + s) := by
  funext v
  by_cases hv : v = lowFaceVert m w₀.1
  · subst hv
    have hins : (Fin.insertNth m false (lowFaceVert m w₀.1) : Vertex 5) = w₀.1 :=
      insertNth_lowFaceVert m hm
    have hlt : Cube.weight (Fin.insertNth m false (lowFaceVert m w₀.1) : Vertex 5) < 4 := by
      rw [hins]; exact w₀.2
    have hsub : (⟨Fin.insertNth m false (lowFaceVert m w₀.1), hlt⟩ : InitialVertex 4) = w₀ :=
      Subtype.ext hins
    simp only [lower4, ext0, hlt, dite_true, layBPerturb, hsub, update_self]
  · rw [update_of_ne hv]
    simp only [lower4, ext0, layBPerturb]
    split_ifs with hlt
    · refine update_of_ne ?_ _ _
      intro heq
      apply hv
      have h1 : (Fin.insertNth m false v : Vertex 5) =
          Fin.insertNth m false (lowFaceVert m w₀.1) := by
        rw [insertNth_lowFaceVert m hm]
        exact congrArg Subtype.val heq
      funext k
      have hk := congrFun h1 (Fin.succAbove m k)
      simpa using hk
    · rfl

private theorem wt_ins_true_sl (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v : Vertex 5) = Cube.weight v + 1 := by
  revert k v; decide

private theorem upLimB_layB_sl (x₀ x₁ x₂ x₃ φ : K) (i : Fin 5) :
    upLimB (layB x₀ x₁ x₂ x₃) (fun _ ↦ φ) i = topProfile x₁ x₂ x₃ (fun _ ↦ φ) 0 := by
  funext v
  have hw := wt_ins_true_sl i v
  have hle := Cube.CountingCompletion.weight_le v
  unfold upLimB topProfile
  rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨
      Cube.weight v = 4 by omega) with h | h | h | h | h
  · rw [dite_eq_left (by omega)]; simp [layB, w3PerturbInit, hw, h]
  · rw [dite_eq_left (by omega)]; simp [layB, w3PerturbInit, hw, h]
  · rw [dite_eq_left (by omega)]; simp [layB, w3PerturbInit, hw, h]
  · rw [dite_eq_right (by omega), ite_eq_left (by omega)]; simp [h]
  · rw [dite_eq_right (by omega), ite_eq_right (by omega)]; simp [h]

private theorem upLimB_layBPerturb_of_false (x₀ x₁ x₂ x₃ φ : K) (w₀ : InitialVertex 4) (s : K)
    {i : Fin 5} (hi : w₀.1 i = false) :
    upLimB (layBPerturb x₀ x₁ x₂ x₃ w₀ s) (fun _ ↦ φ) i = topProfile x₁ x₂ x₃ (fun _ ↦ φ) 0 := by
  rw [← upLimB_layB_sl x₀ x₁ x₂ x₃ φ i]
  funext v
  unfold upLimB
  split_ifs with hlt
  · simp only [layBPerturb]
    refine update_of_ne ?_ _ _
    intro heq
    have hbit := congrArg (fun x : InitialVertex 4 ↦ x.1 i) heq
    simp [hi] at hbit
  · rfl
  · rfl

private theorem eval_layer_A_sl {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (a b c t : K) : eval (topProfile a b c (fun _ ↦ t) 0) (pderiv top4V Q) =
      eval ![a, b, c, t] (allDegA Q) := by
  rw [← eval_topA]; exact (eval_diag_topA_topB_eq_allDeg hMA a b c t).1

private theorem eval_layer_B_sl {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (a b c t : K) : eval (topProfile a b c (fun _ ↦ t) 0) (killVarBT top4V Q) =
      eval ![a, b, c, t] (allDegB Q) := by
  rw [eval_killVarBT, topProfile_update_top4V, ← eval_topB]
  exact (eval_diag_topA_topB_eq_allDeg hMA a b c t).2

private theorem eval_allDegA_sl (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegA Q) =
      eval ![x₁, x₂, t] (allDegAlpha Q) * x₀ + eval ![x₁, x₂, t] (allDegGamma Q) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]; rfl

private theorem eval_allDegB_sl (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegB Q) =
      eval ![x₁, x₂, t] (allDegBeta Q) * x₀ + eval ![x₁, x₂, t] (allDegDelta Q) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]; rfl

/-- **Non-layered perturbed-`b` S2 setup:** whenever every lower-face slot `v_m = lowFaceVert m w₀.1`
(`w₀.1 m = false`) has vanishing lower gradient `∂_{v_m}(topAt φ Q)(W_low) = 0`, ALL five lower
faces of `layBPerturb x₀ x₁ x₂ x₃ w₀ s` still solve to `φ`, and every untouched upper face `i`
(`w₀.1 i = false`) still lands at the degenerate zero `layU Q x₀ x₁ x₂ x₃`! -/
theorem s2_perturbed_setup {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q)
    (hΔ : allDegDisc Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (w₀ : InitialVertex 4) (s : K)
    (hG0 : ∀ m : Fin 5, w₀.1 m = false →
      eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0)
        (pderiv (lowFaceVert m w₀.1) (topAt (x4Val Q ![x₀, x₁, x₂, x₃]) Q)) = 0)
    (hreg : ∀ m : Fin 5,
      eval (lower4 (layBPerturb x₀ x₁ x₂ x₃ w₀ s) m) (pderiv top4V Q) ≠ 0) :
    (∀ i : Fin 5, w₀.1 i = false →
      upLimB (layBPerturb x₀ x₁ x₂ x₃ w₀ s)
        (lowVal Q (layBPerturb x₀ x₁ x₂ x₃ w₀ s)) i = layU Q x₀ x₁ x₂ x₃) ∧
    eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 ∧
    eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
  have hMA := hC.multiAffine
  set x : Fin 4 → K := ![x₀, x₁, x₂, x₃]
  set φ := x4Val Q x
  set W := topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0
  have hQ_W : eval W (topAt φ Q) = 0 := by
    unfold topAt
    rw [map_add, map_mul, eval_C, eval_layer_B_sl hMA, eval_layer_A_sl hMA,
      eval_allDegA_sl, eval_allDegB_sl]
    have hd : eval ![x₁, x₂, x₃] (allDegDisc Q) = 0 := by rw [hΔ, map_zero]
    simp only [allDegDisc, map_sub, map_mul] at hd
    have hφ : φ = -eval ![x₁, x₂, x₃] (allDegBeta Q) / eval ![x₁, x₂, x₃] (allDegAlpha Q) := rfl
    rw [hφ]
    field_simp [hα]
    linear_combination hd
  have hlow : lowVal Q (layBPerturb x₀ x₁ x₂ x₃ w₀ s) = fun _ ↦ φ := by
    funext m
    unfold lowVal
    have htop0 : eval (lower4 (layBPerturb x₀ x₁ x₂ x₃ w₀ s) m) (topAt φ Q) = 0 := by
      cases hm : w₀.1 m with
      | true =>
        rw [lower4_layBPerturb_of_true x₀ x₁ x₂ x₃ w₀ s hm, lower4_layB_sl]
        exact hQ_W
      | false =>
        rw [lower4_layBPerturb_of_false x₀ x₁ x₂ x₃ w₀ s hm, lower4_layB_sl]
        have hlin := eval_update_of_degreeOf_le_one (degreeOf_topAt_le hMA φ (lowFaceVert m w₀.1))
          W (W (lowFaceVert m w₀.1) + s)
        have hlin0 := eval_update_of_degreeOf_le_one (degreeOf_topAt_le hMA φ (lowFaceVert m w₀.1))
          W (W (lowFaceVert m w₀.1))
        have hself : update W (lowFaceVert m w₀.1) (W (lowFaceVert m w₀.1)) = W := by
          funext v; by_cases hv : v = lowFaceVert m w₀.1 <;> simp [hv]
        rw [hself, hQ_W] at hlin0
        rw [hG0 m hm] at hlin hlin0
        linear_combination hlin - hlin0
    unfold topAt at htop0
    rw [map_add, map_mul, eval_C] at htop0
    have hN := hreg m
    rw [div_eq_iff hN]
    linear_combination -htop0
  have hU : ∀ i : Fin 5, w₀.1 i = false →
      upLimB (layBPerturb x₀ x₁ x₂ x₃ w₀ s)
        (lowVal Q (layBPerturb x₀ x₁ x₂ x₃ w₀ s)) i = layU Q x₀ x₁ x₂ x₃ := by
    intro i hi
    rw [hlow, upLimB_layBPerturb_of_false x₀ x₁ x₂ x₃ φ w₀ s hi]; rfl
  have hmid : midTriple x = ![x₁, x₂, x₃] := by funext i; fin_cases i <;> rfl
  have hshift : shift4Val Q x = ![x₁, x₂, x₃, φ] := rfl
  have hαm : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by rw [hmid]; exact hα
  have hAU : eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 := by
    have h := eval_clearedA1 Q x hαm
    rw [hA1, map_zero, hshift] at h
    unfold layU; rw [eval_layer_A_sl hMA]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαm)
  have hBU : eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
    have h := eval_clearedB1 Q x hαm
    rw [hB1, map_zero, hshift] at h
    unfold layU; rw [eval_layer_B_sl hMA]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαm)
  exact ⟨hU, hAU, hBU⟩

/-- **Unified S2Z-Closure obstruction at ANY layered OR single-vertex perturbed basepoint:**
At `b' = layBPerturb x₀ x₁ x₂ x₃ w₀ s` (setting `s = 0` recovers `layB x₀ x₁ x₂ x₃`!), for every
subset `S` of untouched faces (`∀ i ∈ S, s = 0 ∨ w₀.1 i = false`) on which `tauUp Q b'` is
surjective, `kerImgClosure S Q b'` cannot be full (`dim < 15`), cannot contain a full-support
codimension-1 hyperplane, and cannot contain ANY same-lift coordinate subspace (`U_same` off
`top4V` missing at least one non-top vertex `v₀`). -/
def S2ZClosureBlockedPerturbed (Q : MvPolynomial (Vertex 4) K) : Prop :=
  S2ZClosureBlockedStrong Q ∧
  (∀ x₀ x₁ x₂ x₃ : K,
    eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0 →
    eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0 →
    ∀ S : Finset (Fin 5),
      (∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
        ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v) →
      ¬ ∃ (U_same : Finset (Vertex 4)) (v₀ : Vertex 4),
        (∀ u ∈ U_same, u ≠ top4V) ∧ v₀ ≠ top4V ∧ v₀ ∉ U_same ∧
        (∀ u ∈ U_same, ∀ i ∈ S, ∀ j ∈ S,
          (Fin.insertNth i true u : Vertex 5) = (Fin.insertNth j true u : Vertex 5)) ∧
        ∀ w : Vertex 4 → K, w top4V = 0 → (∀ u ∈ U_same, w u = 0) →
          w ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃)) ∧
  (∀ (x₀ x₁ x₂ x₃ : K) (w₀ : InitialVertex 4) (s : K),
    eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0 →
    (∀ m : Fin 5, w₀.1 m = false →
      eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0)
        (pderiv (lowFaceVert m w₀.1) (topAt (x4Val Q ![x₀, x₁, x₂, x₃]) Q)) = 0) →
    (∀ m : Fin 5, eval (lower4 (layBPerturb x₀ x₁ x₂ x₃ w₀ s) m) (pderiv top4V Q) ≠ 0) →
    ∀ S : Finset (Fin 5),
      (∀ i ∈ S, w₀.1 i = false) →
      (∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
        ∀ v, v ≠ top4V → tauUp Q (layBPerturb x₀ x₁ x₂ x₃ w₀ s) η i v = w v) →
      (¬ ∀ w : Vertex 4 → K, w top4V = 0 →
        w ∈ kerImgClosure S Q (layBPerturb x₀ x₁ x₂ x₃ w₀ s)) ∧
      (¬ ∃ v : Vertex 4 → K, v top4V = 0 ∧ (∀ u : Vertex 4, u ≠ top4V → v u ≠ 0) ∧
        ∀ w : Vertex 4 → K, w top4V = 0 → (∑ r : Vertex 4, v r * w r = 0) →
          w ∈ kerImgClosure S Q (layBPerturb x₀ x₁ x₂ x₃ w₀ s)) ∧
      (¬ ∃ (U_same : Finset (Vertex 4)) (v₀ : Vertex 4),
        (∀ u ∈ U_same, u ≠ top4V) ∧ v₀ ≠ top4V ∧ v₀ ∉ U_same ∧
        (∀ u ∈ U_same, ∀ i ∈ S, ∀ j ∈ S,
          (Fin.insertNth i true u : Vertex 5) = (Fin.insertNth j true u : Vertex 5)) ∧
        ∀ w : Vertex 4 → K, w top4V = 0 → (∀ u ∈ U_same, w u = 0) →
          w ∈ kerImgClosure S Q (layBPerturb x₀ x₁ x₂ x₃ w₀ s)))

theorem s2ZClosureBlockedStrong_of_perturbed {Q : MvPolynomial (Vertex 4) K}
    (h : S2ZClosureBlockedPerturbed Q) : S2ZClosureBlockedStrong Q :=
  h.1

private theorem s2_layered_setup_sl {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q)
    (hΔ : allDegDisc Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0) :
    (∀ m, eval (lower4 (layB x₀ x₁ x₂ x₃) m) (pderiv top4V Q) ≠ 0) ∧
    (∀ i, upLimB (layB x₀ x₁ x₂ x₃) (lowVal Q (layB x₀ x₁ x₂ x₃)) i = layU Q x₀ x₁ x₂ x₃) ∧
    eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 ∧
    eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
  have hMA := hC.multiAffine
  set x : Fin 4 → K := ![x₀, x₁, x₂, x₃]
  set φ := x4Val Q x
  have hreg : ∀ m, eval (lower4 (layB x₀ x₁ x₂ x₃) m) (pderiv top4V Q) ≠ 0 := by
    intro m; rw [lower4_layB_sl, eval_layer_A_sl hMA]; exact hN
  have hlow : lowVal Q (layB x₀ x₁ x₂ x₃) = fun _ ↦ φ := by
    funext m; unfold lowVal
    rw [lower4_layB_sl, eval_layer_A_sl hMA, eval_layer_B_sl hMA]
    have hN' := hN; rw [eval_allDegA_sl] at hN' ⊢; rw [eval_allDegB_sl]
    have hd : eval ![x₁, x₂, x₃] (allDegDisc Q) = 0 := by rw [hΔ, map_zero]
    simp only [allDegDisc, map_sub, map_mul] at hd
    show _ = -eval ![x₁, x₂, x₃] (allDegBeta Q) / eval ![x₁, x₂, x₃] (allDegAlpha Q)
    rw [div_eq_div_iff hN' hα]; linear_combination (-1 : K) * hd
  have hU : ∀ i, upLimB (layB x₀ x₁ x₂ x₃) (lowVal Q (layB x₀ x₁ x₂ x₃)) i =
      layU Q x₀ x₁ x₂ x₃ := by
    intro i; rw [hlow, upLimB_layB_sl]; rfl
  have hmid : midTriple x = ![x₁, x₂, x₃] := by funext i; fin_cases i <;> rfl
  have hshift : shift4Val Q x = ![x₁, x₂, x₃, φ] := rfl
  have hαm : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by rw [hmid]; exact hα
  have hAU : eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 := by
    have h := eval_clearedA1 Q x hαm
    rw [hA1, map_zero, hshift] at h
    unfold layU; rw [eval_layer_A_sl hMA]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαm)
  have hBU : eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
    have h := eval_clearedB1 Q x hαm
    rw [hB1, map_zero, hshift] at h
    unfold layU; rw [eval_layer_B_sl hMA]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαm)
  exact ⟨hreg, hU, hAU, hBU⟩

/-- **Master S2Z-Closure obstruction (layered same-lift + non-layered perturbed `b`) for every S2
candidate.** -/
theorem s2ZClosureBlockedPerturbed_of_S2 [Infinite K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q)
    (hΔ : allDegDisc Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0) :
    S2ZClosureBlockedPerturbed Q := by
  refine ⟨s2ZClosureBlockedStrong_of_S2 hC hΔ hA1 hB1, ?_, ?_⟩
  · intro x₀ x₁ x₂ x₃ hα hN S hSURJ ⟨U_same, v₀, hUs_top, hv₀_top, hv₀_notMem, hUs_same, hSub⟩
    obtain ⟨hreg, hU, hAU, hBU⟩ := s2_layered_setup_sl hC hΔ hA1 hB1 hα hN
    exact false_of_kerImgClosure_sameLift hC (layB x₀ x₁ x₂ x₃) hreg (layU Q x₀ x₁ x₂ x₃)
      (fun i _ ↦ hU i) hAU hBU hSURJ U_same hUs_top v₀ hv₀_top hv₀_notMem hUs_same hSub
  · intro x₀ x₁ x₂ x₃ w₀ s hα hG0 hreg S hS_false hSURJ
    obtain ⟨hU, hAU, hBU⟩ := s2_perturbed_setup hC hΔ hA1 hB1 hα w₀ s hG0 hreg
    have hU_S : ∀ i ∈ S, upLimB (layBPerturb x₀ x₁ x₂ x₃ w₀ s)
        (lowVal Q (layBPerturb x₀ x₁ x₂ x₃ w₀ s)) i = layU Q x₀ x₁ x₂ x₃ :=
      fun i hi ↦ hU i (hS_false i hi)
    refine ⟨fun hFull ↦ ?_, fun ⟨v, hv_top, hv_ne, hCodim1⟩ ↦ ?_,
      fun ⟨U_same, v₀, hUs_top, hv₀_top, hv₀_notMem, hUs_same, hSub⟩ ↦ ?_⟩
    · exact false_of_kerImgClosure_full_on hC (layBPerturb x₀ x₁ x₂ x₃ w₀ s) hreg
        (layU Q x₀ x₁ x₂ x₃) hU_S hAU hBU hSURJ hFull
    · exact false_of_kerImgClosure_codim1_full_on hC (layBPerturb x₀ x₁ x₂ x₃ w₀ s) hreg
        (layU Q x₀ x₁ x₂ x₃) hU_S hAU hBU hSURJ v hv_top hv_ne hCodim1
    · exact false_of_kerImgClosure_sameLift hC (layBPerturb x₀ x₁ x₂ x₃ w₀ s) hreg
        (layU Q x₀ x₁ x₂ x₃) hU_S hAU hBU hSURJ U_same hUs_top v₀ hv₀_top hv₀_notMem hUs_same hSub

/-- **Strictly narrower S2 residual (G):** `HypWorldIIS2FifthSingStrong` upgraded to
`S2ZClosureBlockedPerturbed Q`. -/
def HypWorldIIS2FifthSingPerturbed (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0) →
    S2ZClosureBlockedPerturbed Q →
    False

/-- **Strictly narrower S2 residual (A), proportional-bottom stratum:**
`HypWorldIIS2FifthFlatPropBotStrong` upgraded to `S2ZClosureBlockedPerturbed Q`. -/
def HypWorldIIS2FifthFlatPropBotPerturbed (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0) →
    (∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y w : Fin 4 → K,
      eval y (topB Q x₀ x₁ x₂) * eval w (topA Q x₀ x₁ x₂) =
        eval w (topB Q x₀ x₁ x₂) * eval y (topA Q x₀ x₁ x₂)) →
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂)) →
    S2ZClosureBlockedPerturbed Q →
    False

theorem hypWorldIIS2FifthSingStrong_of_perturbed [IsAlgClosed K] [CharZero K]
    (h : HypWorldIIS2FifthSingPerturbed K) : HypWorldIIS2FifthSingStrong K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hSing _
  exact h Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hSing
    (s2ZClosureBlockedPerturbed_of_S2 (allDegCandidate_of_isBHCCPoly hQ).1 hΔ hA1 hB1)

theorem hypWorldIIS2FifthFlatPropBotStrong_of_perturbed [IsAlgClosed K] [CharZero K]
    (h : HypWorldIIS2FifthFlatPropBotPerturbed K) : HypWorldIIS2FifthFlatPropBotStrong K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hflat hprop hbot _
  exact h Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hflat hprop hbot
    (s2ZClosureBlockedPerturbed_of_S2 (allDegCandidate_of_isBHCCPoly hQ).1 hΔ hA1 hB1)

theorem hypWorldIIS2FifthSing_of_perturbed [IsAlgClosed K] [CharZero K]
    (h : HypWorldIIS2FifthSingPerturbed K) : HypWorldIIS2FifthSing K :=
  hypWorldIIS2FifthSing_of_strong (hypWorldIIS2FifthSingStrong_of_perturbed h)

theorem hypWorldIIS2FifthFlatPropBot_of_perturbed [IsAlgClosed K] [CharZero K]
    (h : HypWorldIIS2FifthFlatPropBotPerturbed K) : HypWorldIIS2FifthFlatPropBot K :=
  hypWorldIIS2FifthFlatPropBot_of_strong (hypWorldIIS2FifthFlatPropBotStrong_of_perturbed h)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
