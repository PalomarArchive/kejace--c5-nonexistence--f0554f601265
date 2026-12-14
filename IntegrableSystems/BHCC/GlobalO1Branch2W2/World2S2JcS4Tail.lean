module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcStep3Full

/-!
# World II, Subcase S2, `Q ∈ J_c`: Complete `s = 4` Tail Closure (`World2S2JcS4Tail`)

Closes the remaining codimension-2 tail `{bot4V = 0, singV 0 = 0}` of `s4_reduce_to_codim2`
(`World2S2JcStep3Full`) unconditionally over **ANY infinite field `K` of arbitrary characteristic**
(`no [CharZero K] needed`):

1. **`peel_kill_initWt1F0` & `wron_sing0_eq_zero_of_div_bot4V`:**
   From `X bot4V ∣ topAt c₀ P` (`hbot`), `hA_sing0`, and `hA_U0_bot` alone (ZERO `hWbot_sing0`!),
   `peel_four_lower_faces` on `Z = {initWt1F 0}` kills `mobiusDisc P v` on `{singV 0 = 0}` for
   `v ∈ {lagW3 1, lagW3 3, w2VF 1 2}` unconditionally, and whenever `mobiusDisc P (lagW3 2)` is
   nonzero on `{singV 0 = 0}`, kills all 8 additional vertices
   `{bot4V, singV 1, singV 2, singV 3, w2VF 0 1, w2VF 0 2, w2VF 0 3, w2VF 2 3}`.
2. **`step3_div_sing0_of_div_bot4V`:**
   Coprime-factoring `A_s = killVarBT (singV 0) A = g_s * a_s`, `B_s = killVarBT (singV 0) B = g_s * b_s`:
   - If `mobiusDisc P (lagW3 2)` were nonzero on `{singV 0 = 0}`, `a_s, b_s` depend only on
     `{w2VF 1 3, lagW3 0, lagW3 2}`. Varying `edge5F 1 4` on `{b(01) = 0}` (`U_0` vs `U_1`) +
     sweeping `Z_3` via `edge5F 2 3` (`hW_w201` + `uni_eq_zero_of_mobius_eval_eq_zero`) kills
     `lagW3 0`; then varying `edge5F 2 3` on `{b(01) = b(03) = 0}` (`U_0` vs `U_3`) kills
     `lagW3 2`, contradiction!
   - Thus `mobiusDisc P (lagW3 2)` vanishes on `{singV 0 = 0}` unconditionally. Varying
     `edge5F 0 4` on `{b(01) = 0}` kills `lagW3 0`, leaving all 4 `lagW3 0..3` dead in `a_s, b_s`.
   - A single reusable direct-variable killer (`kill_direct_var_of_U_cross`) then kills:
     - `{bot4V, singV 1, singV 2, singV 3, w2VF 1 2, w2VF 1 3, w2VF 2 3}` via `U_0` vs `U_1` on `{b(01) = 0}`;
     - `{w2VF 0 2, w2VF 0 3}` via `U_0` vs `U_2` on `{b(01) = b(02) = 0}` (`hU02`);
     - `{w2VF 0 1}` via `U_0` vs `U_3` on `{b(01) = b(03) = 0}` (`hU03`).
   - Hence `a_s, b_s` are constants (`∃ c₁, X (singV 0) ∣ topAt c₁ P`)!
3. **`kill_div_bot4V_of_U02_U03` & `s4_close_complete`:**
   Composing `step3_div_sing0_of_div_bot4V` with `kill_div_sing0_topAt_of_W_w201_ne`
   (`World2S2JcStep3Full`) kills `X bot4V ∣ topAt c₀ P` and closes the entire `s = 4` stratum
   (including the codimension-2 tail `{bot4V = 0, singV 0 = 0}`!) unconditionally over every
   `[Field K] [Infinite K]`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

section S4Tail

universe u_K
variable {K : Type u_K} [Field K]

/-! ### 1. Closed Combinatorial Helpers -/

private def bot5VT : InitialVertex 4 :=
  ⟨fun _ : Fin 5 ↦ false, by decide⟩

private theorem wt_ins_false_lt4_st (l : Fin 5) (u : Vertex 4) (hu : u ≠ top4V) :
    Cube.weight (Fin.insertNth l false u : Vertex 5) < 4 := by
  revert l u hu; decide

private theorem not_wt_ins_false_top4V_lt4_st (l : Fin 5) :
    ¬ Cube.weight (Fin.insertNth l false top4V : Vertex 5) < 4 := by
  revert l; decide

private theorem wt_ins_true_lt4_st (i : Fin 5) (u : Vertex 4) (hu : Cube.weight u ≤ 2) :
    Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 := by
  revert i u hu; decide

private theorem lagW3_wt4_ins_st (k : Fin 5) (q : Fin 4) :
    Cube.weight (Fin.insertNth k true (lagW3 q) : Vertex 5) = 4 := by
  revert k q; decide

private theorem lagW3_missCoord_ins_st (k : Fin 5) (q : Fin 4) :
    missCoord (Fin.insertNth k true (lagW3 q) : Vertex 5) = k.succAbove q := by
  revert k q; decide

private theorem lagW3_inj_st : Function.Injective (lagW3 : Fin 4 → Vertex 4) := by
  decide

private theorem eq_lagW3_of_wt3_st (u : Vertex 4) (h : Cube.weight u = 3) :
    u = lagW3 (lagW3Idx u) := by
  revert u h; decide

private theorem eq_top4V_of_wt4_st (u : Vertex 4) (h : Cube.weight u = 4) :
    u = top4V := by
  revert u h; decide

private theorem eq_top4V_of_ins_true_ge5_st (i : Fin 5) (u : Vertex 4)
    (hlt : ¬ Cube.weight (Fin.insertNth i true u : Vertex 5) < 4)
    (hne4 : Cube.weight (Fin.insertNth i true u : Vertex 5) ≠ 4) : u = top4V := by
  revert i u hlt hne4; decide

private theorem wt_ins_true_ne4_of_ne3_st (i : Fin 5) (u : Vertex 4) (h : Cube.weight u ≠ 3) :
    Cube.weight (Fin.insertNth i true u : Vertex 5) ≠ 4 := by
  revert i u h; decide

private theorem v5_ins_same_st (i : Fin 5) (b : Bool) (u : Vertex 4) :
    (Fin.insertNth i b u : Vertex 5) i = b := by
  revert i b u; decide

private theorem v5_rem_ins_st (i : Fin 5) (b : Bool) (u : Vertex 4) :
    Fin.removeNth i (Fin.insertNth i b u : Vertex 5) = u := by
  revert i b u; decide

private theorem ins_false_removeNth_st (m : Fin 5) (S : Vertex 5) (h : S m = false) :
    Fin.insertNth m false (Fin.removeNth m S) = S := by
  revert m S h; decide

private theorem ins_true_removeNth_st (m : Fin 5) (S : Vertex 5) (h : S m = true) :
    Fin.insertNth m true (Fin.removeNth m S) = S := by
  revert m S h; decide

private theorem weight_insertNth_false_st (m : Fin 5) (u : Vertex 4) :
    Cube.weight (Fin.insertNth m false u : Vertex 5) = Cube.weight u := by
  revert m u; decide

private theorem initWt1F_0_false_of_ne (k : Fin 5) (hk : k ≠ 0) :
    (initWt1F 0).1 k = false := by
  revert k hk; decide

private theorem ins_true_0_bot4V_eq_st :
    (Fin.insertNth (0 : Fin 5) true bot4V : Vertex 5) = (initWt1F 0).1 := by
  decide

private theorem ins_false_singV0_eq_initWt1F0 (l : Fin 5) (hl : l ≠ 0) :
    (Fin.insertNth l false (singV 0) : Vertex 5) = (initWt1F 0).1 := by
  revert l hl; decide

private theorem rem_initWt1F0_of_ne (l : Fin 5) (hl : l ≠ 0) :
    Fin.removeNth l (initWt1F 0).1 = singV 0 := by
  revert l hl; decide

private theorem rem_ne_top4V_of_in (m : Fin 5) (S : InitialVertex 4) (h : S.1 m = false) :
    Fin.removeNth m S.1 ≠ top4V := by
  intro htop
  have hwt := weight_insertNth_false_st m (Fin.removeNth m S.1)
  rw [ins_false_removeNth_st m S.1 h, htop, show Cube.weight (top4V : Vertex 4) = 4 by decide] at hwt
  exact absurd hwt (ne_of_lt S.2)

private theorem all_vertex4_cases (u : Vertex 4) :
    u = top4V ∨ u = singV 0 ∨ u = bot4V ∨
    u = singV 1 ∨ u = singV 2 ∨ u = singV 3 ∨
    u = w2VF 0 1 ∨ u = w2VF 0 2 ∨ u = w2VF 0 3 ∨
    u = w2VF 1 2 ∨ u = w2VF 1 3 ∨ u = w2VF 2 3 ∨
    u = lagW3 0 ∨ u = lagW3 1 ∨ u = lagW3 2 ∨ u = lagW3 3 := by
  revert u; decide

private theorem eval_aeval_st {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (f : σ → MvPolynomial τ K) (a : τ → K) (Q : MvPolynomial σ K) :
    eval a (aeval f Q) = eval (fun s ↦ eval a (f s)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.algebraMap_eq]
  | add p₁ p₂ h1 h2 => simp only [map_add, h1, h2]
  | mul_X p₁ s h1 => simp only [map_mul, aeval_X, eval_X, h1]

private def lowSubST (l : Fin 5) : Vertex 4 → MvPolynomial (InitialVertex 4) K :=
  fun u ↦ if hu : u = top4V then 0 else X ⟨Fin.insertNth l false u, wt_ins_false_lt4_st l u hu⟩

private theorem eval_lowSubST (l : Fin 5) (b : InitialData 4 K) (Q : MvPolynomial (Vertex 4) K) :
    eval b (aeval (lowSubST (K := K) l) Q) = eval (lower4 b l) Q := by
  rw [eval_aeval_st]
  congr 2; funext u
  dsimp only [lowSubST]; unfold lower4 ext0
  by_cases hu : u = top4V
  · subst hu; rw [dite_eq_left rfl, dite_eq_right (not_wt_ins_false_top4V_lt4_st l), map_zero]
  · rw [dite_eq_right hu, dite_eq_left (wt_ins_false_lt4_st l u hu), eval_X]

private def clUpST (P : MvPolynomial (Vertex 4) K) (i : Fin 5) (Q : MvPolynomial (Vertex 4) K) :
    MvPolynomial (InitialVertex 4) K :=
  ∑ d ∈ Q.support, C (Q.coeff d) *
    ∏ u : Vertex 4,
      if hw : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 then
        (X ⟨Fin.insertNth i true u, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
      else if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4 then
        let m := missCoord (Fin.insertNth i true u : Vertex 5)
        if d u = 0 then aeval (lowSubST (K := K) m) (pderiv top4V P)
        else -aeval (lowSubST (K := K) m) (killVarBT top4V P)
      else 1

private theorem eval_clUpST {P Q : MvPolynomial (Vertex 4) K} (i : Fin 5)
    (hQma : IsMultiAffine Q) (hQtop : Q.degreeOf top4V = 0)
    (b : InitialData 4 K) (hreg : ∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) :
    eval b (clUpST P i Q) =
      (∏ m ∈ Finset.univ.erase i, eval (lower4 b m) (pderiv top4V P)) *
        eval (upLimB b (lowVal P b) i) Q := by
  classical
  conv_rhs => rw [Q.as_sum, map_sum]
  rw [Finset.mul_sum]; dsimp only [clUpST]; rw [map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [eval_monomial, Finsupp.prod, map_mul, eval_C, map_prod]
  conv_rhs => rw [Finset.prod_subset (Finset.subset_univ d.support)
    (fun u _ hu ↦ by simp [Finsupp.notMem_support_iff.mp hu])]
  have hden : (∏ u : Vertex 4,
      if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4
      then eval (lower4 b (missCoord (Fin.insertNth i true u : Vertex 5))) (pderiv top4V P) else 1) =
      ∏ m ∈ Finset.univ.erase i, eval (lower4 b m) (pderiv top4V P) := by
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image lagW3))]
    · rw [Finset.prod_image (fun a _ c _ h ↦ lagW3_inj_st h)]
      have hbij : Finset.univ.erase i = Finset.univ.image i.succAbove := by
        ext m; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
        exact ⟨fun h ↦ Fin.exists_succAbove_eq h, fun ⟨r, hr⟩ ↦ hr ▸ Fin.succAbove_ne i r⟩
      rw [hbij, Finset.prod_image (fun a _ c _ h ↦ Fin.succAbove_right_injective h)]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [ite_eq_left (lagW3_wt4_ins_st i r), lagW3_missCoord_ins_st]
    · intro u _ hnot
      have hne3 : Cube.weight u ≠ 3 := fun h3 ↦
        hnot (Finset.mem_image.mpr ⟨lagW3Idx u, Finset.mem_univ _, (eq_lagW3_of_wt3_st u h3).symm⟩)
      rw [ite_eq_right (wt_ins_true_ne4_of_ne3_st i u hne3)]
  have hpart : (∏ u : Vertex 4,
      eval b (if hw : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4 then
          (X ⟨Fin.insertNth i true u, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
        else if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4 then
          let m := missCoord (Fin.insertNth i true u : Vertex 5)
          if d u = 0 then aeval (lowSubST (K := K) m) (pderiv top4V P)
          else -aeval (lowSubST (K := K) m) (killVarBT top4V P)
        else 1)) =
      (∏ u : Vertex 4,
        if Cube.weight (Fin.insertNth i true u : Vertex 5) = 4
        then eval (lower4 b (missCoord (Fin.insertNth i true u : Vertex 5))) (pderiv top4V P) else 1) *
      (∏ u : Vertex 4, (upLimB b (lowVal P b) i u) ^ d u) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    unfold upLimB
    by_cases hlt : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4
    · rw [dite_eq_left hlt, dite_eq_left hlt, ite_eq_right (by omega), one_mul, map_pow, eval_X]
    · rw [dite_eq_right hlt, dite_eq_right hlt]
      by_cases hw4 : Cube.weight (Fin.insertNth i true u : Vertex 5) = 4
      · rw [ite_eq_left hw4, ite_eq_left hw4, ite_eq_left hw4]
        have hle1 : d u ≤ 1 := (monomial_le_degreeOf u hd).trans (hQma u)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hd0 | hd1
        · rw [ite_eq_left hd0, hd0, pow_zero, mul_one, eval_lowSubST]
        · rw [ite_eq_right (by omega : d u ≠ 0), hd1, pow_one, map_neg, eval_lowSubST]
          unfold lowVal
          exact ((mul_comm _ _).trans (div_mul_cancel₀ _ (hreg _))).symm
      · rw [ite_eq_right hw4, ite_eq_right hw4, ite_eq_right hw4, one_mul, map_one]
        have hut : u = top4V := eq_top4V_of_ins_true_ge5_st i u hlt hw4
        subst hut
        have hd0 : d top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hd).trans (le_of_eq hQtop))
        rw [hd0, pow_zero]
  rw [hpart, hden]; ring

private theorem mobiusDisc_deg_top_zero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (v : Vertex 4) : (mobiusDisc P v).degreeOf top4V = 0 := by
  have hA_top : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hB_top : (killVarBT top4V P).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V P
  unfold mobiusDisc
  refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_))
  · exact (degreeOf_mul_le top4V _ _).trans (by rw [hA_top, add_zero]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hB_top))
  · exact (degreeOf_mul_le top4V _ _).trans (by rw [hB_top, zero_add]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hA_top))

private theorem pderiv_eq_zero_of_degreeOf_zero {Q : MvPolynomial (Vertex 4) K} {v : Vertex 4}
    (h : Q.degreeOf v = 0) : pderiv v Q = 0 := by
  ext d; rw [coeff_pderiv, MvPolynomial.coeff_zero]
  by_cases h0 : Q.coeff (d + Finsupp.single v 1) = 0
  · simp [h0]
  · exfalso
    have hle := monomial_le_degreeOf v (mem_support_iff.mpr h0)
    rw [h, Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega

private theorem eval_eq_of_deg_zero_outside_st {Q : MvPolynomial (Vertex 4) K}
    {S : Vertex 4 → Prop} (hdeg : ∀ u, ¬ S u → Q.degreeOf u = 0)
    {f g : Vertex 4 → K} (hfg : ∀ u, S u → f u = g u) :
    eval f Q = eval g Q := by
  refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun u hu ↦ ?_
  by_cases hSu : S u
  · exact hfg u hSu
  · exact absurd (hdeg u hSu) (mem_vars_iff_degreeOf_ne_zero.mp hu)

private theorem eval_eq_of_deg_top_zero {Q : MvPolynomial (Vertex 4) K}
    (hQt : Q.degreeOf top4V = 0) {f g : Vertex 4 → K}
    (hfg : ∀ u, u ≠ top4V → f u = g u) : eval f Q = eval g Q :=
  eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hQt hfg

private theorem coprime_indep_var_of_wron_zero_st
    {a b : MvPolynomial (Vertex 4) K} (ha : a ≠ 0)
    (hcop : ∀ q : MvPolynomial (Vertex 4) K, q ∣ a → q ∣ b → IsUnit q)
    {v : Vertex 4} (ha_deg : a.degreeOf v ≤ 1) (hb_deg : b.degreeOf v ≤ 1)
    (hw : pderiv v b * a - b * pderiv v a = 0) :
    a.degreeOf v = 0 ∧ b.degreeOf v = 0 := by
  classical
  have ha0 : a.degreeOf v = 0 := by
    by_contra hne
    have hpos : 0 < a.degreeOf v := Nat.pos_of_ne_zero hne
    obtain ⟨s, hs_prime, hs_ass⟩ := UniqueFactorizationMonoid.exists_prime_factors a ha
    have hex : ∃ q ∈ s, q.degreeOf v ≠ 0 := by
      by_contra hall; push Not at hall
      have hprod0 : s.prod.degreeOf v = 0 := by
        clear hs_prime hs_ass
        induction s using Multiset.induction_on with
        | empty => simp
        | cons p t ih =>
          rw [Multiset.prod_cons]
          exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le v p t.prod).trans (by
            rw [hall p (Multiset.mem_cons_self p t),
              ih (fun q hq ↦ hall q (Multiset.mem_cons_of_mem hq))]))
      obtain ⟨u, hu⟩ := hs_ass
      obtain ⟨c, _, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
      have hle : a.degreeOf v ≤ 0 := by
        rw [← hu, hc]; exact (degreeOf_mul_le v s.prod (C c)).trans (by rw [hprod0, degreeOf_C])
      omega
    obtain ⟨q, hq_mem, hq_deg_ne⟩ := hex
    have hq_prime : Prime q := hs_prime q hq_mem
    have hq_dvd_a : q ∣ a := dvd_trans (Multiset.dvd_prod hq_mem) hs_ass.dvd
    have hq_dvd_prod : q ∣ b * pderiv v a := by
      have hmul : b * pderiv v a = pderiv v b * a := by linear_combination -hw
      rw [hmul]; exact dvd_mul_of_dvd_right hq_dvd_a _
    have hq_not_pd : ¬ q ∣ pderiv v a := fun hd ↦ by
      by_cases hp0 : pderiv v a = 0
      · have hdec := eq_killVarBT_add_X_mul_pderiv ha_deg
        rw [hp0, mul_zero, add_zero] at hdec
        have h0 := degreeOf_killVarBT_self v a
        rw [← hdec] at h0; omega
      · obtain ⟨r, hr⟩ := hd
        have hr_ne : r ≠ 0 := fun h0 ↦ hp0 (by rw [hr, h0, mul_zero])
        have hpd0 : (pderiv v a).degreeOf v = 0 := degreeOf_pderiv_self_eq_zero_bt ha_deg
        rw [hr, MvPolynomial.degreeOf_mul_eq hq_prime.ne_zero hr_ne] at hpd0
        omega
    exact hq_prime.not_unit (hcop q hq_dvd_a ((hq_prime.dvd_or_dvd hq_dvd_prod).resolve_right hq_not_pd))
  have hp_a : pderiv v a = 0 := pderiv_eq_zero_of_degreeOf_zero ha0
  rw [hp_a, mul_zero, sub_zero] at hw
  have hp_b : pderiv v b = 0 := (mul_eq_zero.mp hw).resolve_right ha
  have hb0 : b.degreeOf v = 0 := by
    have hdec := eq_killVarBT_add_X_mul_pderiv hb_deg
    rw [hp_b, mul_zero, add_zero] at hdec
    rw [hdec]; exact degreeOf_killVarBT_self v b
  exact ⟨ha0, hb0⟩

/-! ### 2. Reusable `peel_four_lower_faces` Killer on `Z = {initWt1F 0}` (ZERO `hWbot_sing0`) -/

set_option maxHeartbeats 600000 in
/-- Whenever `X bot4V ∣ topAt c₀ P`, `A|_{singV 0 = 0} ≠ 0`, and `A(U_0) ≠ 0` on `{b(initWt1F 0) = 0}`,
any valid triangular 4-face peel on `Z = {initWt1F 0}` (`k_hit ≠ 0`) with nonzero `mobiusDisc` on
`{singV 0 = 0}` yields `False`. -/
private theorem peel_kill_initWt1F0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P) {c₀ : K}
    (hbot : ∀ w : Vertex 4 → K, w bot4V = 0 → eval w (topAt c₀ P) = 0)
    (hA_sing0 : ∃ w : Vertex 4 → K, w (singV 0) = 0 ∧ eval w (pderiv top4V P) ≠ 0)
    (hA_U0_bot : ∃ b : InitialData 4 K, b (initWt1F 0) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0)
    (k_hit : Fin 5) (hk0 : k_hit ≠ 0)
    (m : Fin 4 → Fin 5) (hm_ne : ∀ r, m r ≠ k_hit) (hm_inj : Function.Injective m)
    (S : Fin 4 → InitialVertex 4)
    (hS_miss : ∀ r, (S r).1 k_hit = false) (hS_notZ : ∀ r, S r ≠ initWt1F 0)
    (hS_in : ∀ r, (S r).1 (m r) = false) (hS_tri : ∀ r s : Fin 4, r < s → (S r).1 (m s) = true)
    (hdisc_ne : ∀ r : Fin 4, m r ≠ 0 →
      ∃ w : Vertex 4 → K, w (singV 0) = 0 ∧ eval w (mobiusDisc P (Fin.removeNth (m r) (S r).1)) ≠ 0) :
    False := by
  classical
  have hMA := hC.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn P) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC.consistent i l
  have hA_top : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hB_top : (killVarBT top4V P).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V P
  have hA_ma : IsMultiAffine (pderiv top4V P) := fun v ↦ by
    by_cases hv : v = top4V
    · subst hv; rw [hA_top]; exact Nat.zero_le 1
    · exact (pderiv_degreeOf_le_bt top4V v P).trans (hMA v)
  have hB_ma : IsMultiAffine (killVarBT top4V P) := fun v ↦ (degreeOf_killVarBT_le top4V v P).trans (hMA v)
  have htop_ma : IsMultiAffine (topAt c₀ P) := fun v ↦ by
    unfold topAt
    exact (degreeOf_add_le v _ _).trans (max_le (hB_ma v)
      ((degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact hA_ma v)))
  have htop_top : (topAt c₀ P).degreeOf top4V = 0 := by
    unfold topAt
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le top4V _ _).trans (max_le (le_of_eq hB_top)
      ((degreeOf_mul_le top4V _ _).trans (by rw [degreeOf_C, zero_add, hA_top]))))
  -- Step 1: On `{b (initWt1F 0) = 0}`, `topAt c₀ P (U_{k_hit}) = 0` for all regular `b`!
  let sub0 : InitialVertex 4 → MvPolynomial (InitialVertex 4) K :=
    fun M ↦ if M = initWt1F 0 then 0 else X M
  have eval_sub0 (b : InitialData 4 K) (F : MvPolynomial (InitialVertex 4) K) :
      eval b (aeval sub0 F) = eval (update b (initWt1F 0) 0) F := by
    rw [eval_aeval_st]; refine congrArg (fun f ↦ eval f F) (funext fun M ↦ ?_); dsimp only [sub0]
    by_cases hM : M = initWt1F 0
    · subst hM; simp
    · simp [hM, update_of_ne hM]
  let G0 : MvPolynomial (InitialVertex 4) K :=
    aeval sub0 (clUpST P 0 (pderiv top4V P) * ∏ l : Fin 5, aeval (lowSubST (K := K) l) (pderiv top4V P))
  have hG0_ne : G0 ≠ 0 := by
    obtain ⟨b₁, hb₁_z, hb₁_reg, hb₁_A0⟩ := hA_U0_bot
    intro h0
    have he := congrArg (MvPolynomial.eval b₁) h0
    have hupd : update b₁ (initWt1F 0) 0 = b₁ := by rw [← hb₁_z, update_eq_self]
    rw [map_zero] at he; dsimp only [G0] at he
    rw [eval_sub0, hupd, map_mul, map_prod, eval_clUpST 0 hA_ma hA_top b₁ hb₁_reg] at he
    have hpr : (∏ l : Fin 5, eval b₁ (aeval (lowSubST (K := K) l) (pderiv top4V P))) =
        ∏ l : Fin 5, eval (lower4 b₁ l) (pderiv top4V P) :=
      Finset.prod_congr rfl fun l _ ↦ eval_lowSubST l b₁ _
    rw [hpr] at he
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hb₁_reg l) hb₁_A0)
      (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hb₁_reg l) he
  have hcl_kill : aeval sub0 (clUpST P k_hit (topAt c₀ P)) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG0_ne fun a ha ↦ ?_
    set b' := update a (initWt1F 0) 0
    dsimp only [G0] at ha; rw [eval_sub0, map_mul, map_prod] at ha
    have hreg : ∀ l : Fin 5, eval (lower4 b' l) (pderiv top4V P) ≠ 0 := fun l ↦ by
      have h1 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha) l (Finset.mem_univ l)
      rwa [eval_lowSubST] at h1
    have hA0 : eval (upLimB b' (lowVal P b') 0) (pderiv top4V P) ≠ 0 := by
      have h1 := left_ne_zero_of_mul ha
      rw [eval_clUpST 0 hA_ma hA_top b' hreg] at h1
      exact right_ne_zero_of_mul h1
    have hU0_top : eval (upLimB b' (lowVal P b') 0) (topAt c₀ P) = 0 := by
      refine hbot _ ?_
      unfold upLimB
      rw [dite_eq_left (wt_ins_true_lt4_st 0 bot4V (by decide))]
      have heq : (⟨Fin.insertNth (0 : Fin 5) true bot4V, wt_ins_true_lt4_st 0 bot4V (by decide)⟩ : InitialVertex 4) =
          initWt1F 0 := Subtype.ext ins_true_0_bot4V_eq_st
      rw [heq]; exact update_self _ _ _
    have hcr := upLimB_topAt_cross_eq hMA hcross b' hreg c₀ 0 k_hit
    rw [hU0_top, zero_mul] at hcr
    have hUk : eval (upLimB b' (lowVal P b') k_hit) (topAt c₀ P) = 0 :=
      (mul_eq_zero.mp hcr.symm).resolve_right hA0
    rw [eval_sub0, eval_clUpST k_hit htop_ma htop_top b' hreg, hUk, mul_zero]
  have hvan : ∀ b : InitialData 4 K, b (initWt1F 0) = 0 →
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) →
      eval (upLimB b (lowVal P b) k_hit) (topAt c₀ P) = 0 := fun b hbz hreg ↦ by
    have he := congrArg (MvPolynomial.eval b) hcl_kill
    have hupd : update b (initWt1F 0) 0 = b := by rw [← hbz, update_eq_self]
    rw [map_zero, eval_sub0, hupd, eval_clUpST k_hit htop_ma htop_top b hreg] at he
    exact (mul_eq_zero.mp he).resolve_left (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hreg l)
  -- Step 2: Apply `peel_four_lower_faces` to deduce `topAt c₀ P = 0`!
  have hlow_ne (l : Fin 5) {Q : MvPolynomial (Vertex 4) K} (hQtop : Q.degreeOf top4V = 0)
      (hQ : if l = 0 then Q ≠ 0 else ∃ w : Vertex 4 → K, w (singV 0) = 0 ∧ eval w Q ≠ 0) :
      aeval (R := K) sub0 (aeval (lowSubST (K := K) l) Q) ≠ 0 := by
    intro h0
    by_cases hl0 : l = 0
    · subst hl0; rw [if_pos rfl] at hQ
      obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hQ
      let b₀ : InitialData 4 K := fun M ↦ if M = initWt1F 0 then 0 else w₀ (Fin.removeNth 0 M.1)
      have he := congrArg (MvPolynomial.eval b₀) h0
      rw [map_zero, eval_sub0, eval_lowSubST] at he
      have harg : ∀ u : Vertex 4, u ≠ top4V → lower4 (update b₀ (initWt1F 0) 0) 0 u = w₀ u := fun u hu ↦ by
        have hlt := wt_ins_false_lt4_st 0 u hu
        unfold lower4 ext0; rw [dite_eq_left hlt]
        have hne : (⟨Fin.insertNth 0 false u, hlt⟩ : InitialVertex 4) ≠ initWt1F 0 := fun h1 ↦ by
          have hb := congrFun (congrArg Subtype.val h1) 0
          dsimp only at hb; rw [v5_ins_same_st] at hb; exact Bool.noConfusion hb
        rw [update_of_ne hne]; dsimp only [b₀]; rw [ite_eq_right hne, v5_rem_ins_st]
      change eval₂ (RingHom.id K) _ Q = 0 at he
      rw [eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hQtop harg] at he; exact hw₀ he
    · rw [if_neg hl0] at hQ
      obtain ⟨w₀, hw₀_s, hw₀⟩ := hQ
      let b₀ : InitialData 4 K := fun M ↦ if M = initWt1F 0 then 0 else w₀ (Fin.removeNth l M.1)
      have he := congrArg (MvPolynomial.eval b₀) h0
      rw [map_zero, eval_sub0, eval_lowSubST] at he
      have harg : ∀ u : Vertex 4, u ≠ top4V → lower4 (update b₀ (initWt1F 0) 0) l u = w₀ u := fun u hu ↦ by
        have hlt := wt_ins_false_lt4_st l u hu
        unfold lower4 ext0; rw [dite_eq_left hlt]
        by_cases hus : u = singV 0
        · subst hus
          have heq : (⟨Fin.insertNth l false (singV 0), hlt⟩ : InitialVertex 4) = initWt1F 0 :=
            Subtype.ext (ins_false_singV0_eq_initWt1F0 l hl0)
          rw [heq, update_self, hw₀_s]
        · have hne : (⟨Fin.insertNth l false u, hlt⟩ : InitialVertex 4) ≠ initWt1F 0 := fun h1 ↦ hus (by
            have h2 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth l x.1) h1
            simpa [v5_rem_ins_st, rem_initWt1F0_of_ne l hl0] using h2)
          rw [update_of_ne hne]; dsimp only [b₀]; rw [ite_eq_right hne, v5_rem_ins_st]
      change eval₂ (RingHom.id K) _ Q = 0 at he
      rw [eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hQtop harg] at he; exact hw₀ he
  have hA_ne : pderiv top4V P ≠ 0 := fun h0 ↦ by
    obtain ⟨w₀, _, hw₀⟩ := hA_sing0; rw [h0, map_zero] at hw₀; exact hw₀ rfl
  have hT_zero : topAt c₀ P = 0 := by
    refine peel_four_lower_faces hMA htop_ma htop_top k_hit {initWt1F 0}
      (fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact initWt1F_0_false_of_ne k_hit hk0)
      m hm_ne hm_inj S hS_miss (fun r hr ↦ hS_notZ r (Finset.mem_singleton.mp hr)) hS_in hS_tri
      (fun r ↦ ?_) (fun b hbZ hreg ↦ hvan b (hbZ _ (Finset.mem_singleton_self _)) hreg)
    have hP_ne : (∏ l : Fin 5, aeval (R := K) sub0 (aeval (lowSubST (K := K) l) (pderiv top4V P))) *
        aeval (R := K) sub0 (aeval (lowSubST (K := K) (m r)) (mobiusDisc P (Fin.removeNth (m r) (S r).1))) ≠ 0 := by
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦
        hlow_ne l hA_top (by split_ifs; exact hA_ne; exact hA_sing0))
        (hlow_ne (m r) (mobiusDisc_deg_top_zero hMA _) ?_)
      split_ifs with hmr0
      · exact mobiusDisc_ne_zero_of_allDegCandidate hC (rem_ne_top4V_of_in (m r) (S r) (hS_in r))
      · exact hdisc_ne r hmr0
    obtain ⟨b₀, hb₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_ne
    rw [map_mul, map_prod] at hb₀
    refine ⟨update b₀ (initWt1F 0) 0, fun z hz ↦ by rw [Finset.mem_singleton.mp hz, update_self], fun l ↦ ?_, ?_⟩
    · have h1 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hb₀) l (Finset.mem_univ l)
      rwa [eval_sub0, eval_lowSubST] at h1
    · have h1 := right_ne_zero_of_mul hb₀
      rwa [eval_sub0, eval_lowSubST] at h1
  -- Step 3: `topAt c₀ P = 0` forces `mobiusDisc P bot4V = 0`, contradicting `mobiusDisc_ne_zero_of_allDegCandidate`!
  have hB_eq : killVarBT top4V P = -(C c₀ * pderiv top4V P) := by
    unfold topAt at hT_zero; exact eq_neg_of_add_eq_zero_left hT_zero
  have hW_zero : mobiusDisc P bot4V = 0 := by
    unfold mobiusDisc
    rw [hB_eq, map_neg, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    ring
  exact mobiusDisc_ne_zero_of_allDegCandidate hC (v := bot4V) (by decide) hW_zero

/-- Unconditional `mobiusDisc` vanishing on `{singV 0 = 0}` for `lagW3 1, lagW3 3, w2VF 1 2`
from `X bot4V ∣ topAt c₀ P` alone! -/
private theorem wron_sing0_uncond_of_div_bot4V [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P) {c₀ : K}
    (hbot : ∀ w : Vertex 4 → K, w bot4V = 0 → eval w (topAt c₀ P) = 0)
    (hA_sing0 : ∃ w : Vertex 4 → K, w (singV 0) = 0 ∧ eval w (pderiv top4V P) ≠ 0)
    (hA_U0_bot : ∃ b : InitialData 4 K, b (initWt1F 0) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0) :
    (∀ w : Vertex 4 → K, w (singV 0) = 0 → eval w (mobiusDisc P (lagW3 1)) = 0) ∧
    (∀ w : Vertex 4 → K, w (singV 0) = 0 → eval w (mobiusDisc P (lagW3 3)) = 0) ∧
    (∀ w : Vertex 4 → K, w (singV 0) = 0 → eval w (mobiusDisc P (w2VF 1 2)) = 0) := by
  refine ⟨fun w hw ↦ by_contra fun hne ↦ ?_, fun w hw ↦ by_contra fun hne ↦ ?_,
    fun w hw ↦ by_contra fun hne ↦ ?_⟩
  · exact peel_kill_initWt1F0 hC hbot hA_sing0 hA_U0_bot 1 (by decide) ![0, 2, 3, 4]
      (by decide) (by decide) ![edge5F 0 1, edge5F 1 2, edge5F 1 3, edge5F 1 4]
      (by decide) (by decide) (by decide) (by decide) fun r hr ↦ by
        fin_cases r
        · exact absurd rfl hr
        · exact ⟨w, hw, by simpa [show Fin.removeNth (2 : Fin 5) (edge5F 1 2).1 = lagW3 1 by decide] using hne⟩
        · exact ⟨w, hw, by simpa [show Fin.removeNth (3 : Fin 5) (edge5F 1 3).1 = lagW3 1 by decide] using hne⟩
        · exact ⟨w, hw, by simpa [show Fin.removeNth (4 : Fin 5) (edge5F 1 4).1 = lagW3 1 by decide] using hne⟩
  · exact peel_kill_initWt1F0 hC hbot hA_sing0 hA_U0_bot 4 (by decide) ![0, 1, 2, 3]
      (by decide) (by decide) ![edge5F 0 4, edge5F 1 4, edge5F 2 4, edge5F 3 4]
      (by decide) (by decide) (by decide) (by decide) fun r hr ↦ by
        fin_cases r
        · exact absurd rfl hr
        · exact ⟨w, hw, by simpa [show Fin.removeNth (1 : Fin 5) (edge5F 1 4).1 = lagW3 3 by decide] using hne⟩
        · exact ⟨w, hw, by simpa [show Fin.removeNth (2 : Fin 5) (edge5F 2 4).1 = lagW3 3 by decide] using hne⟩
        · exact ⟨w, hw, by simpa [show Fin.removeNth (3 : Fin 5) (edge5F 3 4).1 = lagW3 3 by decide] using hne⟩
  · exact peel_kill_initWt1F0 hC hbot hA_sing0 hA_U0_bot 4 (by decide) ![0, 1, 2, 3]
      (by decide) (by decide) ![edge5F 0 4, initWt2F 2 3, initWt2F 1 3, initWt2F 1 2]
      (by decide) (by decide) (by decide) (by decide) fun r hr ↦ by
        fin_cases r
        · exact absurd rfl hr
        · exact ⟨w, hw, by simpa [show Fin.removeNth (1 : Fin 5) (initWt2F 2 3).1 = w2VF 1 2 by decide] using hne⟩
        · exact ⟨w, hw, by simpa [show Fin.removeNth (2 : Fin 5) (initWt2F 1 3).1 = w2VF 1 2 by decide] using hne⟩
        · exact ⟨w, hw, by simpa [show Fin.removeNth (3 : Fin 5) (initWt2F 1 2).1 = w2VF 1 2 by decide] using hne⟩

/-- If `mobiusDisc P (lagW3 2)` is nonzero on `{singV 0 = 0}`, then `peel_kill_initWt1F0` at
`k_hit = 2` and `k_hit = 3` kills ALL 8 vertices
`{bot4V, singV 1, singV 2, singV 3, w2VF 0 1, w2VF 0 2, w2VF 0 3, w2VF 2 3}` on `{singV 0 = 0}`! -/
private theorem wron_sing0_eight_of_Wlag2_ne [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P) {c₀ : K}
    (hbot : ∀ w : Vertex 4 → K, w bot4V = 0 → eval w (topAt c₀ P) = 0)
    (hA_sing0 : ∃ w : Vertex 4 → K, w (singV 0) = 0 ∧ eval w (pderiv top4V P) ≠ 0)
    (hA_U0_bot : ∃ b : InitialData 4 K, b (initWt1F 0) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0)
    (hW2 : ∃ w : Vertex 4 → K, w (singV 0) = 0 ∧ eval w (mobiusDisc P (lagW3 2)) ≠ 0) :
    ∀ v : Vertex 4,
      (v = bot4V ∨ v = singV 1 ∨ v = singV 2 ∨ v = singV 3 ∨
       v = w2VF 0 1 ∨ v = w2VF 0 2 ∨ v = w2VF 0 3 ∨ v = w2VF 2 3) →
      ∀ w : Vertex 4 → K, w (singV 0) = 0 → eval w (mobiusDisc P v) = 0 := by
  obtain ⟨w2, hw2_0, hw2_ne⟩ := hW2
  have hk2 (S3 : InitialVertex 4) (hS3_2 : S3.1 2 = false) (hS3_1 : S3.1 1 = false)
      (hS3_Z : S3 ≠ initWt1F 0) :
      ∀ w : Vertex 4 → K, w (singV 0) = 0 → eval w (mobiusDisc P (Fin.removeNth 1 S3.1)) = 0 := by
    intro w hw; by_contra hne
    exact peel_kill_initWt1F0 hC hbot hA_sing0 hA_U0_bot 2 (by decide) ![0, 3, 4, 1]
      (by decide) (by decide) ![edge5F 0 2, edge5F 2 3, edge5F 2 4, S3]
      (fun r ↦ by
        fin_cases r
        · exact show (edge5F 0 2).1 2 = false by decide
        · exact show (edge5F 2 3).1 2 = false by decide
        · exact show (edge5F 2 4).1 2 = false by decide
        · exact hS3_2)
      (fun r ↦ by
        fin_cases r
        · exact show edge5F 0 2 ≠ initWt1F 0 by decide
        · exact show edge5F 2 3 ≠ initWt1F 0 by decide
        · exact show edge5F 2 4 ≠ initWt1F 0 by decide
        · exact hS3_Z)
      (fun r ↦ by
        fin_cases r
        · exact show (edge5F 0 2).1 0 = false by decide
        · exact show (edge5F 2 3).1 3 = false by decide
        · exact show (edge5F 2 4).1 4 = false by decide
        · exact hS3_1)
      (fun r s hrs ↦ by
        fin_cases r <;> fin_cases s
        all_goals first
          | exact absurd hrs (by decide)
          | exact show (edge5F 0 2).1 3 = true by decide
          | exact show (edge5F 0 2).1 4 = true by decide
          | exact show (edge5F 0 2).1 1 = true by decide
          | exact show (edge5F 2 3).1 4 = true by decide
          | exact show (edge5F 2 3).1 1 = true by decide
          | exact show (edge5F 2 4).1 1 = true by decide)
      fun r hr ↦ by
        fin_cases r
        · exact absurd rfl hr
        · exact ⟨w2, hw2_0, by simpa [show Fin.removeNth (3 : Fin 5) (edge5F 2 3).1 = lagW3 2 by decide] using hw2_ne⟩
        · exact ⟨w2, hw2_0, by simpa [show Fin.removeNth (4 : Fin 5) (edge5F 2 4).1 = lagW3 2 by decide] using hw2_ne⟩
        · exact ⟨w, hw, hne⟩
  have hk3 (S3 : InitialVertex 4) (hS3_3 : S3.1 3 = false) (hS3_4 : S3.1 4 = false)
      (hS3_Z : S3 ≠ initWt1F 0) :
      ∀ w : Vertex 4 → K, w (singV 0) = 0 → eval w (mobiusDisc P (Fin.removeNth 4 S3.1)) = 0 := by
    intro w hw; by_contra hne
    exact peel_kill_initWt1F0 hC hbot hA_sing0 hA_U0_bot 3 (by decide) ![0, 1, 2, 4]
      (by decide) (by decide) ![edge5F 0 3, edge5F 1 3, edge5F 2 3, S3]
      (fun r ↦ by
        fin_cases r
        · exact show (edge5F 0 3).1 3 = false by decide
        · exact show (edge5F 1 3).1 3 = false by decide
        · exact show (edge5F 2 3).1 3 = false by decide
        · exact hS3_3)
      (fun r ↦ by
        fin_cases r
        · exact show edge5F 0 3 ≠ initWt1F 0 by decide
        · exact show edge5F 1 3 ≠ initWt1F 0 by decide
        · exact show edge5F 2 3 ≠ initWt1F 0 by decide
        · exact hS3_Z)
      (fun r ↦ by
        fin_cases r
        · exact show (edge5F 0 3).1 0 = false by decide
        · exact show (edge5F 1 3).1 1 = false by decide
        · exact show (edge5F 2 3).1 2 = false by decide
        · exact hS3_4)
      (fun r s hrs ↦ by
        fin_cases r <;> fin_cases s
        all_goals first
          | exact absurd hrs (by decide)
          | exact show (edge5F 0 3).1 1 = true by decide
          | exact show (edge5F 0 3).1 2 = true by decide
          | exact show (edge5F 0 3).1 4 = true by decide
          | exact show (edge5F 1 3).1 2 = true by decide
          | exact show (edge5F 1 3).1 4 = true by decide
          | exact show (edge5F 2 3).1 4 = true by decide)
      fun r hr ↦ by
        fin_cases r
        · exact absurd rfl hr
        · exact ⟨w2, hw2_0, by simpa [show Fin.removeNth (1 : Fin 5) (edge5F 1 3).1 = lagW3 2 by decide] using hw2_ne⟩
        · exact ⟨w2, hw2_0, by simpa [show Fin.removeNth (2 : Fin 5) (edge5F 2 3).1 = lagW3 2 by decide] using hw2_ne⟩
        · exact ⟨w, hw, hne⟩
  intro v hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [show Fin.removeNth (1 : Fin 5) bot5VT.1 = bot4V by decide] using
      hk2 bot5VT (by decide) (by decide) (by decide)
  · simpa [show Fin.removeNth (4 : Fin 5) (initWt1F 1).1 = singV 1 by decide] using
      hk3 (initWt1F 1) (by decide) (by decide) (by decide)
  · simpa [show Fin.removeNth (1 : Fin 5) (initWt1F 3).1 = singV 2 by decide] using
      hk2 (initWt1F 3) (by decide) (by decide) (by decide)
  · simpa [show Fin.removeNth (1 : Fin 5) (initWt1F 4).1 = singV 3 by decide] using
      hk2 (initWt1F 4) (by decide) (by decide) (by decide)
  · simpa [show Fin.removeNth (4 : Fin 5) (initWt2F 0 1).1 = w2VF 0 1 by decide] using
      hk3 (initWt2F 0 1) (by decide) (by decide) (by decide)
  · simpa [show Fin.removeNth (1 : Fin 5) (initWt2F 0 3).1 = w2VF 0 2 by decide] using
      hk2 (initWt2F 0 3) (by decide) (by decide) (by decide)
  · simpa [show Fin.removeNth (1 : Fin 5) (initWt2F 0 4).1 = w2VF 0 3 by decide] using
      hk2 (initWt2F 0 4) (by decide) (by decide) (by decide)
  · simpa [show Fin.removeNth (1 : Fin 5) (initWt2F 3 4).1 = w2VF 2 3 by decide] using
      hk2 (initWt2F 3 4) (by decide) (by decide) (by decide)

/-! ### 3. Coprime-Factor Variable Killers on `{singV 0 = 0}` -/

/-- Convert vanishing of `mobiusDisc P v` on `{singV 0 = 0}` into `a_s.degreeOf v = 0 ∧ b_s.degreeOf v = 0`
for coprime factors `killVarBT (singV 0) A = g_s * a_s`, `killVarBT (singV 0) B = g_s * b_s`. -/
private theorem deg_zero_of_mobiusDisc_sing0_zero [Infinite K]
    {P g_s a_s b_s : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hgs_ne : g_s ≠ 0) (has_ne : a_s ≠ 0)
    (hAs_fac : killVarBT (singV 0) (pderiv top4V P) = g_s * a_s)
    (hBs_fac : killVarBT (singV 0) (killVarBT top4V P) = g_s * b_s)
    (hab_cop : ∀ q : MvPolynomial (Vertex 4) K, q ∣ a_s → q ∣ b_s → IsUnit q)
    (has_deg : ∀ u, a_s.degreeOf u ≤ 1) (hbs_deg : ∀ u, b_s.degreeOf u ≤ 1)
    {v : Vertex 4} (hv_s0 : v ≠ singV 0)
    (hdead : ∀ w : Vertex 4 → K, w (singV 0) = 0 → eval w (mobiusDisc P v) = 0) :
    a_s.degreeOf v = 0 ∧ b_s.degreeOf v = 0 := by
  have hA_ma : IsMultiAffine (pderiv top4V P) := fun u ↦ by
    by_cases hu : u = top4V
    · subst hu; rw [degreeOf_pderiv_self_eq_zero_bt (hMA top4V)]; exact Nat.zero_le 1
    · exact (pderiv_degreeOf_le_bt top4V u P).trans (hMA u)
  have hB_ma : IsMultiAffine (killVarBT top4V P) := fun u ↦ (degreeOf_killVarBT_le top4V u P).trans (hMA u)
  have hpd_kill (Q : MvPolynomial (Vertex 4) K) (hQma : IsMultiAffine Q) :
      pderiv v (killVarBT (singV 0) Q) = killVarBT (singV 0) (pderiv v Q) := by
    refine MvPolynomial.funext fun w ↦ ?_
    have h1 := eval_update_of_degreeOf_le_one (hQma v) (update w (singV 0) 0) (w v + 1)
    have h0 := eval_update_of_degreeOf_le_one (hQma v) (update w (singV 0) 0) (w v)
    have h1' := eval_update_of_degreeOf_le_one ((degreeOf_killVarBT_le (singV 0) v Q).trans (hQma v)) w (w v + 1)
    have h0' := eval_update_of_degreeOf_le_one ((degreeOf_killVarBT_le (singV 0) v Q).trans (hQma v)) w (w v)
    rw [eval_killVarBT, eval_killVarBT, update_comm hv_s0, update_comm hv_s0] at h1' h0'
    rw [eval_killVarBT]
    have hws : update (update w (singV 0) 0) v (w v) = update w (singV 0) 0 := by
      rw [← update_of_ne hv_s0 (0 : K) w, update_eq_self]
    rw [hws] at h0; rw [hws] at h0'
    linear_combination (h1 - h0) - (h1' - h0')
  have hW_zero : pderiv v (killVarBT (singV 0) (killVarBT top4V P)) * killVarBT (singV 0) (pderiv top4V P) -
      killVarBT (singV 0) (killVarBT top4V P) * pderiv v (killVarBT (singV 0) (pderiv top4V P)) = 0 := by
    rw [hpd_kill _ hB_ma, hpd_kill _ hA_ma]
    refine MvPolynomial.funext fun w ↦ ?_
    have hd := hdead (update w (singV 0) 0) (update_self _ _ _)
    rw [mobiusDisc, map_sub, map_mul, map_mul] at hd
    rw [map_zero, map_sub, map_mul, map_mul]
    simpa only [eval_killVarBT] using hd
  rw [hAs_fac, hBs_fac, Derivation.leibniz, Derivation.leibniz] at hW_zero
  have hfac : g_s * g_s * (pderiv v b_s * a_s - b_s * pderiv v a_s) = 0 := by
    simp only [smul_eq_mul] at hW_zero
    linear_combination hW_zero
  have hwr : pderiv v b_s * a_s - b_s * pderiv v a_s = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hgs_ne hgs_ne)
  exact coprime_indep_var_of_wron_zero_st has_ne hab_cop (has_deg v) (hbs_deg v) hwr

/-- Evaluate `a_s, b_s` on `U_0` vs `U_j` whenever both have `singV 0 = 0` and nonzero `A(U_0), A(U_j)`. -/
private theorem cross_as_bs_of_U0j [Infinite K] {P g_s a_s b_s : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P)
    (hAs_fac : killVarBT (singV 0) (pderiv top4V P) = g_s * a_s)
    (hBs_fac : killVarBT (singV 0) (killVarBT top4V P) = g_s * b_s)
    {b : InitialData 4 K} {j : Fin 5}
    (hreg : ∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0)
    (h0s : upLimB b (lowVal P b) 0 (singV 0) = 0)
    (hjs : upLimB b (lowVal P b) j (singV 0) = 0)
    (hA0 : eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0)
    (hAj : eval (upLimB b (lowVal P b) j) (pderiv top4V P) ≠ 0) :
    eval (upLimB b (lowVal P b) 0) b_s * eval (upLimB b (lowVal P b) j) a_s =
      eval (upLimB b (lowVal P b) j) b_s * eval (upLimB b (lowVal P b) 0) a_s := by
  have hcross := upLimB_topAt_cross_eq hC.multiAffine
    (fun i l ↦ crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hC.multiAffine) hC.consistent i l)
    b hreg 0 0 j
  simp only [topAt, map_zero, zero_mul, add_zero] at hcross
  have hfac_eval (u : Vertex 4 → K) (hus : u (singV 0) = 0) :
      eval u (pderiv top4V P) = eval u g_s * eval u a_s ∧
      eval u (killVarBT top4V P) = eval u g_s * eval u b_s := by
    have hupd : update u (singV 0) 0 = u := by rw [← hus, update_eq_self]
    constructor
    · rw [← map_mul, ← hAs_fac, eval_killVarBT, hupd]
    · rw [← map_mul, ← hBs_fac]
      conv_rhs => rw [eval_killVarBT, hupd]
  obtain ⟨hA0_f, hB0_f⟩ := hfac_eval _ h0s
  obtain ⟨hAj_f, hBj_f⟩ := hfac_eval _ hjs
  have hg0 : eval (upLimB b (lowVal P b) 0) g_s ≠ 0 := left_ne_zero_of_mul (hA0_f ▸ hA0)
  have hgj : eval (upLimB b (lowVal P b) j) g_s ≠ 0 := left_ne_zero_of_mul (hAj_f ▸ hAj)
  rw [hA0_f, hB0_f, hAj_f, hBj_f] at hcross
  have hmul : (eval (upLimB b (lowVal P b) 0) g_s * eval (upLimB b (lowVal P b) j) g_s) *
      (eval (upLimB b (lowVal P b) 0) b_s * eval (upLimB b (lowVal P b) j) a_s -
       eval (upLimB b (lowVal P b) j) b_s * eval (upLimB b (lowVal P b) 0) a_s) = 0 := by
    linear_combination hcross
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hg0 hgj))

set_option maxHeartbeats 600000 in
/-- **Reusable Direct-Variable Killer (`U_0` vs `U_j`):**
When all 4 `lagW3 0..3` are already dead in `a_s, b_s`, if `Z ⊆ InitialVertex 4` forces
`U_0(singV 0) = U_j(singV 0) = 0` with a regular witness `hU0j`, `v : Vertex 4` has `weight v ≤ 2`,
its lift `p₂ = ⟨Fin.insertNth 0 true v, _⟩` satisfies `p₂ ∉ Z` and `p₂.1 j = false`, and every
`z ∈ Z` with `z.1 0 = true` already has `Fin.removeNth 0 z.1` dead in `a_s, b_s`, then
`a_s.degreeOf v = 0 ∧ b_s.degreeOf v = 0`! -/
private theorem kill_direct_var_of_U_cross [Infinite K]
    {P g_s a_s b_s : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P) (has_ne : a_s ≠ 0)
    (hAs_fac : killVarBT (singV 0) (pderiv top4V P) = g_s * a_s)
    (hBs_fac : killVarBT (singV 0) (killVarBT top4V P) = g_s * b_s)
    (hab_cop : ∀ q : MvPolynomial (Vertex 4) K, q ∣ a_s → q ∣ b_s → IsUnit q)
    (has_deg : ∀ u, a_s.degreeOf u ≤ 1) (hbs_deg : ∀ u, b_s.degreeOf u ≤ 1)
    (hdead_top : a_s.degreeOf top4V = 0 ∧ b_s.degreeOf top4V = 0)
    (hdead_w3 : ∀ q : Fin 4, a_s.degreeOf (lagW3 q) = 0 ∧ b_s.degreeOf (lagW3 q) = 0)
    (Z : Finset (InitialVertex 4)) (j : Fin 5)
    (hZ_0s : ∀ b : InitialData 4 K, (∀ z ∈ Z, b z = 0) → upLimB b (lowVal P b) 0 (singV 0) = 0)
    (hZ_js : ∀ b : InitialData 4 K, (∀ z ∈ Z, b z = 0) → upLimB b (lowVal P b) j (singV 0) = 0)
    (hU0j : ∃ b : InitialData 4 K, (∀ z ∈ Z, b z = 0) ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) j) (pderiv top4V P) ≠ 0)
    (v : Vertex 4) (hv_le2 : Cube.weight v ≤ 2)
    (hv_notZ : (⟨Fin.insertNth 0 true v, wt_ins_true_lt4_st 0 v hv_le2⟩ : InitialVertex 4) ∉ Z)
    (hv_miss_j : (Fin.insertNth (0 : Fin 5) true v : Vertex 5) j = false)
    (hZ_dead : ∀ z ∈ Z, z.1 0 = true →
      a_s.degreeOf (Fin.removeNth 0 z.1) = 0 ∧ b_s.degreeOf (Fin.removeNth 0 z.1) = 0) :
    a_s.degreeOf v = 0 ∧ b_s.degreeOf v = 0 := by
  classical
  have hMA := hC.multiAffine
  have hA_top : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hA_ma : IsMultiAffine (pderiv top4V P) := fun u ↦ by
    by_cases hu : u = top4V
    · subst hu; rw [hA_top]; exact Nat.zero_le 1
    · exact (pderiv_degreeOf_le_bt top4V u P).trans (hMA u)
  let p₂ : InitialVertex 4 := ⟨Fin.insertNth 0 true v, wt_ins_true_lt4_st 0 v hv_le2⟩
  let subZ : InitialVertex 4 → MvPolynomial (InitialVertex 4) K := fun M ↦ if M ∈ Z then 0 else X M
  let zeroZ (b : InitialData 4 K) : InitialData 4 K := fun M ↦ if M ∈ Z then 0 else b M
  have eval_subZ (b : InitialData 4 K) (F : MvPolynomial (InitialVertex 4) K) :
      eval b (aeval subZ F) = eval (zeroZ b) F := by
    rw [eval_aeval_st]; refine congrArg (fun f ↦ eval f F) (funext fun M ↦ ?_)
    dsimp only [subZ, zeroZ]; by_cases hM : M ∈ Z <;> simp [hM]
  have zeroZ_mem (b : InitialData 4 K) : ∀ z ∈ Z, zeroZ b z = 0 := fun z hz ↦ by
    dsimp only [zeroZ]; simp [hz]
  have zeroZ_idem (b : InitialData 4 K) : zeroZ (zeroZ b) = zeroZ b := funext fun M ↦ by
    dsimp only [zeroZ]; by_cases hM : M ∈ Z <;> simp [hM]
  have zeroZ_eq_self (b : InitialData 4 K) (hb : ∀ z ∈ Z, b z = 0) : zeroZ b = b := funext fun M ↦ by
    dsimp only [zeroZ]; by_cases hM : M ∈ Z
    · simp [hM, hb M hM]
    · simp [hM]
  let GZ : MvPolynomial (InitialVertex 4) K :=
    aeval subZ ((∏ l : Fin 5, aeval (lowSubST (K := K) l) (pderiv top4V P)) *
      clUpST P 0 (pderiv top4V P) * clUpST P j (pderiv top4V P))
  have hGZ_ne : GZ ≠ 0 := by
    obtain ⟨b₁, hb₁_Z, hb₁_reg, hb₁_A0, hb₁_Aj⟩ := hU0j
    intro h0
    have he := congrArg (MvPolynomial.eval b₁) h0
    rw [map_zero] at he; dsimp only [GZ] at he
    rw [eval_subZ, zeroZ_eq_self b₁ hb₁_Z, map_mul, map_mul, map_prod,
      eval_clUpST 0 hA_ma hA_top b₁ hb₁_reg, eval_clUpST j hA_ma hA_top b₁ hb₁_reg] at he
    have hpr : (∏ l : Fin 5, eval b₁ (aeval (lowSubST (K := K) l) (pderiv top4V P))) =
        ∏ l : Fin 5, eval (lower4 b₁ l) (pderiv top4V P) :=
      Finset.prod_congr rfl fun l _ ↦ eval_lowSubST l b₁ _
    rw [hpr] at he
    exact mul_ne_zero
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hb₁_reg l)
        (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hb₁_reg l) hb₁_A0))
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hb₁_reg l) hb₁_Aj) he
  refine coprime_indep_var_of_wron_zero_st has_ne hab_cop (has_deg v) (hbs_deg v) ?_
  set Wv := pderiv v b_s * a_s - b_s * pderiv v a_s
  have hcongr_le2 (Q : MvPolynomial (Vertex 4) K) (hQt : Q.degreeOf top4V = 0)
      (hQw3 : ∀ q : Fin 4, Q.degreeOf (lagW3 q) = 0) {f g : Vertex 4 → K}
      (hfg : ∀ u : Vertex 4, Cube.weight u ≤ 2 → f u = g u) : eval f Q = eval g Q := by
    refine eval_eq_of_deg_zero_outside_st (S := fun u ↦ Cube.weight u ≤ 2) (fun u hu ↦ ?_) hfg
    have hle := Cube.CountingCompletion.weight_le u
    have hc : Cube.weight u = 3 ∨ Cube.weight u = 4 := by omega
    rcases hc with h3 | h4
    · rw [eq_lagW3_of_wt3_st u h3]; exact hQw3 _
    · rw [eq_top4V_of_wt4_st u h4]; exact hQt
  have hWv_deg0 (u : Vertex 4) (hu : a_s.degreeOf u = 0 ∧ b_s.degreeOf u = 0) : Wv.degreeOf u = 0 := by
    dsimp only [Wv]
    refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le u _ _).trans (max_le ?_ ?_))
    · exact (degreeOf_mul_le u _ _).trans (by rw [hu.1, add_zero]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hu.2))
    · exact (degreeOf_mul_le u _ _).trans (by rw [hu.2, zero_add]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hu.1))
  -- Show `eval (U_0 (zeroZ b)) Wv = 0` for all `b` with `eval b GZ ≠ 0`!
  have hWv_at_U0 (b : InitialData 4 K) (hbG : eval b GZ ≠ 0) :
      eval (upLimB (zeroZ b) (lowVal P (zeroZ b)) 0) Wv = 0 := by
    set b' := zeroZ b
    have hb'_reg (l : Fin 5) : eval (lower4 b' l) (pderiv top4V P) ≠ 0 := by
      have h1 := hbG; dsimp only [GZ] at h1; rw [eval_subZ, map_mul, map_mul, map_prod] at h1
      have h2 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul h1)) l (Finset.mem_univ l)
      rwa [eval_lowSubST] at h2
    have hb'_A0 : eval (upLimB b' (lowVal P b') 0) (pderiv top4V P) ≠ 0 := by
      have h1 := hbG; dsimp only [GZ] at h1; rw [eval_subZ, map_mul, map_mul] at h1
      have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
      rw [eval_clUpST 0 hA_ma hA_top b' hb'_reg] at h2; exact right_ne_zero_of_mul h2
    have hb'_Aj : eval (upLimB b' (lowVal P b') j) (pderiv top4V P) ≠ 0 := by
      have h1 := hbG; dsimp only [GZ] at h1; rw [eval_subZ, map_mul, map_mul] at h1
      have h2 := right_ne_zero_of_mul h1
      rw [eval_clUpST j hA_ma hA_top b' hb'_reg] at h2; exact right_ne_zero_of_mul h2
    have haj_ne : eval (upLimB b' (lowVal P b') j) a_s ≠ 0 := by
      have hupd : update (upLimB b' (lowVal P b') j) (singV 0) 0 = upLimB b' (lowVal P b') j := by
        rw [← hZ_js b' (zeroZ_mem b), update_eq_self]
      have h1 : eval (upLimB b' (lowVal P b') j) (pderiv top4V P) =
          eval (upLimB b' (lowVal P b') j) g_s * eval (upLimB b' (lowVal P b') j) a_s := by
        rw [← map_mul, ← hAs_fac, eval_killVarBT, hupd]
      exact right_ne_zero_of_mul (h1 ▸ hb'_Aj)
    let qG : Polynomial K := aeval (R := K) (fun M ↦ if M = p₂ then Polynomial.X else Polynomial.C (b' M)) GZ
    have hev_qG (t : K) : qG.eval t = eval (update b' p₂ t) GZ := by
      dsimp only [qG]; generalize GZ = Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p M hp =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, hp, eval_X]
        by_cases hM : M = p₂
        · subst hM; simp
        · simp [hM, update_of_ne hM]
    have hqG_ne : qG ≠ 0 := fun h0 ↦ hbG (by
      have he := congrArg (Polynomial.eval (b' p₂)) h0
      rw [Polynomial.eval_zero, hev_qG, update_eq_self] at he
      dsimp only [GZ] at he ⊢
      rw [eval_subZ] at he; rw [eval_subZ]; rwa [zeroZ_idem] at he)
    obtain ⟨t, ht_not⟩ := Infinite.exists_notMem_finset (insert (b' p₂) qG.roots.toFinset)
    have ht_ne : t ≠ b' p₂ := fun h1 ↦ ht_not (h1 ▸ Finset.mem_insert_self _ _)
    have htG : eval (update b' p₂ t) GZ ≠ 0 := fun h0 ↦
      ht_not (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hqG_ne).mpr (by rw [Polynomial.IsRoot, hev_qG]; exact h0))))
    set bt := update b' p₂ t
    have hbt_Z : ∀ z ∈ Z, bt z = 0 := fun z hz ↦ by
      dsimp only [bt]
      have hne : z ≠ p₂ := fun h ↦ hv_notZ (by
        have hsub : (⟨Fin.insertNth 0 true v, wt_ins_true_lt4_st 0 v hv_le2⟩ : InitialVertex 4) = z := h.symm
        exact hsub.symm ▸ hz)
      rw [update_of_ne hne]; exact zeroZ_mem b z hz
    have hbt_reg (l : Fin 5) : eval (lower4 bt l) (pderiv top4V P) ≠ 0 := by
      have h1 := htG; dsimp only [GZ] at h1; rw [eval_subZ, zeroZ_eq_self bt hbt_Z, map_mul, map_mul, map_prod] at h1
      have h2 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul h1)) l (Finset.mem_univ l)
      rwa [eval_lowSubST] at h2
    have hbt_A0 : eval (upLimB bt (lowVal P bt) 0) (pderiv top4V P) ≠ 0 := by
      have h1 := htG; dsimp only [GZ] at h1; rw [eval_subZ, zeroZ_eq_self bt hbt_Z, map_mul, map_mul] at h1
      have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
      rw [eval_clUpST 0 hA_ma hA_top bt hbt_reg] at h2; exact right_ne_zero_of_mul h2
    have hbt_Aj : eval (upLimB bt (lowVal P bt) j) (pderiv top4V P) ≠ 0 := by
      have h1 := htG; dsimp only [GZ] at h1; rw [eval_subZ, zeroZ_eq_self bt hbt_Z, map_mul, map_mul] at h1
      have h2 := right_ne_zero_of_mul h1
      rw [eval_clUpST j hA_ma hA_top bt hbt_reg] at h2; exact right_ne_zero_of_mul h2
    have hc0 := cross_as_bs_of_U0j hC hAs_fac hBs_fac hb'_reg (hZ_0s b' (zeroZ_mem b)) (hZ_js b' (zeroZ_mem b)) hb'_A0 hb'_Aj
    have hct := cross_as_bs_of_U0j hC hAs_fac hBs_fac hbt_reg (hZ_0s bt hbt_Z) (hZ_js bt hbt_Z) hbt_A0 hbt_Aj
    have hUj_eq (u : Vertex 4) (hu : Cube.weight u ≤ 2) :
        upLimB bt (lowVal P bt) j u = upLimB b' (lowVal P b') j u := by
      unfold upLimB; rw [dite_eq_left (wt_ins_true_lt4_st j u hu), dite_eq_left (wt_ins_true_lt4_st j u hu)]
      dsimp only [bt]
      refine update_of_ne (fun h1 ↦ ?_) t b'
      have hb := congrFun (congrArg Subtype.val h1) j
      dsimp only [p₂] at hb; rw [v5_ins_same_st, hv_miss_j] at hb; exact Bool.noConfusion hb
    have hU0_eq (u : Vertex 4) (hu : Cube.weight u ≤ 2) :
        upLimB bt (lowVal P bt) 0 u = update (upLimB b' (lowVal P b') 0) v t u := by
      by_cases huv : u = v
      · subst huv; rw [update_self]; unfold upLimB; dsimp only [bt]
        rw [dite_eq_left (wt_ins_true_lt4_st 0 u hu)]; exact update_self _ _ _
      · rw [update_of_ne huv]; unfold upLimB
        rw [dite_eq_left (wt_ins_true_lt4_st 0 u hu), dite_eq_left (wt_ins_true_lt4_st 0 u hu)]
        dsimp only [bt]
        refine update_of_ne (fun h1 ↦ huv ?_) t b'
        have h2 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth 0 x.1) h1
        simpa [p₂, v5_rem_ins_st] using h2
    rw [hcongr_le2 a_s hdead_top.1 (fun q ↦ (hdead_w3 q).1) hUj_eq,
      hcongr_le2 b_s hdead_top.2 (fun q ↦ (hdead_w3 q).2) hUj_eq,
      hcongr_le2 a_s hdead_top.1 (fun q ↦ (hdead_w3 q).1) hU0_eq,
      hcongr_le2 b_s hdead_top.2 (fun q ↦ (hdead_w3 q).2) hU0_eq] at hct
    set u0 := upLimB b' (lowVal P b') 0
    have hcr_v : eval (update u0 v t) b_s * eval u0 a_s = eval u0 b_s * eval (update u0 v t) a_s := by
      have hmul : eval (upLimB b' (lowVal P b') j) a_s *
          (eval (update u0 v t) b_s * eval u0 a_s - eval u0 b_s * eval (update u0 v t) a_s) = 0 := by
        linear_combination eval u0 a_s * hct - eval (update u0 v t) a_s * hc0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left haj_ne)
    have ha_t := eval_update_of_degreeOf_le_one (has_deg v) u0 t
    have hb_t := eval_update_of_degreeOf_le_one (hbs_deg v) u0 t
    have ha_s := eval_update_of_degreeOf_le_one (has_deg v) u0 (u0 v)
    have hb_s := eval_update_of_degreeOf_le_one (hbs_deg v) u0 (u0 v)
    rw [update_eq_self] at ha_s hb_s
    have hu0_v : u0 v = b' p₂ := by
      unfold u0 upLimB; rw [dite_eq_left (wt_ins_true_lt4_st 0 v hv_le2)]
    have hfac : (t - b' p₂) * eval u0 Wv = 0 := by
      dsimp only [Wv]; rw [map_sub, map_mul, map_mul]
      rw [ha_t, hb_t] at hcr_v; rw [ha_s, hb_s, hu0_v] at hcr_v ⊢
      linear_combination hcr_v
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr ht_ne)
  -- Pull back `GZ` to `Vertex 4` via `U_0`!
  obtain ⟨b₀, hb₀G⟩ := CubeType.exists_eval_ne_zero_iff.mpr hGZ_ne
  let emb0 (f : Vertex 4 → K) : InitialData 4 K := fun M ↦
    if M.1 0 = true then f (Fin.removeNth 0 M.1) else b₀ M
  let G_on_f : MvPolynomial (Vertex 4) K :=
    aeval (fun M : InitialVertex 4 ↦ if M.1 0 = true then X (Fin.removeNth 0 M.1) else C (b₀ M)) GZ
  have hev_Gf (f : Vertex 4 → K) : eval f G_on_f = eval (emb0 f) GZ := by
    rw [eval_aeval_st]; refine congrArg (fun g ↦ eval g GZ) (funext fun M ↦ ?_)
    dsimp only [emb0]; by_cases h0 : M.1 0 = true <;> simp [h0]
  have hGf_ne : G_on_f ≠ 0 := fun h0 ↦ hb₀G (by
    let f₀ : Vertex 4 → K := fun u ↦
      if hu : Cube.weight (Fin.insertNth (0 : Fin 5) true u : Vertex 5) < 4 then
        b₀ ⟨Fin.insertNth 0 true u, hu⟩
      else 0
    have he := congrArg (MvPolynomial.eval f₀) h0; rw [map_zero, hev_Gf] at he
    have hemb : emb0 f₀ = b₀ := funext fun M ↦ by
      dsimp only [emb0, f₀]
      by_cases h0' : M.1 0 = true
      · rw [ite_eq_left h0']
        have hins := ins_true_removeNth_st 0 M.1 h0'
        rw [dite_eq_left (by rw [hins]; exact M.2)]; exact congrArg b₀ (Subtype.ext hins)
      · rw [ite_eq_right h0']
    rwa [hemb] at he)
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGf_ne fun f hf ↦ ?_
  rw [hev_Gf] at hf
  rw [← hWv_at_U0 (emb0 f) hf]
  refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun u hu ↦ ?_
  have hne0 : Wv.degreeOf u ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hu
  have hle := Cube.CountingCompletion.weight_le u
  have hu4 : Cube.weight u ≠ 4 := fun h4 ↦ hne0 (eq_top4V_of_wt4_st u h4 ▸ hWv_deg0 top4V hdead_top)
  have hu3 : Cube.weight u ≠ 3 := fun h3 ↦ hne0 (eq_lagW3_of_wt3_st u h3 ▸ hWv_deg0 _ (hdead_w3 _))
  have hlt := wt_ins_true_lt4_st 0 u (by omega)
  unfold upLimB; rw [dite_eq_left hlt]
  have hnotZ : (⟨Fin.insertNth 0 true u, hlt⟩ : InitialVertex 4) ∉ Z := fun hz ↦ by
    have h0t : (⟨Fin.insertNth 0 true u, hlt⟩ : InitialVertex 4).1 0 = true := v5_ins_same_st 0 true u
    have hrem : Fin.removeNth 0 (⟨Fin.insertNth 0 true u, hlt⟩ : InitialVertex 4).1 = u := v5_rem_ins_st 0 true u
    have hdead := hZ_dead _ hz h0t
    rw [hrem] at hdead
    exact hne0 (hWv_deg0 u hdead)
  dsimp only [zeroZ, emb0]
  rw [if_neg hnotZ, ite_eq_left (v5_ins_same_st 0 true u), v5_rem_ins_st]

set_option maxHeartbeats 1200000 in
/-- **Elimination of `W_{lagW3 2}|_{singV 0 = 0} ≠ 0` (Case 2):**
When `a_s, b_s` depend only on `{w2VF 1 3, lagW3 0, lagW3 2}`, `U_0` vs `U_1` on `{b(01) = 0}`
(varying `edge5F 1 4` + sweeping `Z_3` via `edge5F 2 3`) kills `lagW3 0`, and then `U_0` vs `U_3`
on `{b(01) = b(03) = 0}` (varying `edge5F 2 3`) kills `lagW3 2`, contradicting `hW2`! -/
private theorem kill_Wlag2_ne_case2 [Infinite K]
    {P g_s a_s b_s : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P) (hgs_ne : g_s ≠ 0) (has_ne : a_s ≠ 0)
    (hAs_fac : killVarBT (singV 0) (pderiv top4V P) = g_s * a_s)
    (hBs_fac : killVarBT (singV 0) (killVarBT top4V P) = g_s * b_s)
    (hab_cop : ∀ q : MvPolynomial (Vertex 4) K, q ∣ a_s → q ∣ b_s → IsUnit q)
    (has_deg : ∀ u, a_s.degreeOf u ≤ 1) (hbs_deg : ∀ u, b_s.degreeOf u ≤ 1)
    (hdead_all : ∀ u : Vertex 4, u ≠ w2VF 1 3 → u ≠ lagW3 0 → u ≠ lagW3 2 →
      a_s.degreeOf u = 0 ∧ b_s.degreeOf u = 0)
    (hU01_w201 : ∃ b : InitialData 4 K, b (initWt2F 0 1) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) 1) (pderiv top4V P) ≠ 0)
    (hU03 : ∃ b : InitialData 4 K, b (initWt2F 0 1) = 0 ∧ b (initWt2F 0 3) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) 3) (pderiv top4V P) ≠ 0)
    (hW_w201 : ∃ w : Vertex 4 → K, w (w2VF 0 1) = 0 ∧ eval w (mobiusDisc P (lagW3 2)) ≠ 0)
    (hW_w201_y3 : ∃ w : Vertex 4 → K, w (w2VF 0 1) = 0 ∧ eval w (mobiusDisc P (lagW3 3)) ≠ 0)
    (hW2 : ∃ w : Vertex 4 → K, w (singV 0) = 0 ∧ eval w (mobiusDisc P (lagW3 2)) ≠ 0) :
    False := by
  classical
  have hMA := hC.multiAffine
  have hA_top : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hB_top : (killVarBT top4V P).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V P
  have hA_ma : IsMultiAffine (pderiv top4V P) := fun u ↦ by
    by_cases hu : u = top4V
    · subst hu; rw [hA_top]; exact Nat.zero_le 1
    · exact (pderiv_degreeOf_le_bt top4V u P).trans (hMA u)
  have hB_ma : IsMultiAffine (killVarBT top4V P) := fun u ↦ (degreeOf_killVarBT_le top4V u P).trans (hMA u)
  -- Helper: Möbius evaluation of `lowVal P (update b p t) m` when `p.1 m = false`!
  have hlow_mobius (b : InitialData 4 K) (m : Fin 5) (p : InitialVertex 4) (hp : p.1 m = false) (t : K) :
      let v := Fin.removeNth m p.1
      let A_m := eval (lower4 b m) (pderiv v (pderiv top4V P))
      let B_m := eval (lower4 b m) (killVarBT v (pderiv top4V P))
      let C_m := eval (lower4 b m) (pderiv v (killVarBT top4V P))
      let D_m := eval (lower4 b m) (killVarBT v (killVarBT top4V P))
      eval (lower4 (update b p t) m) (pderiv top4V P) = A_m * t + B_m ∧
      eval (lower4 (update b p t) m) (killVarBT top4V P) = C_m * t + D_m ∧
      A_m * D_m - B_m * C_m = -eval (lower4 b m) (mobiusDisc P v) := by
    intro v A_m B_m C_m D_m
    have hv_top : v ≠ top4V := rem_ne_top4V_of_in m p hp
    have hlow_upd : ∀ u : Vertex 4, u ≠ top4V →
        lower4 (update b p t) m u = update (lower4 b m) v t u := fun u hu ↦ by
      have hlt := wt_ins_false_lt4_st m u hu
      unfold lower4 ext0; rw [dite_eq_left hlt]
      by_cases huv : u = v
      · subst huv; rw [update_self]
        have heq : (⟨Fin.insertNth m false v, hlt⟩ : InitialVertex 4) = p :=
          Subtype.ext (ins_false_removeNth_st m p.1 hp)
        rw [heq, update_self]
      · rw [update_of_ne huv, dite_eq_left hlt]
        have hne : (⟨Fin.insertNth m false u, hlt⟩ : InitialVertex 4) ≠ p := fun h1 ↦ huv (by
          have h2 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth m x.1) h1
          simpa [v5_rem_ins_st] using h2)
        rw [update_of_ne hne]
    have hev_lin (Q : MvPolynomial (Vertex 4) K) (hQma : IsMultiAffine Q) (hQtop : Q.degreeOf top4V = 0) :
        eval (lower4 (update b p t) m) Q =
          eval (lower4 b m) (pderiv v Q) * t + eval (lower4 b m) (killVarBT v Q) := by
      have h1 : eval (lower4 (update b p t) m) Q = eval (update (lower4 b m) v t) Q :=
        eval_eq_of_deg_top_zero hQtop hlow_upd
      rw [h1, eval_update_of_degreeOf_le_one (hQma v) (lower4 b m) t, ← eval_killVarBT]
      ring
    refine ⟨hev_lin _ hA_ma hA_top, hev_lin _ hB_ma hB_top, ?_⟩
    have hA_dec := congrArg (MvPolynomial.eval (lower4 b m)) (eq_killVarBT_add_X_mul_pderiv (hA_ma v))
    have hB_dec := congrArg (MvPolynomial.eval (lower4 b m)) (eq_killVarBT_add_X_mul_pderiv (hB_ma v))
    simp only [map_add, map_mul, eval_X] at hA_dec hB_dec
    unfold mobiusDisc; rw [map_sub, map_mul, map_mul]
    dsimp only [A_m, B_m, C_m, D_m]
    linear_combination -(eval (lower4 b m) (pderiv v (pderiv top4V P)) * hB_dec) +
      eval (lower4 b m) (pderiv v (killVarBT top4V P)) * hA_dec
  -- Step A: Kill `lagW3 0` from `a_s, b_s` via `U_0` vs `U_1` on `{b(01) = 0}`!
  have hdeg_y0 : a_s.degreeOf (lagW3 0) = 0 ∧ b_s.degreeOf (lagW3 0) = 0 := by
    refine coprime_indep_var_of_wron_zero_st has_ne hab_cop (has_deg (lagW3 0)) (hbs_deg (lagW3 0)) ?_
    set W0 := pderiv (lagW3 0) b_s * a_s - b_s * pderiv (lagW3 0) a_s
    have hW0_deg0 (u : Vertex 4) (h1 : u ≠ w2VF 1 3) (h2 : u ≠ lagW3 2) : W0.degreeOf u = 0 := by
      by_cases h0 : u = lagW3 0
      · subst h0
        have hW0_eq : W0 = pderiv (lagW3 0) b_s * killVarBT (lagW3 0) a_s -
            killVarBT (lagW3 0) b_s * pderiv (lagW3 0) a_s := by
          dsimp only [W0]
          have ha_d := eq_killVarBT_add_X_mul_pderiv (has_deg (lagW3 0))
          have hb_d := eq_killVarBT_add_X_mul_pderiv (hbs_deg (lagW3 0))
          linear_combination pderiv (lagW3 0) b_s * ha_d - pderiv (lagW3 0) a_s * hb_d
        rw [hW0_eq]
        refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le (lagW3 0) _ _).trans (max_le ?_ ?_))
        · exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_pderiv_self_eq_zero_bt (hbs_deg _), degreeOf_killVarBT_self])
        · exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_killVarBT_self, degreeOf_pderiv_self_eq_zero_bt (has_deg _)])
      · have hd := hdead_all u h1 h0 h2
        dsimp only [W0]
        refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le u _ _).trans (max_le ?_ ?_))
        · exact (degreeOf_mul_le u _ _).trans (by rw [hd.1, add_zero]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hd.2))
        · exact (degreeOf_mul_le u _ _).trans (by rw [hd.2, zero_add]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hd.1))
    -- Build Zariski open `G01` on `{b(01) = 0}` with `L_0..4` regular, `A(U_0) ≠ 0`, `A(U_1) ≠ 0`, `W_{lagW3 3}(L_1) ≠ 0`, `W_{lagW3 2}(L_3) ≠ 0`!
    let sub01 : InitialVertex 4 → MvPolynomial (InitialVertex 4) K :=
      fun M ↦ if M = initWt2F 0 1 then 0 else X M
    have eval_sub01 (b : InitialData 4 K) (F : MvPolynomial (InitialVertex 4) K) :
        eval b (aeval sub01 F) = eval (update b (initWt2F 0 1) 0) F := by
      rw [eval_aeval_st]; refine congrArg (fun f ↦ eval f F) (funext fun M ↦ ?_); dsimp only [sub01]
      by_cases hM : M = initWt2F 0 1
      · subst hM; simp
      · simp [hM, update_of_ne hM]
    let Gbase : MvPolynomial (InitialVertex 4) K :=
      aeval sub01 ((∏ l : Fin 5, aeval (lowSubST (K := K) l) (pderiv top4V P)) *
        clUpST P 0 (pderiv top4V P) * clUpST P 1 (pderiv top4V P))
    have hGbase_ne : Gbase ≠ 0 := by
      obtain ⟨b₁, hb₁_z, hb₁_reg, hb₁_A0, hb₁_A1⟩ := hU01_w201
      intro h0
      have he := congrArg (MvPolynomial.eval b₁) h0
      have hupd : update b₁ (initWt2F 0 1) 0 = b₁ := by rw [← hb₁_z, update_eq_self]
      rw [map_zero] at he; dsimp only [Gbase] at he
      rw [eval_sub01, hupd, map_mul, map_mul, map_prod,
        eval_clUpST 0 hA_ma hA_top b₁ hb₁_reg, eval_clUpST 1 hA_ma hA_top b₁ hb₁_reg] at he
      have hpr : (∏ l : Fin 5, eval b₁ (aeval (lowSubST (K := K) l) (pderiv top4V P))) =
          ∏ l : Fin 5, eval (lower4 b₁ l) (pderiv top4V P) :=
        Finset.prod_congr rfl fun l _ ↦ eval_lowSubST l b₁ _
      rw [hpr] at he
      exact mul_ne_zero
        (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hb₁_reg l)
          (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hb₁_reg l) hb₁_A0))
        (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hb₁_reg l) hb₁_A1) he
    have hWL1_ne : aeval sub01 (aeval (lowSubST (K := K) 1) (mobiusDisc P (lagW3 3))) ≠ 0 := by
      have hne := mobiusDisc_ne_zero_of_allDegCandidate hC (v := lagW3 3) (by decide)
      obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne
      let b₀ : InitialData 4 K := fun M ↦ if M.1 1 = false then w₀ (Fin.removeNth 1 M.1) else 0
      intro h0
      have he := congrArg (MvPolynomial.eval b₀) h0
      rw [map_zero, eval_sub01, eval_lowSubST] at he
      have harg : ∀ u : Vertex 4, u ≠ top4V → lower4 (update b₀ (initWt2F 0 1) 0) 1 u = w₀ u := fun u hu ↦ by
        have hlt := wt_ins_false_lt4_st 1 u hu
        unfold lower4 ext0; rw [dite_eq_left hlt]
        have hne2 : (⟨Fin.insertNth 1 false u, hlt⟩ : InitialVertex 4) ≠ initWt2F 0 1 := fun h1 ↦ by
          have hb := congrFun (congrArg Subtype.val h1) 1
          dsimp only at hb; rw [v5_ins_same_st] at hb; exact Bool.noConfusion hb
        rw [update_of_ne hne2]; dsimp only [b₀]; rw [ite_eq_left (v5_ins_same_st 1 false u), v5_rem_ins_st]
      change eval₂ (RingHom.id K) _ _ = 0 at he
      rw [eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (mobiusDisc_deg_top_zero hMA _) harg] at he
      exact hw₀ he
    have hWL3_ne : aeval sub01 (aeval (lowSubST (K := K) 3) (mobiusDisc P (lagW3 2))) ≠ 0 := by
      obtain ⟨w₀, hw₀_2, hw₀_W⟩ := hW_w201
      let b₀ : InitialData 4 K := fun M ↦ if M.1 3 = false then w₀ (Fin.removeNth 3 M.1) else 0
      intro h0
      have he := congrArg (MvPolynomial.eval b₀) h0
      rw [map_zero, eval_sub01, eval_lowSubST] at he
      have harg : ∀ u : Vertex 4, u ≠ top4V → lower4 (update b₀ (initWt2F 0 1) 0) 3 u = w₀ u := fun u hu ↦ by
        have hlt := wt_ins_false_lt4_st 3 u hu
        unfold lower4 ext0; rw [dite_eq_left hlt]
        by_cases hu2 : u = w2VF 0 1
        · subst hu2
          have heq : (⟨Fin.insertNth 3 false (w2VF 0 1), hlt⟩ : InitialVertex 4) = initWt2F 0 1 :=
            Subtype.ext (show (Fin.insertNth 3 false (w2VF 0 1) : Vertex 5) = (initWt2F 0 1).1 by decide)
          rw [heq, update_self, hw₀_2]
        · have hne2 : (⟨Fin.insertNth 3 false u, hlt⟩ : InitialVertex 4) ≠ initWt2F 0 1 := fun h1 ↦ hu2 (by
            have h2 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth 3 x.1) h1
            have h3 : Fin.removeNth 3 (initWt2F 0 1).1 = w2VF 0 1 := by decide
            simpa [v5_rem_ins_st, h3] using h2)
          rw [update_of_ne hne2]; dsimp only [b₀]; rw [ite_eq_left (v5_ins_same_st 3 false u), v5_rem_ins_st]
      change eval₂ (RingHom.id K) _ _ = 0 at he
      rw [eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (mobiusDisc_deg_top_zero hMA _) harg] at he
      exact hw₀_W he
    let G01 : MvPolynomial (InitialVertex 4) K :=
      Gbase * aeval sub01 (aeval (lowSubST (K := K) 1) (mobiusDisc P (lagW3 3)))
    have hG01_ne : G01 ≠ 0 := mul_ne_zero hGbase_ne hWL1_ne
    -- For every `b` with `eval b G01 ≠ 0`, varying `p := edge5F 1 4` kills `eval (U_0 b') W0`!
    have hW0_at_U0 (b : InitialData 4 K) (hbG : eval b G01 ≠ 0) :
        eval (upLimB (update b (initWt2F 0 1) 0) (lowVal P (update b (initWt2F 0 1) 0)) 0) W0 = 0 := by
      set b' := update b (initWt2F 0 1) 0
      set p := edge5F 1 4
      have hbG_base : eval b Gbase ≠ 0 := left_ne_zero_of_mul (by dsimp only [G01] at hbG; rwa [map_mul] at hbG)
      have hbG_W1 : eval (lower4 b' 1) (mobiusDisc P (lagW3 3)) ≠ 0 := by
        have h1 := right_ne_zero_of_mul (by dsimp only [G01] at hbG; rwa [map_mul] at hbG)
        rwa [eval_sub01, eval_lowSubST] at h1
      have hreg_b' (l : Fin 5) : eval (lower4 b' l) (pderiv top4V P) ≠ 0 := by
        have h1 := hbG_base; dsimp only [Gbase] at h1; rw [eval_sub01, map_mul, map_mul, map_prod] at h1
        have h2 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul h1)) l (Finset.mem_univ l)
        rwa [eval_lowSubST] at h2
      have hA0_b' : eval (upLimB b' (lowVal P b') 0) (pderiv top4V P) ≠ 0 := by
        have h1 := hbG_base; dsimp only [Gbase] at h1; rw [eval_sub01, map_mul, map_mul] at h1
        have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
        rw [eval_clUpST 0 hA_ma hA_top b' hreg_b'] at h2; exact right_ne_zero_of_mul h2
      have hA1_b' : eval (upLimB b' (lowVal P b') 1) (pderiv top4V P) ≠ 0 := by
        have h1 := hbG_base; dsimp only [Gbase] at h1; rw [eval_sub01, map_mul, map_mul] at h1
        have h2 := right_ne_zero_of_mul h1
        rw [eval_clUpST 1 hA_ma hA_top b' hreg_b'] at h2; exact right_ne_zero_of_mul h2
      have h0s (c : InitialData 4 K) (hc : c (initWt2F 0 1) = 0) : upLimB c (lowVal P c) 0 (singV 0) = 0 := by
        unfold upLimB; rw [dite_eq_left (by decide)]
        rw [show (⟨Fin.insertNth 0 true (singV 0), by decide⟩ : InitialVertex 4) = initWt2F 0 1 by decide, hc]
      have h1s (c : InitialData 4 K) (hc : c (initWt2F 0 1) = 0) : upLimB c (lowVal P c) 1 (singV 0) = 0 := by
        unfold upLimB; rw [dite_eq_left (by decide)]
        rw [show (⟨Fin.insertNth 1 true (singV 0), by decide⟩ : InitialVertex 4) = initWt2F 0 1 by decide, hc]
      have ha1_ne : eval (upLimB b' (lowVal P b') 1) a_s ≠ 0 := by
        have hupd : update (upLimB b' (lowVal P b') 1) (singV 0) 0 = upLimB b' (lowVal P b') 1 := by
          rw [← h1s b' (update_self _ _ _), update_eq_self]
        have h1 : eval (upLimB b' (lowVal P b') 1) (pderiv top4V P) =
            eval (upLimB b' (lowVal P b') 1) g_s * eval (upLimB b' (lowVal P b') 1) a_s := by
          rw [← map_mul, ← hAs_fac, eval_killVarBT, hupd]
        exact right_ne_zero_of_mul (h1 ▸ hA1_b')
      -- Pick `t` so `update b' p t` stays in `Gbase ≠ 0` and moves `lowVal P · 1`!
      let qG : Polynomial K := aeval (R := K) (fun M ↦ if M = p then Polynomial.X else Polynomial.C (b' M)) Gbase
      have hev_qG (t : K) : qG.eval t = eval (update b' p t) Gbase := by
        dsimp only [qG]; generalize Gbase = Q
        induction Q using MvPolynomial.induction_on with
        | C a => simp
        | add p₁ p₂ h1 h2 => simp [h1, h2]
        | mul_X p₁ M h1 =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, h1, eval_X]
          by_cases hM : M = p
          · subst hM; simp
          · simp [hM, update_of_ne hM]
      have hqG_ne : qG ≠ 0 := fun h0 ↦ hbG_base (by
        have he := congrArg (Polynomial.eval (b' p)) h0
        rw [Polynomial.eval_zero, hev_qG, update_eq_self] at he
        dsimp only [Gbase] at he ⊢
        rw [eval_sub01] at he; rw [eval_sub01]; rwa [update_idem] at he)
      obtain ⟨t, ht_not⟩ := Infinite.exists_notMem_finset (insert (b' p) qG.roots.toFinset)
      have ht_ne : t ≠ b' p := fun h1 ↦ ht_not (h1 ▸ Finset.mem_insert_self _ _)
      have htG : eval (update b' p t) Gbase ≠ 0 := fun h0 ↦
        ht_not (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hqG_ne).mpr (by rw [Polynomial.IsRoot, hev_qG]; exact h0))))
      set bt := update b' p t
      have hbt_01 : bt (initWt2F 0 1) = 0 := by
        dsimp only [bt, b', p]; rw [update_of_ne (by decide), update_self]
      have hbt_upd : update bt (initWt2F 0 1) 0 = bt := by rw [← hbt_01, update_eq_self]
      have hreg_bt (l : Fin 5) : eval (lower4 bt l) (pderiv top4V P) ≠ 0 := by
        have h1 := htG; dsimp only [Gbase] at h1; rw [eval_sub01, hbt_upd, map_mul, map_mul, map_prod] at h1
        have h2 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul h1)) l (Finset.mem_univ l)
        rwa [eval_lowSubST] at h2
      have hA0_bt : eval (upLimB bt (lowVal P bt) 0) (pderiv top4V P) ≠ 0 := by
        have h1 := htG; dsimp only [Gbase] at h1; rw [eval_sub01, hbt_upd, map_mul, map_mul] at h1
        have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
        rw [eval_clUpST 0 hA_ma hA_top bt hreg_bt] at h2; exact right_ne_zero_of_mul h2
      have hA1_bt : eval (upLimB bt (lowVal P bt) 1) (pderiv top4V P) ≠ 0 := by
        have h1 := htG; dsimp only [Gbase] at h1; rw [eval_sub01, hbt_upd, map_mul, map_mul] at h1
        have h2 := right_ne_zero_of_mul h1
        rw [eval_clUpST 1 hA_ma hA_top bt hreg_bt] at h2; exact right_ne_zero_of_mul h2
      have hZ1_ne : lowVal P bt 1 ≠ lowVal P b' 1 := by
        have hm1 := hlow_mobius b' 1 p (by dsimp only [p]; decide) t
        have hm0 := hlow_mobius b' 1 p (by dsimp only [p]; decide) (b' p)
        rw [update_eq_self] at hm0
        have hrem : Fin.removeNth 1 p.1 = lagW3 3 := by dsimp only [p]; decide
        intro heq
        unfold lowVal at heq
        rw [div_eq_div_iff (hreg_bt 1) (hreg_b' 1)] at heq
        rw [hm1.1, hm1.2.1, hm0.1, hm0.2.1] at heq
        have hdet : eval (lower4 b' 1) (pderiv (Fin.removeNth 1 p.1) (pderiv top4V P)) *
              eval (lower4 b' 1) (killVarBT (Fin.removeNth 1 p.1) (killVarBT top4V P)) -
            eval (lower4 b' 1) (killVarBT (Fin.removeNth 1 p.1) (pderiv top4V P)) *
              eval (lower4 b' 1) (pderiv (Fin.removeNth 1 p.1) (killVarBT top4V P)) ≠ 0 := by
          rw [hm1.2.2, hrem]; exact neg_ne_zero.mpr hbG_W1
        have hfac : (t - b' p) * (eval (lower4 b' 1) (pderiv (Fin.removeNth 1 p.1) (pderiv top4V P)) *
              eval (lower4 b' 1) (killVarBT (Fin.removeNth 1 p.1) (killVarBT top4V P)) -
            eval (lower4 b' 1) (killVarBT (Fin.removeNth 1 p.1) (pderiv top4V P)) *
              eval (lower4 b' 1) (pderiv (Fin.removeNth 1 p.1) (killVarBT top4V P))) = 0 := by
          linear_combination heq
        exact mul_ne_zero (sub_ne_zero.mpr ht_ne) hdet hfac
      -- `a_s, b_s` only depend on `{w2VF 1 3, lagW3 0, lagW3 2}`!
      have hlow_eq_of_true (m : Fin 5) (hpm : p.1 m = true) : lowVal P bt m = lowVal P b' m := by
        have harg : ∀ u : Vertex 4, u ≠ top4V → lower4 bt m u = lower4 b' m u := fun u hu ↦ by
          have hlt := wt_ins_false_lt4_st m u hu
          unfold lower4 ext0; rw [dite_eq_left hlt, dite_eq_left hlt]; dsimp only [bt]
          refine update_of_ne (fun h1 ↦ ?_) t b'
          have hb := congrFun (congrArg Subtype.val h1) m
          dsimp only at hb; rw [v5_ins_same_st, hpm] at hb; exact Bool.noConfusion hb
        unfold lowVal
        rw [eval_eq_of_deg_top_zero hB_top harg, eval_eq_of_deg_top_zero hA_top harg]
      have hU1_agree : ∀ u : Vertex 4, (u = w2VF 1 3 ∨ u = lagW3 0 ∨ u = lagW3 2) →
          upLimB bt (lowVal P bt) 1 u = upLimB b' (lowVal P b') 1 u := by
        intro u hu
        rcases hu with rfl | rfl | rfl
        · unfold upLimB; rw [dite_eq_left (by decide), dite_eq_left (by decide)]
          dsimp only [bt, p]
          exact update_of_ne (show (⟨Fin.insertNth 1 true (w2VF 1 3), by decide⟩ : InitialVertex 4) ≠ edge5F 1 4 by decide) t b'
        · unfold upLimB; rw [dite_eq_right (by decide), ite_eq_left (by decide),
            dite_eq_right (by decide), ite_eq_left (by decide)]
          rw [show missCoord (Fin.insertNth (1 : Fin 5) true (lagW3 0) : Vertex 5) = 0 by decide]
          exact hlow_eq_of_true 0 (by dsimp only [p]; decide)
        · unfold upLimB; rw [dite_eq_right (by decide), ite_eq_left (by decide),
            dite_eq_right (by decide), ite_eq_left (by decide)]
          rw [show missCoord (Fin.insertNth (1 : Fin 5) true (lagW3 2) : Vertex 5) = 3 by decide]
          exact hlow_eq_of_true 3 (by dsimp only [p]; decide)
      have hU0_agree : ∀ u : Vertex 4, (u = w2VF 1 3 ∨ u = lagW3 0 ∨ u = lagW3 2) →
          upLimB bt (lowVal P bt) 0 u = update (upLimB b' (lowVal P b') 0) (lagW3 0) (lowVal P bt 1) u := by
        intro u hu
        rcases hu with rfl | rfl | rfl
        · rw [update_of_ne (by decide)]; unfold upLimB
          rw [dite_eq_left (by decide), dite_eq_left (by decide)]
          dsimp only [bt, p]
          exact update_of_ne (show (⟨Fin.insertNth 0 true (w2VF 1 3), by decide⟩ : InitialVertex 4) ≠ edge5F 1 4 by decide) t b'
        · rw [update_self]; unfold upLimB
          rw [dite_eq_right (by decide), ite_eq_left (by decide)]
          rw [show missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 0) : Vertex 5) = 1 by decide]
        · rw [update_of_ne (by decide)]; unfold upLimB
          rw [dite_eq_right (by decide), ite_eq_left (by decide),
            dite_eq_right (by decide), ite_eq_left (by decide)]
          rw [show missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 2) : Vertex 5) = 3 by decide]
          exact hlow_eq_of_true 3 (by dsimp only [p]; decide)
      have hc0 := cross_as_bs_of_U0j hC hAs_fac hBs_fac hreg_b' (h0s b' (update_self _ _ _)) (h1s b' (update_self _ _ _)) hA0_b' hA1_b'
      have hct := cross_as_bs_of_U0j hC hAs_fac hBs_fac hreg_bt (h0s bt hbt_01) (h1s bt hbt_01) hA0_bt hA1_bt
      have hS_deg (Q : MvPolynomial (Vertex 4) K) (hQ : ∀ u, u ≠ w2VF 1 3 → u ≠ lagW3 0 → u ≠ lagW3 2 → Q.degreeOf u = 0) :
          ∀ u, ¬ (u = w2VF 1 3 ∨ u = lagW3 0 ∨ u = lagW3 2) → Q.degreeOf u = 0 := fun u hu ↦ by
        push Not at hu; exact hQ u hu.1 hu.2.1 hu.2.2
      rw [eval_eq_of_deg_zero_outside_st (hS_deg a_s fun u h1 h2 h3 ↦ (hdead_all u h1 h2 h3).1) hU1_agree,
        eval_eq_of_deg_zero_outside_st (hS_deg b_s fun u h1 h2 h3 ↦ (hdead_all u h1 h2 h3).2) hU1_agree,
        eval_eq_of_deg_zero_outside_st (hS_deg a_s fun u h1 h2 h3 ↦ (hdead_all u h1 h2 h3).1) hU0_agree,
        eval_eq_of_deg_zero_outside_st (hS_deg b_s fun u h1 h2 h3 ↦ (hdead_all u h1 h2 h3).2) hU0_agree] at hct
      set u0 := upLimB b' (lowVal P b') 0
      have hcr_z : eval (update u0 (lagW3 0) (lowVal P bt 1)) b_s * eval u0 a_s =
          eval u0 b_s * eval (update u0 (lagW3 0) (lowVal P bt 1)) a_s := by
        have hmul : eval (upLimB b' (lowVal P b') 1) a_s *
            (eval (update u0 (lagW3 0) (lowVal P bt 1)) b_s * eval u0 a_s -
             eval u0 b_s * eval (update u0 (lagW3 0) (lowVal P bt 1)) a_s) = 0 := by
          linear_combination eval u0 a_s * hct - eval (update u0 (lagW3 0) (lowVal P bt 1)) a_s * hc0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha1_ne)
      have ha_t := eval_update_of_degreeOf_le_one (has_deg (lagW3 0)) u0 (lowVal P bt 1)
      have hb_t := eval_update_of_degreeOf_le_one (hbs_deg (lagW3 0)) u0 (lowVal P bt 1)
      have ha_s := eval_update_of_degreeOf_le_one (has_deg (lagW3 0)) u0 (u0 (lagW3 0))
      have hb_s := eval_update_of_degreeOf_le_one (hbs_deg (lagW3 0)) u0 (u0 (lagW3 0))
      rw [update_eq_self] at ha_s hb_s
      have hu0_z : u0 (lagW3 0) = lowVal P b' 1 := by
        unfold u0 upLimB; rw [dite_eq_right (by decide), ite_eq_left (by decide)]
        rw [show missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 0) : Vertex 5) = 1 by decide]
      have hfac : (lowVal P bt 1 - lowVal P b' 1) * eval u0 W0 = 0 := by
        dsimp only [W0]; rw [map_sub, map_mul, map_mul]
        rw [ha_t, hb_t] at hcr_z; rw [ha_s, hb_s, hu0_z] at hcr_z ⊢
        linear_combination hcr_z
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hZ1_ne)
    -- Sweep `Z_3 = U_0(lagW3 2)` via `q := edge5F 2 3` on `Gsw := G01 * W_{lagW3 2}(L_3) ≠ 0`, then sweep `w2VF 1 3 = edge5F 1 3`!
    let Gsw : MvPolynomial (InitialVertex 4) K :=
      G01 * aeval sub01 (aeval (lowSubST (K := K) 3) (mobiusDisc P (lagW3 2)))
    have hGsw_ne : Gsw ≠ 0 := mul_ne_zero hG01_ne hWL3_ne
    have hW0_eval_all (b : InitialData 4 K) (hbG : eval b Gsw ≠ 0) (z : K) :
        eval (fun u ↦ if u = w2VF 1 3 then b (edge5F 1 3) else if u = lagW3 2 then z else 0) W0 = 0 := by
      set b' := update b (initWt2F 0 1) 0
      set q := edge5F 2 3
      have hb_G01 : eval b G01 ≠ 0 := left_ne_zero_of_mul (by dsimp only [Gsw] at hbG; rwa [map_mul] at hbG)
      have hb_W3 : eval (lower4 b' 3) (mobiusDisc P (lagW3 2)) ≠ 0 := by
        have h1 := right_ne_zero_of_mul (by dsimp only [Gsw] at hbG; rwa [map_mul] at hbG)
        rwa [eval_sub01, eval_lowSubST] at h1
      let p_z : Polynomial K := aeval (R := K)
        (fun u : Vertex 4 ↦ if u = w2VF 1 3 then Polynomial.C (b (edge5F 1 3))
          else if u = lagW3 2 then Polynomial.X else 0) W0
      have hpz_eval (z' : K) : p_z.eval z' =
          eval (fun u ↦ if u = w2VF 1 3 then b (edge5F 1 3) else if u = lagW3 2 then z' else 0) W0 := by
        dsimp only [p_z]; generalize W0 = Q
        induction Q using MvPolynomial.induction_on with
        | C a => simp
        | add p₁ p₂ h1 h2 => simp [h1, h2]
        | mul_X p₁ u h1 =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, h1, eval_X]
          by_cases h1u : u = w2VF 1 3
          · subst h1u; simp
          · by_cases h2u : u = lagW3 2
            · subst h2u; simp [h1u]
            · simp [h1u, h2u]
      let q_t : Polynomial K := aeval (R := K)
        (fun M ↦ if M = q then Polynomial.X else Polynomial.C (b' M)) G01
      have hqt_eval (t : K) : q_t.eval t = eval (update b' q t) G01 := by
        dsimp only [q_t]; generalize G01 = Q
        induction Q using MvPolynomial.induction_on with
        | C a => simp
        | add p₁ p₂ h1 h2 => simp [h1, h2]
        | mul_X p₁ M h1 =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, h1, eval_X]
          by_cases hM : M = q
          · subst hM; simp
          · simp [hM, update_of_ne hM]
      have hqt_ne : q_t ≠ 0 := fun h0 ↦ hb_G01 (by
        have he := congrArg (Polynomial.eval (b' q)) h0
        rw [Polynomial.eval_zero, hqt_eval, update_eq_self] at he
        dsimp only [G01, Gbase] at he ⊢; rw [map_mul, eval_sub01, eval_sub01, update_idem] at he
        rwa [map_mul, eval_sub01, eval_sub01])
      have hm_spec := hlow_mobius b' 3 q (by dsimp only [q]; decide)
      have hrem : Fin.removeNth 3 q.1 = lagW3 2 := by dsimp only [q]; decide
      have hpz_zero : p_z = 0 := by
        refine uni_eq_zero_of_mobius_eval_eq_zero p_z q_t hqt_ne
          (eval (lower4 b' 3) (pderiv (Fin.removeNth 3 q.1) (pderiv top4V P)))
          (eval (lower4 b' 3) (killVarBT (Fin.removeNth 3 q.1) (pderiv top4V P)))
          (eval (lower4 b' 3) (pderiv (Fin.removeNth 3 q.1) (killVarBT top4V P)))
          (eval (lower4 b' 3) (killVarBT (Fin.removeNth 3 q.1) (killVarBT top4V P)))
          (by rw [(hm_spec 0).2.2, hrem]; exact neg_ne_zero.mpr hb_W3)
          fun t ht_q ht_den ↦ ?_
        rw [hqt_eval] at ht_q
        set bt := update b' q t
        have hbt_01 : bt (initWt2F 0 1) = 0 := by
          dsimp only [bt, b', q]; rw [update_of_ne (by decide), update_self]
        have hbt_upd : update bt (initWt2F 0 1) 0 = bt := by rw [← hbt_01, update_eq_self]
        have h0 := hW0_at_U0 bt ht_q
        rw [hbt_upd] at h0
        rw [hpz_eval, ← h0]
        refine eval_eq_of_deg_zero_outside_st (S := fun u ↦ u = w2VF 1 3 ∨ u = lagW3 2)
          (fun u hu ↦ by push Not at hu; exact hW0_deg0 u hu.1 hu.2) fun u hu ↦ ?_
        rcases hu with rfl | rfl
        · rw [if_pos rfl]; unfold upLimB; rw [dite_eq_left (by decide)]
          have heq : (⟨Fin.insertNth (0 : Fin 5) true (w2VF 1 3), by decide⟩ : InitialVertex 4) = edge5F 1 3 := by decide
          rw [heq]; dsimp only [bt, b', q]
          rw [update_of_ne (by decide), update_of_ne (by decide)]
        · rw [if_neg (by decide), if_pos rfl]; unfold upLimB
          rw [dite_eq_right (by decide), ite_eq_left (by decide)]
          rw [show missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 2) : Vertex 5) = 3 by decide]
          unfold lowVal; rw [(hm_spec t).1, (hm_spec t).2.1]
      have he := congrArg (Polynomial.eval z) hpz_zero
      rwa [Polynomial.eval_zero, hpz_eval] at he
    -- Fix `b₀` with `eval b₀ Gsw ≠ 0`; vary ONLY `edge5F 1 3` to prove `W0 = 0`!
    obtain ⟨b₀, hb₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hGsw_ne
    let g_x : Polynomial K := aeval (R := K)
      (fun M ↦ if M = edge5F 1 3 then Polynomial.X else Polynomial.C (b₀ M)) Gsw
    have hgx_eval (x : K) : g_x.eval x = eval (update b₀ (edge5F 1 3) x) Gsw := by
      dsimp only [g_x]; generalize Gsw = Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ h1 h2 => simp [h1, h2]
      | mul_X p₁ M h1 =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, h1, eval_X]
        by_cases hM : M = edge5F 1 3
        · subst hM; simp
        · simp [hM, update_of_ne hM]
    have hgx_ne : g_x ≠ 0 := fun h0 ↦ hb₀ (by
      have he := congrArg (Polynomial.eval (b₀ (edge5F 1 3))) h0
      rwa [Polynomial.eval_zero, hgx_eval, update_eq_self] at he)
    refine MvPolynomial.funext fun f ↦ ?_
    rw [map_zero]
    rw [eval_eq_of_deg_zero_outside_st (S := fun u ↦ u = w2VF 1 3 ∨ u = lagW3 2)
      (fun u hu ↦ by push Not at hu; exact hW0_deg0 u hu.1 hu.2)
      (g := fun u ↦ if u = w2VF 1 3 then f (w2VF 1 3) else if u = lagW3 2 then f (lagW3 2) else 0)
      (fun u hu ↦ by rcases hu with rfl | rfl <;> simp [show lagW3 2 ≠ w2VF 1 3 by decide])]
    let p_x : Polynomial K := aeval (R := K)
      (fun u : Vertex 4 ↦ if u = w2VF 1 3 then Polynomial.X
        else if u = lagW3 2 then Polynomial.C (f (lagW3 2)) else 0) W0
    have hpx_eval (x : K) : p_x.eval x =
        eval (fun u ↦ if u = w2VF 1 3 then x else if u = lagW3 2 then f (lagW3 2) else 0) W0 := by
      dsimp only [p_x]; generalize W0 = Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ h1 h2 => simp [h1, h2]
      | mul_X p₁ u h1 =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, h1, eval_X]
        by_cases h1u : u = w2VF 1 3
        · subst h1u; simp
        · by_cases h2u : u = lagW3 2
          · subst h2u; simp [h1u]
          · simp [h1u, h2u]
    have hpx_zero : p_x = 0 := by
      by_contra hne
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (g_x.roots.toFinset ∪ p_x.roots.toFinset)
      have hxg : eval (update b₀ (edge5F 1 3) x) Gsw ≠ 0 := fun h0 ↦
        hx (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hgx_ne).mpr (by rw [Polynomial.IsRoot, hgx_eval]; exact h0))))
      have hxp : p_x.eval x ≠ 0 := fun h0 ↦
        hx (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h0)))
      apply hxp; rw [hpx_eval]
      have h1 := hW0_eval_all (update b₀ (edge5F 1 3) x) hxg (f (lagW3 2))
      rwa [update_self] at h1
    have he := congrArg (Polynomial.eval (f (w2VF 1 3))) hpx_zero
    rwa [Polynomial.eval_zero, hpx_eval] at he
  -- Step B: Now `a_s, b_s` depend ONLY on `{w2VF 1 3, lagW3 2}`!
  -- Vary `p := edge5F 2 3` on `{b(01) = b(03) = 0}` (`U_0` vs `U_3`) to kill `lagW3 2`, contradicting `hW2`!
  have hdeg_y2 : a_s.degreeOf (lagW3 2) = 0 ∧ b_s.degreeOf (lagW3 2) = 0 := by
    refine coprime_indep_var_of_wron_zero_st has_ne hab_cop (has_deg (lagW3 2)) (hbs_deg (lagW3 2)) ?_
    set W2 := pderiv (lagW3 2) b_s * a_s - b_s * pderiv (lagW3 2) a_s
    have hW2_deg0 (u : Vertex 4) (h1 : u ≠ w2VF 1 3) : W2.degreeOf u = 0 := by
      by_cases h2 : u = lagW3 2
      · subst h2
        have hW2_eq : W2 = pderiv (lagW3 2) b_s * killVarBT (lagW3 2) a_s -
            killVarBT (lagW3 2) b_s * pderiv (lagW3 2) a_s := by
          dsimp only [W2]
          have ha_d := eq_killVarBT_add_X_mul_pderiv (has_deg (lagW3 2))
          have hb_d := eq_killVarBT_add_X_mul_pderiv (hbs_deg (lagW3 2))
          linear_combination pderiv (lagW3 2) b_s * ha_d - pderiv (lagW3 2) a_s * hb_d
        rw [hW2_eq]
        refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le (lagW3 2) _ _).trans (max_le ?_ ?_))
        · exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_pderiv_self_eq_zero_bt (hbs_deg _), degreeOf_killVarBT_self])
        · exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_killVarBT_self, degreeOf_pderiv_self_eq_zero_bt (has_deg _)])
      · have hd : a_s.degreeOf u = 0 ∧ b_s.degreeOf u = 0 := by
          by_cases h0 : u = lagW3 0
          · subst h0; exact hdeg_y0
          · exact hdead_all u h1 h0 h2
        dsimp only [W2]
        refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le u _ _).trans (max_le ?_ ?_))
        · exact (degreeOf_mul_le u _ _).trans (by rw [hd.1, add_zero]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hd.2))
        · exact (degreeOf_mul_le u _ _).trans (by rw [hd.2, zero_add]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq hd.1))
    let Z03 : Finset (InitialVertex 4) := {initWt2F 0 1, initWt2F 0 3}
    let sub03 : InitialVertex 4 → MvPolynomial (InitialVertex 4) K := fun M ↦ if M ∈ Z03 then 0 else X M
    let zero03 (b : InitialData 4 K) : InitialData 4 K := fun M ↦ if M ∈ Z03 then 0 else b M
    have eval_sub03 (b : InitialData 4 K) (F : MvPolynomial (InitialVertex 4) K) :
        eval b (aeval sub03 F) = eval (zero03 b) F := by
      rw [eval_aeval_st]; refine congrArg (fun f ↦ eval f F) (funext fun M ↦ ?_)
      dsimp only [sub03, zero03]; by_cases hM : M ∈ Z03 <;> simp [hM]
    let G03b : MvPolynomial (InitialVertex 4) K :=
      aeval sub03 ((∏ l : Fin 5, aeval (lowSubST (K := K) l) (pderiv top4V P)) *
        clUpST P 0 (pderiv top4V P) * clUpST P 3 (pderiv top4V P))
    have hG03b_ne : G03b ≠ 0 := by
      obtain ⟨b₁, hb₁_01, hb₁_03, hb₁_reg, hb₁_A0, hb₁_A3⟩ := hU03
      intro h0
      have he := congrArg (MvPolynomial.eval b₁) h0
      have hze : zero03 b₁ = b₁ := funext fun M ↦ by
        dsimp only [zero03, Z03]; by_cases hM : M ∈ ({initWt2F 0 1, initWt2F 0 3} : Finset _)
        · rw [ite_eq_left hM]; simp only [Finset.mem_insert, Finset.mem_singleton] at hM
          rcases hM with rfl | rfl
          · exact hb₁_01.symm
          · exact hb₁_03.symm
        · rw [ite_eq_right hM]
      rw [map_zero] at he; dsimp only [G03b] at he
      rw [eval_sub03, hze, map_mul, map_mul, map_prod,
        eval_clUpST 0 hA_ma hA_top b₁ hb₁_reg, eval_clUpST 3 hA_ma hA_top b₁ hb₁_reg] at he
      have hpr : (∏ l : Fin 5, eval b₁ (aeval (lowSubST (K := K) l) (pderiv top4V P))) =
          ∏ l : Fin 5, eval (lower4 b₁ l) (pderiv top4V P) :=
        Finset.prod_congr rfl fun l _ ↦ eval_lowSubST l b₁ _
      rw [hpr] at he
      exact mul_ne_zero
        (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hb₁_reg l)
          (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hb₁_reg l) hb₁_A0))
        (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hb₁_reg l) hb₁_A3) he
    have hWL3_03_ne : aeval sub03 (aeval (lowSubST (K := K) 3) (mobiusDisc P (lagW3 3))) ≠ 0 := by
      obtain ⟨w₀, hw₀_2, hw₀_W⟩ := hW_w201_y3
      let b₀ : InitialData 4 K := fun M ↦ if M.1 3 = false then w₀ (Fin.removeNth 3 M.1) else 0
      intro h0
      have he := congrArg (MvPolynomial.eval b₀) h0
      rw [map_zero, eval_sub03, eval_lowSubST] at he
      have harg : ∀ u : Vertex 4, u ≠ top4V → lower4 (zero03 b₀) 3 u = w₀ u := fun u hu ↦ by
        have hlt := wt_ins_false_lt4_st 3 u hu
        unfold lower4 ext0; rw [dite_eq_left hlt]
        have hne03 : (⟨Fin.insertNth 3 false u, hlt⟩ : InitialVertex 4) ≠ initWt2F 0 3 := fun h1 ↦ by
          have hb := congrFun (congrArg Subtype.val h1) 3
          dsimp only at hb; rw [v5_ins_same_st] at hb; exact Bool.noConfusion hb
        by_cases hu2 : u = w2VF 0 1
        · subst hu2
          have heq : (⟨Fin.insertNth 3 false (w2VF 0 1), hlt⟩ : InitialVertex 4) = initWt2F 0 1 :=
            Subtype.ext (show (Fin.insertNth 3 false (w2VF 0 1) : Vertex 5) = (initWt2F 0 1).1 by decide)
          dsimp only [zero03, Z03]; rw [heq, ite_eq_left (by simp), hw₀_2]
        · have hne01 : (⟨Fin.insertNth 3 false u, hlt⟩ : InitialVertex 4) ≠ initWt2F 0 1 := fun h1 ↦ hu2 (by
            have h2 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth 3 x.1) h1
            have h3 : Fin.removeNth 3 (initWt2F 0 1).1 = w2VF 0 1 := by decide
            simpa [v5_rem_ins_st, h3] using h2)
          dsimp only [zero03, Z03, b₀]
          rw [ite_eq_right (by simp [hne01, hne03]), ite_eq_left (v5_ins_same_st 3 false u), v5_rem_ins_st]
      change eval₂ (RingHom.id K) _ _ = 0 at he
      rw [eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (mobiusDisc_deg_top_zero hMA _) harg] at he
      exact hw₀_W he
    let G03 : MvPolynomial (InitialVertex 4) K :=
      G03b * aeval sub03 (aeval (lowSubST (K := K) 3) (mobiusDisc P (lagW3 3)))
    have hG03_ne : G03 ≠ 0 := mul_ne_zero hG03b_ne hWL3_03_ne
    have hW2_at_b (b : InitialData 4 K) (hbG : eval b G03 ≠ 0) :
        eval (fun u ↦ if u = w2VF 1 3 then b (edge5F 1 3) else 0) W2 = 0 := by
      set b' := zero03 b
      set p := edge5F 3 4
      have hbG_base : eval b G03b ≠ 0 := left_ne_zero_of_mul (by dsimp only [G03] at hbG; rwa [map_mul] at hbG)
      have hbG_W3 : eval (lower4 b' 3) (mobiusDisc P (lagW3 3)) ≠ 0 := by
        have h1 := right_ne_zero_of_mul (by dsimp only [G03] at hbG; rwa [map_mul] at hbG)
        rwa [eval_sub03, eval_lowSubST] at h1
      have hreg_b' (l : Fin 5) : eval (lower4 b' l) (pderiv top4V P) ≠ 0 := by
        have h1 := hbG_base; dsimp only [G03b] at h1; rw [eval_sub03, map_mul, map_mul, map_prod] at h1
        have h2 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul h1)) l (Finset.mem_univ l)
        rwa [eval_lowSubST] at h2
      have hA0_b' : eval (upLimB b' (lowVal P b') 0) (pderiv top4V P) ≠ 0 := by
        have h1 := hbG_base; dsimp only [G03b] at h1; rw [eval_sub03, map_mul, map_mul] at h1
        have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
        rw [eval_clUpST 0 hA_ma hA_top b' hreg_b'] at h2; exact right_ne_zero_of_mul h2
      have hA3_b' : eval (upLimB b' (lowVal P b') 3) (pderiv top4V P) ≠ 0 := by
        have h1 := hbG_base; dsimp only [G03b] at h1; rw [eval_sub03, map_mul, map_mul] at h1
        have h2 := right_ne_zero_of_mul h1
        rw [eval_clUpST 3 hA_ma hA_top b' hreg_b'] at h2; exact right_ne_zero_of_mul h2
      have h0s (c : InitialData 4 K) (hc : c (initWt2F 0 1) = 0) : upLimB c (lowVal P c) 0 (singV 0) = 0 := by
        unfold upLimB; rw [dite_eq_left (by decide)]
        rw [show (⟨Fin.insertNth 0 true (singV 0), by decide⟩ : InitialVertex 4) = initWt2F 0 1 by decide, hc]
      have h3s (c : InitialData 4 K) (hc : c (initWt2F 0 3) = 0) : upLimB c (lowVal P c) 3 (singV 0) = 0 := by
        unfold upLimB; rw [dite_eq_left (by decide)]
        rw [show (⟨Fin.insertNth 3 true (singV 0), by decide⟩ : InitialVertex 4) = initWt2F 0 3 by decide, hc]
      have hb'_01 : b' (initWt2F 0 1) = 0 := if_pos (by simp [Z03])
      have hb'_03 : b' (initWt2F 0 3) = 0 := if_pos (by simp [Z03])
      have ha3_ne : eval (upLimB b' (lowVal P b') 3) a_s ≠ 0 := by
        have hupd : update (upLimB b' (lowVal P b') 3) (singV 0) 0 = upLimB b' (lowVal P b') 3 := by
          rw [← h3s b' hb'_03, update_eq_self]
        have h1 : eval (upLimB b' (lowVal P b') 3) (pderiv top4V P) =
            eval (upLimB b' (lowVal P b') 3) g_s * eval (upLimB b' (lowVal P b') 3) a_s := by
          rw [← map_mul, ← hAs_fac, eval_killVarBT, hupd]
        exact right_ne_zero_of_mul (h1 ▸ hA3_b')
      let qG : Polynomial K := aeval (R := K) (fun M ↦ if M = p then Polynomial.X else Polynomial.C (b' M)) G03b
      have hev_qG (t : K) : qG.eval t = eval (update b' p t) G03b := by
        dsimp only [qG]; generalize G03b = Q
        induction Q using MvPolynomial.induction_on with
        | C a => simp
        | add p₁ p₂ h1 h2 => simp [h1, h2]
        | mul_X p₁ M h1 =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, h1, eval_X]
          by_cases hM : M = p
          · subst hM; simp
          · simp [hM, update_of_ne hM]
      have hqG_ne : qG ≠ 0 := fun h0 ↦ hbG_base (by
        have he := congrArg (Polynomial.eval (b' p)) h0
        rw [Polynomial.eval_zero, hev_qG, update_eq_self] at he
        have hidem : zero03 b' = b' := funext fun M ↦ by dsimp only [b', zero03]; by_cases hM : M ∈ Z03 <;> simp [hM]
        dsimp only [G03b] at he ⊢
        rw [eval_sub03] at he; rw [eval_sub03]; rwa [hidem] at he)
      obtain ⟨t, ht_not⟩ := Infinite.exists_notMem_finset (insert (b' p) qG.roots.toFinset)
      have ht_ne : t ≠ b' p := fun h1 ↦ ht_not (h1 ▸ Finset.mem_insert_self _ _)
      have htG : eval (update b' p t) G03b ≠ 0 := fun h0 ↦
        ht_not (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hqG_ne).mpr (by rw [Polynomial.IsRoot, hev_qG]; exact h0))))
      set bt := update b' p t
      have hbt_01 : bt (initWt2F 0 1) = 0 := by dsimp only [bt, p]; rw [update_of_ne (by decide)]; exact hb'_01
      have hbt_03 : bt (initWt2F 0 3) = 0 := by dsimp only [bt, p]; rw [update_of_ne (by decide)]; exact hb'_03
      have hbt_ze : zero03 bt = bt := funext fun M ↦ by
        dsimp only [zero03, Z03]; by_cases hM : M ∈ ({initWt2F 0 1, initWt2F 0 3} : Finset _)
        · rw [ite_eq_left hM]; simp only [Finset.mem_insert, Finset.mem_singleton] at hM
          rcases hM with rfl | rfl
          · exact hbt_01.symm
          · exact hbt_03.symm
        · rw [ite_eq_right hM]
      have hreg_bt (l : Fin 5) : eval (lower4 bt l) (pderiv top4V P) ≠ 0 := by
        have h1 := htG; dsimp only [G03b] at h1; rw [eval_sub03, hbt_ze, map_mul, map_mul, map_prod] at h1
        have h2 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul h1)) l (Finset.mem_univ l)
        rwa [eval_lowSubST] at h2
      have hA0_bt : eval (upLimB bt (lowVal P bt) 0) (pderiv top4V P) ≠ 0 := by
        have h1 := htG; dsimp only [G03b] at h1; rw [eval_sub03, hbt_ze, map_mul, map_mul] at h1
        have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
        rw [eval_clUpST 0 hA_ma hA_top bt hreg_bt] at h2; exact right_ne_zero_of_mul h2
      have hA3_bt : eval (upLimB bt (lowVal P bt) 3) (pderiv top4V P) ≠ 0 := by
        have h1 := htG; dsimp only [G03b] at h1; rw [eval_sub03, hbt_ze, map_mul, map_mul] at h1
        have h2 := right_ne_zero_of_mul h1
        rw [eval_clUpST 3 hA_ma hA_top bt hreg_bt] at h2; exact right_ne_zero_of_mul h2
      have hZ3_ne : lowVal P bt 3 ≠ lowVal P b' 3 := by
        have hm1 := hlow_mobius b' 3 p (by dsimp only [p]; decide) t
        have hm0 := hlow_mobius b' 3 p (by dsimp only [p]; decide) (b' p)
        rw [update_eq_self] at hm0
        have hrem : Fin.removeNth 3 p.1 = lagW3 3 := by dsimp only [p]; decide
        intro heq; unfold lowVal at heq
        rw [div_eq_div_iff (hreg_bt 3) (hreg_b' 3)] at heq
        rw [hm1.1, hm1.2.1, hm0.1, hm0.2.1] at heq
        have hdet : eval (lower4 b' 3) (pderiv (Fin.removeNth 3 p.1) (pderiv top4V P)) *
              eval (lower4 b' 3) (killVarBT (Fin.removeNth 3 p.1) (killVarBT top4V P)) -
            eval (lower4 b' 3) (killVarBT (Fin.removeNth 3 p.1) (pderiv top4V P)) *
              eval (lower4 b' 3) (pderiv (Fin.removeNth 3 p.1) (killVarBT top4V P)) ≠ 0 := by
          rw [hm1.2.2, hrem]; exact neg_ne_zero.mpr hbG_W3
        have hfac : (t - b' p) * (eval (lower4 b' 3) (pderiv (Fin.removeNth 3 p.1) (pderiv top4V P)) *
              eval (lower4 b' 3) (killVarBT (Fin.removeNth 3 p.1) (killVarBT top4V P)) -
            eval (lower4 b' 3) (killVarBT (Fin.removeNth 3 p.1) (pderiv top4V P)) *
              eval (lower4 b' 3) (pderiv (Fin.removeNth 3 p.1) (killVarBT top4V P))) = 0 := by
          linear_combination heq
        exact mul_ne_zero (sub_ne_zero.mpr ht_ne) hdet hfac
      have hZ2_eq : lowVal P bt 2 = lowVal P b' 2 := by
        have harg : ∀ u : Vertex 4, u ≠ top4V → lower4 bt 2 u = lower4 b' 2 u := fun u hu ↦ by
          have hlt := wt_ins_false_lt4_st 2 u hu
          unfold lower4 ext0; rw [dite_eq_left hlt, dite_eq_left hlt]; dsimp only [bt]
          refine update_of_ne (fun h1 ↦ ?_) t b'
          have hb := congrFun (congrArg Subtype.val h1) 2
          dsimp only [p] at hb; rw [v5_ins_same_st] at hb; exact Bool.noConfusion hb
        unfold lowVal
        rw [eval_eq_of_deg_top_zero hB_top harg, eval_eq_of_deg_top_zero hA_top harg]
      have hU3_agree : ∀ u : Vertex 4, (u = w2VF 1 3 ∨ u = lagW3 2) →
          upLimB bt (lowVal P bt) 3 u = upLimB b' (lowVal P b') 3 u := by
        intro u hu; rcases hu with rfl | rfl
        · unfold upLimB; rw [dite_eq_left (by decide), dite_eq_left (by decide)]
          dsimp only [bt, p]
          exact update_of_ne (show (⟨Fin.insertNth 3 true (w2VF 1 3), by decide⟩ : InitialVertex 4) ≠ edge5F 3 4 by decide) t b'
        · unfold upLimB; rw [dite_eq_right (by decide), ite_eq_left (by decide),
            dite_eq_right (by decide), ite_eq_left (by decide)]
          rw [show missCoord (Fin.insertNth (3 : Fin 5) true (lagW3 2) : Vertex 5) = 2 by decide]
          exact hZ2_eq
      have hU0_agree : ∀ u : Vertex 4, (u = w2VF 1 3 ∨ u = lagW3 2) →
          upLimB bt (lowVal P bt) 0 u = update (upLimB b' (lowVal P b') 0) (lagW3 2) (lowVal P bt 3) u := by
        intro u hu; rcases hu with rfl | rfl
        · rw [update_of_ne (by decide)]; unfold upLimB
          rw [dite_eq_left (by decide), dite_eq_left (by decide)]
          dsimp only [bt, p]
          exact update_of_ne (show (⟨Fin.insertNth 0 true (w2VF 1 3), by decide⟩ : InitialVertex 4) ≠ edge5F 3 4 by decide) t b'
        · rw [update_self]; unfold upLimB
          rw [dite_eq_right (by decide), ite_eq_left (by decide)]
          rw [show missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 2) : Vertex 5) = 3 by decide]
      have hS2_deg (Q : MvPolynomial (Vertex 4) K) (hQ : ∀ u, u ≠ w2VF 1 3 → u ≠ lagW3 2 → Q.degreeOf u = 0) :
          ∀ u, ¬ (u = w2VF 1 3 ∨ u = lagW3 2) → Q.degreeOf u = 0 := fun u hu ↦ by
        push Not at hu; exact hQ u hu.1 hu.2
      have hQ_a : ∀ u, u ≠ w2VF 1 3 → u ≠ lagW3 2 → a_s.degreeOf u = 0 := fun u h1 h2 ↦ by
        by_cases h0 : u = lagW3 0
        · subst h0; exact hdeg_y0.1
        · exact (hdead_all u h1 h0 h2).1
      have hQ_b : ∀ u, u ≠ w2VF 1 3 → u ≠ lagW3 2 → b_s.degreeOf u = 0 := fun u h1 h2 ↦ by
        by_cases h0 : u = lagW3 0
        · subst h0; exact hdeg_y0.2
        · exact (hdead_all u h1 h0 h2).2
      have hc0 := cross_as_bs_of_U0j hC hAs_fac hBs_fac hreg_b' (h0s b' hb'_01) (h3s b' hb'_03) hA0_b' hA3_b'
      have hct := cross_as_bs_of_U0j hC hAs_fac hBs_fac hreg_bt (h0s bt hbt_01) (h3s bt hbt_03) hA0_bt hA3_bt
      rw [eval_eq_of_deg_zero_outside_st (hS2_deg a_s hQ_a) hU3_agree,
        eval_eq_of_deg_zero_outside_st (hS2_deg b_s hQ_b) hU3_agree,
        eval_eq_of_deg_zero_outside_st (hS2_deg a_s hQ_a) hU0_agree,
        eval_eq_of_deg_zero_outside_st (hS2_deg b_s hQ_b) hU0_agree] at hct
      set u0 := upLimB b' (lowVal P b') 0
      have hcr_z : eval (update u0 (lagW3 2) (lowVal P bt 3)) b_s * eval u0 a_s =
          eval u0 b_s * eval (update u0 (lagW3 2) (lowVal P bt 3)) a_s := by
        have hmul : eval (upLimB b' (lowVal P b') 3) a_s *
            (eval (update u0 (lagW3 2) (lowVal P bt 3)) b_s * eval u0 a_s -
             eval u0 b_s * eval (update u0 (lagW3 2) (lowVal P bt 3)) a_s) = 0 := by
          linear_combination eval u0 a_s * hct - eval (update u0 (lagW3 2) (lowVal P bt 3)) a_s * hc0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha3_ne)
      have ha_t := eval_update_of_degreeOf_le_one (has_deg (lagW3 2)) u0 (lowVal P bt 3)
      have hb_t := eval_update_of_degreeOf_le_one (hbs_deg (lagW3 2)) u0 (lowVal P bt 3)
      have ha_s := eval_update_of_degreeOf_le_one (has_deg (lagW3 2)) u0 (u0 (lagW3 2))
      have hb_s := eval_update_of_degreeOf_le_one (hbs_deg (lagW3 2)) u0 (u0 (lagW3 2))
      rw [update_eq_self] at ha_s hb_s
      have hu0_z : u0 (lagW3 2) = lowVal P b' 3 := by
        unfold u0 upLimB; rw [dite_eq_right (by decide), ite_eq_left (by decide)]
        rw [show missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 2) : Vertex 5) = 3 by decide]
      have hW2_u0 : eval u0 W2 = 0 := by
        have hfac : (lowVal P bt 3 - lowVal P b' 3) * eval u0 W2 = 0 := by
          dsimp only [W2]; rw [map_sub, map_mul, map_mul]
          rw [ha_t, hb_t] at hcr_z; rw [ha_s, hb_s, hu0_z] at hcr_z ⊢
          linear_combination hcr_z
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hZ3_ne)
      rw [← hW2_u0]
      refine eval_eq_of_deg_zero_outside_st (S := fun u ↦ u = w2VF 1 3) (fun u hu ↦ hW2_deg0 u hu) fun u hu ↦ ?_
      subst hu; rw [if_pos rfl]; unfold u0 upLimB; rw [dite_eq_left (by decide)]
      have heq : (⟨Fin.insertNth (0 : Fin 5) true (w2VF 1 3), by decide⟩ : InitialVertex 4) = edge5F 1 3 := by decide
      rw [heq]; dsimp only [b', zero03, Z03]
      rw [if_neg (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨by decide, by decide⟩)]
    -- Fix `b₀` with `eval b₀ G03 ≠ 0`, vary `edge5F 1 3` to conclude `W2 = 0`!
    obtain ⟨b₀, hb₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG03_ne
    let g_x : Polynomial K := aeval (R := K)
      (fun M ↦ if M = edge5F 1 3 then Polynomial.X else Polynomial.C (b₀ M)) G03
    have hgx_eval (x : K) : g_x.eval x = eval (update b₀ (edge5F 1 3) x) G03 := by
      dsimp only [g_x]; generalize G03 = Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ h1 h2 => simp [h1, h2]
      | mul_X p₁ M h1 =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, h1, eval_X]
        by_cases hM : M = edge5F 1 3
        · subst hM; simp
        · simp [hM, update_of_ne hM]
    have hgx_ne : g_x ≠ 0 := fun h0 ↦ hb₀ (by
      have he := congrArg (Polynomial.eval (b₀ (edge5F 1 3))) h0
      rwa [Polynomial.eval_zero, hgx_eval, update_eq_self] at he)
    let p_x : Polynomial K := aeval (R := K)
      (fun u : Vertex 4 ↦ if u = w2VF 1 3 then Polynomial.X else 0) W2
    have hpx_eval (x : K) : p_x.eval x = eval (fun u ↦ if u = w2VF 1 3 then x else 0) W2 := by
      dsimp only [p_x]; generalize W2 = Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ h1 h2 => simp [h1, h2]
      | mul_X p₁ u h1 =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, h1, eval_X]
        by_cases h1u : u = w2VF 1 3
        · subst h1u; simp
        · simp [h1u]
    have hpx_zero : p_x = 0 := by
      by_contra hne
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (g_x.roots.toFinset ∪ p_x.roots.toFinset)
      have hxg : eval (update b₀ (edge5F 1 3) x) G03 ≠ 0 := fun h0 ↦
        hx (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hgx_ne).mpr (by rw [Polynomial.IsRoot, hgx_eval]; exact h0))))
      have hxp : p_x.eval x ≠ 0 := fun h0 ↦
        hx (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h0)))
      apply hxp; rw [hpx_eval]
      have h1 := hW2_at_b (update b₀ (edge5F 1 3) x) hxg
      rwa [update_self] at h1
    refine MvPolynomial.funext fun f ↦ ?_
    rw [map_zero]
    rw [eval_eq_of_deg_zero_outside_st (S := fun u ↦ u = w2VF 1 3) (fun u hu ↦ hW2_deg0 u hu)
      (g := fun u ↦ if u = w2VF 1 3 then f (w2VF 1 3) else 0) (fun u hu ↦ by subst hu; simp)]
    have he := congrArg (Polynomial.eval (f (w2VF 1 3))) hpx_zero
    rwa [Polynomial.eval_zero, hpx_eval] at he
  -- Step C: Contradict `hW2` using `hdeg_y2`!
  obtain ⟨wb, hwb0, hwb⟩ := hW2
  apply hwb
  have hupd : update wb (singV 0) 0 = wb := by rw [← hwb0, update_eq_self]
  have hpd_comm (Q : MvPolynomial (Vertex 4) K) (hQma : IsMultiAffine Q) :
      eval wb (pderiv (lagW3 2) (killVarBT (singV 0) Q)) = eval wb (pderiv (lagW3 2) Q) := by
    have h1 := eval_update_of_degreeOf_le_one (hQma (lagW3 2)) wb (wb (lagW3 2) + 1)
    have h0 := eval_update_of_degreeOf_le_one (hQma (lagW3 2)) wb (wb (lagW3 2))
    have h1' := eval_update_of_degreeOf_le_one ((degreeOf_killVarBT_le (singV 0) (lagW3 2) Q).trans (hQma (lagW3 2))) wb (wb (lagW3 2) + 1)
    have h0' := eval_update_of_degreeOf_le_one ((degreeOf_killVarBT_le (singV 0) (lagW3 2) Q).trans (hQma (lagW3 2))) wb (wb (lagW3 2))
    rw [eval_killVarBT, eval_killVarBT, update_comm (by decide : lagW3 2 ≠ singV 0),
      update_comm (by decide : lagW3 2 ≠ singV 0), hupd] at h1' h0'
    linear_combination (h1 - h0) - (h1' - h0')
  have hA_wb : eval wb (pderiv top4V P) = eval wb (killVarBT (singV 0) (pderiv top4V P)) := by
    rw [eval_killVarBT, hupd]
  have hB_wb : eval wb (killVarBT top4V P) = eval wb (killVarBT (singV 0) (killVarBT top4V P)) := by
    conv_rhs => rw [eval_killVarBT, hupd]
  unfold mobiusDisc
  rw [map_sub, map_mul, map_mul, ← hpd_comm _ hB_ma, ← hpd_comm _ hA_ma, hA_wb, hB_wb,
    hAs_fac, hBs_fac, Derivation.leibniz, Derivation.leibniz,
    pderiv_eq_zero_of_degreeOf_zero hdeg_y2.1, pderiv_eq_zero_of_degreeOf_zero hdeg_y2.2]
  simp only [smul_eq_mul, mul_zero, zero_add, add_zero, map_mul]
  ring

set_option maxHeartbeats 600000 in
/-- **Killing `lagW3 0` in Case 1:**
When `lagW3 1, lagW3 2, lagW3 3, w2VF 1 2` are already dead in `a_s, b_s`, varying `edge5F 0 4` on
`{b(01) = 0}` (`U_0` vs `U_1`) kills `lagW3 0` from `a_s, b_s`! -/
private theorem kill_lagW3_0_case1 [Infinite K]
    {P g_s a_s b_s : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P) (has_ne : a_s ≠ 0)
    (hAs_fac : killVarBT (singV 0) (pderiv top4V P) = g_s * a_s)
    (hBs_fac : killVarBT (singV 0) (killVarBT top4V P) = g_s * b_s)
    (hab_cop : ∀ q : MvPolynomial (Vertex 4) K, q ∣ a_s → q ∣ b_s → IsUnit q)
    (has_deg : ∀ u, a_s.degreeOf u ≤ 1) (hbs_deg : ∀ u, b_s.degreeOf u ≤ 1)
    (hdead_s0 : a_s.degreeOf (singV 0) = 0 ∧ b_s.degreeOf (singV 0) = 0)
    (hdead_top : a_s.degreeOf top4V = 0 ∧ b_s.degreeOf top4V = 0)
    (hdead_y1 : a_s.degreeOf (lagW3 1) = 0 ∧ b_s.degreeOf (lagW3 1) = 0)
    (hdead_y2 : a_s.degreeOf (lagW3 2) = 0 ∧ b_s.degreeOf (lagW3 2) = 0)
    (hdead_y3 : a_s.degreeOf (lagW3 3) = 0 ∧ b_s.degreeOf (lagW3 3) = 0)
    (hdead_w12 : a_s.degreeOf (w2VF 1 2) = 0 ∧ b_s.degreeOf (w2VF 1 2) = 0)
    (hU01_w201 : ∃ b : InitialData 4 K, b (initWt2F 0 1) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) 1) (pderiv top4V P) ≠ 0) :
    a_s.degreeOf (lagW3 0) = 0 ∧ b_s.degreeOf (lagW3 0) = 0 := by
  classical
  have hMA := hC.multiAffine
  have hA_top : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hB_top : (killVarBT top4V P).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V P
  have hA_ma : IsMultiAffine (pderiv top4V P) := fun u ↦ by
    by_cases hu : u = top4V
    · subst hu; rw [hA_top]; exact Nat.zero_le 1
    · exact (pderiv_degreeOf_le_bt top4V u P).trans (hMA u)
  have hB_ma : IsMultiAffine (killVarBT top4V P) := fun u ↦ (degreeOf_killVarBT_le top4V u P).trans (hMA u)
  refine coprime_indep_var_of_wron_zero_st has_ne hab_cop (has_deg (lagW3 0)) (hbs_deg (lagW3 0)) ?_
  set W0 := pderiv (lagW3 0) b_s * a_s - b_s * pderiv (lagW3 0) a_s
  have hW0_deg0 (u : Vertex 4)
      (hu : u = singV 0 ∨ u = top4V ∨ u = lagW3 0 ∨ u = lagW3 1 ∨ u = lagW3 2 ∨ u = lagW3 3 ∨ u = w2VF 1 2) :
      W0.degreeOf u = 0 := by
    have hkill (h : a_s.degreeOf u = 0 ∧ b_s.degreeOf u = 0) : W0.degreeOf u = 0 := by
      dsimp only [W0]
      refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le u _ _).trans (max_le ?_ ?_))
      · exact (degreeOf_mul_le u _ _).trans (by rw [h.1, add_zero]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq h.2))
      · exact (degreeOf_mul_le u _ _).trans (by rw [h.2, zero_add]; exact (pderiv_degreeOf_le_bt _ _ _).trans (le_of_eq h.1))
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill hdead_s0
    · exact hkill hdead_top
    · have hW0_eq : W0 = pderiv (lagW3 0) b_s * killVarBT (lagW3 0) a_s -
          killVarBT (lagW3 0) b_s * pderiv (lagW3 0) a_s := by
        dsimp only [W0]
        have ha_d := eq_killVarBT_add_X_mul_pderiv (has_deg (lagW3 0))
        have hb_d := eq_killVarBT_add_X_mul_pderiv (hbs_deg (lagW3 0))
        linear_combination pderiv (lagW3 0) b_s * ha_d - pderiv (lagW3 0) a_s * hb_d
      rw [hW0_eq]
      refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le (lagW3 0) _ _).trans (max_le ?_ ?_))
      · exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_pderiv_self_eq_zero_bt (hbs_deg _), degreeOf_killVarBT_self])
      · exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_killVarBT_self, degreeOf_pderiv_self_eq_zero_bt (has_deg _)])
    · exact hkill hdead_y1
    · exact hkill hdead_y2
    · exact hkill hdead_y3
    · exact hkill hdead_w12
  let sub01 : InitialVertex 4 → MvPolynomial (InitialVertex 4) K := fun M ↦ if M = initWt2F 0 1 then 0 else X M
  have eval_sub01 (b : InitialData 4 K) (F : MvPolynomial (InitialVertex 4) K) :
      eval b (aeval sub01 F) = eval (update b (initWt2F 0 1) 0) F := by
    rw [eval_aeval_st]; refine congrArg (fun f ↦ eval f F) (funext fun M ↦ ?_); dsimp only [sub01]
    by_cases hM : M = initWt2F 0 1
    · subst hM; simp
    · simp [hM, update_of_ne hM]
  let Gbase : MvPolynomial (InitialVertex 4) K :=
    aeval sub01 ((∏ l : Fin 5, aeval (lowSubST (K := K) l) (pderiv top4V P)) *
      clUpST P 0 (pderiv top4V P) * clUpST P 1 (pderiv top4V P))
  have hGbase_ne : Gbase ≠ 0 := by
    obtain ⟨b₁, hb₁_z, hb₁_reg, hb₁_A0, hb₁_A1⟩ := hU01_w201
    intro h0
    have he := congrArg (MvPolynomial.eval b₁) h0
    have hupd : update b₁ (initWt2F 0 1) 0 = b₁ := by rw [← hb₁_z, update_eq_self]
    rw [map_zero] at he; dsimp only [Gbase] at he
    rw [eval_sub01, hupd, map_mul, map_mul, map_prod,
      eval_clUpST 0 hA_ma hA_top b₁ hb₁_reg, eval_clUpST 1 hA_ma hA_top b₁ hb₁_reg] at he
    have hpr : (∏ l : Fin 5, eval b₁ (aeval (lowSubST (K := K) l) (pderiv top4V P))) =
        ∏ l : Fin 5, eval (lower4 b₁ l) (pderiv top4V P) :=
      Finset.prod_congr rfl fun l _ ↦ eval_lowSubST l b₁ _
    rw [hpr] at he
    exact mul_ne_zero
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hb₁_reg l)
        (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hb₁_reg l) hb₁_A0))
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hb₁_reg l) hb₁_A1) he
  have hWL0_ne : aeval sub01 (aeval (lowSubST (K := K) 0) (mobiusDisc P (lagW3 3))) ≠ 0 := by
    have hne := mobiusDisc_ne_zero_of_allDegCandidate hC (v := lagW3 3) (by decide)
    obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne
    let b₀ : InitialData 4 K := fun M ↦ if M.1 0 = false then w₀ (Fin.removeNth 0 M.1) else 0
    intro h0
    have he := congrArg (MvPolynomial.eval b₀) h0
    rw [map_zero, eval_sub01, eval_lowSubST] at he
    have harg : ∀ u : Vertex 4, u ≠ top4V → lower4 (update b₀ (initWt2F 0 1) 0) 0 u = w₀ u := fun u hu ↦ by
      have hlt := wt_ins_false_lt4_st 0 u hu
      unfold lower4 ext0; rw [dite_eq_left hlt]
      have hne2 : (⟨Fin.insertNth 0 false u, hlt⟩ : InitialVertex 4) ≠ initWt2F 0 1 := fun h1 ↦ by
        have hb := congrFun (congrArg Subtype.val h1) 0
        dsimp only at hb; rw [v5_ins_same_st] at hb; exact Bool.noConfusion hb
      rw [update_of_ne hne2]; dsimp only [b₀]; rw [ite_eq_left (v5_ins_same_st 0 false u), v5_rem_ins_st]
    change eval₂ (RingHom.id K) _ _ = 0 at he
    rw [eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (mobiusDisc_deg_top_zero hMA _) harg] at he
    exact hw₀ he
  let G01 : MvPolynomial (InitialVertex 4) K :=
    Gbase * aeval sub01 (aeval (lowSubST (K := K) 0) (mobiusDisc P (lagW3 3)))
  have hG01_ne : G01 ≠ 0 := mul_ne_zero hGbase_ne hWL0_ne
  have hW0_at_U1 (b : InitialData 4 K) (hbG : eval b G01 ≠ 0) :
      eval (upLimB (update b (initWt2F 0 1) 0) (lowVal P (update b (initWt2F 0 1) 0)) 1) W0 = 0 := by
    set b' := update b (initWt2F 0 1) 0
    set p := edge5F 0 4
    have hbG_base : eval b Gbase ≠ 0 := left_ne_zero_of_mul (by dsimp only [G01] at hbG; rwa [map_mul] at hbG)
    have hbG_W0 : eval (lower4 b' 0) (mobiusDisc P (lagW3 3)) ≠ 0 := by
      have h1 := right_ne_zero_of_mul (by dsimp only [G01] at hbG; rwa [map_mul] at hbG)
      rwa [eval_sub01, eval_lowSubST] at h1
    have hreg_b' (l : Fin 5) : eval (lower4 b' l) (pderiv top4V P) ≠ 0 := by
      have h1 := hbG_base; dsimp only [Gbase] at h1; rw [eval_sub01, map_mul, map_mul, map_prod] at h1
      have h2 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul h1)) l (Finset.mem_univ l)
      rwa [eval_lowSubST] at h2
    have hA0_b' : eval (upLimB b' (lowVal P b') 0) (pderiv top4V P) ≠ 0 := by
      have h1 := hbG_base; dsimp only [Gbase] at h1; rw [eval_sub01, map_mul, map_mul] at h1
      have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
      rw [eval_clUpST 0 hA_ma hA_top b' hreg_b'] at h2; exact right_ne_zero_of_mul h2
    have hA1_b' : eval (upLimB b' (lowVal P b') 1) (pderiv top4V P) ≠ 0 := by
      have h1 := hbG_base; dsimp only [Gbase] at h1; rw [eval_sub01, map_mul, map_mul] at h1
      have h2 := right_ne_zero_of_mul h1
      rw [eval_clUpST 1 hA_ma hA_top b' hreg_b'] at h2; exact right_ne_zero_of_mul h2
    have h0s (c : InitialData 4 K) (hc : c (initWt2F 0 1) = 0) : upLimB c (lowVal P c) 0 (singV 0) = 0 := by
      unfold upLimB; rw [dite_eq_left (by decide)]
      rw [show (⟨Fin.insertNth 0 true (singV 0), by decide⟩ : InitialVertex 4) = initWt2F 0 1 by decide, hc]
    have h1s (c : InitialData 4 K) (hc : c (initWt2F 0 1) = 0) : upLimB c (lowVal P c) 1 (singV 0) = 0 := by
      unfold upLimB; rw [dite_eq_left (by decide)]
      rw [show (⟨Fin.insertNth 1 true (singV 0), by decide⟩ : InitialVertex 4) = initWt2F 0 1 by decide, hc]
    have ha0_ne : eval (upLimB b' (lowVal P b') 0) a_s ≠ 0 := by
      have hupd : update (upLimB b' (lowVal P b') 0) (singV 0) 0 = upLimB b' (lowVal P b') 0 := by
        rw [← h0s b' (update_self _ _ _), update_eq_self]
      have h1 : eval (upLimB b' (lowVal P b') 0) (pderiv top4V P) =
          eval (upLimB b' (lowVal P b') 0) g_s * eval (upLimB b' (lowVal P b') 0) a_s := by
        rw [← map_mul, ← hAs_fac, eval_killVarBT, hupd]
      exact right_ne_zero_of_mul (h1 ▸ hA0_b')
    let qG : Polynomial K := aeval (R := K) (fun M ↦ if M = p then Polynomial.X else Polynomial.C (b' M)) Gbase
    have hev_qG (t : K) : qG.eval t = eval (update b' p t) Gbase := by
      dsimp only [qG]; generalize Gbase = Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ h1 h2 => simp [h1, h2]
      | mul_X p₁ M h1 =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, h1, eval_X]
        by_cases hM : M = p
        · subst hM; simp
        · simp [hM, update_of_ne hM]
    have hqG_ne : qG ≠ 0 := fun h0 ↦ hbG_base (by
      have he := congrArg (Polynomial.eval (b' p)) h0
      rw [Polynomial.eval_zero, hev_qG, update_eq_self] at he
      dsimp only [Gbase] at he ⊢
      rw [eval_sub01] at he; rw [eval_sub01]; rwa [update_idem] at he)
    obtain ⟨t, ht_not⟩ := Infinite.exists_notMem_finset (insert (b' p) qG.roots.toFinset)
    have ht_ne : t ≠ b' p := fun h1 ↦ ht_not (h1 ▸ Finset.mem_insert_self _ _)
    have htG : eval (update b' p t) Gbase ≠ 0 := fun h0 ↦
      ht_not (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hqG_ne).mpr (by rw [Polynomial.IsRoot, hev_qG]; exact h0))))
    set bt := update b' p t
    have hbt_01 : bt (initWt2F 0 1) = 0 := by dsimp only [bt, b', p]; rw [update_of_ne (by decide), update_self]
    have hbt_upd : update bt (initWt2F 0 1) 0 = bt := by rw [← hbt_01, update_eq_self]
    have hreg_bt (l : Fin 5) : eval (lower4 bt l) (pderiv top4V P) ≠ 0 := by
      have h1 := htG; dsimp only [Gbase] at h1; rw [eval_sub01, hbt_upd, map_mul, map_mul, map_prod] at h1
      have h2 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul h1)) l (Finset.mem_univ l)
      rwa [eval_lowSubST] at h2
    have hA0_bt : eval (upLimB bt (lowVal P bt) 0) (pderiv top4V P) ≠ 0 := by
      have h1 := htG; dsimp only [Gbase] at h1; rw [eval_sub01, hbt_upd, map_mul, map_mul] at h1
      have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
      rw [eval_clUpST 0 hA_ma hA_top bt hreg_bt] at h2; exact right_ne_zero_of_mul h2
    have hA1_bt : eval (upLimB bt (lowVal P bt) 1) (pderiv top4V P) ≠ 0 := by
      have h1 := htG; dsimp only [Gbase] at h1; rw [eval_sub01, hbt_upd, map_mul, map_mul] at h1
      have h2 := right_ne_zero_of_mul h1
      rw [eval_clUpST 1 hA_ma hA_top bt hreg_bt] at h2; exact right_ne_zero_of_mul h2
    have hZ0_ne : lowVal P bt 0 ≠ lowVal P b' 0 := by
      have hlow_upd : ∀ u : Vertex 4, u ≠ top4V → lower4 bt 0 u = update (lower4 b' 0) (lagW3 3) t u := fun u hu ↦ by
        have hlt := wt_ins_false_lt4_st 0 u hu
        unfold lower4 ext0; rw [dite_eq_left hlt]
        by_cases huv : u = lagW3 3
        · subst huv; rw [update_self]
          have heq : (⟨Fin.insertNth (0 : Fin 5) false (lagW3 3), hlt⟩ : InitialVertex 4) = p :=
            Subtype.ext (show (Fin.insertNth (0 : Fin 5) false (lagW3 3) : Vertex 5) = (edge5F 0 4).1 by decide)
          rw [heq]; dsimp only [bt]; exact update_self _ _ _
        · rw [update_of_ne huv, dite_eq_left hlt]; dsimp only [bt]
          refine update_of_ne (fun h1 ↦ huv ?_) t b'
          have h2 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth 0 x.1) h1
          have h3 : Fin.removeNth 0 p.1 = lagW3 3 := by dsimp only [p]; decide
          simpa [v5_rem_ins_st, h3] using h2
      have hAt : eval (lower4 bt 0) (pderiv top4V P) = eval (lower4 b' 0) (killVarBT (lagW3 3) (pderiv top4V P)) +
          t * eval (lower4 b' 0) (pderiv (lagW3 3) (pderiv top4V P)) := by
        rw [eval_eq_of_deg_top_zero hA_top hlow_upd, eval_update_of_degreeOf_le_one (hA_ma (lagW3 3)), ← eval_killVarBT]
        ring
      have hBt : eval (lower4 bt 0) (killVarBT top4V P) = eval (lower4 b' 0) (killVarBT (lagW3 3) (killVarBT top4V P)) +
          t * eval (lower4 b' 0) (pderiv (lagW3 3) (killVarBT top4V P)) := by
        rw [eval_eq_of_deg_top_zero hB_top hlow_upd, eval_update_of_degreeOf_le_one (hB_ma (lagW3 3)), ← eval_killVarBT]
        ring
      have hA0_dec := eval_update_of_degreeOf_le_one (hA_ma (lagW3 3)) (lower4 b' 0) (lower4 b' 0 (lagW3 3))
      have hB0_dec := eval_update_of_degreeOf_le_one (hB_ma (lagW3 3)) (lower4 b' 0) (lower4 b' 0 (lagW3 3))
      rw [update_eq_self, ← eval_killVarBT] at hA0_dec hB0_dec
      have hlb : lower4 b' 0 (lagW3 3) = b' p := by
        unfold lower4 ext0; rw [dite_eq_left (by decide)]
        exact congrArg b' (Subtype.ext (by dsimp only [p]; decide))
      intro heq; unfold lowVal at heq
      rw [div_eq_div_iff (hreg_bt 0) (hreg_b' 0)] at heq
      have hfac : (t - b' p) * eval (lower4 b' 0) (mobiusDisc P (lagW3 3)) = 0 := by
        unfold mobiusDisc; rw [map_sub, map_mul, map_mul]
        rw [hAt, hBt] at heq; rw [hA0_dec, hB0_dec, hlb] at heq ⊢
        linear_combination -heq
      exact mul_ne_zero (sub_ne_zero.mpr ht_ne) hbG_W0 hfac
    have hZ1_eq : lowVal P bt 1 = lowVal P b' 1 := by
      have harg : ∀ u : Vertex 4, u ≠ top4V → lower4 bt 1 u = lower4 b' 1 u := fun u hu ↦ by
        have hlt := wt_ins_false_lt4_st 1 u hu
        unfold lower4 ext0; rw [dite_eq_left hlt, dite_eq_left hlt]; dsimp only [bt]
        refine update_of_ne (fun h1 ↦ ?_) t b'
        have hb := congrFun (congrArg Subtype.val h1) 1
        dsimp only [p] at hb; rw [v5_ins_same_st] at hb; exact Bool.noConfusion hb
      unfold lowVal
      rw [eval_eq_of_deg_top_zero hB_top harg, eval_eq_of_deg_top_zero hA_top harg]
    have hS_ab (Q : MvPolynomial (Vertex 4) K) (hQt : Q.degreeOf top4V = 0)
        (hQ1 : Q.degreeOf (lagW3 1) = 0) (hQ2 : Q.degreeOf (lagW3 2) = 0)
        (hQ3 : Q.degreeOf (lagW3 3) = 0) (hQw : Q.degreeOf (w2VF 1 2) = 0) :
        ∀ u, ¬ (Cube.weight u ≤ 2 ∧ u ≠ w2VF 1 2 ∨ u = lagW3 0) → Q.degreeOf u = 0 := fun u hu ↦ by
      by_cases hw : Cube.weight u ≤ 2
      · have heq : u = w2VF 1 2 := by by_contra hne; exact hu (Or.inl ⟨hw, hne⟩)
        subst heq; exact hQw
      · have hle := Cube.CountingCompletion.weight_le u
        have hc : Cube.weight u = 3 ∨ Cube.weight u = 4 := by omega
        rcases hc with h3 | h4
        · have hq := eq_lagW3_of_wt3_st u h3
          have hidx : lagW3Idx u = 0 ∨ lagW3Idx u = 1 ∨ lagW3Idx u = 2 ∨ lagW3Idx u = 3 :=
            (show ∀ u' : Vertex 4, lagW3Idx u' = 0 ∨ lagW3Idx u' = 1 ∨ lagW3Idx u' = 2 ∨ lagW3Idx u' = 3 by decide) u
          rcases hidx with h0 | h1 | h2 | h3'
          · exfalso; exact hu (Or.inr (by rw [hq, h0]))
          · rw [hq, h1]; exact hQ1
          · rw [hq, h2]; exact hQ2
          · rw [hq, h3']; exact hQ3
        · rw [eq_top4V_of_wt4_st u h4]; exact hQt
    have hU0_agree : ∀ u : Vertex 4, (Cube.weight u ≤ 2 ∧ u ≠ w2VF 1 2 ∨ u = lagW3 0) →
        upLimB bt (lowVal P bt) 0 u = upLimB b' (lowVal P b') 0 u := by
      intro u hu; rcases hu with ⟨hle2, _⟩ | rfl
      · unfold upLimB; rw [dite_eq_left (wt_ins_true_lt4_st 0 u hle2), dite_eq_left (wt_ins_true_lt4_st 0 u hle2)]
        dsimp only [bt]; refine update_of_ne (fun h1 ↦ ?_) t b'
        have hb := congrFun (congrArg Subtype.val h1) 0
        dsimp only [p] at hb; rw [v5_ins_same_st] at hb; exact Bool.noConfusion hb
      · unfold upLimB; rw [dite_eq_right (by decide), ite_eq_left (by decide),
          dite_eq_right (by decide), ite_eq_left (by decide)]
        rw [show missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 0) : Vertex 5) = 1 by decide]
        exact hZ1_eq
    have hU1_agree : ∀ u : Vertex 4, (Cube.weight u ≤ 2 ∧ u ≠ w2VF 1 2 ∨ u = lagW3 0) →
        upLimB bt (lowVal P bt) 1 u = update (upLimB b' (lowVal P b') 1) (lagW3 0) (lowVal P bt 0) u := by
      intro u hu; rcases hu with ⟨hle2, hnw⟩ | rfl
      · have hne0 : u ≠ lagW3 0 := fun h ↦ by subst h; exact absurd (show Cube.weight (lagW3 0) = 3 by decide) (by omega)
        rw [update_of_ne hne0]; unfold upLimB
        rw [dite_eq_left (wt_ins_true_lt4_st 1 u hle2), dite_eq_left (wt_ins_true_lt4_st 1 u hle2)]
        dsimp only [bt]; refine update_of_ne (fun h1 ↦ hnw ?_) t b'
        have h2 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth 1 x.1) h1
        have h3 : Fin.removeNth 1 p.1 = w2VF 1 2 := by dsimp only [p]; decide
        simpa [v5_rem_ins_st, h3] using h2
      · rw [update_self]; unfold upLimB
        rw [dite_eq_right (by decide), ite_eq_left (by decide)]
        rw [show missCoord (Fin.insertNth (1 : Fin 5) true (lagW3 0) : Vertex 5) = 0 by decide]
    have hc0 := cross_as_bs_of_U0j hC hAs_fac hBs_fac hreg_b' (h0s b' (update_self _ _ _)) (h1s b' (update_self _ _ _)) hA0_b' hA1_b'
    have hct := cross_as_bs_of_U0j hC hAs_fac hBs_fac hreg_bt (h0s bt hbt_01) (h1s bt hbt_01) hA0_bt hA1_bt
    rw [eval_eq_of_deg_zero_outside_st (hS_ab a_s hdead_top.1 hdead_y1.1 hdead_y2.1 hdead_y3.1 hdead_w12.1) hU0_agree,
      eval_eq_of_deg_zero_outside_st (hS_ab b_s hdead_top.2 hdead_y1.2 hdead_y2.2 hdead_y3.2 hdead_w12.2) hU0_agree,
      eval_eq_of_deg_zero_outside_st (hS_ab a_s hdead_top.1 hdead_y1.1 hdead_y2.1 hdead_y3.1 hdead_w12.1) hU1_agree,
      eval_eq_of_deg_zero_outside_st (hS_ab b_s hdead_top.2 hdead_y1.2 hdead_y2.2 hdead_y3.2 hdead_w12.2) hU1_agree] at hct
    set u1 := upLimB b' (lowVal P b') 1
    have hcr_z : eval (update u1 (lagW3 0) (lowVal P bt 0)) b_s * eval u1 a_s =
        eval u1 b_s * eval (update u1 (lagW3 0) (lowVal P bt 0)) a_s := by
      have hmul : eval (upLimB b' (lowVal P b') 0) a_s *
          (eval (update u1 (lagW3 0) (lowVal P bt 0)) b_s * eval u1 a_s -
           eval u1 b_s * eval (update u1 (lagW3 0) (lowVal P bt 0)) a_s) = 0 := by
        linear_combination eval (update u1 (lagW3 0) (lowVal P bt 0)) a_s * hc0 - eval u1 a_s * hct
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha0_ne)
    have ha_t := eval_update_of_degreeOf_le_one (has_deg (lagW3 0)) u1 (lowVal P bt 0)
    have hb_t := eval_update_of_degreeOf_le_one (hbs_deg (lagW3 0)) u1 (lowVal P bt 0)
    have ha_s := eval_update_of_degreeOf_le_one (has_deg (lagW3 0)) u1 (u1 (lagW3 0))
    have hb_s := eval_update_of_degreeOf_le_one (hbs_deg (lagW3 0)) u1 (u1 (lagW3 0))
    rw [update_eq_self] at ha_s hb_s
    have hu1_z : u1 (lagW3 0) = lowVal P b' 0 := by
      unfold u1 upLimB; rw [dite_eq_right (by decide), ite_eq_left (by decide)]
      rw [show missCoord (Fin.insertNth (1 : Fin 5) true (lagW3 0) : Vertex 5) = 0 by decide]
    have hfac : (lowVal P bt 0 - lowVal P b' 0) * eval u1 W0 = 0 := by
      dsimp only [W0]; rw [map_sub, map_mul, map_mul]
      rw [ha_t, hb_t] at hcr_z; rw [ha_s, hb_s, hu1_z] at hcr_z ⊢
      linear_combination hcr_z
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hZ0_ne)
  -- Pull back `G01` to `Vertex 4` via `U_1`!
  obtain ⟨b₀, hb₀G⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG01_ne
  let emb1 (f : Vertex 4 → K) : InitialData 4 K := fun M ↦
    if M.1 1 = true then f (Fin.removeNth 1 M.1) else b₀ M
  let G_on_f : MvPolynomial (Vertex 4) K :=
    aeval (fun M : InitialVertex 4 ↦ if M.1 1 = true then X (Fin.removeNth 1 M.1) else C (b₀ M)) G01
  have hev_Gf (f : Vertex 4 → K) : eval f G_on_f = eval (emb1 f) G01 := by
    rw [eval_aeval_st]; refine congrArg (fun g ↦ eval g G01) (funext fun M ↦ ?_)
    dsimp only [emb1]; by_cases h1 : M.1 1 = true <;> simp [h1]
  have hGf_ne : G_on_f ≠ 0 := fun h0 ↦ hb₀G (by
    let f₀ : Vertex 4 → K := fun u ↦
      if hu : Cube.weight (Fin.insertNth (1 : Fin 5) true u : Vertex 5) < 4 then
        b₀ ⟨Fin.insertNth 1 true u, hu⟩
      else 0
    have he := congrArg (MvPolynomial.eval f₀) h0; rw [map_zero, hev_Gf] at he
    have hemb : emb1 f₀ = b₀ := funext fun M ↦ by
      dsimp only [emb1, f₀]
      by_cases h1' : M.1 1 = true
      · rw [ite_eq_left h1']
        have hins := ins_true_removeNth_st 1 M.1 h1'
        rw [dite_eq_left (by rw [hins]; exact M.2)]; exact congrArg b₀ (Subtype.ext hins)
      · rw [ite_eq_right h1']
    rwa [hemb] at he)
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGf_ne fun f hf ↦ ?_
  rw [hev_Gf] at hf
  rw [← hW0_at_U1 (emb1 f) hf]
  refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun u hu ↦ ?_
  have hne0 : W0.degreeOf u ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hu
  have hus0 : u ≠ singV 0 := fun h ↦ hne0 (h ▸ hW0_deg0 _ (Or.inl rfl))
  have hle := Cube.CountingCompletion.weight_le u
  have hu4 : Cube.weight u ≠ 4 := fun h4 ↦ hne0 (eq_top4V_of_wt4_st u h4 ▸ hW0_deg0 _ (Or.inr (Or.inl rfl)))
  have hu3 : Cube.weight u ≠ 3 := fun h3 ↦ by
    have hq := eq_lagW3_of_wt3_st u h3
    have hidx : lagW3Idx u = 0 ∨ lagW3Idx u = 1 ∨ lagW3Idx u = 2 ∨ lagW3Idx u = 3 :=
      (show ∀ u' : Vertex 4, lagW3Idx u' = 0 ∨ lagW3Idx u' = 1 ∨ lagW3Idx u' = 2 ∨ lagW3Idx u' = 3 by decide) u
    rcases hidx with h0 | h1 | h2 | h3'
    · rw [h0] at hq; exact hne0 (hq ▸ hW0_deg0 _ (Or.inr (Or.inr (Or.inl rfl))))
    · rw [h1] at hq; exact hne0 (hq ▸ hW0_deg0 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · rw [h2] at hq; exact hne0 (hq ▸ hW0_deg0 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · rw [h3'] at hq; exact hne0 (hq ▸ hW0_deg0 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have hlt := wt_ins_true_lt4_st 1 u (by omega)
  unfold upLimB; rw [dite_eq_left hlt]
  have hne01 : (⟨Fin.insertNth 1 true u, hlt⟩ : InitialVertex 4) ≠ initWt2F 0 1 := fun h1 ↦ hus0 (by
    have h2 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth 1 x.1) h1
    have h3 : Fin.removeNth 1 (initWt2F 0 1).1 = singV 0 := by decide
    simpa [v5_rem_ins_st, h3] using h2)
  rw [update_of_ne hne01]; dsimp only [emb1]
  rw [ite_eq_left (v5_ins_same_st 1 true u), v5_rem_ins_st]

/-! ### 4. Master `s = 4` Tail Closure Theorems (`[Field K] [Infinite K]`) -/

set_option maxHeartbeats 800000 in
/-- **Complete `X bot4V ∣ topAt c₀ P ⇒ ∃ c₁, X (singV 0) ∣ topAt c₁ P` (`[Field K] [Infinite K]`):**
Under `hA_sing0`, `hA_U0_bot`, `hU01_w201`, `hU02`, `hU03`, `hW_w201` (ZERO `hWbot_sing0` needed!),
every `AllDegCandidate P` with `X bot4V ∣ topAt c₀ P` MUST satisfy `∃ c₁, X (singV 0) ∣ topAt c₁ P`! -/
theorem step3_div_sing0_of_div_bot4V [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P) {c₀ : K}
    (hbot : ∀ w : Vertex 4 → K, w bot4V = 0 → eval w (topAt c₀ P) = 0)
    (hA_sing0 : ∃ w : Vertex 4 → K, w (singV 0) = 0 ∧ eval w (pderiv top4V P) ≠ 0)
    (hA_U0_bot : ∃ b : InitialData 4 K, b (initWt1F 0) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0)
    (hU01_w201 : ∃ b : InitialData 4 K, b (initWt2F 0 1) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) 1) (pderiv top4V P) ≠ 0)
    (hU02 : ∃ b : InitialData 4 K, b (initWt2F 0 1) = 0 ∧ b (initWt2F 0 2) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) 2) (pderiv top4V P) ≠ 0)
    (hU03 : ∃ b : InitialData 4 K, b (initWt2F 0 1) = 0 ∧ b (initWt2F 0 3) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) 3) (pderiv top4V P) ≠ 0)
    (hW_w201 : ∃ w : Vertex 4 → K, w (w2VF 0 1) = 0 ∧ eval w (mobiusDisc P (lagW3 2)) ≠ 0)
    (hW_w201_y3 : ∃ w : Vertex 4 → K, w (w2VF 0 1) = 0 ∧ eval w (mobiusDisc P (lagW3 3)) ≠ 0) :
    ∃ c₁ : K, ∀ w : Vertex 4 → K, w (singV 0) = 0 → eval w (topAt c₁ P) = 0 := by
  classical
  have hMA := hC.multiAffine
  have hA_top : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hB_top : (killVarBT top4V P).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V P
  have hA_ma : IsMultiAffine (pderiv top4V P) := fun u ↦ by
    by_cases hu : u = top4V
    · subst hu; rw [hA_top]; exact Nat.zero_le 1
    · exact (pderiv_degreeOf_le_bt top4V u P).trans (hMA u)
  have hB_ma : IsMultiAffine (killVarBT top4V P) := fun u ↦ (degreeOf_killVarBT_le top4V u P).trans (hMA u)
  -- Step 1: Coprime-factor `A_s = killVarBT (singV 0) A = g_s * a_s`, `B_s = killVarBT (singV 0) B = g_s * b_s`!
  set A_s := killVarBT (singV 0) (pderiv top4V P)
  set B_s := killVarBT (singV 0) (killVarBT top4V P)
  have hAs_ne : A_s ≠ 0 := by
    obtain ⟨w, hw0, hwA⟩ := hA_sing0
    intro h0
    have he := congrArg (MvPolynomial.eval w) h0
    rw [map_zero, eval_killVarBT, show update w (singV 0) 0 = w by rw [← hw0, update_eq_self]] at he
    exact hwA he
  let _ : GCDMonoid (MvPolynomial (Vertex 4) K) := UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Vertex 4) K)
  set g_s := gcd A_s B_s
  obtain ⟨a_s, hAs_fac⟩ := gcd_dvd_left A_s B_s
  obtain ⟨b_s, hBs_fac⟩ := gcd_dvd_right A_s B_s
  have hgs_ne : g_s ≠ 0 := left_ne_zero_of_mul (hAs_fac ▸ hAs_ne)
  have has_ne : a_s ≠ 0 := right_ne_zero_of_mul (hAs_fac ▸ hAs_ne)
  have hab_cop : ∀ q : MvPolynomial (Vertex 4) K, q ∣ a_s → q ∣ b_s → IsUnit q := fun q hqa hqb ↦ by
    have hgq : g_s * q ∣ g_s := dvd_gcd (hAs_fac ▸ mul_dvd_mul_left g_s hqa) (hBs_fac ▸ mul_dvd_mul_left g_s hqb)
    obtain ⟨r, hr⟩ := hgq
    exact isUnit_iff_exists_inv.mpr ⟨r, mul_left_cancel₀ hgs_ne (by linear_combination -hr)⟩
  have has_deg (v : Vertex 4) : a_s.degreeOf v ≤ 1 := by
    have h1 := MvPolynomial.degreeOf_mul_eq (n := v) hgs_ne has_ne
    rw [← hAs_fac] at h1
    have h2 : A_s.degreeOf v ≤ 1 := (degreeOf_killVarBT_le (singV 0) v _).trans (hA_ma v)
    omega
  have hbs_deg (v : Vertex 4) : b_s.degreeOf v ≤ 1 := by
    by_cases hb0 : b_s = 0
    · rw [hb0, degreeOf_zero]; exact Nat.zero_le 1
    · have h1 := MvPolynomial.degreeOf_mul_eq (n := v) hgs_ne hb0
      rw [← hBs_fac] at h1
      have h2 : B_s.degreeOf v ≤ 1 := (degreeOf_killVarBT_le (singV 0) v _).trans (hB_ma v)
      omega
  have hdeg_s0 : a_s.degreeOf (singV 0) = 0 ∧ b_s.degreeOf (singV 0) = 0 := by
    constructor
    · have h1 := MvPolynomial.degreeOf_mul_eq (n := singV 0) hgs_ne has_ne
      rw [← hAs_fac, degreeOf_killVarBT_self] at h1; omega
    · by_cases hb0 : b_s = 0
      · rw [hb0, degreeOf_zero]
      · have h1 := MvPolynomial.degreeOf_mul_eq (n := singV 0) hgs_ne hb0
        rw [← hBs_fac, degreeOf_killVarBT_self] at h1; omega
  have hdeg_top : a_s.degreeOf top4V = 0 ∧ b_s.degreeOf top4V = 0 := by
    constructor
    · have h1 := MvPolynomial.degreeOf_mul_eq (n := top4V) hgs_ne has_ne
      rw [← hAs_fac] at h1
      have h2 : A_s.degreeOf top4V = 0 := Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le (singV 0) top4V _).trans (le_of_eq hA_top))
      omega
    · by_cases hb0 : b_s = 0
      · rw [hb0, degreeOf_zero]
      · have h1 := MvPolynomial.degreeOf_mul_eq (n := top4V) hgs_ne hb0
        rw [← hBs_fac] at h1
        have h2 : B_s.degreeOf top4V = 0 := Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le (singV 0) top4V _).trans (le_of_eq hB_top))
        omega
  -- Step 2: Unconditional `lagW3 1, lagW3 3, w2VF 1 2` dead in `a_s, b_s`!
  obtain ⟨hdead_y1_w, hdead_y3_w, hdead_w12_w⟩ := wron_sing0_uncond_of_div_bot4V hC hbot hA_sing0 hA_U0_bot
  have hdeg_y1 := deg_zero_of_mobiusDisc_sing0_zero hMA hgs_ne has_ne hAs_fac hBs_fac hab_cop has_deg hbs_deg (by decide) hdead_y1_w
  have hdeg_y3 := deg_zero_of_mobiusDisc_sing0_zero hMA hgs_ne has_ne hAs_fac hBs_fac hab_cop has_deg hbs_deg (by decide) hdead_y3_w
  have hdeg_w12 := deg_zero_of_mobiusDisc_sing0_zero hMA hgs_ne has_ne hAs_fac hBs_fac hab_cop has_deg hbs_deg (by decide) hdead_w12_w
  -- Step 3: Rule out `W_{lagW3 2}|_{singV 0 = 0} ≠ 0` (Case 2) via `kill_Wlag2_ne_case2`!
  have hdead_y2_w : ∀ w : Vertex 4 → K, w (singV 0) = 0 → eval w (mobiusDisc P (lagW3 2)) = 0 := by
    by_contra hne; push Not at hne
    have h8 := wron_sing0_eight_of_Wlag2_ne hC hbot hA_sing0 hA_U0_bot hne
    have hdead_all : ∀ u : Vertex 4, u ≠ w2VF 1 3 → u ≠ lagW3 0 → u ≠ lagW3 2 →
        a_s.degreeOf u = 0 ∧ b_s.degreeOf u = 0 := fun u hu1 hu2 hu3 ↦ by
      rcases all_vertex4_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hdeg_top
      · exact hdeg_s0
      · exact deg_zero_of_mobiusDisc_sing0_zero hMA hgs_ne has_ne hAs_fac hBs_fac hab_cop has_deg hbs_deg (by decide) (h8 _ (Or.inl rfl))
      · exact deg_zero_of_mobiusDisc_sing0_zero hMA hgs_ne has_ne hAs_fac hBs_fac hab_cop has_deg hbs_deg (by decide) (h8 _ (Or.inr (Or.inl rfl)))
      · exact deg_zero_of_mobiusDisc_sing0_zero hMA hgs_ne has_ne hAs_fac hBs_fac hab_cop has_deg hbs_deg (by decide) (h8 _ (Or.inr (Or.inr (Or.inl rfl))))
      · exact deg_zero_of_mobiusDisc_sing0_zero hMA hgs_ne has_ne hAs_fac hBs_fac hab_cop has_deg hbs_deg (by decide) (h8 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact deg_zero_of_mobiusDisc_sing0_zero hMA hgs_ne has_ne hAs_fac hBs_fac hab_cop has_deg hbs_deg (by decide) (h8 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact deg_zero_of_mobiusDisc_sing0_zero hMA hgs_ne has_ne hAs_fac hBs_fac hab_cop has_deg hbs_deg (by decide) (h8 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact deg_zero_of_mobiusDisc_sing0_zero hMA hgs_ne has_ne hAs_fac hBs_fac hab_cop has_deg hbs_deg (by decide) (h8 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact hdeg_w12
      · exact absurd rfl hu1
      · exact deg_zero_of_mobiusDisc_sing0_zero hMA hgs_ne has_ne hAs_fac hBs_fac hab_cop has_deg hbs_deg (by decide) (h8 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
      · exact absurd rfl hu2
      · exact hdeg_y1
      · exact absurd rfl hu3
      · exact hdeg_y3
    exact kill_Wlag2_ne_case2 hC hgs_ne has_ne hAs_fac hBs_fac hab_cop has_deg hbs_deg hdead_all hU01_w201 hU03 hW_w201 hW_w201_y3 hne
  have hdeg_y2 := deg_zero_of_mobiusDisc_sing0_zero hMA hgs_ne has_ne hAs_fac hBs_fac hab_cop has_deg hbs_deg (by decide) hdead_y2_w
  -- Step 4: Kill `lagW3 0` via `kill_lagW3_0_case1`!
  have hdeg_y0 := kill_lagW3_0_case1 hC has_ne hAs_fac hBs_fac hab_cop has_deg hbs_deg
    hdeg_s0 hdeg_top hdeg_y1 hdeg_y2 hdeg_y3 hdeg_w12 hU01_w201
  have hdeg_w3 : ∀ q : Fin 4, a_s.degreeOf (lagW3 q) = 0 ∧ b_s.degreeOf (lagW3 q) = 0 := fun q ↦ by
    fin_cases q; exact hdeg_y0; exact hdeg_y1; exact hdeg_y2; exact hdeg_y3
  -- Step 5: Kill `{bot4V, singV 1, singV 2, singV 3, w2VF 1 3, w2VF 2 3}` via `U_0` vs `U_1` on `{initWt2F 0 1}`!
  have hU01_Z : ∃ b : InitialData 4 K, (∀ z ∈ ({initWt2F 0 1} : Finset (InitialVertex 4)), b z = 0) ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) 1) (pderiv top4V P) ≠ 0 := by
    obtain ⟨b, hb0, hr, h0, h1⟩ := hU01_w201
    exact ⟨b, fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact hb0, hr, h0, h1⟩
  have h0s_01 (Z : Finset (InitialVertex 4)) (hmem : initWt2F 0 1 ∈ Z) (b : InitialData 4 K) (hb : ∀ z ∈ Z, b z = 0) :
      upLimB b (lowVal P b) 0 (singV 0) = 0 := by
    unfold upLimB; rw [dite_eq_left (by decide)]
    rw [show (⟨Fin.insertNth 0 true (singV 0), by decide⟩ : InitialVertex 4) = initWt2F 0 1 by decide]
    exact hb _ hmem
  have h1s_01 (b : InitialData 4 K) (hb : ∀ z ∈ ({initWt2F 0 1} : Finset (InitialVertex 4)), b z = 0) :
      upLimB b (lowVal P b) 1 (singV 0) = 0 := by
    unfold upLimB; rw [dite_eq_left (by decide)]
    rw [show (⟨Fin.insertNth 1 true (singV 0), by decide⟩ : InitialVertex 4) = initWt2F 0 1 by decide]
    exact hb _ (Finset.mem_singleton_self _)
  have hZ01_dead : ∀ z ∈ ({initWt2F 0 1} : Finset (InitialVertex 4)), z.1 0 = true →
      a_s.degreeOf (Fin.removeNth 0 z.1) = 0 ∧ b_s.degreeOf (Fin.removeNth 0 z.1) = 0 := fun z hz _ ↦ by
    rw [Finset.mem_singleton.mp hz, show Fin.removeNth 0 (initWt2F 0 1).1 = singV 0 by decide]; exact hdeg_s0
  have hkill01 (v : Vertex 4) (hv2 : Cube.weight v ≤ 2)
      (hnotZ : (⟨Fin.insertNth 0 true v, wt_ins_true_lt4_st 0 v hv2⟩ : InitialVertex 4) ∉ ({initWt2F 0 1} : Finset _))
      (hmiss : (Fin.insertNth (0 : Fin 5) true v : Vertex 5) 1 = false) :
      a_s.degreeOf v = 0 ∧ b_s.degreeOf v = 0 :=
    kill_direct_var_of_U_cross hC has_ne hAs_fac hBs_fac hab_cop has_deg hbs_deg
      hdeg_top hdeg_w3 {initWt2F 0 1} 1 (h0s_01 _ (Finset.mem_singleton_self _)) h1s_01 hU01_Z
      v hv2 hnotZ hmiss hZ01_dead
  have hdeg_bot := hkill01 bot4V (by decide) (by rw [Finset.mem_singleton]; decide) (by decide)
  have hdeg_s1 := hkill01 (singV 1) (by decide) (by rw [Finset.mem_singleton]; decide) (by decide)
  have hdeg_s2 := hkill01 (singV 2) (by decide) (by rw [Finset.mem_singleton]; decide) (by decide)
  have hdeg_s3 := hkill01 (singV 3) (by decide) (by rw [Finset.mem_singleton]; decide) (by decide)
  have hdeg_w13 := hkill01 (w2VF 1 3) (by decide) (by rw [Finset.mem_singleton]; decide) (by decide)
  have hdeg_w23 := hkill01 (w2VF 2 3) (by decide) (by rw [Finset.mem_singleton]; decide) (by decide)
  -- Step 6: Kill `{w2VF 0 2, w2VF 0 3}` via `U_0` vs `U_2` on `{initWt2F 0 1, initWt2F 0 2}`!
  let Z02 : Finset (InitialVertex 4) := {initWt2F 0 1, initWt2F 0 2}
  have hU02_Z : ∃ b : InitialData 4 K, (∀ z ∈ Z02, b z = 0) ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) 2) (pderiv top4V P) ≠ 0 := by
    obtain ⟨b, hb1, hb2, hr, h0, h2⟩ := hU02
    exact ⟨b, fun z hz ↦ by
      simp only [Z02, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption, hr, h0, h2⟩
  have h2s_02 (b : InitialData 4 K) (hb : ∀ z ∈ Z02, b z = 0) :
      upLimB b (lowVal P b) 2 (singV 0) = 0 := by
    unfold upLimB; rw [dite_eq_left (by decide)]
    rw [show (⟨Fin.insertNth 2 true (singV 0), by decide⟩ : InitialVertex 4) = initWt2F 0 2 by decide]
    exact hb _ (by simp [Z02])
  have hZ02_dead : ∀ z ∈ Z02, z.1 0 = true →
      a_s.degreeOf (Fin.removeNth 0 z.1) = 0 ∧ b_s.degreeOf (Fin.removeNth 0 z.1) = 0 := fun z hz _ ↦ by
    simp only [Z02, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [show Fin.removeNth 0 (initWt2F 0 1).1 = singV 0 by decide]; exact hdeg_s0
    · rw [show Fin.removeNth 0 (initWt2F 0 2).1 = singV 1 by decide]; exact hdeg_s1
  have hdeg_w02 := kill_direct_var_of_U_cross hC has_ne hAs_fac hBs_fac hab_cop has_deg hbs_deg
    hdeg_top hdeg_w3 Z02 2 (h0s_01 Z02 (by simp [Z02])) h2s_02 hU02_Z
    (w2VF 0 2) (by decide) (by simp only [Z02, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨by decide, by decide⟩) (by decide) hZ02_dead
  have hdeg_w03 := kill_direct_var_of_U_cross hC has_ne hAs_fac hBs_fac hab_cop has_deg hbs_deg
    hdeg_top hdeg_w3 Z02 2 (h0s_01 Z02 (by simp [Z02])) h2s_02 hU02_Z
    (w2VF 0 3) (by decide) (by simp only [Z02, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨by decide, by decide⟩) (by decide) hZ02_dead
  -- Step 7: Kill `w2VF 0 1` via `U_0` vs `U_3` on `{initWt2F 0 1, initWt2F 0 3}`!
  let Z03 : Finset (InitialVertex 4) := {initWt2F 0 1, initWt2F 0 3}
  have hU03_Z : ∃ b : InitialData 4 K, (∀ z ∈ Z03, b z = 0) ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) 3) (pderiv top4V P) ≠ 0 := by
    obtain ⟨b, hb1, hb3, hr, h0, h3⟩ := hU03
    exact ⟨b, fun z hz ↦ by
      simp only [Z03, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption, hr, h0, h3⟩
  have h3s_03 (b : InitialData 4 K) (hb : ∀ z ∈ Z03, b z = 0) :
      upLimB b (lowVal P b) 3 (singV 0) = 0 := by
    unfold upLimB; rw [dite_eq_left (by decide)]
    rw [show (⟨Fin.insertNth 3 true (singV 0), by decide⟩ : InitialVertex 4) = initWt2F 0 3 by decide]
    exact hb _ (by simp [Z03])
  have hZ03_dead : ∀ z ∈ Z03, z.1 0 = true →
      a_s.degreeOf (Fin.removeNth 0 z.1) = 0 ∧ b_s.degreeOf (Fin.removeNth 0 z.1) = 0 := fun z hz _ ↦ by
    simp only [Z03, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [show Fin.removeNth 0 (initWt2F 0 1).1 = singV 0 by decide]; exact hdeg_s0
    · rw [show Fin.removeNth 0 (initWt2F 0 3).1 = singV 2 by decide]; exact hdeg_s2
  have hdeg_w01 := kill_direct_var_of_U_cross hC has_ne hAs_fac hBs_fac hab_cop has_deg hbs_deg
    hdeg_top hdeg_w3 Z03 3 (h0s_01 Z03 (by simp [Z03])) h3s_03 hU03_Z
    (w2VF 0 1) (by decide) (by simp only [Z03, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨by decide, by decide⟩) (by decide) hZ03_dead
  -- Step 8: Every variable has degree `0` in `a_s` and `b_s`, so both are constants!
  have hall_dead (u : Vertex 4) : a_s.degreeOf u = 0 ∧ b_s.degreeOf u = 0 := by
    rcases all_vertex4_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hdeg_top
    · exact hdeg_s0
    · exact hdeg_bot
    · exact hdeg_s1
    · exact hdeg_s2
    · exact hdeg_s3
    · exact hdeg_w01
    · exact hdeg_w02
    · exact hdeg_w03
    · exact hdeg_w12
    · exact hdeg_w13
    · exact hdeg_w23
    · exact hdeg_y0
    · exact hdeg_y1
    · exact hdeg_y2
    · exact hdeg_y3
  have ha_const : a_s = C (eval 0 a_s) := MvPolynomial.funext fun w ↦ by
    rw [eval_C]; exact eval_eq_of_deg_zero_outside_st (S := fun _ ↦ False) (fun u _ ↦ (hall_dead u).1) (fun _ h ↦ h.elim)
  have hb_const : b_s = C (eval 0 b_s) := MvPolynomial.funext fun w ↦ by
    rw [eval_C]; exact eval_eq_of_deg_zero_outside_st (S := fun _ ↦ False) (fun u _ ↦ (hall_dead u).2) (fun _ h ↦ h.elim)
  have hα_ne : eval 0 a_s ≠ 0 := fun h0 ↦ has_ne (by rw [ha_const, h0, map_zero])
  refine ⟨-(eval 0 b_s) / (eval 0 a_s), fun w hw0 ↦ ?_⟩
  have hupd : update w (singV 0) 0 = w := by rw [← hw0, update_eq_self]
  have hAw : eval w (pderiv top4V P) = eval w g_s * eval 0 a_s := by
    have h1 : eval w (pderiv top4V P) = eval w A_s := by
      conv_rhs => rw [show A_s = killVarBT (singV 0) (pderiv top4V P) from rfl, eval_killVarBT, hupd]
    rw [h1, hAs_fac, map_mul]
    conv_lhs => rw [ha_const]
    rw [eval_C]
  have hBw : eval w (killVarBT top4V P) = eval w g_s * eval 0 b_s := by
    have h1 : eval w (killVarBT top4V P) = eval w B_s := by
      conv_rhs => rw [show B_s = killVarBT (singV 0) (killVarBT top4V P) from rfl, eval_killVarBT, hupd]
    rw [h1, hBs_fac, map_mul]
    conv_lhs => rw [hb_const]
    rw [eval_C]
  unfold topAt
  rw [map_add, map_mul, eval_C, hAw, hBw]
  field_simp [hα_ne]; ring

/-- **Complete Elimination of `X bot4V ∣ topAt c₀ P` (`[Field K] [Infinite K]`):**
Composes `step3_div_sing0_of_div_bot4V` with `kill_div_sing0_topAt_of_W_w201_ne`! -/
theorem kill_div_bot4V_of_U02_U03 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P) {c₀ : K}
    (hbot : ∀ w : Vertex 4 → K, w bot4V = 0 → eval w (topAt c₀ P) = 0)
    (hA_sing0 : ∃ w : Vertex 4 → K, w (singV 0) = 0 ∧ eval w (pderiv top4V P) ≠ 0)
    (hA_U0_bot : ∃ b : InitialData 4 K, b (initWt1F 0) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0)
    (hU01_w201 : ∃ b : InitialData 4 K, b (initWt2F 0 1) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) 1) (pderiv top4V P) ≠ 0)
    (hU02 : ∃ b : InitialData 4 K, b (initWt2F 0 1) = 0 ∧ b (initWt2F 0 2) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) 2) (pderiv top4V P) ≠ 0)
    (hU03 : ∃ b : InitialData 4 K, b (initWt2F 0 1) = 0 ∧ b (initWt2F 0 3) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) 3) (pderiv top4V P) ≠ 0)
    (hW_w201 : ∃ w : Vertex 4 → K, w (w2VF 0 1) = 0 ∧ eval w (mobiusDisc P (lagW3 2)) ≠ 0)
    (hW_w201_y3 : ∃ w : Vertex 4 → K, w (w2VF 0 1) = 0 ∧ eval w (mobiusDisc P (lagW3 3)) ≠ 0) :
    False := by
  obtain ⟨c₁, hs0⟩ := step3_div_sing0_of_div_bot4V hC hbot hA_sing0 hA_U0_bot hU01_w201 hU02 hU03 hW_w201 hW_w201_y3
  obtain ⟨b, hbz, hreg, hA0, _⟩ := hU01_w201
  exact kill_div_sing0_topAt_of_W_w201_ne hC hs0 ⟨b, hbz, hreg, hA0⟩ hW_w201

/-- **Complete `s = 4` Elimination (`[Field K] [Infinite K]`):**
Closes the entire `s = 4` stratum — including the codimension-2 tail `{bot4V = 0, singV 0 = 0}`
of `s4_reduce_to_codim2` — over EVERY infinite field `K` of arbitrary characteristic! -/
theorem s4_close_complete [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P)
    (hV4 : ∀ w : Vertex 4 → K, (∀ r : Fin 4, w (singV r) = 0) → eval w P = 0)
    (hA_bot : ∃ w : Vertex 4 → K, w bot4V = 0 ∧ eval w (pderiv top4V P) ≠ 0)
    (hA_sing0 : ∃ w : Vertex 4 → K, w (singV 0) = 0 ∧ eval w (pderiv top4V P) ≠ 0)
    (hA_min4 : ∀ (q : Fin 4) (m : Fin 5), m ≠ (0 : Fin 5).succAbove q →
      ∃ b : InitialData 4 K, (∀ r : Fin 4, b (initWt1F (((0 : Fin 5).succAbove q).succAbove r)) = 0) ∧
        eval (lower4 b m) (pderiv top4V P) ≠ 0)
    (hUj_ne : ∀ q : Fin 4, ∃ b : InitialData 4 K,
      (∀ r : Fin 4, b (initWt1F (((0 : Fin 5).succAbove q).succAbove r)) = 0) ∧
      (∀ m : Fin 5, m ≠ (0 : Fin 5).succAbove q → eval (lower4 b m) (pderiv top4V P) ≠ 0) ∧
      (eval (upLimB b (lowVal P b) ((0 : Fin 5).succAbove q)) (pderiv top4V P) ≠ 0 ∨
       eval (upLimB b (lowVal P b) ((0 : Fin 5).succAbove q)) (killVarBT top4V P) ≠ 0))
    (hW_sweep : ∀ (q : Fin 4) (i : Fin 3),
      let m := (0 : Fin 5).succAbove (q.succAbove i)
      ∃ (v : InitialVertex 4) (b : InitialData 4 K),
        v.1 0 = false ∧ v.1 m = false ∧
        (∀ r : Fin 4, v ≠ initWt1F (((0 : Fin 5).succAbove q).succAbove r)) ∧
        (∀ i' : Fin 3, i' ≠ i → v.1 ((0 : Fin 5).succAbove (q.succAbove i')) = true) ∧
        (∀ r : Fin 4, b (initWt1F (((0 : Fin 5).succAbove q).succAbove r)) = 0) ∧
        eval (lower4 b m) (mobiusDisc P (Fin.removeNth m v.1)) ≠ 0)
    (hA_up : ∀ i j : Fin 5, i ≠ j → ∃ b : InitialData 4 K,
      b (initWt1F i) = 0 ∧ b (initWt1F j) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) i) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) j) (pderiv top4V P) ≠ 0)
    (hA_U0_bot : ∃ b : InitialData 4 K, b (initWt1F 0) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0)
    (hU01_w201 : ∃ b : InitialData 4 K, b (initWt2F 0 1) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) 1) (pderiv top4V P) ≠ 0)
    (hU02 : ∃ b : InitialData 4 K, b (initWt2F 0 1) = 0 ∧ b (initWt2F 0 2) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) 2) (pderiv top4V P) ≠ 0)
    (hU03 : ∃ b : InitialData 4 K, b (initWt2F 0 1) = 0 ∧ b (initWt2F 0 3) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) 0) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) 3) (pderiv top4V P) ≠ 0)
    (hW_w201 : ∃ w : Vertex 4 → K, w (w2VF 0 1) = 0 ∧ eval w (mobiusDisc P (lagW3 2)) ≠ 0)
    (hW_w201_y3 : ∃ w : Vertex 4 → K, w (w2VF 0 1) = 0 ∧ eval w (mobiusDisc P (lagW3 3)) ≠ 0) :
    False := by
  obtain ⟨c₀, hbot, _⟩ :=
    s4_step123_reduction hC hV4 hA_bot hA_sing0 hA_min4 hUj_ne hW_sweep hA_up hA_U0_bot hU01_w201
  exact kill_div_bot4V_of_U02_U03 hC hbot hA_sing0 hA_U0_bot hU01_w201 hU02 hU03 hW_w201 hW_w201_y3

end S4Tail

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc
