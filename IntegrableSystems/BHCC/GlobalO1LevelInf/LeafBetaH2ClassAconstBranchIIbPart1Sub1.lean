module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIa

/-!
# Constant-ratio and polynomial evaluation tools

Part 1 of the Branch `(II'b)` elimination.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section BranchIIbKill

variable {K : Type*} [Field K]

namespace LeafBetaH2ClassAconstBranchIIbPart1Internal
end LeafBetaH2ClassAconstBranchIIbPart1Internal

open LeafBetaH2ClassAconstBranchIIbPart1Internal

def w23SubB : NonTop4 := w2Sub 2 3 (by decide)
def w13SubB : NonTop4 := w2Sub 1 3 (by decide)
def w12SubB : NonTop4 := w2Sub 1 2 (by decide)
def w01SubB : NonTop4 := w2Sub 0 1 (by decide)
def w02SubB : NonTop4 := w2Sub 0 2 (by decide)
def w03SubB : NonTop4 := w2Sub 0 3 (by decide)
def bSubB : NonTop4 := ⟨fun _ ↦ false, by decide⟩

/-- Helper: `v ∉ (evalZeroVar u Q).vars` whenever `v ∉ Q.vars`. -/
theorem notMem_vars_ez_of_notMem {σ : Type*} [Fintype σ] [DecidableEq σ]
    (Q : MvPolynomial σ K) (u v : σ) (hQv : v ∉ Q.vars) : v ∉ (evalZeroVar u Q).vars := fun hv ↦ by
  have hsub := vars_aeval_sub _ Q hv; simp only [Finset.mem_biUnion] at hsub
  obtain ⟨w, hw, hvw⟩ := hsub; split_ifs at hvw with hwu
  · simp at hvw
  · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; exact hQv (hvw ▸ hw)

/-- Helper: `v ∉ (pderiv u Q).vars` whenever `v ∉ Q.vars`. -/
theorem notMem_vars_pd_of_notMem {σ : Type*} [Fintype σ] [DecidableEq σ]
    (Q : MvPolynomial σ K) (u v : σ) (hQv : v ∉ Q.vars) : v ∉ (pderiv u Q).vars := fun hv ↦
  hQv (vars_pderiv_sub u Q hv)

/-! ## 1. `U₁`-anchored constant-ratio lemma and kill of `B₁ = C k * A₀` -/

/-- Closed decidable identity: `edgeY5 1 r = lowerInitSub r (lagW3 (dIdx r 1))` for `r ≠ 1`. -/
private theorem edgeY5_1_eq_lowerInitSub_lagW3 (r : Fin 5) (hr : r ≠ 1) :
    edgeY5 1 r hr.symm = lowerInitSub r ⟨lagW3 (dIdx r 1), lagW3_ne_top4V _⟩ := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
  exact edgeY5_eq_lowerInitSub_lagW3 1 j

/-- Closed decidable identity: `upSlot r 1 = w3Sub 1` for every `r ∈ {2, 3, 4}`. -/
theorem upSlot_one_eq_w3Sub_1 (r : Fin 5) (hr : r = 2 ∨ r = 3 ∨ r = 4) :
    upSlot r 1 = w3Sub 1 := by
  rcases hr with rfl | rfl | rfl <;> decide

/-- Helper: if `F, G` (on `U₁`) and `F', G'` (on `U_r`, `r ∈ {2, 3, 4}`) are multiaffine with
`w3Sub 1 ∉ F'.vars ∪ G'.vars` and `w3Sub 0 ∉ F'.vars ∪ G'.vars` (wait: only `w3Sub 1 ∉ F'.vars ∪ G'.vars`
is needed because `edgeY5 1 r` moves `L_r` and `L_1`, and `U_r`'s slot for `L_1` is `w3Sub 1`!),
`G' ≠ 0`, and `F(U₁) G'(U_r) = F'(U_r) G(U₁)` on an open locus, then
`pairWronskian F G (upSlot 1 r) = 0`. -/
theorem pairWronskian_upSlot1_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {F G F' G' : MvPolynomial NonTop4 K}
    (hF : ∀ v, F.degreeOf v ≤ 1) (hG : ∀ v, G.degreeOf v ≤ 1)
    (hG' : ∀ v, G'.degreeOf v ≤ 1) (hG'ne : G' ≠ 0)
    (hF'y1 : w3Sub 1 ∉ F'.vars) (hG'y1 : w3Sub 1 ∉ G'.vars)
    {r : Fin 5} (hr : r = 2 ∨ r = 3 ∨ r = 4)
    (Gopen : MvPolynomial (InitialVertex 4) K) (hGopen : Gopen ≠ 0)
    (heq : ∀ (a : InitialData 4 K), eval a Gopen ≠ 0 →
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        eval (upperProf P a 1) F * eval (upperProf P a r) G' =
          eval (upperProf P a r) F' * eval (upperProf P a 1) G) :
    pairWronskian F G (upSlot 1 r) = 0 := by
  have hMA := h.multiAffine
  have hr1 : r ≠ 1 := by rcases hr with rfl | rfl | rfl <;> decide
  let e : InitialVertex 4 := edgeY5 1 r hr1.symm
  let s : NonTop4 := ⟨lagW3 (dIdx r 1), lagW3_ne_top4V _⟩
  have he_eq : e = lowerInitSub r s := edgeY5_1_eq_lowerInitSub_lagW3 r hr1
  have hW_ne : rename (lowerInitSub r) (wronskianSub P s) ≠ 0 := fun h0 ↦
    wronskianSub_ne_zero h.irreducible h.fullSupport hMA s
      (MvPolynomial.rename_injective _ (lowerInitSub_injective r) (h0.trans (map_zero _).symm))
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  let Hopen : MvPolynomial (InitialVertex 4) K :=
    Gopen * rename (lowerInitSub r) (wronskianSub P s) * clearedUpperEval P r G'
  have hHopen : Hopen ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGopen hW_ne) (clearedUpperEval_ne_zero h r hG' hG'ne)
  refine eq_zero_of_eval_upperProf_zero h 1 (pairWronskian F G (upSlot 1 r)) Hopen hHopen fun a haH haA ↦ ?_
  rw [map_mul, map_mul] at haH
  have haGopen : eval a Gopen ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul haH)
  have haW : eval a (rename (lowerInitSub r) (wronskianSub P s)) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul haH)
  have haG'r : eval (upperProf P a r) G' ≠ 0 := by
    have hcl := right_ne_zero_of_mul haH
    rw [eval_clearedUpperEval r hG' a (fun k _ ↦ haA k)] at hcl
    exact right_ne_zero_of_mul hcl
  let Gbad : MvPolynomial (InitialVertex 4) K := Gopen * (∏ m : Fin 5, lowerA4 (polyFn P) m)
  have haGbad : eval a Gbad ≠ 0 := by
    rw [map_mul, map_prod]; exact mul_ne_zero haGopen (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m)
  obtain ⟨t₁, t₂, ht₁_bad, ht₂_bad, _, _, hzne⟩ :=
    exists_two_lowerZ_of_wronskian hMA he_eq a haW Gbad haGbad
  have ht_ok (t : K) (hbad : eval (update a e t) Gbad ≠ 0) :
      eval (update a e t) Gopen ≠ 0 ∧ ∀ m : Fin 5, eval (update a e t) (lowerA4 (polyFn P) m) ≠ 0 := by
    rw [map_mul, map_prod] at hbad
    exact ⟨left_ne_zero_of_mul hbad, fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hbad)) m (Finset.mem_univ m)⟩
  obtain ⟨ht₁G, ht₁A⟩ := ht_ok t₁ ht₁_bad
  obtain ⟨ht₂G, ht₂A⟩ := ht_ok t₂ ht₂_bad
  have hUr_eq (Q : MvPolynomial NonTop4 K) (hQy1 : w3Sub 1 ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e t) r) Q = eval (upperProf P a r) Q := by
    refine eval_congr_vars fun u hu ↦ ?_
    by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
    · rw [upperProf_of_lt P _ r u hw, upperProf_of_lt P _ r u hw]
      have hne : (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) ≠ e := fun heq ↦ by
        have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 r) heq
        simp only [Fin.insertNth_apply_same, e, edgeY5_val] at h1
        have hf : decide (r ≠ 1 ∧ r ≠ r) = false := by simp
        rw [hf] at h1; exact Bool.noConfusion h1
      exact update_of_ne hne t a
    · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt r u hw
      set m := missCoord (Fin.insertNth r true u.1)
      rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
      have hm1 : m ≠ 1 := fun hm1' ↦ hQy1 (by
        rw [← upSlot_one_eq_w3Sub_1 r hr, ← hm1', ← heq_u]; exact hu)
      exact lowerZ_update_of_not_mem hMA id a m e t (edgeY5_not_in_lower hr1.symm hm1 hne_m)
  have hU1_eq (t : K) :
      upperProf P (update a e t) 1 = update (upperProf P a 1) (upSlot 1 r) (lowerZ P id (update a e t) r) := by
    funext u
    by_cases hu : u = upSlot 1 r
    · subst hu; rw [update_self, upperProf_upSlot P _ hr1]
    · rw [update_of_ne hu]
      by_cases hw : Cube.weight (Fin.insertNth 1 true u.1) < 4
      · rw [upperProf_of_lt P _ 1 u hw, upperProf_of_lt P _ 1 u hw]
        have hne : (⟨Fin.insertNth 1 true u.1, hw⟩ : InitialVertex 4) ≠ e := fun heq ↦ by
          have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 1) heq
          simp only [Fin.insertNth_apply_same, e, edgeY5_val] at h1
          have hf : decide ((1 : Fin 5) ≠ 1 ∧ (1 : Fin 5) ≠ r) = false := by simp
          rw [hf] at h1; exact Bool.noConfusion h1
        exact update_of_ne hne t a
      · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 1 u hw
        set m := missCoord (Fin.insertNth 1 true u.1)
        have hmr : m ≠ r := fun hmr' ↦ hu (heq_u.trans (by rw [hmr']))
        rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
        exact lowerZ_update_of_not_mem hMA id a m e t (edgeY5_not_in_lower hr1.symm hne_m hmr)
  have h1 := heq (update a e t₁) ht₁G ht₁A
  have h2 := heq (update a e t₂) ht₂G ht₂A
  rw [hUr_eq F' hF'y1 t₁, hUr_eq G' hG'y1 t₁, hU1_eq t₁] at h1
  rw [hUr_eq F' hF'y1 t₂, hUr_eq G' hG'y1 t₂, hU1_eq t₂] at h2
  have hcross : eval (update (upperProf P a 1) (upSlot 1 r) (lowerZ P id (update a e t₁) r)) F *
      eval (update (upperProf P a 1) (upSlot 1 r) (lowerZ P id (update a e t₂) r)) G =
    eval (update (upperProf P a 1) (upSlot 1 r) (lowerZ P id (update a e t₂) r)) F *
      eval (update (upperProf P a 1) (upSlot 1 r) (lowerZ P id (update a e t₁) r)) G := by
    have hfac : eval (upperProf P a r) G' *
        (eval (update (upperProf P a 1) (upSlot 1 r) (lowerZ P id (update a e t₁) r)) F *
          eval (update (upperProf P a 1) (upSlot 1 r) (lowerZ P id (update a e t₂) r)) G -
        eval (update (upperProf P a 1) (upSlot 1 r) (lowerZ P id (update a e t₂) r)) F *
          eval (update (upperProf P a 1) (upSlot 1 r) (lowerZ P id (update a e t₁) r)) G) = 0 := by
      linear_combination eval (update (upperProf P a 1) (upSlot 1 r) (lowerZ P id (update a e t₂) r)) G * h1 -
        eval (update (upperProf P a 1) (upSlot 1 r) (lowerZ P id (update a e t₁) r)) G * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haG'r)
  exact eval_pairWronskian_eq_zero_of_two_points (hF (upSlot 1 r)) (hG (upSlot 1 r))
    (upperProf P a 1) hzne hcross

set_option maxHeartbeats 1200000 in
/-- **`U₁`-anchored Heterogeneous Constant-Ratio Lemma (`ratio_const_of_equal_upper1_234`):**
Exact twin of `ratio_const_of_equal_upper0_234` anchored at `U₁` against `U_r` (`r ∈ {2, 3, 4}`):
every weight `< 4` vertex with bit `1 = true` has bit `2`, `3`, or `4` equal to `false`! -/
theorem ratio_const_of_equal_upper1_234 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {F G F' G' : MvPolynomial NonTop4 K}
    (hF : ∀ v, F.degreeOf v ≤ 1) (hG : ∀ v, G.degreeOf v ≤ 1)
    (hF' : ∀ v, F'.degreeOf v ≤ 1) (hG' : ∀ v, G'.degreeOf v ≤ 1)
    (hFy0 : w3Sub 0 ∉ F.vars) (hGy0 : w3Sub 0 ∉ G.vars)
    (hF'y1 : w3Sub 1 ∉ F'.vars) (hG'y1 : w3Sub 1 ∉ G'.vars)
    (hGne : G ≠ 0) (hG'ne : G' ≠ 0)
    (hWy_imp : (∀ j : Fin 4, pairWronskian F G (w3Sub j) = 0) →
      ∀ j : Fin 4, pairWronskian F' G' (w3Sub j) = 0)
    (Gopen : MvPolynomial (InitialVertex 4) K) (hGopen : Gopen ≠ 0)
    (heq : ∀ (a : InitialData 4 K), eval a Gopen ≠ 0 →
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
        eval (upperProf P a 1) F * eval (upperProf P a r) G' =
          eval (upperProf P a r) F' * eval (upperProf P a 1) G) :
    ∃ c : K, F = C c * G := by
  have hMA := h.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hWy : ∀ j : Fin 4, pairWronskian F G (w3Sub j) = 0 := by
    intro j; fin_cases j
    · simp [pairWronskian, pderiv_eq_zero_of_notMem_vars hFy0, pderiv_eq_zero_of_notMem_vars hGy0]
    · simpa [show upSlot 1 2 = w3Sub 1 by decide] using
        pairWronskian_upSlot1_eq_zero h hF hG hG' hG'ne hF'y1 hG'y1 (r := 2) (Or.inl rfl)
          Gopen hGopen (fun a haG haA ↦ heq a haG haA 2 (Or.inl rfl))
    · simpa [show upSlot 1 3 = w3Sub 2 by decide] using
        pairWronskian_upSlot1_eq_zero h hF hG hG' hG'ne hF'y1 hG'y1 (r := 3) (Or.inr (Or.inl rfl))
          Gopen hGopen (fun a haG haA ↦ heq a haG haA 3 (Or.inr (Or.inl rfl)))
    · simpa [show upSlot 1 4 = w3Sub 3 by decide] using
        pairWronskian_upSlot1_eq_zero h hF hG hG' hG'ne hF'y1 hG'y1 (r := 4) (Or.inr (Or.inr rfl))
          Gopen hGopen (fun a haG haA ↦ heq a haG haA 4 (Or.inr (Or.inr rfl)))
  have hWy' : ∀ j : Fin 4, pairWronskian F' G' (w3Sub j) = 0 := hWy_imp hWy
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : NonTop4 → K, eval g₀ (G * G') ≠ 0 := by
    by_contra hall; push Not at hall
    exact mul_ne_zero hGne hG'ne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ hall g)
  rw [map_mul] at hg₀
  have hg₀G : eval g₀ G ≠ 0 := left_ne_zero_of_mul hg₀
  have hg₀G' : eval g₀ G' ≠ 0 := right_ne_zero_of_mul hg₀
  let substY (Q : MvPolynomial NonTop4 K) : MvPolynomial NonTop4 K :=
    aeval (fun u : NonTop4 ↦
      if u = w3Sub 0 then C (g₀ (w3Sub 0))
      else if u = w3Sub 1 then C (g₀ (w3Sub 1))
      else if u = w3Sub 2 then C (g₀ (w3Sub 2))
      else if u = w3Sub 3 then C (g₀ (w3Sub 3))
      else X u) Q
  let Fy := substY F; let Gy := substY G
  let F'y := substY F'; let G'y := substY G'
  have hsubstY_rel : ∀ (A B : MvPolynomial NonTop4 K),
      (∀ v, A.degreeOf v ≤ 1) → (∀ v, B.degreeOf v ≤ 1) →
      eval g₀ B ≠ 0 → (∀ j : Fin 4, pairWronskian A B (w3Sub j) = 0) →
      substY A * B = substY B * A ∧ substY B ≠ 0 := by
    intro A B hAd hBd hBg0 hWAB
    have hev_s (Q : MvPolynomial NonTop4 K) (g : NonTop4 → K) :
        eval g (substY Q) =
          eval (update (update (update (update g (w3Sub 3) (g₀ (w3Sub 3))) (w3Sub 2) (g₀ (w3Sub 2)))
            (w3Sub 1) (g₀ (w3Sub 1))) (w3Sub 0) (g₀ (w3Sub 0))) Q := by
      unfold substY; rw [eval_aeval_eq]
      refine congrArg (fun f ↦ MvPolynomial.eval f Q) (funext fun u ↦ ?_)
      by_cases h0 : u = w3Sub 0
      · subst h0; simp
      · by_cases h1 : u = w3Sub 1
        · subst h1; simp [show w3Sub 1 ≠ w3Sub 0 by decide]
        · by_cases h2 : u = w3Sub 2
          · subst h2; simp [show w3Sub 2 ≠ w3Sub 0 by decide, show w3Sub 2 ≠ w3Sub 1 by decide]
          · by_cases h3 : u = w3Sub 3
            · subst h3
              simp [show w3Sub 3 ≠ w3Sub 0 by decide, show w3Sub 3 ≠ w3Sub 1 by decide,
                show w3Sub 3 ≠ w3Sub 2 by decide]
            · simp [h0, h1, h2, h3, update_of_ne]
    have hBne : substY B ≠ 0 := fun h0 ↦ hBg0 (by
      have hev := congrArg (MvPolynomial.eval g₀) h0
      rw [map_zero, hev_s] at hev
      simpa [update_eq_self] using hev)
    refine ⟨?_, hBne⟩
    let B1 : MvPolynomial NonTop4 K := aeval (fun u ↦ if u = w3Sub 3 then C (g₀ (w3Sub 3)) else X u) B
    let B2 : MvPolynomial NonTop4 K := aeval (fun u ↦ if u = w3Sub 2 then C (g₀ (w3Sub 2))
      else if u = w3Sub 3 then C (g₀ (w3Sub 3)) else X u) B
    let B3 : MvPolynomial NonTop4 K := aeval (fun u ↦ if u = w3Sub 1 then C (g₀ (w3Sub 1))
      else if u = w3Sub 2 then C (g₀ (w3Sub 2))
      else if u = w3Sub 3 then C (g₀ (w3Sub 3)) else X u) B
    have hB1 : B1 ≠ 0 := fun h0 ↦ hBg0 (by
      have hev := congrArg (MvPolynomial.eval g₀) h0; rw [map_zero, eval_aeval_eq] at hev
      convert hev using 3; funext u; split_ifs with hu <;> simp [hu])
    have hB2 : B2 ≠ 0 := fun h0 ↦ hBg0 (by
      have hev := congrArg (MvPolynomial.eval g₀) h0; rw [map_zero, eval_aeval_eq] at hev
      convert hev using 3; funext u; split_ifs <;> simp [*])
    have hB3 : B3 ≠ 0 := fun h0 ↦ hBg0 (by
      have hev := congrArg (MvPolynomial.eval g₀) h0; rw [map_zero, eval_aeval_eq] at hev
      convert hev using 3; funext u; split_ifs <;> simp [*])
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := B1 * B2 * B3) (mul_ne_zero (mul_ne_zero hB1 hB2) hB3) fun g hnz ↦ ?_)
    rw [map_mul, map_mul] at hnz
    let g1 := update g (w3Sub 3) (g₀ (w3Sub 3))
    let g2 := update g1 (w3Sub 2) (g₀ (w3Sub 2))
    let g3 := update g2 (w3Sub 1) (g₀ (w3Sub 1))
    have hne1 : eval g1 B ≠ 0 := by
      have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hnz); rw [eval_aeval_eq] at h1
      convert h1 using 3; funext u; by_cases hu : u = w3Sub 3 <;> simp [g1, hu, update_of_ne]
    have hne2 : eval g2 B ≠ 0 := by
      have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul hnz); rw [eval_aeval_eq] at h2
      convert h2 using 3; funext u
      by_cases h2u : u = w3Sub 2
      · subst h2u; simp [g2, g1]
      · by_cases h3u : u = w3Sub 3
        · subst h3u; simp [g2, g1, show w3Sub 3 ≠ w3Sub 2 by decide]
        · simp [g2, g1, h2u, h3u, update_of_ne]
    have hne3 : eval g3 B ≠ 0 := by
      have h3 := right_ne_zero_of_mul hnz; rw [eval_aeval_eq] at h3
      convert h3 using 3; funext u
      by_cases h1u : u = w3Sub 1
      · subst h1u; simp [g3, g2, g1]
      · by_cases h2u : u = w3Sub 2
        · subst h2u; simp [g3, g2, g1, show w3Sub 2 ≠ w3Sub 1 by decide]
        · by_cases h3u : u = w3Sub 3
          · subst h3u; simp [g3, g2, g1, show w3Sub 3 ≠ w3Sub 1 by decide, show w3Sub 3 ≠ w3Sub 2 by decide]
          · simp [g3, g2, g1, h1u, h2u, h3u, update_of_ne]
    have hc1 := cross_update_of_pairWronskian_zero (hAd (w3Sub 3)) (hBd (w3Sub 3)) (hWAB 3) g (g₀ (w3Sub 3))
    have hc2 := cross_update_of_pairWronskian_zero (hAd (w3Sub 2)) (hBd (w3Sub 2)) (hWAB 2) g1 (g₀ (w3Sub 2))
    have hc3 := cross_update_of_pairWronskian_zero (hAd (w3Sub 1)) (hBd (w3Sub 1)) (hWAB 1) g2 (g₀ (w3Sub 1))
    have hc4 := cross_update_of_pairWronskian_zero (hAd (w3Sub 0)) (hBd (w3Sub 0)) (hWAB 0) g3 (g₀ (w3Sub 0))
    have h12 : eval g2 A * eval g B = eval g2 B * eval g A := sub_eq_zero.mp
      ((mul_eq_zero.mp (show eval g1 B * (eval g2 A * eval g B - eval g2 B * eval g A) = 0 by
        linear_combination eval g B * hc2 + eval g2 B * hc1)).resolve_left hne1)
    have h13 : eval g3 A * eval g B = eval g3 B * eval g A := sub_eq_zero.mp
      ((mul_eq_zero.mp (show eval g2 B * (eval g3 A * eval g B - eval g3 B * eval g A) = 0 by
        linear_combination eval g B * hc3 + eval g3 B * h12)).resolve_left hne2)
    have h14 : eval g (substY A) * eval g B = eval g (substY B) * eval g A := by
      rw [hev_s, hev_s]
      exact sub_eq_zero.mp ((mul_eq_zero.mp
        (show eval g3 B * (eval (update g3 (w3Sub 0) (g₀ (w3Sub 0))) A * eval g B -
            eval (update g3 (w3Sub 0) (g₀ (w3Sub 0))) B * eval g A) = 0 by
          linear_combination eval g B * hc4 + eval (update g3 (w3Sub 0) (g₀ (w3Sub 0))) B * h13)).resolve_left hne3)
    rw [map_sub, map_mul, map_mul]; linear_combination h14
  obtain ⟨hFyG_eq, hGy_ne⟩ := hsubstY_rel F G hF hG hg₀G hWy
  obtain ⟨hF'yG'_eq, hG'y_ne⟩ := hsubstY_rel F' G' hF' hG' hg₀G' hWy'
  let dirEmb (r : Fin 5) (u : NonTop4) : InitialVertex 4 :=
    if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then ⟨Fin.insertNth r true u.1, hw⟩
    else ⟨fun _ ↦ false, by decide⟩
  have hvars_substY (Q : MvPolynomial NonTop4 K) :
      ∀ u ∈ (substY Q).vars, u ≠ w3Sub 0 ∧ u ≠ w3Sub 1 ∧ u ≠ w3Sub 2 ∧ u ≠ w3Sub 3 := by
    intro u hu
    have hmv := vars_aeval_sub _ Q hu
    simp only [Finset.mem_biUnion] at hmv
    obtain ⟨w, _, huw⟩ := hmv
    split_ifs at huw with h0 h1 h2 h3
    · simp at huw
    · simp at huw
    · simp at huw
    · simp at huw
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at huw
      subst huw; exact ⟨h0, h1, h2, h3⟩
  have hw_of_substY (Q : MvPolynomial NonTop4 K) (r : Fin 5) {u : NonTop4} (hu : u ∈ (substY Q).vars) :
      Cube.weight (Fin.insertNth r true u.1) < 4 := by
    obtain ⟨h0, h1, h2, h3⟩ := hvars_substY Q u hu
    by_contra hge
    obtain ⟨heq_u, _⟩ := eq_upSlot_of_not_lt r u hge
    have h4 : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 := by
      rw [heq_u]; exact upSlot_mem_w3Sub r (missCoord (Fin.insertNth r true u.1))
    rcases h4 with h4 | h4 | h4 | h4
    · exact h0 h4
    · exact h1 h4
    · exact h2 h4
    · exact h3 h4
  have hev_dir (Q : MvPolynomial NonTop4 K) (r : Fin 5) (a : InitialData 4 K) :
      eval (upperProf P a r) (substY Q) = eval a (rename (dirEmb r) (substY Q)) := by
    rw [eval_rename]
    refine eval_congr_vars fun u hu ↦ ?_
    have hw := hw_of_substY Q r hu
    simp [upperProf_of_lt P a r u hw, dirEmb, hw]
  have hdir_eq : ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
      rename (dirEmb 1) Fy * rename (dirEmb r) G'y =
        rename (dirEmb r) F'y * rename (dirEmb 1) Gy := by
    intro r hr
    let Hbad : MvPolynomial (InitialVertex 4) K :=
      Gopen * (∏ m : Fin 5, lowerA4 (polyFn P) m) *
        clearedUpperEval P 1 G * clearedUpperEval P r G'
    have hHbad : Hbad ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hGopen (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m))
        (clearedUpperEval_ne_zero h 1 hG hGne)) (clearedUpperEval_ne_zero h r hG' hG'ne)
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := Hbad) hHbad fun a ha ↦ ?_)
    rw [map_mul, map_mul, map_mul, map_prod] at ha
    have haG : eval a Gopen ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
      (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
        m (Finset.mem_univ m)
    have haG1 : eval (upperProf P a 1) G ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval 1 hG a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have haG'r : eval (upperProf P a r) G' ≠ 0 := by
      have hcl := right_ne_zero_of_mul ha
      rw [eval_clearedUpperEval r hG' a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have hcross := heq a haG haA r hr
    have he1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hFyG_eq
    have he2 := congrArg (MvPolynomial.eval (upperProf P a r)) hF'yG'_eq
    rw [map_mul, map_mul] at he1 he2
    rw [map_sub, map_mul, map_mul, ← hev_dir F 1 a, ← hev_dir G' r a, ← hev_dir F' r a, ← hev_dir G 1 a]
    have hfac : eval (upperProf P a 1) G * eval (upperProf P a r) G' *
        (eval (upperProf P a 1) Fy * eval (upperProf P a r) G'y -
          eval (upperProf P a r) F'y * eval (upperProf P a 1) Gy) = 0 := by
      linear_combination eval (upperProf P a r) G'y * eval (upperProf P a r) G' * he1 -
        eval (upperProf P a 1) Gy * eval (upperProf P a 1) G * he2 +
        eval (upperProf P a 1) Gy * eval (upperProf P a r) G'y * hcross
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero haG1 haG'r)
  have hsubstY_deg : ∀ (Q : MvPolynomial NonTop4 K) (v : NonTop4), (substY Q).degreeOf v ≤ Q.degreeOf v := fun Q v ↦
    degreeOf_aeval_constOrX_le _ (fun u ↦ by split_ifs <;> simp) Q v
  have hbit_false : ∀ u : NonTop4, Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) 1 true u.1) < 4 →
      (Fin.insertNth (α := fun _ ↦ Bool) 1 true u.1) 2 = false ∨
        (Fin.insertNth (α := fun _ ↦ Bool) 1 true u.1) 3 = false ∨
        (Fin.insertNth (α := fun _ ↦ Bool) 1 true u.1) 4 = false := by decide
  have hW_all : ∀ u : NonTop4, pairWronskian Fy Gy u = 0 := by
    intro u
    by_cases hu : u ∈ Fy.vars ∨ u ∈ Gy.vars
    · have hw : Cube.weight (Fin.insertNth 1 true u.1) < 4 := by
        rcases hu with hu | hu
        · exact hw_of_substY F 1 hu
        · exact hw_of_substY G 1 hu
      have ⟨r, hr, hfalse⟩ : ∃ r : Fin 5, (r = 2 ∨ r = 3 ∨ r = 4) ∧
          (Fin.insertNth (α := fun _ ↦ Bool) 1 true u.1) r = false := by
        rcases hbit_false u hw with h2 | h3 | h4
        · exact ⟨2, Or.inl rfl, h2⟩
        · exact ⟨3, Or.inr (Or.inl rfl), h3⟩
        · exact ⟨4, Or.inr (Or.inr rfl), h4⟩
      let e : InitialVertex 4 := ⟨Fin.insertNth 1 true u.1, hw⟩
      have he_not_r : ∀ Q : MvPolynomial NonTop4 K, e ∉ (rename (dirEmb r) (substY Q)).vars := by
        intro Q hmem
        obtain ⟨v, hv, hve⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename (dirEmb r) (substY Q) hmem)
        have hbit : (dirEmb r v).1 r = true := by simp [dirEmb, hw_of_substY Q r hv]
        rw [hve] at hbit; exact Bool.noConfusion (hbit.symm.trans hfalse)
      have he_pre : ∀ (Q : MvPolynomial NonTop4 K) (v : NonTop4), v ∈ (substY Q).vars →
          dirEmb 1 v = e → v = u := by
        intro Q v hv hve
        have hwv := hw_of_substY Q 1 hv
        simp only [dirEmb, hwv, ↓reduceDIte, e, Subtype.mk.injEq] at hve
        exact Subtype.ext (insertNth_bool_injective 1 true hve)
      have hG'yr_ne : rename (dirEmb r) G'y ≠ 0 := by
        intro h0; apply hG'y_ne
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_
        let a : InitialData 4 K := fun w ↦
          if hbit : w.1 r = true then
            let v4 : Vertex 4 := fun i ↦ w.1 (r.succAbove i)
            if htop : v4 = top4V then 0 else g ⟨v4, htop⟩
          else 0
        have hev := congrArg (MvPolynomial.eval a) h0
        rw [map_zero, eval_rename] at hev
        have hfn : ∀ v ∈ G'y.vars, (a ∘ dirEmb r) v = g v := fun v hv ↦ by
          have hwv := hw_of_substY G' r hv
          simp only [Function.comp_apply, dirEmb, hwv, ↓reduceDIte]
          have hbit : (Fin.insertNth (α := fun _ ↦ Bool) r true v.1) r = true := Fin.insertNth_apply_same (α := fun _ ↦ Bool) r true v.1
          have hv4 : (fun i : Fin 4 ↦ (Fin.insertNth (α := fun _ ↦ Bool) r true v.1) (r.succAbove i)) = v.1 :=
            funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) r true v.1 i
          dsimp only [a]; rw [dite_eq_left hbit]
          have htop : (fun i : Fin 4 ↦ (Fin.insertNth (α := fun _ ↦ Bool) r true v.1) (r.succAbove i)) ≠ top4V := by
            rw [hv4]; exact v.2
          rw [dite_eq_right htop]; exact congrArg g (Subtype.ext hv4)
        rwa [eval_congr_vars hfn] at hev
      have hren_W1 : rename (dirEmb 1) (pairWronskian Fy Gy u) = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := rename (dirEmb r) G'y) hG'yr_ne fun a haG'yr ↦ ?_
        have h1 := congrArg (MvPolynomial.eval (update a e 1)) (hdir_eq r hr)
        have h0 := congrArg (MvPolynomial.eval (update a e 0)) (hdir_eq r hr)
        simp only [map_mul] at h1 h0
        have hr_const (Q : MvPolynomial NonTop4 K) (t : K) :
            eval (update a e t) (rename (dirEmb r) (substY Q)) =
              eval a (rename (dirEmb r) (substY Q)) :=
          eval_congr_vars fun w hw' ↦ Function.update_of_ne (fun heq ↦ by subst heq; exact he_not_r Q hw') t a
        have hr1_upd (Q : MvPolynomial NonTop4 K) (t : K) :
            eval (update a e t) (rename (dirEmb 1) (substY Q)) =
              eval (update (a ∘ dirEmb 1) u t) (substY Q) := by
          rw [eval_rename]
          refine eval_congr_vars fun v hv ↦ ?_
          by_cases hvu : v = u
          · subst hvu; dsimp only [Function.comp_apply, dirEmb]; rw [dite_eq_left hw]; simp [e]
          · have hne : dirEmb 1 v ≠ e := fun heq ↦ hvu (he_pre Q v hv heq)
            simp [hvu, update_of_ne hne]
        rw [hr_const F' 1, hr_const G' 1, hr1_upd F 1, hr1_upd G 1] at h1
        rw [hr_const F' 0, hr_const G' 0, hr1_upd F 0, hr1_upd G 0] at h0
        have hcross : eval (update (a ∘ dirEmb 1) u 1) Fy * eval (update (a ∘ dirEmb 1) u 0) Gy =
            eval (update (a ∘ dirEmb 1) u 0) Fy * eval (update (a ∘ dirEmb 1) u 1) Gy := by
          have hfac : eval a (rename (dirEmb r) G'y) *
              (eval (update (a ∘ dirEmb 1) u 1) Fy * eval (update (a ∘ dirEmb 1) u 0) Gy -
                eval (update (a ∘ dirEmb 1) u 0) Fy * eval (update (a ∘ dirEmb 1) u 1) Gy) = 0 := by
            linear_combination eval (update (a ∘ dirEmb 1) u 0) Gy * h1 -
              eval (update (a ∘ dirEmb 1) u 1) Gy * h0
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haG'yr)
        rw [eval_rename]
        exact eval_pairWronskian_eq_zero_of_two_points ((hsubstY_deg F u).trans (hF u))
          ((hsubstY_deg G u).trans (hG u)) (a ∘ dirEmb 1) one_ne_zero hcross
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_
      let a : InitialData 4 K := fun w ↦
        if hbit : w.1 1 = true then
          let v4 : Vertex 4 := fun i ↦ w.1 ((1 : Fin 5).succAbove i)
          if htop : v4 = top4V then 0 else g ⟨v4, htop⟩
        else 0
      have hev := congrArg (MvPolynomial.eval a) hren_W1
      rw [map_zero, eval_rename] at hev
      have hfn : ∀ v ∈ (pairWronskian Fy Gy u).vars, (a ∘ dirEmb 1) v = g v := fun v hv ↦ by
        have hvFG : v ∈ Fy.vars ∨ v ∈ Gy.vars := by
          unfold pairWronskian at hv
          rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := _) (q := _) hv) with hL | hR
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hL) with h1 | h2
            · exact Or.inl (vars_pderiv_sub u Fy h1)
            · exact Or.inr h2
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hR) with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (vars_pderiv_sub u Gy h2)
        have hwv : Cube.weight (Fin.insertNth 1 true v.1) < 4 := by
          rcases hvFG with h1 | h2
          · exact hw_of_substY F 1 h1
          · exact hw_of_substY G 1 h2
        simp only [Function.comp_apply, dirEmb, hwv, ↓reduceDIte]
        have hbit : (Fin.insertNth (α := fun _ ↦ Bool) 1 true v.1) 1 = true := Fin.insertNth_apply_same (α := fun _ ↦ Bool) 1 true v.1
        have hv4 : (fun i : Fin 4 ↦ (Fin.insertNth (α := fun _ ↦ Bool) 1 true v.1) ((1 : Fin 5).succAbove i)) = v.1 :=
          funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) 1 true v.1 i
        dsimp only [a]; rw [dite_eq_left hbit]
        have htop : (fun i : Fin 4 ↦ (Fin.insertNth (α := fun _ ↦ Bool) 1 true v.1) ((1 : Fin 5).succAbove i)) ≠ top4V := by
          rw [hv4]; exact v.2
        rw [dite_eq_right htop]; exact congrArg g (Subtype.ext hv4)
      rwa [eval_congr_vars hfn] at hev
    · push Not at hu
      simp [pairWronskian, pderiv_eq_zero_of_notMem_vars hu.1, pderiv_eq_zero_of_notMem_vars hu.2]
  obtain ⟨c, hc⟩ := ratio_const_of_all_pairWronskian_zero
    (fun v ↦ (hsubstY_deg F v).trans (hF v)) (fun v ↦ (hsubstY_deg G v).trans (hG v)) hGy_ne hW_all
  refine ⟨c, ?_⟩
  have hmul : Gy * (F - C c * G) = 0 := by rw [mul_sub, ← hFyG_eq, hc]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hGy_ne)

namespace LeafBetaH2ClassAconstBranchIIbPart1Internal

/-- Helper: if `topASub P = A₀ + X (w3Sub 0) * A₁`, `topBSub P = X (w3Sub 0) * (C k * A₀)` (`k ≠ 0`),
and `A₁ = C c * A₀`, then `A₀ ∣ P` and `A₀|_{S₁} = 0` (so `A₀` is a non-unit!), contradicting `h.irreducible`. -/
theorem not_A1_and_B1_proportional_A0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0)
    {k c : K} (hk : k ≠ 0)
    (hB1_eq : pderiv (w3Sub 0) (topBSub P) = C k * evalZeroVar (w3Sub 0) (topASub P))
    (hA1_eq : pderiv (w3Sub 0) (topASub P) = C c * evalZeroVar (w3Sub 0) (topASub P)) :
    False := by
  have hMA := h.multiAffine
  set A₀ := evalZeroVar (w3Sub 0) (topASub P)
  have hA_eq : topASub P = A₀ * (1 + C c * X (w3Sub 0)) := by
    have hdec := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0))
    rw [hA1_eq] at hdec; linear_combination hdec
  have hB_eq : topBSub P = A₀ * (C k * X (w3Sub 0)) := by
    have hdec := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0))
    rw [hB0, hB1_eq] at hdec; linear_combination hdec
  have hA_ren : rename (Subtype.val : NonTop4 → Vertex 4) (topASub P) = pderiv top4V P := by
    rw [topASub, rename_val_restrictNonTop]
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial (Vertex 4) K)) one_ne_zero fun f _ ↦ ?_)
    rw [map_sub, eval_evalZeroVar]
    have heq := eval_congr_vars (a := update f top4V 0) (b := f) (p := pderiv top4V P)
      (fun u hu ↦ Function.update_of_ne (fun he ↦ by subst he; exact notMem_vars_pderiv_of_degreeOf_le_one (hMA top4V) hu) 0 f)
    rw [heq, sub_self]
  have hB_ren : rename (Subtype.val : NonTop4 → Vertex 4) (topBSub P) = evalZeroVar top4V P := by
    rw [topBSub, rename_val_restrictNonTop]
  have hP_fac : P = rename Subtype.val A₀ *
      (X top4V * (1 + C c * X (w3Sub 0).1) + C k * X (w3Sub 0).1) := by
    have hdec := eq_X_mul_pderiv_add_evalZeroVar (hMA top4V)
    rw [← hA_ren, ← hB_ren, hA_eq, hB_eq] at hdec
    simp only [map_mul, map_add, map_one, rename_C, rename_X] at hdec
    linear_combination hdec
  rcases h.irreducible.isUnit_or_isUnit hP_fac with hU1 | hU2
  · obtain ⟨u, hu_u, hu⟩ := isUnit_iff_eq_C_of_isReduced.mp hU1
    have hu_ne : u ≠ 0 := isUnit_iff_ne_zero.mp hu_u
    have hA0_C : A₀ = C u := MvPolynomial.rename_injective Subtype.val Subtype.val_injective (by
      rw [rename_C]; exact hu)
    have hBs1' : rename s1Collapse4 (topBSub P) = C (u * k) * X (s1Collapse4 (w3Sub 0)) := by
      rw [hB_eq, hA0_C]; simp only [map_mul, rename_C, rename_X]; ring
    rw [hBs1'] at hBs1
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) hBs1
    simp only [map_zero, map_mul, eval_C, eval_X, mul_one] at hev
    exact mul_ne_zero hu_ne hk hev
  · obtain ⟨u, _, hu⟩ := isUnit_iff_eq_C_of_isReduced.mp hU2
    have hpd : pderiv top4V (X top4V * (1 + C c * X (w3Sub 0).1) + C k * X (w3Sub 0).1) = 0 := by
      rw [hu, pderiv_C]
    have hne_top : (w3Sub 0).1 ≠ top4V := (w3Sub 0).2
    have hpd' : pderiv top4V (X top4V * (1 + C c * X (w3Sub 0).1) + C k * X (w3Sub 0).1) =
        1 + C c * X (w3Sub 0).1 := by
      rw [map_add, Derivation.leibniz, Derivation.leibniz, pderiv_X_self, pderiv_C,
        pderiv_X_of_ne hne_top, map_add, pderiv_one, Derivation.leibniz, pderiv_C,
        pderiv_X_of_ne hne_top]
      simp
    rw [hpd'] at hpd
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) hpd
    simp at hev

end LeafBetaH2ClassAconstBranchIIbPart1Internal

def upperInitSub (r : Fin 5) (u : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then ⟨Fin.insertNth r true u.1, hw⟩ else edgeY5 0 1 (by decide)

/-- Helper: every nonzero multivariate polynomial over an infinite field has a nonzero evaluation. -/
theorem exists_eval_ne_zero_of_ne_zero [Infinite K] {σ : Type*} [Fintype σ]
    {F : MvPolynomial σ K} (hF : F ≠ 0) : ∃ a : σ → K, eval a F ≠ 0 := by
  by_contra hall; push Not at hall
  exact hF (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial σ K))
    one_ne_zero fun a _ ↦ hall a)

/-- Closed helper: inserting `true` at `r` into any `NonTop4` outside `{w3Sub 0..3}` stays `< 4` in weight. -/
theorem weight_insertNth_lt_four_of_ne_w3 (r : Fin 5) (u : NonTop4)
    (h0 : u ≠ w3Sub 0) (h1 : u ≠ w3Sub 1) (h2 : u ≠ w3Sub 2) (h3 : u ≠ w3Sub 3) :
    Cube.weight (Fin.insertNth r true u.1) < 4 := by
  fin_cases r <;> revert u h0 h1 h2 h3 <;> decide

/-- Closed helper: if `⟨Fin.insertNth r true u.1, hw⟩ = e` and `upperInitSub r v = e` (with `v` of weight `< 4` after `insertNth`), then `u = v`. -/
theorem eq_of_insertNth_eq_upperInitSub (r : Fin 5) (u v : NonTop4)
    (hw : Cube.weight (Fin.insertNth r true u.1) < 4)
    (hv : Cube.weight (Fin.insertNth r true v.1) < 4)
    {e : InitialVertex 4}
    (heq : (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) = e)
    (hv_eq : upperInitSub r v = e) : u = v := by
  have h1 : Fin.insertNth (α := fun _ ↦ Bool) r true u.1 = Fin.insertNth (α := fun _ ↦ Bool) r true v.1 := by
    have h2 := congrArg Subtype.val (heq.trans hv_eq.symm)
    dsimp only [upperInitSub] at h2; rwa [dite_eq_left hv] at h2
  exact Subtype.ext (insertNth_bool_injective r true h1)

/-- Closed helper: `upperProf P a r v = a e` when `upperInitSub r v = e` and `v` has `< 4`-weight image. -/
theorem upperProf_eq_of_upperInitSub {P : MvPolynomial (Vertex 4) K} (a : InitialData 4 K)
    (r : Fin 5) (v : NonTop4) (hv : Cube.weight (Fin.insertNth r true v.1) < 4)
    {e : InitialVertex 4} (he : upperInitSub r v = e) :
    upperProf P a r v = a e := by
  rw [upperProf_of_lt P a r v hv, ← he]; simp only [upperInitSub, dite_eq_left hv]

/-- Helper: `rename (upperInitSub r) Q = 0 ↔ Q = 0` when `w3Sub 0..3 ∉ Q.vars`. -/
theorem rename_upperInitSub_eq_zero_iff [Infinite K] (r : Fin 5) {Q : MvPolynomial NonTop4 K}
    (h0 : w3Sub 0 ∉ Q.vars) (h1 : w3Sub 1 ∉ Q.vars) (h2 : w3Sub 2 ∉ Q.vars) (h3 : w3Sub 3 ∉ Q.vars) :
    rename (upperInitSub r) Q = 0 ↔ Q = 0 := by
  refine ⟨fun hren ↦ ?_, fun hQ ↦ by rw [hQ, map_zero]⟩
  let inv : InitialVertex 4 → NonTop4 := fun e ↦
    if hne : Fin.removeNth r e.1 ≠ top4V then ⟨Fin.removeNth r e.1, hne⟩ else bSubB
  have hinv_u : ∀ u ∈ Q.vars, inv (upperInitSub r u) = u := fun u hu ↦ by
    have hw : Cube.weight (Fin.insertNth r true u.1) < 4 :=
      weight_insertNth_lt_four_of_ne_w3 r u (fun h' ↦ h0 (h' ▸ hu)) (fun h' ↦ h1 (h' ▸ hu))
        (fun h' ↦ h2 (h' ▸ hu)) (fun h' ↦ h3 (h' ▸ hu))
    dsimp only [inv, upperInitSub]
    rw [dite_eq_left hw]
    have hrem : Fin.removeNth r (Fin.insertNth (α := fun _ ↦ Bool) r true u.1) = u.1 :=
      Fin.removeNth_insertNth (α := fun _ ↦ Bool) r true u.1
    rw [dite_eq_left (by rw [hrem]; exact u.2)]
    exact Subtype.ext hrem
  have hren' := congrArg (rename inv) hren
  rw [map_zero, rename_rename] at hren'
  rw [← hren']
  refine MvPolynomial.funext fun g ↦ ?_
  rw [eval_rename]
  exact eval_congr_vars fun u hu ↦ by simp only [Function.comp_apply, hinv_u u hu]

/-- Helper: `rename (upperInitSub r) Q ≠ 0` when `Q ≠ 0` and `w3Sub 0..3 ∉ Q.vars`. -/
theorem rename_upperInitSub_ne_zero [Infinite K] (r : Fin 5) {Q : MvPolynomial NonTop4 K}
    (h0 : w3Sub 0 ∉ Q.vars) (h1 : w3Sub 1 ∉ Q.vars) (h2 : w3Sub 2 ∉ Q.vars) (h3 : w3Sub 3 ∉ Q.vars)
    (hQ : Q ≠ 0) : rename (upperInitSub r) Q ≠ 0 :=
  fun hren ↦ hQ ((rename_upperInitSub_eq_zero_iff r h0 h1 h2 h3).mp hren)

/-- Helper: `pderiv (upperInitSub r u) (rename (upperInitSub r) Q) = rename (upperInitSub r) (pderiv u Q)`
when `u` has `< 4`-weight image and `w3Sub 0..3 ∉ Q.vars`. -/
theorem pderiv_rename_upperInitSub [Infinite K] (r : Fin 5) (u : NonTop4)
    (hu : Cube.weight (Fin.insertNth r true u.1) < 4)
    {Q : MvPolynomial NonTop4 K}
    (h0 : w3Sub 0 ∉ Q.vars) (h1 : w3Sub 1 ∉ Q.vars) (h2 : w3Sub 2 ∉ Q.vars) (h3 : w3Sub 3 ∉ Q.vars) :
    pderiv (upperInitSub r u) (rename (upperInitSub r) Q) = rename (upperInitSub r) (pderiv u Q) := by
  let f_strip : NonTop4 → MvPolynomial NonTop4 K := fun w ↦
    if w = w3Sub 0 ∨ w = w3Sub 1 ∨ w = w3Sub 2 ∨ w = w3Sub 3 then 0 else X w
  have hstrip : aeval f_strip Q = Q := by
    refine MvPolynomial.funext fun g ↦ ?_
    have hev : ∀ R : MvPolynomial NonTop4 K, eval g (aeval f_strip R) = eval (fun w ↦ eval g (f_strip w)) R := fun R ↦ by
      induction R using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p w ih => rw [map_mul, map_mul, map_mul, aeval_X, eval_X, ih]
    rw [hev]
    refine eval_congr_vars fun w hw ↦ ?_
    dsimp only [f_strip]
    rw [ite_eq_right (by rintro (rfl | rfl | rfl | rfl); exact h0 hw; exact h1 hw; exact h2 hw; exact h3 hw), eval_X]
  have hind : ∀ R : MvPolynomial NonTop4 K,
      pderiv (upperInitSub r u) (rename (upperInitSub r) (aeval f_strip R)) =
        rename (upperInitSub r) (pderiv u (aeval f_strip R)) := fun R ↦ by
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p w ih =>
      simp only [map_mul, aeval_X]
      by_cases hw3 : w = w3Sub 0 ∨ w = w3Sub 1 ∨ w = w3Sub 2 ∨ w = w3Sub 3
      · dsimp only [f_strip]; rw [ite_eq_left hw3]; simp
      · dsimp only [f_strip]; rw [ite_eq_right hw3]
        conv_lhs => arg 2; rw [rename_X]
        rw [Derivation.leibniz, Derivation.leibniz, ih]
        simp only [smul_eq_mul, map_add, map_mul, rename_X]
        by_cases hwu : w = u
        · subst hwu; rw [pderiv_X_self, pderiv_X_self, map_one]
        · have hw_lt : Cube.weight (Fin.insertNth r true w.1) < 4 := by
            push Not at hw3
            exact weight_insertNth_lt_four_of_ne_w3 r w hw3.1 hw3.2.1 hw3.2.2.1 hw3.2.2.2
          have hne : upperInitSub r w ≠ upperInitSub r u := fun heq ↦
            hwu (eq_of_insertNth_eq_upperInitSub r w u hw_lt hu (by
              have h' := heq; dsimp only [upperInitSub] at h'; rwa [dite_eq_left hw_lt] at h') rfl)
          rw [pderiv_X_of_ne hne, pderiv_X_of_ne hwu, map_zero]
  rw [← hstrip, hind Q]

/-- Closed helper: `upperInitSub r` is injective on `< 4`-weight vertices. -/
theorem eq_of_upperInitSub_eq (r : Fin 5) {u v : NonTop4}
    (hu : Cube.weight (Fin.insertNth r true u.1) < 4)
    (hv : Cube.weight (Fin.insertNth r true v.1) < 4)
    (h : upperInitSub r u = upperInitSub r v) : u = v := by
  have h1 : (⟨Fin.insertNth r true u.1, hu⟩ : InitialVertex 4) = upperInitSub r v := by
    have h' := h; dsimp only [upperInitSub] at h'; rwa [dite_eq_left hu] at h'
  exact eq_of_insertNth_eq_upperInitSub r u v hu hv h1 rfl

/-- Closed helper: `(upperInitSub r u).1 r = true` whenever `Cube.weight (Fin.insertNth r true u.1) < 4`. -/
theorem upperInitSub_bit_same (r : Fin 5) {u : NonTop4} (hu : Cube.weight (Fin.insertNth r true u.1) < 4) :
    (upperInitSub r u).1 r = true := by
  dsimp only [upperInitSub]; rw [dite_eq_left hu]; exact Fin.insertNth_apply_same (α := fun _ ↦ Bool) r true u.1

/-- Helper: if `e.1 r = false` and `w3Sub 0..3 ∉ Q.vars`, then `e ∉ (rename (upperInitSub r) Q).vars`. -/
theorem notMem_vars_rename_upperInitSub_of_bit_false (r : Fin 5) (e : InitialVertex 4)
    (he : e.1 r = false) {Q : MvPolynomial NonTop4 K}
    (h0 : w3Sub 0 ∉ Q.vars) (h1 : w3Sub 1 ∉ Q.vars) (h2 : w3Sub 2 ∉ Q.vars) (h3 : w3Sub 3 ∉ Q.vars) :
    e ∉ (rename (upperInitSub r) Q).vars := fun hm ↦ by
  obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
  have hlt : Cube.weight (Fin.insertNth r true w.1) < 4 :=
    weight_insertNth_lt_four_of_ne_w3 r w (fun h' ↦ h0 (h' ▸ hw)) (fun h' ↦ h1 (h' ▸ hw))
      (fun h' ↦ h2 (h' ▸ hw)) (fun h' ↦ h3 (h' ▸ hw))
  have hbit := upperInitSub_bit_same r hlt
  rw [hwe, he] at hbit; exact Bool.noConfusion hbit

/-- Helper: `eval (upperProf P a j) Q = eval (a ∘ upperInitSub j) Q` when `w3Sub 0..3 ∉ Q.vars`. -/
theorem eval_upperProf_eq_eval_upperInitSub {P : MvPolynomial (Vertex 4) K}
    (j : Fin 5) (Q : MvPolynomial NonTop4 K) (hQy : ∀ l : Fin 4, w3Sub l ∉ Q.vars) (a : InitialData 4 K) :
    eval (upperProf P a j) Q = eval (a ∘ upperInitSub j) Q := by
  refine eval_congr_vars fun w hw ↦ ?_
  have hlt : Cube.weight (Fin.insertNth j true w.1) < 4 :=
    weight_insertNth_lt_four_of_ne_w3 j w
      (fun h' ↦ hQy 0 (h' ▸ hw)) (fun h' ↦ hQy 1 (h' ▸ hw))
      (fun h' ↦ hQy 2 (h' ▸ hw)) (fun h' ↦ hQy 3 (h' ▸ hw))
  exact upperProf_eq_of_upperInitSub a j w hlt rfl

/-- Helper: `evalZeroVar v (X u) = X u` whenever `u ≠ v`. -/
theorem evalZeroVar_X_of_ne {σ : Type*} [DecidableEq σ] {u v : σ} (huv : u ≠ v) :
    evalZeroVar v (X u : MvPolynomial σ K) = X u := by
  simp [evalZeroVar, huv]

/-- Helper: `evalZeroVar v (C c) = C c`. -/
theorem evalZeroVar_C {σ : Type*} [DecidableEq σ] (v : σ) (c : K) :
    evalZeroVar v (C c : MvPolynomial σ K) = C c := by
  simp [evalZeroVar]

/-- Helper: `v ∉ (p + q).vars` if `v ∉ p.vars` and `v ∉ q.vars`. -/
theorem notMem_vars_add_of_notMem {σ : Type*} [DecidableEq σ] {p q : MvPolynomial σ K} {v : σ}
    (hp : v ∉ p.vars) (hq : v ∉ q.vars) : v ∉ (p + q).vars :=
  fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_add_subset p q h)).elim hp hq

/-- Helper: `v ∉ (p * q).vars` if `v ∉ p.vars` and `v ∉ q.vars`. -/
theorem notMem_vars_mul_of_notMem {σ : Type*} [DecidableEq σ] {p q : MvPolynomial σ K} {v : σ}
    (hp : v ∉ p.vars) (hq : v ∉ q.vars) : v ∉ (p * q).vars :=
  fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul p q h)).elim hp hq

/-- Helper: `p.degreeOf v = 0` whenever `v ∉ p.vars`. -/
theorem degreeOf_eq_zero_of_notMem_vars {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ K} {v : σ}
    (hv : v ∉ p.vars) : p.degreeOf v = 0 := by
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd ↦ ?_)
  by_contra h0
  exact hv ((MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr (by omega)⟩)

/-- Helper: `v ∉ (p - q).vars` if `v ∉ p.vars` and `v ∉ q.vars`. -/
theorem notMem_vars_sub_of_notMem {σ : Type*} [DecidableEq σ] {p q : MvPolynomial σ K} {v : σ}
    (hp : v ∉ p.vars) (hq : v ∉ q.vars) : v ∉ (p - q).vars := by
  rw [sub_eq_add_neg]; exact notMem_vars_add_of_notMem hp (by rwa [MvPolynomial.vars_neg])

/-- Helper: `evalZeroVar v Q = Q` whenever `v ∉ Q.vars`. -/
theorem evalZeroVar_eq_self_of_notMem [Infinite K] {σ : Type*} [DecidableEq σ] {v : σ}
    {Q : MvPolynomial σ K} (hv : v ∉ Q.vars) : evalZeroVar v Q = Q :=
  MvPolynomial.funext fun g ↦ by rw [eval_evalZeroVar, eval_update_of_notMem hv]

/-- Helper: `clearedUpperEval P r 0 = 0`. -/
theorem clearedUpperEval_zero (P : MvPolynomial (Vertex 4) K) (r : Fin 5) :
    clearedUpperEval P r (0 : MvPolynomial NonTop4 K) = 0 := by
  unfold clearedUpperEval; rw [MvPolynomial.support_zero, Finset.sum_empty]

/-- Helper: `upperProf P a r u = a (upperInitSub r u)` whenever `u` is not an `upSlot r m`. -/
theorem upperProf_of_not_upSlot (P : MvPolynomial (Vertex 4) K) (a : InitialData 4 K) (r : Fin 5)
    (u : NonTop4) (hnot : ∀ m : Fin 5, ∀ _hm : m ≠ r, u ≠ upSlot r m) :
    upperProf P a r u = a (upperInitSub r u) := by
  have hlt : Cube.weight (Fin.insertNth r true u.1) < 4 := by
    by_contra hge
    obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt r u hge
    exact hnot _ hne_m heq_u
  exact upperProf_eq_of_upperInitSub a r u hlt rfl

/-- Helper: `pderiv u (evalZeroVar v Q) = evalZeroVar v (pderiv u Q)` whenever `u ≠ v`. -/
theorem pderiv_evalZeroVar_of_ne {σ : Type*} [DecidableEq σ] {u v : σ} (huv : u ≠ v)
    (Q : MvPolynomial σ K) :
    pderiv u (evalZeroVar v Q) = evalZeroVar v (pderiv u Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [evalZeroVar]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p w ih =>
    simp only [map_add, map_mul, Derivation.leibniz, ih, smul_eq_mul]
    by_cases hwu : w = u
    · subst hwu
      rw [pderiv_X_self, evalZeroVar_X_of_ne huv, pderiv_X_self, map_one]
    · rw [pderiv_X_of_ne hwu, map_zero]
      by_cases hwv : w = v
      · subst hwv; rw [evalZeroVar_X_self, map_zero]
      · rw [evalZeroVar_X_of_ne hwv, pderiv_X_of_ne hwu]

/-- Helper: `pairWronskian F G u = pderiv u F * evalZeroVar u G - evalZeroVar u F * pderiv u G` for multiaffine `F, G`. -/
theorem pairWronskian_eq_pderiv_evalZeroVar [Infinite K] {F G : MvPolynomial NonTop4 K} {u : NonTop4}
    (hFd : F.degreeOf u ≤ 1) (hGd : G.degreeOf u ≤ 1) :
    pairWronskian F G u = pderiv u F * evalZeroVar u G - evalZeroVar u F * pderiv u G := by
  have hF := eq_X_mul_pderiv_add_evalZeroVar hFd
  have hG := eq_X_mul_pderiv_add_evalZeroVar hGd
  rw [pairWronskian]
  linear_combination pderiv u F * hG - pderiv u G * hF

/-- Helper: two nonzero univariate polynomials over an infinite field share a common non-root. -/
theorem exists_eval_ne_zero_of_ne_zero_poly [Infinite K]
    (p : Polynomial K) (hp : p ≠ 0) (q : Polynomial K) (hq : q ≠ 0) :
    ∃ s : K, p.eval s ≠ 0 ∧ q.eval s ≠ 0 := by
  by_contra hall; push Not at hall
  have h0 : p * q = 0 := poly_eq_zero_of_eval_zero_outside (p * q) 1 one_ne_zero fun s _ ↦ by
    rw [Polynomial.eval_mul]
    by_cases hps : p.eval s = 0
    · rw [hps, zero_mul]
    · rw [hall s hps, mul_zero]
  exact mul_ne_zero hp hq h0

/-! ## 3. Kill of Subcase 2B-1 (`A₀,₀₀ = B₁,₀₀ = 0 ∧ A₁,₀₀ ≠ 0`) -/

set_option maxHeartbeats 800000 in
/-- Step 3.1 (`branchIIb_y1_dvd_B1`): When `B|_{y₀=0} = 0`, `A₀,₀₀ = B₁,₀₀ = 0`, and `A₁,₀₀ ≠ 0`,
setting `s = edgeY5 0 2 = a₁₃₄ = 0` in `U₀` vs `U₁` forces `evalZeroVar (w3Sub 1) B₁ = 0` (`y₁ ∣ B₁`). -/
theorem branchIIb_y1_dvd_B1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0)
    (hA0_ne : evalZeroVar (w3Sub 0) (topASub P) ≠ 0)
    (hA000 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hB100 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))) = 0)
    (hA100 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P))) ≠ 0) :
    evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topBSub P)) = 0 := by
  have hMA := h.multiAffine
  set A₀ := evalZeroVar (w3Sub 0) (topASub P)
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  have hA_eq : topASub P = A₀ + X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0)); linear_combination h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0)); rwa [hB0, add_zero] at h1
  have hA₀_deg : ∀ v, A₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (degreeOf_topASub_le_one hMA v)
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (degreeOf_topASub_le_one hMA v)
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (degreeOf_topBSub_le_one hMA v)
  have hA₀_y0 : w3Sub 0 ∉ A₀.vars := notMem_vars_evalZeroVar (w3Sub 0) (topASub P)
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hnot_ez (Q : MvPolynomial NonTop4 K) (u v : NonTop4) (hQv : v ∉ Q.vars) : v ∉ (evalZeroVar u Q).vars := fun hv ↦ by
    have hsub := vars_aeval_sub _ Q hv; simp only [Finset.mem_biUnion] at hsub
    obtain ⟨w, hw, hvw⟩ := hsub; split_ifs at hvw with hwu
    · simp at hvw
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; exact hQv (hvw ▸ hw)
  by_contra hB1_y1_ne
  let B₁_y1 := evalZeroVar (w3Sub 1) B₁
  let A_y1 := evalZeroVar (w3Sub 1) (topASub P)
  let A₁00 := evalZeroVar w23SubB (evalZeroVar (w3Sub 1) A₁)
  have hB1_y1_deg : ∀ v, B₁_y1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₁_deg v)
  have hA100_deg : ∀ v, A₁00.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_evalZeroVar_le _ v _).trans (hA₁_deg v))
  have hA_y1_ne : A_y1 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q ↦ evalZeroVar w23SubB (pderiv (w3Sub 0) q)) h0
    rw [map_zero, map_zero] at h1
    rw [show pderiv (w3Sub 0) A_y1 = evalZeroVar (w3Sub 1) A₁ from by
      symm; exact evalZeroVar_pderiv (by decide : w3Sub 1 ≠ w3Sub 0) (degreeOf_topASub_le_one hMA (w3Sub 0))] at h1
    exact hA100 h1
  have hren_ne (m : Fin 5) {Q : MvPolynomial NonTop4 K} (hQ : Q ≠ 0) : rename (lowerInitSub m) Q ≠ 0 := fun h0 ↦
    hQ (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  let e_t : InitialVertex 4 := edgeY5 0 1 (by decide)
  have he_t_L0 : e_t = lowerInitSub 0 (w3Sub 0) := by decide
  have he_t_L1 : e_t = lowerInitSub 1 (w3Sub 0) := by decide
  let e_s : InitialVertex 4 := edgeY5 0 2 (by decide)
  let H : MvPolynomial (InitialVertex 4) K :=
    (∏ m : Fin 5, lowerA4 (polyFn P) m) *
      rename (lowerInitSub 0) A_y1 * rename (lowerInitSub 2) A₀ *
      lowerB4 (polyFn P) 1 * X e_t *
      rename (lowerInitSub 0) B₁_y1 *
      clearedUpperEval P 0 B₁_y1 * clearedUpperEval P 1 A₁00
  have hB1_L_ne : lowerB4 (polyFn P) 1 ≠ 0 := by
    rw [lowerB4_eq_rename_topBSub hMA]; exact hren_ne 1 (topBSub_ne_zero_of_allDeg h)
  have hH_ne : H ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ by rw [lowerA4_eq_rename_topASub hMA]; exact hren_ne m (topASub_ne_zero_of_allDeg h))
      (hren_ne 0 hA_y1_ne)) (hren_ne 2 hA0_ne)) hB1_L_ne) (MvPolynomial.X_ne_zero _))
      (hren_ne 0 hB1_y1_ne)) (clearedUpperEval_ne_zero h 0 hB1_y1_deg hB1_y1_ne))
      (clearedUpperEval_ne_zero h 1 hA100_deg hA100)
  obtain ⟨a, ha⟩ : ∃ a : InitialData 4 K, eval a H ≠ 0 := by
    by_contra hall; push Not at hall
    exact hH_ne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (InitialVertex 4) K))
      one_ne_zero fun a _ ↦ hall a)
  simp only [H, map_mul, map_prod, eval_rename, eval_X] at ha
  have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
    (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))))) m (Finset.mem_univ m)
  have haA0_y1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
  have haA0_L2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))
  have haB1_L1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
  have hat := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
  have haB1_L0_y1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
  have haB1_U0_y1 : eval (upperProf P a 0) B₁_y1 ≠ 0 := by
    have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
    rw [eval_clearedUpperEval 0 hB1_y1_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
  have haA100_U1 : eval (upperProf P a 1) A₁00 ≠ 0 := by
    have hcl := right_ne_zero_of_mul ha
    rw [eval_clearedUpperEval 1 hA100_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
  -- Evaluate `cross_upperProf h (update a e_s 0) 0 1`!
  let a0 := update a e_s 0
  have hL0_eq : a0 ∘ lowerInitSub 0 = update (a ∘ lowerInitSub 0) (w3Sub 1) 0 := by
    have h0 : e_s = lowerInitSub 0 (w3Sub 1) := by decide
    funext v; dsimp only [a0, Function.comp_apply]; by_cases hv : v = w3Sub 1
    · subst hv; rw [← h0, update_self, update_self]
    · rw [Function.update_of_ne hv, Function.update_of_ne (fun h' ↦ hv (lowerInitSub_injective 0 (h'.trans h0)))]; rfl
  have hL2_eq : a0 ∘ lowerInitSub 2 = update (a ∘ lowerInitSub 2) (w3Sub 0) 0 := by
    have h2 : e_s = lowerInitSub 2 (w3Sub 0) := by decide
    funext v; dsimp only [a0, Function.comp_apply]; by_cases hv : v = w3Sub 0
    · subst hv; rw [← h2, update_self, update_self]
    · rw [Function.update_of_ne hv, Function.update_of_ne (fun h' ↦ hv (lowerInitSub_injective 2 (h'.trans h2)))]; rfl
  have ha0A : ∀ m : Fin 5, eval a0 (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA, eval_rename]
    by_cases hm0 : m = 0
    · subst hm0; rw [hL0_eq]; simpa [A_y1, eval_evalZeroVar] using haA0_y1
    · by_cases hm2 : m = 2
      · subst hm2; rw [hL2_eq]; simpa [A₀, eval_evalZeroVar] using haA0_L2
      · rw [comp_update_lowerInitSub_of_edgeY5 (by decide) hm0 hm2 a 0]
        simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA m
  have hZ2_0 : lowerZ P id a0 2 = 0 := by
    rw [lowerZ_id_eq hMA, hL2_eq, hB_eq, map_mul, eval_X, update_self, zero_mul, neg_zero, zero_div]
  have hZ1_ne : lowerZ P id a0 1 ≠ 0 := by
    rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a 0]
    exact div_ne_zero (neg_ne_zero.mpr (by simpa [lowerB4_eq_rename_topBSub hMA, eval_rename] using haB1_L1))
      (by simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 1)
  have hZ0_ne : lowerZ P id a0 0 ≠ 0 := by
    rw [lowerZ_id_eq hMA, hL0_eq, hB_eq, map_mul, eval_X,
      Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1)]
    have h0t : (a ∘ lowerInitSub 0) (w3Sub 0) = a e_t := by change a (lowerInitSub 0 (w3Sub 0)) = _; congr 1; decide
    rw [h0t]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hat (by simpa [B₁_y1, eval_evalZeroVar] using haB1_L0_y1)))
      (by simpa [A_y1, eval_evalZeroVar] using haA0_y1)
  have hU0_ind (Q : MvPolynomial NonTop4 K) (hQy1 : w3Sub 1 ∉ Q.vars) :
      eval (upperProf P a0 0) Q = eval (upperProf P a 0) Q := by
    refine eval_congr_vars fun u hu ↦ ?_
    by_cases hw : Cube.weight (Fin.insertNth 0 true u.1) < 4
    · rw [upperProf_of_lt P _ 0 u hw, upperProf_of_lt P _ 0 u hw]
      have hne : (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) ≠ e_s := fun heq ↦ by
        have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
        simp only [Fin.insertNth_apply_same, e_s, edgeY5_val] at h1; exact Bool.noConfusion h1
      exact Function.update_of_ne hne 0 a
    · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 0 u hw
      set m := missCoord (Fin.insertNth 0 true u.1)
      have hm2 : m ≠ 2 := fun h2 ↦ hQy1 (by rw [← show upSlot 0 2 = w3Sub 1 by decide, ← h2, ← heq_u]; exact hu)
      rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
      exact lowerZ_update_of_not_mem hMA id a m e_s 0 (edgeY5_not_in_lower (by decide) hne_m hm2)
  have hU1_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars)
      (hQy1 : w3Sub 1 ∉ Q.vars) (hQw : w23SubB ∉ Q.vars) :
      eval (upperProf P a0 1) Q = eval (upperProf P a 1) Q := by
    refine eval_congr_vars fun u hu ↦ ?_
    by_cases hw : Cube.weight (Fin.insertNth 1 true u.1) < 4
    · rw [upperProf_of_lt P _ 1 u hw, upperProf_of_lt P _ 1 u hw]
      have hne : (⟨Fin.insertNth 1 true u.1, hw⟩ : InitialVertex 4) ≠ e_s := fun heq ↦ by
        have hu23 : u = w23SubB := Subtype.ext (insertNth_bool_injective 1 true
          (congrArg Subtype.val (heq.trans (by decide : e_s = ⟨Fin.insertNth 1 true w23SubB.1, by decide⟩))))
        exact hQw (hu23 ▸ hu)
      exact Function.update_of_ne hne 0 a
    · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 1 u hw
      set m := missCoord (Fin.insertNth 1 true u.1)
      have hm0 : m ≠ 0 := fun h0 ↦ hQy0 (by rw [← show upSlot 1 0 = w3Sub 0 by decide, ← h0, ← heq_u]; exact hu)
      have hm2 : m ≠ 2 := fun h2 ↦ hQy1 (by rw [← show upSlot 1 2 = w3Sub 1 by decide, ← h2, ← heq_u]; exact hu)
      rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
      exact lowerZ_update_of_not_mem hMA id a m e_s 0 (edgeY5_not_in_lower (by decide) hm0 hm2)
  have hcr := cross_upperProf h a0 0 1 ha0A
  rw [hB_eq, hA_eq] at hcr; simp only [map_add, map_mul, eval_X] at hcr
  have h0y0 : upperProf P a0 0 (w3Sub 0) = lowerZ P id a0 1 := by
    simpa [show upSlot 0 1 = w3Sub 0 by decide] using upperProf_upSlot P a0 (r := 0) (m := 1) (by decide)
  have h0y1 : upperProf P a0 0 (w3Sub 1) = 0 := by
    rw [show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot P a0 (by decide), hZ2_0]
  have h1y0 : upperProf P a0 1 (w3Sub 0) = lowerZ P id a0 0 := by
    simpa [show upSlot 1 0 = w3Sub 0 by decide] using upperProf_upSlot P a0 (r := 1) (m := 0) (by decide)
  have h1y1 : upperProf P a0 1 (w3Sub 1) = 0 := by
    rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot P a0 (by decide), hZ2_0]
  have h1w : upperProf P a0 1 w23SubB = 0 := by
    rw [upperProf_of_lt P a0 1 w23SubB (by decide),
      show (⟨Fin.insertNth 1 true w23SubB.1, _⟩ : InitialVertex 4) = e_s from Subtype.ext (by dsimp only; decide)]; simp [a0]
  have hU1_eval00 (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
      eval (upperProf P a0 1) Q = eval (upperProf P a0 1) (evalZeroVar w23SubB (evalZeroVar (w3Sub 1) Q)) := by
    have h1 := congrArg (MvPolynomial.eval (upperProf P a0 1)) (eq_X_mul_pderiv_add_evalZeroVar (hQd (w3Sub 1)))
    have h2 := congrArg (MvPolynomial.eval (upperProf P a0 1))
      (eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 1) w23SubB Q).trans (hQd w23SubB)))
    simp only [map_add, map_mul, eval_X, h1y1, h1w, zero_mul, zero_add] at h1 h2; exact h1.trans h2
  have hU0_B1 : eval (upperProf P a0 0) B₁ = eval (upperProf P a 0) B₁_y1 := by
    have h1 := congrArg (MvPolynomial.eval (upperProf P a0 0)) (eq_X_mul_pderiv_add_evalZeroVar (hB₁_deg (w3Sub 1)))
    simp only [map_add, map_mul, eval_X, h0y1, zero_mul, zero_add] at h1
    rw [h1, hU0_ind B₁_y1 (notMem_vars_evalZeroVar (w3Sub 1) B₁)]
  rw [h0y0, h1y0, hU0_B1, hU1_eval00 A₀ hA₀_deg, hU1_eval00 A₁ hA₁_deg, hU1_eval00 B₁ hB₁_deg,
    hA000, hB100,
    hU1_ind A₁00 (hnot_ez _ _ _ (hnot_ez _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))))
      (hnot_ez _ _ _ (notMem_vars_evalZeroVar (w3Sub 1) A₁)) (notMem_vars_evalZeroVar w23SubB _)] at hcr
  simp only [map_zero, zero_add, mul_zero, zero_mul] at hcr
  exact mul_ne_zero (mul_ne_zero hZ1_ne haB1_U0_y1) (mul_ne_zero hZ0_ne haA100_U1) hcr

namespace LeafBetaH2ClassAconstBranchIIbPart1Internal

set_option maxHeartbeats 800000 in
/-- Step 3.2 (`branchIIb_t1_rel`): Under `A₀,₀₀ = B₁,₀₀ = 0` and `B₁ = X (w3Sub 1) * B₂`,
the `t¹` coefficient of `U₁` vs `U_r` (`r = 2, 3, 4`) at `t = e_t = a₂₃₄ → 0` gives
`B₁(U₁) * (A₀10(U_r) - c₁ A₀01(U_r) - c₀ A₁00(U_r)) = -c₁ * B₂0(U_r) * A₀(U₁)`. -/
theorem branchIIb_t1_rel [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0)
    (hA000 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hB1_y1 : evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topBSub P)) = 0) :
    let A₀ := evalZeroVar (w3Sub 0) (topASub P)
    let A₁ := pderiv (w3Sub 0) (topASub P)
    let B₁ := pderiv (w3Sub 0) (topBSub P)
    let B₂ := pderiv (w3Sub 1) B₁
    let A₀10 := evalZeroVar (w3Sub 1) (pderiv w23SubB A₀)
    let A₀01 := evalZeroVar w23SubB (pderiv (w3Sub 1) A₀)
    let A₁00 := evalZeroVar w23SubB (evalZeroVar (w3Sub 1) A₁)
    let B₂0 := evalZeroVar w23SubB B₂
    ∀ (a : InitialData 4 K),
      eval (a ∘ lowerInitSub 0) A₀ ≠ 0 → eval (a ∘ lowerInitSub 0) B₁ ≠ 0 →
      eval (a ∘ lowerInitSub 1) A₀ ≠ 0 →
      (∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval a (lowerA4 (polyFn P) m) ≠ 0) →
      ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
        let c₀ := eval (a ∘ lowerInitSub 0) B₁ / eval (a ∘ lowerInitSub 0) A₀
        let c₁ := eval (a ∘ lowerInitSub 1) B₁ / eval (a ∘ lowerInitSub 1) A₀
        eval (upperProf P a 1) B₁ *
            (eval (upperProf P a r) A₀10 - c₁ * eval (upperProf P a r) A₀01 - c₀ * eval (upperProf P a r) A₁00) =
          -c₁ * eval (upperProf P a r) B₂0 * eval (upperProf P a 1) A₀ := by
  intro A₀ A₁ B₁ B₂ A₀10 A₀01 A₁00 B₂0 a haA0_0 haB1_0 haA0_1 haA234 r hr
  have hMA := h.multiAffine
  have hA_eq : topASub P = A₀ + X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0)); linear_combination h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0)); rwa [hB0, add_zero] at h1
  have hA₀_deg : ∀ v, A₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (degreeOf_topASub_le_one hMA v)
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (degreeOf_topASub_le_one hMA v)
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (degreeOf_topBSub_le_one hMA v)
  have hB₂_deg : ∀ v, B₂.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁_deg v)
  have hA₀_y0 : w3Sub 0 ∉ A₀.vars := notMem_vars_evalZeroVar (w3Sub 0) (topASub P)
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hB1_eq : B₁ = X (w3Sub 1) * B₂ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hB₁_deg (w3Sub 1)); rwa [hB1_y1, add_zero] at h1
  have hB100 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) B₁) = 0 := by rw [hB1_y1, map_zero]
  have hB110 : evalZeroVar (w3Sub 1) (pderiv w23SubB B₁) = 0 := by
    rw [evalZeroVar_pderiv (by decide : w3Sub 1 ≠ w23SubB) (hB₁_deg w23SubB), hB1_y1, map_zero]
  have hnot_ez (Q : MvPolynomial NonTop4 K) (u v : NonTop4) (hQv : v ∉ Q.vars) : v ∉ (evalZeroVar u Q).vars := fun hv ↦ by
    have hsub := vars_aeval_sub _ Q hv; simp only [Finset.mem_biUnion] at hsub
    obtain ⟨w, hw, hvw⟩ := hsub; split_ifs at hvw with hwu
    · simp at hvw
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; exact hQv (hvw ▸ hw)
  let e_t : InitialVertex 4 := edgeY5 0 1 (by decide)
  have he_t_L0 : e_t = lowerInitSub 0 (w3Sub 0) := by decide
  have he_t_L1 : e_t = lowerInitSub 1 (w3Sub 0) := by decide
  have hL_y0 (m : Fin 5) (hm : m = 0 ∨ m = 1) (t : K) :
      (update a e_t t ∘ lowerInitSub m) = update (a ∘ lowerInitSub m) (w3Sub 0) t := by
    have he_m : e_t = lowerInitSub m (w3Sub 0) := by rcases hm with rfl | rfl; exact he_t_L0; exact he_t_L1
    funext u; dsimp only [Function.comp_apply]; by_cases hu : u = w3Sub 0
    · subst hu; rw [← he_m, update_self, update_self]
    · rw [Function.update_of_ne hu, Function.update_of_ne (fun h' ↦ hu (lowerInitSub_injective m (h'.trans he_m)))]; rfl
  have hU1_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e_t t) 1) Q = eval (upperProf P a 1) Q := by
    refine eval_congr_vars fun u hu ↦ ?_
    by_cases hw : Cube.weight (Fin.insertNth 1 true u.1) < 4
    · rw [upperProf_of_lt P _ 1 u hw, upperProf_of_lt P _ 1 u hw]
      have hne : (⟨Fin.insertNth 1 true u.1, hw⟩ : InitialVertex 4) ≠ e_t := fun heq ↦ by
        have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 1) heq
        simp only [Fin.insertNth_apply_same, e_t, edgeY5_val] at h1
        have hf : decide ((1 : Fin 5) ≠ 0 ∧ (1 : Fin 5) ≠ 1) = false := by simp
        rw [hf] at h1; exact Bool.noConfusion h1
      exact Function.update_of_ne hne t a
    · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 1 u hw
      set m := missCoord (Fin.insertNth 1 true u.1)
      have hm0 : m ≠ 0 := fun hm0' ↦ hQy0 (by rw [← show upSlot 1 0 = w3Sub 0 by decide, ← hm0', ← heq_u]; exact hu)
      rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
      exact lowerZ_update_of_not_mem hMA id a m e_t t (edgeY5_not_in_lower (by decide) hm0 hne_m)
  have hUr_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars)
      (hQy1 : w3Sub 1 ∉ Q.vars) (hQw : w23SubB ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e_t t) r) Q = eval (upperProf P a r) Q := by
    refine eval_congr_vars fun u hu ↦ ?_
    by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
    · rw [upperProf_of_lt P _ r u hw, upperProf_of_lt P _ r u hw]
      have hne : (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) ≠ e_t := fun heq ↦ by
        have hw23 : Cube.weight (Fin.insertNth r true w23SubB.1) < 4 := by rcases hr with rfl | rfl | rfl <;> decide
        have he23 : (⟨Fin.insertNth r true w23SubB.1, hw23⟩ : InitialVertex 4) = e_t := by rcases hr with rfl | rfl | rfl <;> exact Subtype.ext (by dsimp only; decide)
        have hu23 : u = w23SubB := Subtype.ext (insertNth_bool_injective r true (congrArg Subtype.val (heq.trans he23.symm)))
        exact hQw (hu23 ▸ hu)
      exact Function.update_of_ne hne t a
    · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt r u hw
      set m := missCoord (Fin.insertNth r true u.1)
      have hm0 : m ≠ 0 := fun hm0' ↦ hQy0 (by
        rw [← upSlot_zero_eq_w3Sub_0 r (by rcases hr with rfl | rfl | rfl <;> decide), ← hm0', ← heq_u]; exact hu)
      have hm1 : m ≠ 1 := fun hm1' ↦ hQy1 (by rw [← upSlot_one_eq_w3Sub_1 r hr, ← hm1', ← heq_u]; exact hu)
      rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
      exact lowerZ_update_of_not_mem hMA id a m e_t t (edgeY5_not_in_lower (by decide) hm0 hm1)
  let a0L0 := eval (a ∘ lowerInitSub 0) A₀; let a1L0 := eval (a ∘ lowerInitSub 0) A₁
  let b1L0 := eval (a ∘ lowerInitSub 0) B₁
  let a0L1 := eval (a ∘ lowerInitSub 1) A₀; let a1L1 := eval (a ∘ lowerInitSub 1) A₁
  let b1L1 := eval (a ∘ lowerInitSub 1) B₁
  let q_t : Polynomial K := Polynomial.X *
    (Polynomial.C a0L0 + Polynomial.C a1L0 * Polynomial.X) *
    (Polynomial.C a0L1 + Polynomial.C a1L1 * Polynomial.X)
  have hq_ne : q_t ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) ?_
    · intro h0; have := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0; simp [a0L0, haA0_0] at this
    · intro h0; have := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0; simp [a0L1, haA0_1] at this
  have hQ_decomp (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
      Q = evalZeroVar w23SubB (evalZeroVar (w3Sub 1) Q) +
          X w23SubB * evalZeroVar (w3Sub 1) (pderiv w23SubB Q) +
          X (w3Sub 1) * evalZeroVar w23SubB (pderiv (w3Sub 1) Q) +
          X w23SubB * X (w3Sub 1) * pderiv w23SubB (pderiv (w3Sub 1) Q) := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hQd (w3Sub 1))
    have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 1) w23SubB Q).trans (hQd w23SubB))
    have h3 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 1) w23SubB Q).trans (hQd w23SubB))
    rw [← evalZeroVar_pderiv (by decide : w3Sub 1 ≠ w23SubB) (hQd w23SubB)] at h3
    rw [h2, h3] at h1; linear_combination h1
  -- Divide the cleared `t`-polynomial by `t` explicitly!
  let evalA0_div : Polynomial K :=
    let d1p := Polynomial.C a0L1 + Polynomial.C a1L1 * Polynomial.X
    d1p * Polynomial.C (MvPolynomial.eval (upperProf P a r) A₀10) -
      Polynomial.C b1L1 * Polynomial.C (MvPolynomial.eval (upperProf P a r) A₀01) -
      Polynomial.X * Polynomial.C b1L1 * Polynomial.C (MvPolynomial.eval (upperProf P a r) (pderiv w23SubB (pderiv (w3Sub 1) A₀)))
  let evalA1_p : Polynomial K :=
    let d1p := Polynomial.C a0L1 + Polynomial.C a1L1 * Polynomial.X
    let z1p := -Polynomial.X * Polynomial.C b1L1
    d1p * Polynomial.C (MvPolynomial.eval (upperProf P a r) A₁00) +
      Polynomial.X * d1p * Polynomial.C (MvPolynomial.eval (upperProf P a r) (evalZeroVar (w3Sub 1) (pderiv w23SubB A₁))) +
      z1p * Polynomial.C (MvPolynomial.eval (upperProf P a r) (evalZeroVar w23SubB (pderiv (w3Sub 1) A₁))) +
      Polynomial.X * z1p * Polynomial.C (MvPolynomial.eval (upperProf P a r) (pderiv w23SubB (pderiv (w3Sub 1) A₁)))
  let evalB1_div : Polynomial K :=
    -Polynomial.C b1L1 * (Polynomial.C (MvPolynomial.eval (upperProf P a r) B₂0) +
      Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a r) (pderiv w23SubB B₂)))
  let P_t : Polynomial K :=
    let d0p := Polynomial.C a0L0 + Polynomial.C a1L0 * Polynomial.X
    Polynomial.C (MvPolynomial.eval (upperProf P a 1) B₁) * (d0p * evalA0_div - Polynomial.C b1L0 * evalA1_p) -
      evalB1_div * (d0p * Polynomial.C (MvPolynomial.eval (upperProf P a 1) A₀) - Polynomial.X * Polynomial.C b1L0 * Polynomial.C (MvPolynomial.eval (upperProf P a 1) A₁))
  have hP_zero : P_t = 0 := poly_eq_zero_of_eval_zero_outside P_t q_t hq_ne fun t ht ↦ by
    simp only [q_t, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at ht
    have ht0 : t ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hd0 : a0L0 + a1L0 * t ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hd1 : a0L1 + a1L1 * t ≠ 0 := right_ne_zero_of_mul ht
    have hAa_t : ∀ m : Fin 5, eval (update a e_t t) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename]
      by_cases hm0 : m = 0
      · subst hm0; rw [hL_y0 0 (Or.inl rfl) t, hA_eq, map_add, map_mul, eval_X, update_self,
          eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0]; convert hd0 using 1; ring
      · by_cases hm1 : m = 1
        · subst hm1; rw [hL_y0 1 (Or.inr rfl) t, hA_eq, map_add, map_mul, eval_X, update_self,
            eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0]; convert hd1 using 1; ring
        · rw [comp_update_lowerInitSub_of_edgeY5 (by decide) hm0 hm1 a t]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA234 m hm0 hm1
    have hZ0_t : lowerZ P id (update a e_t t) 0 = -(t * b1L0) / (a0L0 + a1L0 * t) := by
      rw [lowerZ_id_eq hMA, hL_y0 0 (Or.inl rfl) t, hB_eq, hA_eq]
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0, eval_update_of_notMem hB₁_y0]; ring
    have hZ1_t : lowerZ P id (update a e_t t) 1 = -(t * b1L1) / (a0L1 + a1L1 * t) := by
      rw [lowerZ_id_eq hMA, hL_y0 1 (Or.inr rfl) t, hB_eq, hA_eq]
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0, eval_update_of_notMem hB₁_y0]; ring
    have hZ0_ne : lowerZ P id (update a e_t t) 0 ≠ 0 := by
      rw [hZ0_t]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ht0 haB1_0)) hd0
    have hcr := cross_upperProf h (update a e_t t) 1 r hAa_t
    rw [hB_eq, hA_eq] at hcr; simp only [map_add, map_mul, eval_X] at hcr
    have h1y0 : upperProf P (update a e_t t) 1 (w3Sub 0) = lowerZ P id (update a e_t t) 0 := by
      simpa [show upSlot 1 0 = w3Sub 0 by decide] using upperProf_upSlot P _ (r := 1) (m := 0) (by decide)
    have hry0 : upperProf P (update a e_t t) r (w3Sub 0) = lowerZ P id (update a e_t t) 0 := by
      have hr0 : (0 : Fin 5) ≠ r := by rcases hr with rfl | rfl | rfl <;> decide
      simpa [upSlot_zero_eq_w3Sub_0 r hr0.symm] using upperProf_upSlot P _ hr0
    rw [h1y0, hry0, hU1_ind B₁ hB₁_y0 t, hU1_ind A₀ hA₀_y0 t, hU1_ind A₁ hA₁_y0 t] at hcr
    have hcr' : eval (upperProf P a 1) B₁ *
          (eval (upperProf P (update a e_t t) r) A₀ + lowerZ P id (update a e_t t) 0 * eval (upperProf P (update a e_t t) r) A₁) =
        eval (upperProf P (update a e_t t) r) B₁ *
          (eval (upperProf P a 1) A₀ + lowerZ P id (update a e_t t) 0 * eval (upperProf P a 1) A₁) := by
      have hfac : lowerZ P id (update a e_t t) 0 *
          (eval (upperProf P a 1) B₁ * (eval (upperProf P (update a e_t t) r) A₀ + lowerZ P id (update a e_t t) 0 * eval (upperProf P (update a e_t t) r) A₁) -
            eval (upperProf P (update a e_t t) r) B₁ * (eval (upperProf P a 1) A₀ + lowerZ P id (update a e_t t) 0 * eval (upperProf P a 1) A₁)) = 0 := by
        linear_combination hcr
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hZ0_ne)
    have hrw : upperProf P (update a e_t t) r w23SubB = t := by
      have hw : Cube.weight (Fin.insertNth r true w23SubB.1) < 4 := by rcases hr with rfl | rfl | rfl <;> decide
      have heq : (⟨Fin.insertNth r true w23SubB.1, hw⟩ : InitialVertex 4) = e_t := by rcases hr with rfl | rfl | rfl <;> exact Subtype.ext (by dsimp only; decide)
      rw [upperProf_of_lt P _ r w23SubB hw, heq, update_self]
    have hry1 : upperProf P (update a e_t t) r (w3Sub 1) = lowerZ P id (update a e_t t) 1 := by
      have hr1 : (1 : Fin 5) ≠ r := by rcases hr with rfl | rfl | rfl <;> decide
      simpa [upSlot_one_eq_w3Sub_1 r hr] using upperProf_upSlot P _ hr1
    have hA0r : (a0L1 + a1L1 * t) * eval (upperProf P (update a e_t t) r) A₀ = t * evalA0_div.eval t := by
      conv_lhs => rw [hQ_decomp A₀ hA₀_deg, hA000, zero_add]
      simp only [map_add, map_mul, eval_X, hrw, hry1, hZ1_t,
        hUr_ind _ (hnot_ez _ _ _ (fun hv ↦ hA₀_y0 (vars_pderiv_sub _ _ hv))) (notMem_vars_evalZeroVar (w3Sub 1) _)
          (hnot_ez _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀_deg w23SubB))) t,
        hUr_ind _ (hnot_ez _ _ _ (fun hv ↦ hA₀_y0 (vars_pderiv_sub _ _ hv)))
          (hnot_ez _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀_deg (w3Sub 1)))) (notMem_vars_evalZeroVar w23SubB _) t,
        hUr_ind _ (fun hv ↦ hA₀_y0 (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ hv)))
          (fun hv ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA₀_deg (w3Sub 1)) (vars_pderiv_sub _ _ hv))
          (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le (w3Sub 1) w23SubB A₀).trans (hA₀_deg w23SubB))) t]
      simp only [evalA0_div, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      field_simp [hd1]; ring
    have hA1r : (a0L1 + a1L1 * t) * eval (upperProf P (update a e_t t) r) A₁ = evalA1_p.eval t := by
      conv_lhs => rw [hQ_decomp A₁ hA₁_deg]
      simp only [map_add, map_mul, eval_X, hrw, hry1, hZ1_t,
        hUr_ind _ (hnot_ez _ _ _ (hnot_ez _ _ _ hA₁_y0)) (hnot_ez _ _ _ (notMem_vars_evalZeroVar (w3Sub 1) A₁)) (notMem_vars_evalZeroVar w23SubB _) t,
        hUr_ind _ (hnot_ez _ _ _ (fun hv ↦ hA₁_y0 (vars_pderiv_sub _ _ hv))) (notMem_vars_evalZeroVar (w3Sub 1) _)
          (hnot_ez _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg w23SubB))) t,
        hUr_ind _ (hnot_ez _ _ _ (fun hv ↦ hA₁_y0 (vars_pderiv_sub _ _ hv)))
          (hnot_ez _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 1)))) (notMem_vars_evalZeroVar w23SubB _) t,
        hUr_ind _ (fun hv ↦ hA₁_y0 (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ hv)))
          (fun hv ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 1)) (vars_pderiv_sub _ _ hv))
          (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le (w3Sub 1) w23SubB A₁).trans (hA₁_deg w23SubB))) t]
      simp only [evalA1_p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
      field_simp [hd1]; ring
    have hB1r : (a0L1 + a1L1 * t) * eval (upperProf P (update a e_t t) r) B₁ = t * evalB1_div.eval t := by
      conv_lhs => rw [hB1_eq, eq_X_mul_pderiv_add_evalZeroVar (hB₂_deg w23SubB)]
      simp only [map_add, map_mul, eval_X, hrw, hry1, hZ1_t,
        hUr_ind (pderiv w23SubB B₂) (fun hv ↦ hB₁_y0 (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ hv)))
          (fun hv ↦ notMem_vars_pderiv_of_degreeOf_le_one (hB₁_deg (w3Sub 1)) (vars_pderiv_sub _ _ hv))
          (notMem_vars_pderiv_of_degreeOf_le_one (hB₂_deg w23SubB)) t,
        hUr_ind (evalZeroVar w23SubB B₂) (hnot_ez _ _ _ (fun hv ↦ hB₁_y0 (vars_pderiv_sub _ _ hv)))
          (hnot_ez _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₁_deg (w3Sub 1)))) (notMem_vars_evalZeroVar w23SubB _) t]
      simp only [evalB1_div, B₂0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
      field_simp [hd1]; ring
    rw [hZ0_t] at hcr'
    have hinv0 : (a0L0 + a1L0 * t) * (-(t * b1L0) / (a0L0 + a1L0 * t)) = -(t * b1L0) := mul_div_cancel₀ _ hd0
    have hcr'' : eval (upperProf P a 1) B₁ *
          ((a0L0 + a1L0 * t) * eval (upperProf P (update a e_t t) r) A₀ - t * b1L0 * eval (upperProf P (update a e_t t) r) A₁) =
        eval (upperProf P (update a e_t t) r) B₁ *
          ((a0L0 + a1L0 * t) * eval (upperProf P a 1) A₀ - t * b1L0 * eval (upperProf P a 1) A₁) := by
      linear_combination (a0L0 + a1L0 * t) * hcr' -
        eval (upperProf P a 1) B₁ * eval (upperProf P (update a e_t t) r) A₁ * hinv0 +
        eval (upperProf P (update a e_t t) r) B₁ * eval (upperProf P a 1) A₁ * hinv0
    have hfac : t * P_t.eval t = 0 := by
      simp only [P_t, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination (a0L1 + a1L1 * t) * hcr'' -
        eval (upperProf P a 1) B₁ * (a0L0 + a1L0 * t) * hA0r +
        eval (upperProf P a 1) B₁ * (t * b1L0) * hA1r +
        (eval (upperProf P a 1) A₀ * (a0L0 + a1L0 * t) - t * b1L0 * eval (upperProf P a 1) A₁) * hB1r
    exact (mul_eq_zero.mp hfac).resolve_left ht0
  have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hP_zero
  simp only [P_t, evalA0_div, evalA1_p, evalB1_div, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, neg_zero,
    add_zero, sub_zero] at h0
  dsimp only; field_simp [haA0_0, haA0_1]; dsimp only [a0L0, b1L0, a0L1, b1L1] at h0; linear_combination h0


end LeafBetaH2ClassAconstBranchIIbPart1Internal
/-- Helper: `rename (lowerInitSub m) Q ≠ 0` when `Q ≠ 0`. -/
theorem rename_lowerInitSub_ne_zero (m : Fin 5) {Q : MvPolynomial NonTop4 K} (hQ : Q ≠ 0) :
    rename (lowerInitSub m) Q ≠ 0 := fun h0 ↦
  hQ (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))

omit [Field K] in
/-- Helper: `e = lowerInitSub m s` implies `update a e t ∘ lowerInitSub m = update (a ∘ lowerInitSub m) s t`. -/
theorem comp_update_lowerInitSub_eq [Field K] (m : Fin 5) (e : InitialVertex 4) (s : NonTop4)
    (he : e = lowerInitSub m s) (a : InitialData 4 K) (t : K) :
    (update a e t ∘ lowerInitSub m) = update (a ∘ lowerInitSub m) s t := by
  funext u; dsimp only [Function.comp_apply]
  by_cases hu : u = s
  · subst hu; rw [← he, update_self, update_self]
  · rw [Function.update_of_ne hu, Function.update_of_ne (fun h' ↦ hu (lowerInitSub_injective m (h'.trans he)))]; rfl

/-- Helper: two-point Wronskian difference identity for `lowerZ P id` on face `k`. -/
theorem eval_wronskianSub_two_point_diff' [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (k : Fin 5) (vk : InitialVertex 4) (sk : NonTop4)
    (hvk : vk = lowerInitSub k sk) (a : InitialData 4 K) (s : K)
    (ha : eval a (lowerA4 (polyFn P) k) ≠ 0) (hs : eval (update a vk s) (lowerA4 (polyFn P) k) ≠ 0) :
    eval (update a vk s) (lowerA4 (polyFn P) k) * eval a (lowerA4 (polyFn P) k) *
      (lowerZ P id (update a vk s) k - lowerZ P id a k) =
      (s - a vk) * eval (a ∘ lowerInitSub k) (wronskianSub P sk) := by
  have hA_deg : (topASub P).degreeOf sk ≤ 1 := degreeOf_topASub_le_one hMA sk
  have hB_deg : (topBSub P).degreeOf sk ≤ 1 := degreeOf_topBSub_le_one hMA sk
  have hcomp : update a vk s ∘ lowerInitSub k = update (a ∘ lowerInitSub k) sk s :=
    comp_update_lowerInitSub_eq k vk sk hvk a s
  have hAs_eq : eval (update a vk s) (lowerA4 (polyFn P) k) = eval (update (a ∘ lowerInitSub k) sk s) (topASub P) := by
    rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp]
  have hAa_eq : eval a (lowerA4 (polyFn P) k) = eval (a ∘ lowerInitSub k) (topASub P) := by
    rw [lowerA4_eq_rename_topASub hMA, eval_rename]
  have hZs_eq : lowerZ P id (update a vk s) k =
      -eval (update (a ∘ lowerInitSub k) sk s) (topBSub P) / eval (update (a ∘ lowerInitSub k) sk s) (topASub P) := by
    rw [lowerZ_id_eq hMA, hcomp]
  have hZa_eq : lowerZ P id a k =
      -eval (a ∘ lowerInitSub k) (topBSub P) / eval (a ∘ lowerInitSub k) (topASub P) :=
    lowerZ_id_eq hMA a k
  rw [hAs_eq, hAa_eq, hZs_eq, hZa_eq]
  rw [hAs_eq] at hs; rw [hAa_eq] at ha
  have hinv_s : eval (update (a ∘ lowerInitSub k) sk s) (topASub P) *
      (-eval (update (a ∘ lowerInitSub k) sk s) (topBSub P) / eval (update (a ∘ lowerInitSub k) sk s) (topASub P)) =
      -eval (update (a ∘ lowerInitSub k) sk s) (topBSub P) := mul_div_cancel₀ _ hs
  have hinv_a : eval (a ∘ lowerInitSub k) (topASub P) *
      (-eval (a ∘ lowerInitSub k) (topBSub P) / eval (a ∘ lowerInitSub k) (topASub P)) =
      -eval (a ∘ lowerInitSub k) (topBSub P) := mul_div_cancel₀ _ ha
  have hlin_As := eval_update_linear hA_deg (a ∘ lowerInitSub k) s
  have hlin_Bs := eval_update_linear hB_deg (a ∘ lowerInitSub k) s
  have hlin_Aa := eval_update_linear hA_deg (a ∘ lowerInitSub k) (a vk)
  have hlin_Ba := eval_update_linear hB_deg (a ∘ lowerInitSub k) (a vk)
  have hvk_val : (a ∘ lowerInitSub k) sk = a vk := by change a (lowerInitSub k sk) = _; rw [← hvk]
  have hAa_id : eval (a ∘ lowerInitSub k) (topASub P) =
      eval (a ∘ lowerInitSub k) (evalZeroVar sk (topASub P)) + a vk * eval (a ∘ lowerInitSub k) (pderiv sk (topASub P)) := by
    rw [← hvk_val] at hlin_Aa; rw [update_eq_self] at hlin_Aa; rw [hvk_val] at hlin_Aa; exact hlin_Aa
  have hBa_id : eval (a ∘ lowerInitSub k) (topBSub P) =
      eval (a ∘ lowerInitSub k) (evalZeroVar sk (topBSub P)) + a vk * eval (a ∘ lowerInitSub k) (pderiv sk (topBSub P)) := by
    rw [← hvk_val] at hlin_Ba; rw [update_eq_self] at hlin_Ba; rw [hvk_val] at hlin_Ba; exact hlin_Ba
  rw [wronskianSub, map_sub, map_mul, map_mul]
  linear_combination
    eval (a ∘ lowerInitSub k) (topASub P) * hinv_s -
    eval (update (a ∘ lowerInitSub k) sk s) (topASub P) * hinv_a -
    eval (a ∘ lowerInitSub k) (topASub P) * hlin_Bs +
    eval (a ∘ lowerInitSub k) (topBSub P) * hlin_As +
    eval (a ∘ lowerInitSub k) (topASub P) * hBa_id -
    eval (a ∘ lowerInitSub k) (topBSub P) * hAa_id

/-- Helper: `eval (update a e t) (rename (lowerInitSub m) Q)` is unchanged when `e` is not in `L_m`. -/
theorem eval_update_rename_lower_indep (m : Fin 5) (e : InitialVertex 4)
    (he : e.1 m = true) (a : InitialData 4 K) (t : K) (Q : MvPolynomial NonTop4 K) :
    eval (update a e t ∘ lowerInitSub m) Q = eval (a ∘ lowerInitSub m) Q := by
  refine eval_congr_vars fun u _ ↦ ?_; dsimp only [Function.comp_apply]
  refine Function.update_of_ne (fun h' ↦ ?_) t a
  have hbit := congrArg (fun w : InitialVertex 4 ↦ w.1 m) h'
  simp only [lowerInitSub, lowerInit, Fin.insertNth_apply_same (α := fun _ ↦ Bool), he] at hbit
  exact Bool.noConfusion hbit

/-- Helper: when `e = lowerInitSub m s` with `s ∉ Q.vars`, updating `e` preserves `eval (a ∘ lowerInitSub m) Q`. -/
theorem eval_update_lower_indep_of_notMem (m : Fin 5) (e : InitialVertex 4) (s : NonTop4)
    (he : e = lowerInitSub m s) (Q : MvPolynomial NonTop4 K) (hQs : s ∉ Q.vars)
    (a : InitialData 4 K) (t : K) :
    eval (update a e t ∘ lowerInitSub m) Q = eval (a ∘ lowerInitSub m) Q := by
  rw [comp_update_lowerInitSub_eq m e s he a t]
  exact eval_update_of_notMem hQs (a ∘ lowerInitSub m) t

/-- Helper: `upperProf P (update a e t) r` preserves `Q` when `e` does not hit any direct vertex in `Q.vars`
and `e` does not lie in any `L_m` whose slot `upSlot r m` is in `Q.vars`. -/
theorem eval_upperProf_update_indep [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (r : Fin 5) (e : InitialVertex 4) (Q : MvPolynomial NonTop4 K)
    (hdir : ∀ u ∈ Q.vars, ∀ hw : Cube.weight (Fin.insertNth r true u.1) < 4,
      (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) ≠ e)
    (hslot : ∀ m : Fin 5, m ≠ r → upSlot r m ∈ Q.vars → e.1 m = true)
    (a : InitialData 4 K) (t : K) :
    eval (upperProf P (update a e t) r) Q = eval (upperProf P a r) Q := by
  refine eval_congr_vars fun u hu ↦ ?_
  by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
  · rw [upperProf_of_lt P _ r u hw, upperProf_of_lt P _ r u hw]
    exact Function.update_of_ne (hdir u hu hw) t a
  · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt r u hw
    set m := missCoord (Fin.insertNth r true u.1)
    rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
    have hbit := hslot m hne_m (heq_u ▸ hu)
    refine lowerZ_update_of_not_mem hMA id a m e t fun w hw' ↦ ?_
    have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 m) hw'
    simp only [lowerInitSub, lowerInit, id_eq, Fin.insertNth_apply_same (α := fun _ ↦ Bool), hbit] at hb
    exact Bool.noConfusion hb

/-- Helper: bilinear decomposition in `(w23SubB, w3Sub 1)`. -/
theorem decomp_w23_y1 [Infinite K] (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
    Q = evalZeroVar w23SubB (evalZeroVar (w3Sub 1) Q) +
        X w23SubB * evalZeroVar (w3Sub 1) (pderiv w23SubB Q) +
        X (w3Sub 1) * evalZeroVar w23SubB (pderiv (w3Sub 1) Q) +
        X w23SubB * X (w3Sub 1) * pderiv w23SubB (pderiv (w3Sub 1) Q) := by
  have h1 := eq_X_mul_pderiv_add_evalZeroVar (hQd (w3Sub 1))
  have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 1) w23SubB Q).trans (hQd w23SubB))
  have h3 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 1) w23SubB Q).trans (hQd w23SubB))
  rw [← evalZeroVar_pderiv (by decide : w3Sub 1 ≠ w23SubB) (hQd w23SubB)] at h3
  rw [h2, h3] at h1; linear_combination h1

set_option maxHeartbeats 800000 in
/-- Step 3.3 (`branchIIb_U01_t0_rel`): Under `B|_{y₀=0} = 0`, comparing `U₀` vs `U₁` at `t = e_t → 0`
yields `c₁ * B₁(U₀) * A₀(U₁) = c₀ * A₀(U₀) * B₁(U₁)` where `c_m = B₁(L_m) / A₀(L_m)`. -/
theorem branchIIb_U01_t0_rel [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0) :
    let A₀ := evalZeroVar (w3Sub 0) (topASub P)
    let B₁ := pderiv (w3Sub 0) (topBSub P)
    ∀ (a : InitialData 4 K),
      eval (a ∘ lowerInitSub 0) A₀ ≠ 0 → eval (a ∘ lowerInitSub 1) A₀ ≠ 0 →
      (∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval a (lowerA4 (polyFn P) m) ≠ 0) →
      (eval (a ∘ lowerInitSub 1) B₁ / eval (a ∘ lowerInitSub 1) A₀) *
          eval (upperProf P a 0) B₁ * eval (upperProf P a 1) A₀ =
        (eval (a ∘ lowerInitSub 0) B₁ / eval (a ∘ lowerInitSub 0) A₀) *
          eval (upperProf P a 0) A₀ * eval (upperProf P a 1) B₁ := by
  intro A₀ B₁ a haA0_0 haA0_1 haA234
  have hMA := h.multiAffine
  set A₁ := pderiv (w3Sub 0) (topASub P)
  have hA_eq : topASub P = A₀ + X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0)); linear_combination h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0)); rwa [hB0, add_zero] at h1
  have hA₀_y0 : w3Sub 0 ∉ A₀.vars := notMem_vars_evalZeroVar (w3Sub 0) (topASub P)
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  let e_t : InitialVertex 4 := edgeY5 0 1 (by decide)
  have he_t_L0 : e_t = lowerInitSub 0 (w3Sub 0) := by decide
  have he_t_L1 : e_t = lowerInitSub 1 (w3Sub 0) := by decide
  have hU0_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e_t t) 0) Q = eval (upperProf P a 0) Q := by
    refine eval_upperProf_update_indep hMA 0 e_t Q (fun u _ hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a t
    · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
      simp only [Fin.insertNth_apply_same, e_t, edgeY5_val] at h1
      have hf : decide ((0 : Fin 5) ≠ 0 ∧ (0 : Fin 5) ≠ 1) = false := by simp
      rw [hf] at h1; exact Bool.noConfusion h1
    · have hm1 : m ≠ 1 := fun hm1' ↦ hQy0 (by rw [← show upSlot 0 1 = w3Sub 0 by decide, ← hm1']; exact hmem)
      simp [e_t, edgeY5_val, hm, hm1]
  have hU1_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e_t t) 1) Q = eval (upperProf P a 1) Q := by
    refine eval_upperProf_update_indep hMA 1 e_t Q (fun u _ hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a t
    · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 1) heq
      simp only [Fin.insertNth_apply_same, e_t, edgeY5_val] at h1
      have hf : decide ((1 : Fin 5) ≠ 0 ∧ (1 : Fin 5) ≠ 1) = false := by simp
      rw [hf] at h1; exact Bool.noConfusion h1
    · have hm0 : m ≠ 0 := fun hm0' ↦ hQy0 (by rw [← show upSlot 1 0 = w3Sub 0 by decide, ← hm0']; exact hmem)
      simp [e_t, edgeY5_val, hm, hm0]
  let a0L0 := eval (a ∘ lowerInitSub 0) A₀; let a1L0 := eval (a ∘ lowerInitSub 0) A₁
  let b1L0 := eval (a ∘ lowerInitSub 0) B₁
  let a0L1 := eval (a ∘ lowerInitSub 1) A₀; let a1L1 := eval (a ∘ lowerInitSub 1) A₁
  let b1L1 := eval (a ∘ lowerInitSub 1) B₁
  let q_t : Polynomial K := Polynomial.X *
    (Polynomial.C a0L0 + Polynomial.C a1L0 * Polynomial.X) *
    (Polynomial.C a0L1 + Polynomial.C a1L1 * Polynomial.X)
  have hq_ne : q_t ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) ?_
    · intro h0; have := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0; simp [a0L0, haA0_0] at this
    · intro h0; have := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0; simp [a0L1, haA0_1] at this
  let P_t : Polynomial K :=
    let d0p := Polynomial.C a0L0 + Polynomial.C a1L0 * Polynomial.X
    let d1p := Polynomial.C a0L1 + Polynomial.C a1L1 * Polynomial.X
    Polynomial.C b1L1 * Polynomial.C (MvPolynomial.eval (upperProf P a 0) B₁) *
        (d0p * Polynomial.C (MvPolynomial.eval (upperProf P a 1) A₀) -
          Polynomial.X * Polynomial.C b1L0 * Polynomial.C (MvPolynomial.eval (upperProf P a 1) A₁)) -
      Polynomial.C b1L0 * Polynomial.C (MvPolynomial.eval (upperProf P a 1) B₁) *
        (d1p * Polynomial.C (MvPolynomial.eval (upperProf P a 0) A₀) -
          Polynomial.X * Polynomial.C b1L1 * Polynomial.C (MvPolynomial.eval (upperProf P a 0) A₁))
  have hP_zero : P_t = 0 := poly_eq_zero_of_eval_zero_outside P_t q_t hq_ne fun t ht ↦ by
    simp only [q_t, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at ht
    have ht0 : t ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hd0 : a0L0 + a1L0 * t ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hd1 : a0L1 + a1L1 * t ≠ 0 := right_ne_zero_of_mul ht
    have hAa_t : ∀ m : Fin 5, eval (update a e_t t) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename]
      by_cases hm0 : m = 0
      · subst hm0; rw [comp_update_lowerInitSub_eq 0 e_t (w3Sub 0) he_t_L0 a t, hA_eq, map_add, map_mul, eval_X,
          update_self, eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0]; convert hd0 using 1; ring
      · by_cases hm1 : m = 1
        · subst hm1; rw [comp_update_lowerInitSub_eq 1 e_t (w3Sub 0) he_t_L1 a t, hA_eq, map_add, map_mul, eval_X,
            update_self, eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0]; convert hd1 using 1; ring
        · rw [comp_update_lowerInitSub_of_edgeY5 (by decide) hm0 hm1 a t]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA234 m hm0 hm1
    have hZ0_t : lowerZ P id (update a e_t t) 0 = -(t * b1L0) / (a0L0 + a1L0 * t) := by
      rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 0 e_t (w3Sub 0) he_t_L0 a t, hB_eq, hA_eq]
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0, eval_update_of_notMem hB₁_y0]; ring
    have hZ1_t : lowerZ P id (update a e_t t) 1 = -(t * b1L1) / (a0L1 + a1L1 * t) := by
      rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 1 e_t (w3Sub 0) he_t_L1 a t, hB_eq, hA_eq]
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0, eval_update_of_notMem hB₁_y0]; ring
    have hcr := cross_upperProf h (update a e_t t) 0 1 hAa_t
    rw [hB_eq, hA_eq] at hcr; simp only [map_add, map_mul, eval_X] at hcr
    have h0y0 : upperProf P (update a e_t t) 0 (w3Sub 0) = lowerZ P id (update a e_t t) 1 := by
      simpa [show upSlot 0 1 = w3Sub 0 by decide] using upperProf_upSlot P _ (r := 0) (m := 1) (by decide)
    have h1y0 : upperProf P (update a e_t t) 1 (w3Sub 0) = lowerZ P id (update a e_t t) 0 := by
      simpa [show upSlot 1 0 = w3Sub 0 by decide] using upperProf_upSlot P _ (r := 1) (m := 0) (by decide)
    rw [h0y0, h1y0, hU0_ind B₁ hB₁_y0 t, hU0_ind A₀ hA₀_y0 t, hU0_ind A₁ hA₁_y0 t,
      hU1_ind B₁ hB₁_y0 t, hU1_ind A₀ hA₀_y0 t, hU1_ind A₁ hA₁_y0 t, hZ0_t, hZ1_t] at hcr
    have hinv0 : (a0L0 + a1L0 * t) * (-(t * b1L0) / (a0L0 + a1L0 * t)) = -(t * b1L0) := mul_div_cancel₀ _ hd0
    have hinv1 : (a0L1 + a1L1 * t) * (-(t * b1L1) / (a0L1 + a1L1 * t)) = -(t * b1L1) := mul_div_cancel₀ _ hd1
    have hfac : -t * P_t.eval t = 0 := by
      simp only [P_t, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination (a0L0 + a1L0 * t) * (a0L1 + a1L1 * t) * hcr -
        eval (upperProf P a 0) B₁ * eval (upperProf P a 1) A₀ * (a0L0 + a1L0 * t) * hinv1 -
        eval (upperProf P a 0) B₁ * eval (upperProf P a 1) A₁ * (-(t * b1L0) / (a0L0 + a1L0 * t)) * (a0L0 + a1L0 * t) * hinv1 +
        eval (upperProf P a 0) B₁ * eval (upperProf P a 1) A₁ * (t * b1L1) * hinv0 +
        eval (upperProf P a 1) B₁ * eval (upperProf P a 0) A₀ * (a0L1 + a1L1 * t) * hinv0 +
        eval (upperProf P a 1) B₁ * eval (upperProf P a 0) A₁ * (-(t * b1L1) / (a0L1 + a1L1 * t)) * (a0L1 + a1L1 * t) * hinv0 -
        eval (upperProf P a 1) B₁ * eval (upperProf P a 0) A₁ * (t * b1L0) * hinv1
    exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr ht0)
  have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hP_zero
  simp only [P_t, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, add_zero, sub_zero] at h0
  field_simp [haA0_0, haA0_1]; dsimp only [a0L0, b1L0, a0L1, b1L1] at h0; linear_combination h0

namespace LeafBetaH2ClassAconstBranchIIbPart1Internal

set_option maxHeartbeats 800000 in
/-- Step 3.5a (`branchIIb_B2_ratio_indep_w23`): Under `A₀00 = A₀10 = B₁_y1 = 0`,
varying `e_s` in `branchIIb_U01_t0_rel` forces `B₂0 * A₀11 = B₂1 * A₀01`, and if `A₁00 ≠ 0`
then both `B₂0 ≠ 0` and `A₀01 ≠ 0`. -/
theorem branchIIb_B2_ratio_indep_w23 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0)
    (hA000 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hA010 : evalZeroVar (w3Sub 1) (pderiv w23SubB (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hB1_y1 : evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topBSub P)) = 0)
    (hA100_ne : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P))) ≠ 0) :
    let A₀ := evalZeroVar (w3Sub 0) (topASub P)
    let B₂ := pderiv (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))
    evalZeroVar w23SubB B₂ * pderiv w23SubB (pderiv (w3Sub 1) A₀) =
      pderiv w23SubB B₂ * evalZeroVar w23SubB (pderiv (w3Sub 1) A₀) ∧
    evalZeroVar w23SubB B₂ ≠ 0 ∧
    evalZeroVar w23SubB (pderiv (w3Sub 1) A₀) ≠ 0 := by
  intro A₀ B₂
  have hMA := h.multiAffine
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  set A₀01 := evalZeroVar w23SubB (pderiv (w3Sub 1) A₀)
  set A₀11 := pderiv w23SubB (pderiv (w3Sub 1) A₀)
  set A₀' := pderiv (w3Sub 1) A₀
  set B₂0 := evalZeroVar w23SubB B₂
  set B₂1 := pderiv w23SubB B₂
  have hA₀_deg : ∀ v, A₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (degreeOf_topASub_le_one hMA v)
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (degreeOf_topBSub_le_one hMA v)
  have hB₂_deg : ∀ v, B₂.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁_deg v)
  have hA₀'_deg : ∀ v, A₀'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₀_deg v)
  have hA₀_y0 : w3Sub 0 ∉ A₀.vars := notMem_vars_evalZeroVar (w3Sub 0) (topASub P)
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hB₂_y0 : w3Sub 0 ∉ B₂.vars := notMem_vars_pd_of_notMem B₁ (w3Sub 1) (w3Sub 0) hB₁_y0
  have hB₂_y1 : w3Sub 1 ∉ B₂.vars := notMem_vars_pderiv_of_degreeOf_le_one (hB₁_deg (w3Sub 1))
  have hA₀'_y0 : w3Sub 0 ∉ A₀'.vars := notMem_vars_pd_of_notMem A₀ (w3Sub 1) (w3Sub 0) hA₀_y0
  have hA₀'_y1 : w3Sub 1 ∉ A₀'.vars := notMem_vars_pderiv_of_degreeOf_le_one (hA₀_deg (w3Sub 1))
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0)); rwa [hB0, add_zero] at h1
  have hB₁_ne : B₁ ≠ 0 := fun h0 ↦ topBSub_ne_zero_of_allDeg h (by rw [hB_eq, h0, mul_zero])
  have hB1_eq : B₁ = X (w3Sub 1) * B₂ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hB₁_deg (w3Sub 1)); rwa [hB1_y1, add_zero] at h1
  have hB₂_ne : B₂ ≠ 0 := fun h0 ↦ hB₁_ne (by rw [hB1_eq, h0, mul_zero])
  have hB₂_sp : B₂ = B₂0 + X w23SubB * B₂1 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hB₂_deg w23SubB); linear_combination h1
  have hA₀_eq : A₀ = X (w3Sub 1) * A₀' := by
    have h1 := decomp_w23_y1 A₀ hA₀_deg; rw [hA000, hA010, mul_zero, zero_add, zero_add] at h1
    have h2 := eq_X_mul_pderiv_add_evalZeroVar (hA₀'_deg w23SubB)
    linear_combination h1 - X (w3Sub 1) * h2
  have hA₀'_sp : A₀' = A₀01 + X w23SubB * A₀11 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA₀'_deg w23SubB); linear_combination h1
  have hA₀_ne : A₀ ≠ 0 := by
    intro h0; exact not_X_dvd_of_allDeg h (w3Sub 0)
      (Q₁ := pderiv (w3Sub 0) (topASub P)) (Q₂ := B₁)
      (by have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0)); dsimp only [A₀] at h0; rwa [h0, add_zero] at h1)
      hB_eq
  have hA₀'_ne : A₀' ≠ 0 := fun h0 ↦ hA₀_ne (by rw [hA₀_eq, h0, mul_zero])
  let e_s : InitialVertex 4 := edgeY5 0 2 (by decide)
  have he_s_L0 : e_s = lowerInitSub 0 (w3Sub 1) := by decide
  have he_s_L2 : e_s = lowerInitSub 2 (w3Sub 0) := by decide
  have hrel : B₂0 * A₀11 = B₂1 * A₀01 := by
    let G0 : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 0) A₀' * rename (lowerInitSub 0) B₂ * rename (lowerInitSub 1) A₀ *
        rename (lowerInitSub 1) B₁ * rename (lowerInitSub 2) B₁ *
        (X e_s : MvPolynomial (InitialVertex 4) K) * clearedUpperEval P 0 B₂ * clearedUpperEval P 0 A₀'
    have hG0 : G0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (rename_lowerInitSub_ne_zero 0 hA₀'_ne) (rename_lowerInitSub_ne_zero 0 hB₂_ne))
        (rename_lowerInitSub_ne_zero 1 hA₀_ne)) (rename_lowerInitSub_ne_zero 1 hB₁_ne))
        (rename_lowerInitSub_ne_zero 2 hB₁_ne)) (MvPolynomial.X_ne_zero e_s))
        (clearedUpperEval_ne_zero h 0 hB₂_deg hB₂_ne)) (clearedUpperEval_ne_zero h 0 hA₀'_deg hA₀'_ne)
    refine sub_eq_zero.mp (eq_zero_of_eval_upperProf_zero h 1 (B₂0 * A₀11 - B₂1 * A₀01) G0 hG0 fun a haG haA ↦ ?_)
    simp only [G0, map_mul, eval_rename, eval_X] at haG
    have haA0'_0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))))
    have haB2_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))))
    have haA0_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))))
    have haB1_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))
    have haB1_2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))
    have haes := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
    have haB2_0u : eval (upperProf P a 0) B₂ ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
      rw [eval_clearedUpperEval 0 hB₂_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have haA0'_0u : eval (upperProf P a 0) A₀' ≠ 0 := by
      have hcl := right_ne_zero_of_mul haG
      rw [eval_clearedUpperEval 0 hA₀'_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    let Gbad : MvPolynomial (InitialVertex 4) K :=
      (X e_s : MvPolynomial (InitialVertex 4) K) * (∏ m : Fin 5, lowerA4 (polyFn P) m)
    let badP : Polynomial K := aeval (fun w : InitialVertex 4 ↦ if w = e_s then Polynomial.X else Polynomial.C (a w)) Gbad
    have hbadP_ev (s : K) : badP.eval s = eval (update a e_s s) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f w ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hw : w = e_s <;> simp [hw]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e_s)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; rw [map_mul, map_prod, eval_X] at hev
      exact mul_ne_zero haes (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m) hev
    let c0 := eval (a ∘ lowerInitSub 0) B₂ / eval (a ∘ lowerInitSub 0) A₀'
    let c1 := eval (a ∘ lowerInitSub 1) B₁ / eval (a ∘ lowerInitSub 1) A₀
    have hc0 : c0 ≠ 0 := div_ne_zero haB2_0 haA0'_0
    have hc1 : c1 ≠ 0 := div_ne_zero haB1_1 haA0_1
    have hU0_ind (Q : MvPolynomial NonTop4 K) (hQy1 : w3Sub 1 ∉ Q.vars) (s : K) :
        eval (upperProf P (update a e_s s) 0) Q = eval (upperProf P a 0) Q := by
      refine eval_upperProf_update_indep hMA 0 e_s Q (fun u _ hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
      · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
        simp only [Fin.insertNth_apply_same, e_s, edgeY5_val] at h1
        have hf : decide ((0 : Fin 5) ≠ 0 ∧ (0 : Fin 5) ≠ 2) = false := by simp
        rw [hf] at h1; exact Bool.noConfusion h1
      · have hm2 : m ≠ 2 := fun h2 ↦ hQy1 (by rw [← show upSlot 0 2 = w3Sub 1 by decide, ← h2]; exact hmem)
        simp [e_s, edgeY5_val, hm, hm2]
    have hU1_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (hQw : w23SubB ∉ Q.vars) (s : K) :
        eval (upperProf P (update a e_s s) 1) Q = eval (upperProf P a 1) Q := by
      refine eval_upperProf_update_indep hMA 1 e_s Q (fun u hu hw heq ↦ ?_) (fun m _ hmem ↦ ?_) a s
      · have hu23 : u = w23SubB := Subtype.ext (insertNth_bool_injective 1 true
          (congrArg Subtype.val (heq.trans (by decide : e_s = ⟨Fin.insertNth 1 true w23SubB.1, by decide⟩))))
        exact hQw (hu23 ▸ hu)
      · have hm0 : m ≠ 0 := fun h0 ↦ hQy0 (by rw [← show upSlot 1 0 = w3Sub 0 by decide, ← h0]; exact hmem)
        have hm2 : m ≠ 2 := fun h2 ↦ hQy1 (by rw [← show upSlot 1 2 = w3Sub 1 by decide, ← h2]; exact hmem)
        simp [e_s, edgeY5_val, hm0, hm2]
    have hlin := lin_coeffs_eq_zero_outside
      (c1 * eval (upperProf P a 0) B₂ * eval (upperProf P a 1) A₀01 -
        c0 * eval (upperProf P a 0) A₀' * eval (upperProf P a 1) B₂0)
      (c1 * eval (upperProf P a 0) B₂ * eval (upperProf P a 1) A₀11 -
        c0 * eval (upperProf P a 0) A₀' * eval (upperProf P a 1) B₂1)
      badP hbadP_ne fun s hs ↦ by
        rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_mul, map_prod, eval_X, update_self] at hs
        have hs0 : s ≠ 0 := left_ne_zero_of_mul hs
        have hsA : ∀ m : Fin 5, eval (update a e_s s) (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hs)) m (Finset.mem_univ m)
        have hsA0_0 : eval (update a e_s s ∘ lowerInitSub 0) A₀ ≠ 0 := by
          rw [comp_update_lowerInitSub_eq 0 e_s (w3Sub 1) he_s_L0 a s, hA₀_eq, map_mul, eval_X, update_self,
            eval_update_of_notMem hA₀'_y1]
          exact mul_ne_zero hs0 haA0'_0
        have hsA0_1 : eval (update a e_s s ∘ lowerInitSub 1) A₀ ≠ 0 := by
          rwa [eval_update_rename_lower_indep 1 e_s (by decide) a s A₀]
        have hcr := branchIIb_U01_t0_rel h hB0 (update a e_s s) hsA0_0 hsA0_1 (fun m _ _ ↦ hsA m)
        have hc0s : eval (update a e_s s ∘ lowerInitSub 0) B₁ / eval (update a e_s s ∘ lowerInitSub 0) A₀ = c0 := by
          rw [comp_update_lowerInitSub_eq 0 e_s (w3Sub 1) he_s_L0 a s, hB1_eq, hA₀_eq, map_mul, map_mul, eval_X,
            update_self, eval_update_of_notMem hB₂_y1, eval_update_of_notMem hA₀'_y1]
          dsimp only [c0]; field_simp [hs0, haA0'_0]
        have hZ2s_ne : lowerZ P id (update a e_s s) 2 ≠ 0 := by
          rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 2 e_s (w3Sub 0) he_s_L2 a s, hB_eq, map_mul, eval_X,
            update_self, eval_update_of_notMem hB₁_y0]
          have hden : eval (update (a ∘ lowerInitSub 2) (w3Sub 0) s) (topASub P) ≠ 0 := by
            have h2 := hsA 2
            rwa [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 2 e_s (w3Sub 0) he_s_L2 a s] at h2
          exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hs0 haB1_2)) hden
        have h0y1 : upperProf P (update a e_s s) 0 (w3Sub 1) = lowerZ P id (update a e_s s) 2 := by
          simpa [show upSlot 0 2 = w3Sub 1 by decide] using upperProf_upSlot P _ (r := 0) (m := 2) (by decide)
        have h1y1 : upperProf P (update a e_s s) 1 (w3Sub 1) = lowerZ P id (update a e_s s) 2 := by
          simpa [show upSlot 1 2 = w3Sub 1 by decide] using upperProf_upSlot P _ (r := 1) (m := 2) (by decide)
        have h1w : upperProf P (update a e_s s) 1 w23SubB = s := by
          rw [upperProf_of_lt P _ 1 w23SubB (by decide),
            show (⟨Fin.insertNth 1 true w23SubB.1, _⟩ : InitialVertex 4) = e_s from Subtype.ext (by dsimp only; decide), update_self]
        change (eval (update a e_s s ∘ lowerInitSub 1) B₁ / eval (update a e_s s ∘ lowerInitSub 1) A₀) *
            eval (upperProf P (update a e_s s) 0) B₁ * eval (upperProf P (update a e_s s) 1) A₀ =
          (eval (update a e_s s ∘ lowerInitSub 0) B₁ / eval (update a e_s s ∘ lowerInitSub 0) A₀) *
            eval (upperProf P (update a e_s s) 0) A₀ * eval (upperProf P (update a e_s s) 1) B₁ at hcr
        rw [hc0s, eval_update_rename_lower_indep 1 e_s (by decide) a s B₁,
          eval_update_rename_lower_indep 1 e_s (by decide) a s A₀] at hcr
        change c1 * eval (upperProf P (update a e_s s) 0) B₁ * eval (upperProf P (update a e_s s) 1) A₀ =
          c0 * eval (upperProf P (update a e_s s) 0) A₀ * eval (upperProf P (update a e_s s) 1) B₁ at hcr
        rw [hB1_eq, hA₀_eq] at hcr
        simp only [map_mul, eval_X, h0y1, h1y1, hU0_ind B₂ hB₂_y1 s, hU0_ind A₀' hA₀'_y1 s] at hcr
        have hU1_B2 : eval (upperProf P (update a e_s s) 1) B₂ =
            eval (upperProf P a 1) B₂0 + s * eval (upperProf P a 1) B₂1 := by
          rw [hB₂_sp]
          simp only [map_add, map_mul, eval_X, h1w,
            hU1_ind B₂0 (notMem_vars_ez_of_notMem _ _ _ hB₂_y0) (notMem_vars_ez_of_notMem _ _ _ hB₂_y1)
              (notMem_vars_evalZeroVar w23SubB B₂) s,
            hU1_ind B₂1 (notMem_vars_pd_of_notMem _ _ _ hB₂_y0) (notMem_vars_pd_of_notMem _ _ _ hB₂_y1)
              (notMem_vars_pderiv_of_degreeOf_le_one (hB₂_deg w23SubB)) s]
        have hU1_A0' : eval (upperProf P (update a e_s s) 1) A₀' =
            eval (upperProf P a 1) A₀01 + s * eval (upperProf P a 1) A₀11 := by
          rw [hA₀'_sp]
          simp only [map_add, map_mul, eval_X, h1w,
            hU1_ind A₀01 (notMem_vars_ez_of_notMem _ _ _ hA₀'_y0) (notMem_vars_ez_of_notMem _ _ _ hA₀'_y1)
              (notMem_vars_evalZeroVar w23SubB A₀') s,
            hU1_ind A₀11 (notMem_vars_pd_of_notMem _ _ _ hA₀'_y0) (notMem_vars_pd_of_notMem _ _ _ hA₀'_y1)
              (notMem_vars_pderiv_of_degreeOf_le_one (hA₀'_deg w23SubB)) s]
        rw [hU1_B2, hU1_A0'] at hcr
        have hfac : lowerZ P id (update a e_s s) 2 * lowerZ P id (update a e_s s) 2 *
            ((c1 * eval (upperProf P a 0) B₂ * eval (upperProf P a 1) A₀01 -
                c0 * eval (upperProf P a 0) A₀' * eval (upperProf P a 1) B₂0) +
              (c1 * eval (upperProf P a 0) B₂ * eval (upperProf P a 1) A₀11 -
                c0 * eval (upperProf P a 0) A₀' * eval (upperProf P a 1) B₂1) * s) = 0 := by
          linear_combination hcr
        exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hZ2s_ne hZ2s_ne)
    rw [map_sub, map_mul, map_mul]
    have hfac : c1 * eval (upperProf P a 0) B₂ * (c0 * eval (upperProf P a 0) A₀') *
        (eval (upperProf P a 1) B₂0 * eval (upperProf P a 1) A₀11 -
          eval (upperProf P a 1) B₂1 * eval (upperProf P a 1) A₀01) = 0 := by
      linear_combination (c0 * eval (upperProf P a 0) A₀' * eval (upperProf P a 1) B₂0) * hlin.2 -
        (c0 * eval (upperProf P a 0) A₀' * eval (upperProf P a 1) B₂1) * hlin.1
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hc1 haB2_0u) (mul_ne_zero hc0 haA0'_0u))
  have hnot_both_z : ¬ (B₂0 = 0 ∧ A₀01 = 0) := fun ⟨hB20_z, hA001_z⟩ ↦ by
    apply hA100_ne
    let G1 : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 0) A₀ * rename (lowerInitSub 0) B₁ * rename (lowerInitSub 1) A₀ * clearedUpperEval P 1 B₁
    have hG1 : G1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 0 hA₀_ne) (rename_lowerInitSub_ne_zero 0 hB₁_ne))
        (rename_lowerInitSub_ne_zero 1 hA₀_ne)) (clearedUpperEval_ne_zero h 1 hB₁_deg hB₁_ne)
    refine eq_zero_of_eval_upperProf_zero h 2 (evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P)))) G1 hG1 fun a haG haA ↦ ?_
    simp only [G1, map_mul, eval_rename] at haG
    have haA0_0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
    have haB1_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
    have haA0_1 := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
    have haB1_U1 : eval (upperProf P a 1) B₁ ≠ 0 := by
      have hcl := right_ne_zero_of_mul haG
      rw [eval_clearedUpperEval 1 hB₁_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have h1 := branchIIb_t1_rel h hB0 hA000 hB1_y1 a haA0_0 haB1_0 haA0_1 (fun m _ _ ↦ haA m) 2 (Or.inl rfl)
    dsimp only at h1; dsimp only [A₀01, A₀', B₂0, B₂, B₁, A₀] at hA001_z hB20_z
    simp only [hA010, hA001_z, hB20_z, map_zero, mul_zero, zero_sub, zero_mul] at h1
    change eval (upperProf P a 1) B₁ * _ = 0 at h1
    have h2 := (mul_eq_zero.mp h1).resolve_left haB1_U1
    simp only [neg_zero, zero_sub] at h2
    exact (mul_eq_zero.mp (neg_eq_zero.mp h2)).resolve_left (div_ne_zero haB1_0 haA0_0)
  have hB20_ne : B₂0 ≠ 0 := fun h0 ↦ by
    have h1 := hrel; rw [h0, zero_mul] at h1
    have hB21_ne : B₂1 ≠ 0 := fun h2 ↦ hB₂_ne (by rw [hB₂_sp, h0, h2]; simp)
    exact hnot_both_z ⟨h0, (mul_eq_zero.mp h1.symm).resolve_left hB21_ne⟩
  have hA001_ne : A₀01 ≠ 0 := fun h0 ↦ by
    have h1 := hrel; rw [h0, mul_zero] at h1
    have hA011_ne : A₀11 ≠ 0 := fun h2 ↦ hA₀'_ne (by rw [hA₀'_sp, h0, h2]; simp)
    exact hnot_both_z ⟨(mul_eq_zero.mp h1).resolve_right hA011_ne, h0⟩
  exact ⟨hrel, hB20_ne, hA001_ne⟩



end LeafBetaH2ClassAconstBranchIIbPart1Internal
namespace LeafBetaH2ClassAconstBranchIIbPart1Internal

set_option maxHeartbeats 800000 in
/-- Step 3.5b-0 (`branchIIb_y1_dvd_A0_E1_E2`): Under `A₀00 = A₀10 = B₁_y1 = 0` and `A₁00 ≠ 0`,
both `B₂0 ≠ 0`, `A₀01 ≠ 0`, `B₂0 * A₀11 = B₂1 * A₀01`, and on the open locus of `L₀, L₁` and `U_r`:
- `(E1)`: `B₂0(L₁) * A₀01(L₀) * B₂0(U₀) * A₀01(U₁) = B₂0(L₀) * A₀01(L₁) * A₀01(U₀) * B₂0(U₁)`,
- `(E2)`: for `r ∈ {2, 3, 4}`, `B₂0(U₁) * (B₂0(L₁) * A₀01(L₀) * A₀01(U_r) + B₂0(L₀) * A₀01(L₁) * A₁00(U_r)) = B₂0(L₁) * A₀01(L₀) * B₂0(U_r) * A₀01(U₁)`. -/
theorem branchIIb_y1_dvd_A0_E1_E2 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0)
    (hA000 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hA010 : evalZeroVar (w3Sub 1) (pderiv w23SubB (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hB1_y1 : evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topBSub P)) = 0)
    (hA100_ne : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P))) ≠ 0) :
    let A₀ := evalZeroVar (w3Sub 0) (topASub P)
    let A₁ := pderiv (w3Sub 0) (topASub P)
    let B₂ := pderiv (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))
    let B₂0 := evalZeroVar w23SubB B₂
    let A₀01 := evalZeroVar w23SubB (pderiv (w3Sub 1) A₀)
    let A₁00 := evalZeroVar w23SubB (evalZeroVar (w3Sub 1) A₁)
    (B₂0 ≠ 0 ∧ A₀01 ≠ 0) ∧
    (∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      eval (a ∘ lowerInitSub 1) B₂0 * eval (a ∘ lowerInitSub 0) A₀01 *
          eval (upperProf P a 0) B₂0 * eval (upperProf P a 1) A₀01 =
        eval (a ∘ lowerInitSub 0) B₂0 * eval (a ∘ lowerInitSub 1) A₀01 *
          eval (upperProf P a 0) A₀01 * eval (upperProf P a 1) B₂0) ∧
    (∀ (r : Fin 5), r = 2 ∨ r = 3 ∨ r = 4 →
      ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        eval (upperProf P a 1) B₂0 *
            (eval (a ∘ lowerInitSub 1) B₂0 * eval (a ∘ lowerInitSub 0) A₀01 * eval (upperProf P a r) A₀01 +
              eval (a ∘ lowerInitSub 0) B₂0 * eval (a ∘ lowerInitSub 1) A₀01 * eval (upperProf P a r) A₁00) =
          eval (a ∘ lowerInitSub 1) B₂0 * eval (a ∘ lowerInitSub 0) A₀01 *
            eval (upperProf P a r) B₂0 * eval (upperProf P a 1) A₀01) := by
  intro A₀ A₁ B₂ B₂0 A₀01 A₁00
  have hMA := h.multiAffine
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  set A₀' := pderiv (w3Sub 1) A₀
  set A₀11 := pderiv w23SubB A₀'
  set B₂1 := pderiv w23SubB B₂
  obtain ⟨hrel_w, hB20_ne, hA001_ne⟩ := branchIIb_B2_ratio_indep_w23 h hB0 hA000 hA010 hB1_y1 hA100_ne
  have hA₀_deg : ∀ v, A₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (degreeOf_topASub_le_one hMA v)
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (degreeOf_topASub_le_one hMA v)
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (degreeOf_topBSub_le_one hMA v)
  have hB₂_deg : ∀ v, B₂.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁_deg v)
  have hA₀'_deg : ∀ v, A₀'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₀_deg v)
  have hB₂0_deg : ∀ v, B₂0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₂_deg v)
  have hA₀01_deg : ∀ v, A₀01.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₀'_deg v)
  have hA₁00_deg : ∀ v, A₁00.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_evalZeroVar_le _ v _).trans (hA₁_deg v))
  have hB1_eq : B₁ = X (w3Sub 1) * B₂ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hB₁_deg (w3Sub 1)); rwa [hB1_y1, add_zero] at h1
  have hA₀_eq : A₀ = X (w3Sub 1) * A₀' := by
    have h1 := decomp_w23_y1 A₀ hA₀_deg; rw [hA000, hA010, mul_zero, zero_add, zero_add] at h1
    have h2 := eq_X_mul_pderiv_add_evalZeroVar (hA₀'_deg w23SubB)
    linear_combination h1 - X (w3Sub 1) * h2
  have hB1_prop : B₁ * A₀01 = A₀ * B₂0 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hB₂_deg w23SubB)
    have h2 := eq_X_mul_pderiv_add_evalZeroVar (hA₀'_deg w23SubB)
    rw [hB1_eq, hA₀_eq]; linear_combination X (w3Sub 1) * A₀01 * h1 - X (w3Sub 1) * B₂0 * h2 - X (w3Sub 1) * X w23SubB * hrel_w
  have hA₀_ne : A₀ ≠ 0 := fun h0 ↦ hA001_ne (by show evalZeroVar w23SubB (pderiv (w3Sub 1) A₀) = 0; rw [h0, map_zero, map_zero])
  have hB₁_ne : B₁ ≠ 0 := fun h0 ↦ hB20_ne (by show evalZeroVar w23SubB (pderiv (w3Sub 1) B₁) = 0; rw [h0, map_zero, map_zero])
  have hA_L_ne (m : Fin 5) : lowerA4 (polyFn P) m ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg h)
  -- Prove polynomial identities for (E1) and (E2) via Zariski density so callers need ONLY `∀ m, lowerA4 m ≠ 0`!
  have hE1_poly :
      rename (lowerInitSub 1) B₂0 * rename (lowerInitSub 0) A₀01 * clearedUpperEval P 0 B₂0 * clearedUpperEval P 1 A₀01 -
        rename (lowerInitSub 0) B₂0 * rename (lowerInitSub 1) A₀01 * clearedUpperEval P 0 A₀01 * clearedUpperEval P 1 B₂0 = 0 := by
    let G0 : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 0) A₀ * rename (lowerInitSub 1) A₀ *
        clearedUpperEval P 0 A₀ * clearedUpperEval P 1 A₀ * (∏ m : Fin 5, lowerA4 (polyFn P) m)
    have hG0 : G0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 0 hA₀_ne)
        (rename_lowerInitSub_ne_zero 1 hA₀_ne)) (clearedUpperEval_ne_zero h 0 hA₀_deg hA₀_ne))
        (clearedUpperEval_ne_zero h 1 hA₀_deg hA₀_ne)) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := G0) hG0 fun a ha ↦ ?_
    simp only [G0, map_mul, map_prod, eval_rename] at ha
    have haA0_0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
    have haA0_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
      fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
    have haA0_U0 : eval (upperProf P a 0) A₀ ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      rw [eval_clearedUpperEval 0 hA₀_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have haA0_U1 : eval (upperProf P a 1) A₀ ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval 1 hA₀_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have hcr := branchIIb_U01_t0_rel h hB0 a haA0_0 haA0_1 (fun m _ _ ↦ haA m)
    have hinv0 : eval (a ∘ lowerInitSub 0) A₀ * (eval (a ∘ lowerInitSub 0) B₁ / eval (a ∘ lowerInitSub 0) A₀) = eval (a ∘ lowerInitSub 0) B₁ := mul_div_cancel₀ _ haA0_0
    have hinv1 : eval (a ∘ lowerInitSub 1) A₀ * (eval (a ∘ lowerInitSub 1) B₁ / eval (a ∘ lowerInitSub 1) A₀) = eval (a ∘ lowerInitSub 1) B₁ := mul_div_cancel₀ _ haA0_1
    have hcr' : eval (a ∘ lowerInitSub 1) B₁ * eval (a ∘ lowerInitSub 0) A₀ * eval (upperProf P a 0) B₁ * eval (upperProf P a 1) A₀ =
        eval (a ∘ lowerInitSub 0) B₁ * eval (a ∘ lowerInitSub 1) A₀ * eval (upperProf P a 0) A₀ * eval (upperProf P a 1) B₁ := by
      linear_combination eval (a ∘ lowerInitSub 0) A₀ * eval (a ∘ lowerInitSub 1) A₀ * hcr -
        eval (a ∘ lowerInitSub 0) A₀ * eval (upperProf P a 0) B₁ * eval (upperProf P a 1) A₀ * hinv1 +
        eval (a ∘ lowerInitSub 1) A₀ * eval (upperProf P a 0) A₀ * eval (upperProf P a 1) B₁ * hinv0
    have hpL0 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 0)) hB1_prop
    have hpL1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 1)) hB1_prop
    have hpU0 := congrArg (MvPolynomial.eval (upperProf P a 0)) hB1_prop
    have hpU1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hB1_prop
    simp only [map_mul] at hpL0 hpL1 hpU0 hpU1
    have hfac : eval (a ∘ lowerInitSub 0) A₀ * eval (a ∘ lowerInitSub 1) A₀ *
        eval (upperProf P a 0) A₀ * eval (upperProf P a 1) A₀ *
        (eval (a ∘ lowerInitSub 1) B₂0 * eval (a ∘ lowerInitSub 0) A₀01 *
            eval (upperProf P a 0) B₂0 * eval (upperProf P a 1) A₀01 -
          eval (a ∘ lowerInitSub 0) B₂0 * eval (a ∘ lowerInitSub 1) A₀01 *
            eval (upperProf P a 0) A₀01 * eval (upperProf P a 1) B₂0) = 0 := by
      linear_combination
        (eval (a ∘ lowerInitSub 0) A₀01 * eval (a ∘ lowerInitSub 1) A₀01 *
          eval (upperProf P a 0) A₀01 * eval (upperProf P a 1) A₀01) * hcr' -
        (eval (a ∘ lowerInitSub 0) A₀ * eval (a ∘ lowerInitSub 0) A₀01 * eval (upperProf P a 0) B₁ *
          eval (upperProf P a 0) A₀01 * eval (upperProf P a 1) A₀ * eval (upperProf P a 1) A₀01) * hpL1 -
        (eval (a ∘ lowerInitSub 0) A₀ * eval (a ∘ lowerInitSub 0) A₀01 * eval (a ∘ lowerInitSub 1) A₀ *
          eval (a ∘ lowerInitSub 1) B₂0 * eval (upperProf P a 1) A₀ * eval (upperProf P a 1) A₀01) * hpU0 +
        (eval (a ∘ lowerInitSub 1) A₀ * eval (a ∘ lowerInitSub 1) A₀01 * eval (upperProf P a 0) A₀ *
          eval (upperProf P a 0) A₀01 * eval (upperProf P a 1) B₁ * eval (upperProf P a 1) A₀01) * hpL0 +
        (eval (a ∘ lowerInitSub 0) A₀ * eval (a ∘ lowerInitSub 0) B₂0 * eval (a ∘ lowerInitSub 1) A₀ *
          eval (a ∘ lowerInitSub 1) A₀01 * eval (upperProf P a 0) A₀ * eval (upperProf P a 0) A₀01) * hpU1
    have hinner := (mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero haA0_0 haA0_1) haA0_U0) haA0_U1)
    simp only [map_sub, map_mul, eval_rename,
      eval_clearedUpperEval 0 hB₂0_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 0 hA₀01_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 1 hB₂0_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 1 hA₀01_deg a (fun k _ ↦ haA k)]
    linear_combination ((∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
      (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k))) * hinner
  have hE2_poly (r : Fin 5) (hr : r = 2 ∨ r = 3 ∨ r = 4) :
      clearedUpperEval P 1 B₂0 *
          (rename (lowerInitSub 1) B₂0 * rename (lowerInitSub 0) A₀01 * clearedUpperEval P r A₀01 +
            rename (lowerInitSub 0) B₂0 * rename (lowerInitSub 1) A₀01 * clearedUpperEval P r A₁00) -
        rename (lowerInitSub 1) B₂0 * rename (lowerInitSub 0) A₀01 *
          clearedUpperEval P r B₂0 * clearedUpperEval P 1 A₀01 = 0 := by
    let G0 : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 0) A₀ * rename (lowerInitSub 0) B₁ * rename (lowerInitSub 1) A₀ *
        clearedUpperEval P 1 A₀ * (∏ m : Fin 5, lowerA4 (polyFn P) m)
    have hG0 : G0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 0 hA₀_ne)
        (rename_lowerInitSub_ne_zero 0 hB₁_ne)) (rename_lowerInitSub_ne_zero 1 hA₀_ne))
        (clearedUpperEval_ne_zero h 1 hA₀_deg hA₀_ne)) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := G0) hG0 fun a ha ↦ ?_
    simp only [G0, map_mul, map_prod, eval_rename] at ha
    have haA0_0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
    have haB1_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
    have haA0_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
      fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
    have haA0_U1 : eval (upperProf P a 1) A₀ ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval 1 hA₀_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have ht1 := branchIIb_t1_rel h hB0 hA000 hB1_y1 a haA0_0 haB1_0 haA0_1 (fun m _ _ ↦ haA m) r hr
    dsimp only at ht1; rw [hA010, map_zero, zero_sub] at ht1
    have hinv0 : eval (a ∘ lowerInitSub 0) A₀ * (eval (a ∘ lowerInitSub 0) B₁ / eval (a ∘ lowerInitSub 0) A₀) = eval (a ∘ lowerInitSub 0) B₁ := mul_div_cancel₀ _ haA0_0
    have hinv1 : eval (a ∘ lowerInitSub 1) A₀ * (eval (a ∘ lowerInitSub 1) B₁ / eval (a ∘ lowerInitSub 1) A₀) = eval (a ∘ lowerInitSub 1) B₁ := mul_div_cancel₀ _ haA0_1
    have ht1' : eval (upperProf P a 1) B₁ *
          (-(eval (a ∘ lowerInitSub 1) B₁ * eval (a ∘ lowerInitSub 0) A₀ * eval (upperProf P a r) A₀01) -
            eval (a ∘ lowerInitSub 0) B₁ * eval (a ∘ lowerInitSub 1) A₀ * eval (upperProf P a r) A₁00) =
        -(eval (a ∘ lowerInitSub 1) B₁ * eval (a ∘ lowerInitSub 0) A₀ * eval (upperProf P a r) B₂0 * eval (upperProf P a 1) A₀) := by
      linear_combination eval (a ∘ lowerInitSub 0) A₀ * eval (a ∘ lowerInitSub 1) A₀ * ht1 +
        eval (upperProf P a 1) B₁ * eval (a ∘ lowerInitSub 0) A₀ * eval (upperProf P a r) A₀01 * hinv1 +
        eval (upperProf P a 1) B₁ * eval (a ∘ lowerInitSub 1) A₀ * eval (upperProf P a r) A₁00 * hinv0 -
        eval (a ∘ lowerInitSub 0) A₀ * eval (upperProf P a r) B₂0 * eval (upperProf P a 1) A₀ * hinv1
    have hpL0 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 0)) hB1_prop
    have hpL1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 1)) hB1_prop
    have hpU1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hB1_prop
    simp only [map_mul] at hpL0 hpL1 hpU1
    have hfac : eval (a ∘ lowerInitSub 0) A₀ * eval (a ∘ lowerInitSub 1) A₀ * eval (upperProf P a 1) A₀ *
        (eval (upperProf P a 1) B₂0 *
            (eval (a ∘ lowerInitSub 1) B₂0 * eval (a ∘ lowerInitSub 0) A₀01 * eval (upperProf P a r) A₀01 +
              eval (a ∘ lowerInitSub 0) B₂0 * eval (a ∘ lowerInitSub 1) A₀01 * eval (upperProf P a r) A₁00) -
          eval (a ∘ lowerInitSub 1) B₂0 * eval (a ∘ lowerInitSub 0) A₀01 *
            eval (upperProf P a r) B₂0 * eval (upperProf P a 1) A₀01) = 0 := by
      linear_combination
        -(eval (a ∘ lowerInitSub 0) A₀01 * eval (a ∘ lowerInitSub 1) A₀01 * eval (upperProf P a 1) A₀01) * ht1' -
        (eval (a ∘ lowerInitSub 0) A₀ * eval (a ∘ lowerInitSub 0) A₀01 *
          eval (a ∘ lowerInitSub 1) B₁ * eval (a ∘ lowerInitSub 1) A₀01 * eval (upperProf P a r) A₀01 +
          eval (a ∘ lowerInitSub 0) B₁ * eval (a ∘ lowerInitSub 0) A₀01 *
            eval (a ∘ lowerInitSub 1) A₀ * eval (a ∘ lowerInitSub 1) A₀01 * eval (upperProf P a r) A₁00) * hpU1 -
        (eval (a ∘ lowerInitSub 0) A₀ * eval (a ∘ lowerInitSub 0) A₀01 * eval (upperProf P a 1) A₀ *
          (eval (upperProf P a 1) B₂0 * eval (upperProf P a r) A₀01 -
            eval (upperProf P a r) B₂0 * eval (upperProf P a 1) A₀01)) * hpL1 -
        (eval (a ∘ lowerInitSub 1) A₀ * eval (a ∘ lowerInitSub 1) A₀01 * eval (upperProf P a 1) A₀ *
          eval (upperProf P a 1) B₂0 * eval (upperProf P a r) A₁00) * hpL0
    have hinner := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero haA0_0 haA0_1) haA0_U1)
    simp only [map_sub, map_add, map_mul, eval_rename,
      eval_clearedUpperEval 1 hB₂0_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 1 hA₀01_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hA₀01_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hA₁00_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hB₂0_deg a (fun k _ ↦ haA k)]
    linear_combination ((∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
      (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k))) * hinner
  refine ⟨⟨hB20_ne, hA001_ne⟩, fun a haA ↦ ?_, fun r hr a haA ↦ ?_⟩
  · have h1 := congrArg (MvPolynomial.eval a) hE1_poly
    simp only [map_zero, map_sub, map_mul, eval_rename,
      eval_clearedUpperEval 0 hB₂0_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 0 hA₀01_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 1 hB₂0_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 1 hA₀01_deg a (fun k _ ↦ haA k)] at h1
    have hfac : ((∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
        (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k))) *
        (eval (a ∘ lowerInitSub 1) B₂0 * eval (a ∘ lowerInitSub 0) A₀01 *
            eval (upperProf P a 0) B₂0 * eval (upperProf P a 1) A₀01 -
          eval (a ∘ lowerInitSub 0) B₂0 * eval (a ∘ lowerInitSub 1) A₀01 *
            eval (upperProf P a 0) A₀01 * eval (upperProf P a 1) B₂0) = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k) (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k)))
  · have h1 := congrArg (MvPolynomial.eval a) (hE2_poly r hr)
    simp only [map_zero, map_sub, map_add, map_mul, eval_rename,
      eval_clearedUpperEval 1 hB₂0_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 1 hA₀01_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hA₀01_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hA₁00_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hB₂0_deg a (fun k _ ↦ haA k)] at h1
    have hfac : ((∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
        (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k))) *
        (eval (upperProf P a 1) B₂0 *
            (eval (a ∘ lowerInitSub 1) B₂0 * eval (a ∘ lowerInitSub 0) A₀01 * eval (upperProf P a r) A₀01 +
              eval (a ∘ lowerInitSub 0) B₂0 * eval (a ∘ lowerInitSub 1) A₀01 * eval (upperProf P a r) A₁00) -
          eval (a ∘ lowerInitSub 1) B₂0 * eval (a ∘ lowerInitSub 0) A₀01 *
            eval (upperProf P a r) B₂0 * eval (upperProf P a 1) A₀01) = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k) (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k)))



end LeafBetaH2ClassAconstBranchIIbPart1Internal

def u0SubB : NonTop4 := ⟨fun i ↦ decide (i = 0), by decide⟩
def u1SubB : NonTop4 := ⟨fun i ↦ decide (i = 1), by decide⟩
def u2SubB : NonTop4 := ⟨fun i ↦ decide (i = 2), by decide⟩
def u3SubB : NonTop4 := ⟨fun i ↦ decide (i = 3), by decide⟩

/-- Helper: if `F, G` are multiaffine with `pairWronskian F G v = 0`, `G ≠ 0`, and `evalZeroVar v G = 0`,
then `evalZeroVar v F = 0`. -/
theorem evalZeroVar_eq_zero_of_pairWronskian_zero [Infinite K] {F G : MvPolynomial NonTop4 K} {v : NonTop4}
    (hFd : F.degreeOf v ≤ 1) (hGd : G.degreeOf v ≤ 1)
    (hW : pairWronskian F G v = 0) (hGne : G ≠ 0) (hG0 : evalZeroVar v G = 0) :
    evalZeroVar v F = 0 := by
  have hF := eq_X_mul_pderiv_add_evalZeroVar hFd
  have hG : G = X v * pderiv v G := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar hGd; rwa [hG0, add_zero] at h1
  have hpG_ne : pderiv v G ≠ 0 := fun h0 ↦ hGne (by rw [hG, h0, mul_zero])
  have hW' : -(evalZeroVar v F * pderiv v G) = 0 := by
    rw [pairWronskian] at hW
    linear_combination hW - pderiv v F * hG + pderiv v G * hF
  exact (mul_eq_zero.mp (neg_eq_zero.mp hW')).resolve_right hpG_ne

/-- Helper (`exists_reduced_ratio_of_dead_vars`): Given multiaffine `F, G` (`G ≠ 0`) and a list `L`
of variables with `pairWronskian F G v = 0`, produces multiaffine `F', G'` with `F * G' = G * F'`,
`G' ≠ 0`, `F'.vars ⊆ F.vars`, `G'.vars ⊆ G.vars`, and `∀ v ∈ L, v ∉ F'.vars ∧ v ∉ G'.vars`. -/
theorem exists_reduced_ratio_of_dead_vars [Infinite K]
    {F G : MvPolynomial NonTop4 K}
    (hFd : ∀ v, F.degreeOf v ≤ 1) (hGd : ∀ v, G.degreeOf v ≤ 1) (hGne : G ≠ 0)
    (L : List NonTop4) (hW : ∀ v ∈ L, pairWronskian F G v = 0) :
    ∃ F' G' : MvPolynomial NonTop4 K,
      (∀ v, F'.degreeOf v ≤ 1) ∧ (∀ v, G'.degreeOf v ≤ 1) ∧ G' ≠ 0 ∧
      F'.vars ⊆ F.vars ∧ G'.vars ⊆ G.vars ∧
      (∀ v ∈ L, v ∉ F'.vars ∧ v ∉ G'.vars) ∧
      F * G' = G * F' := by
  induction L with
  | nil =>
    exact ⟨F, G, hFd, hGd, hGne, Finset.Subset.refl _, Finset.Subset.refl _, fun _ h ↦ absurd h (List.not_mem_nil), mul_comm F G⟩
  | cons v L ih =>
    obtain ⟨F', G', hF'd, hG'd, hG'ne, hF'sub, hG'sub, hL, hrel⟩ :=
      ih (fun u hu ↦ hW u (List.mem_cons_of_mem v hu))
    have hWv' : pairWronskian F' G' v = 0 := by
      have h1 := congrArg (pderiv v) hrel
      simp only [Derivation.leibniz, smul_eq_mul] at h1
      have hW0 := hW v List.mem_cons_self
      rw [pairWronskian] at hW0 ⊢
      have h2 : (G * G) * (pderiv v F' * G' - F' * pderiv v G') = 0 := by
        linear_combination (G' * G') * hW0 - G * G' * h1 + (G * pderiv v G' + G' * pderiv v G) * hrel
      exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hGne hGne)
    obtain ⟨g0, hg0⟩ := exists_eval_ne_zero_of_ne_zero hG'ne
    let c : K := g0 v
    let sub : MvPolynomial NonTop4 K →ₐ[K] MvPolynomial NonTop4 K :=
      aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) v (C c))
    let F'' := sub F'; let G'' := sub G'
    have hsub_ev (Q : MvPolynomial NonTop4 K) (x : NonTop4 → K) :
        eval x (sub Q) = eval (update x v c) Q := by
      dsimp only [sub]; induction Q using MvPolynomial.induction_on with
      | C k => simp
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p u ih =>
        simp only [map_mul, aeval_X, ih, eval_X]
        by_cases hu : u = v <;> simp [hu]
    have hsub_vars (Q : MvPolynomial NonTop4 K) : (sub Q).vars ⊆ Q.vars.erase v := by
      intro u hu
      have h1 := MvPolynomial.vars_bind₁ (update (X : NonTop4 → MvPolynomial NonTop4 K) v (C c)) Q hu
      simp only [Finset.mem_biUnion] at h1
      obtain ⟨w, hwQ, huw⟩ := h1
      by_cases hwv : w = v
      · subst hwv; simp [update_self] at huw
      · rw [update_of_ne hwv, MvPolynomial.vars_X, Finset.mem_singleton] at huw
        subst huw; exact Finset.mem_erase.mpr ⟨hwv, hwQ⟩
    have hsub_deg (Q : MvPolynomial NonTop4 K) (hQd : ∀ u, Q.degreeOf u ≤ 1) (u : NonTop4) :
        (sub Q).degreeOf u ≤ 1 := by
      have hlin := eq_X_mul_pderiv_add_evalZeroVar (hQd v)
      have hsub_eq : sub Q = C c * pderiv v Q + evalZeroVar v Q := by
        have hnot (R : MvPolynomial NonTop4 K) (hRv : v ∉ R.vars) : sub R = R := by
          refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
            one_ne_zero fun x _ ↦ ?_)
          rw [map_sub, hsub_ev, eval_update_of_notMem hRv, sub_self]
        conv_lhs => rw [hlin]
        rw [map_add, map_mul, show sub (X v) = C c by simp [sub],
          hnot (pderiv v Q) (notMem_vars_pderiv_of_degreeOf_le_one (hQd v)),
          hnot (evalZeroVar v Q) (notMem_vars_evalZeroVar v Q)]
      rw [hsub_eq]
      exact (MvPolynomial.degreeOf_add_le u _ _).trans (max_le
        ((MvPolynomial.degreeOf_mul_le u _ _).trans (by
          rw [MvPolynomial.degreeOf_C, zero_add]; exact (degreeOf_pderiv_le _ u _).trans (hQd u)))
        ((degreeOf_evalZeroVar_le _ u _).trans (hQd u)))
    have hG''ne : G'' ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (MvPolynomial.eval g0) h0
      rw [hsub_ev, update_eq_self, map_zero] at h1; exact hg0 h1
    have hrel'' : F' * G'' = G' * F'' := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
        one_ne_zero fun x _ ↦ ?_)
      dsimp only [F'', G'']
      simp only [map_sub, map_mul, hsub_ev]
      linear_combination -(cross_update_of_pairWronskian_zero (hF'd v) (hG'd v) hWv' x c)
    have hrel_orig : F * G'' = G * F'' := by
      have h1 : G' * (F * G'' - G * F'') = 0 := by linear_combination G'' * hrel + G * hrel''
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hG'ne)
    refine ⟨F'', G'', hsub_deg F' hF'd, hsub_deg G' hG'd, hG''ne,
      (hsub_vars F').trans ((Finset.erase_subset v _).trans hF'sub),
      (hsub_vars G').trans ((Finset.erase_subset v _).trans hG'sub), fun u hu ↦ ?_, hrel_orig⟩
    rcases List.mem_cons.mp hu with rfl | huL
    · exact ⟨fun hm ↦ (Finset.mem_erase.mp (hsub_vars F' hm)).1 rfl,
        fun hm ↦ (Finset.mem_erase.mp (hsub_vars G' hm)).1 rfl⟩
    · exact ⟨fun hm ↦ (hL u huL).1 (Finset.erase_subset v _ (hsub_vars F' hm)),
        fun hm ↦ (hL u huL).2 (Finset.erase_subset v _ (hsub_vars G' hm))⟩

/-- Helper (`pairWronskian_zero_of_cross_eq`): If `F, G` are multiaffine with `G ≠ 0`, `F' * G = G' * F`
with `G' ≠ 0`, and `pairWronskian F' G' v = 0`, then `pairWronskian F G v = 0`. -/
theorem pairWronskian_zero_of_cross_eq {F G F' G' : MvPolynomial NonTop4 K} {v : NonTop4}
    (hG'ne : G' ≠ 0) (hrel : F * G' = G * F') (hW' : pairWronskian F' G' v = 0) :
    pairWronskian F G v = 0 := by
  have h1 := congrArg (pderiv v) hrel
  simp only [Derivation.leibniz, smul_eq_mul] at h1
  rw [pairWronskian] at hW' ⊢
  have h2 : (G' * G') * (pderiv v F * G - F * pderiv v G) = 0 := by
    linear_combination (G * G) * hW' + G' * G * h1 - (G' * pderiv v G + G * pderiv v G') * hrel
  exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hG'ne hG'ne)


end BranchIIbKill

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
