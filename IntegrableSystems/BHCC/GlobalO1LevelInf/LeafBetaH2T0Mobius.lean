module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2Phi23

/-!
# Unconditional `T₀`-Möbius Reduction and `H₂₃` (`Λ'`) Factorization (`LeafBetaH2T0Mobius`)

Proves unconditionally over **any infinite field `K` of arbitrary characteristic** (eliminating the
Subcase I / Subcase II dichotomy for the Möbius reduction, with no `revDirPoly` applied to `P`):

1. **`classAnc_mobius_and_t0_factor`**: Restricting the kernel-checked `Λ₂₃, Λ₁₃, Λ₁₂` identities
   (`LeafBetaH2PhiS0`, `LeafBetaH2Phi23`) to `T₀ = {u₁ = u₂ = u₃}` and using `tripleAlive_y0`:
   - `α.vars, β.vars ⊆ {w2Sub 1 2}` with `degreeOf (w2Sub 1 2) ≤ 1` (`f(U, W) = μ(W)` is
     **unconditionally Möbius in `W` alone**);
   - `clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R) = Q₁ * Q₂ * Q₃ * C_R` for
     `R ∈ {topASub P, topBSub P}`, with `(C_A, C_B) ≠ (0, 0)`, `y₀..y₃ ∉ vars(C_A, C_B)`, and
     `C_A.degreeOf (w1Sub 1), C_B.degreeOf (w1Sub 1) ≤ 1`.
2. **`classAnc_h23_lambdaPrime_factor`**: On `H₂₃ = {u₂ = u₃}`,
   `clearOneSlot pairCollapse23 (w3Sub 0) α₂₃ β₂₃ R = (α₂₃ * X (w3Sub 1) + β₂₃) * M_R` for
   `R ∈ {topASub P, topBSub P}`, with `(M_A, M_B) ≠ (0, 0)` (by `pairAlive_y0`),
   `y₀, y₁ ∉ vars(M_A, M_B)`, and `M_A, M_B` multiaffine in every variable `≠ w1Sub 2`.
3. **`eval_h23_lambdaPrime_eq`**: Pointwise evaluation formula for `M_A, M_B` on
   `Λ' = H₂₃ ∩ {y₀ = -β₂₃ / α₂₃}`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section LeafBetaH2T0Mobius

variable {K : Type*} [Field K]

/-! ## 1. General collapse / `clearOneSlot` / `clearTwoSlots` helpers -/

private theorem rename_aeval_zero_comm [Infinite K] (coll : NonTop4 → NonTop4)
    {v : NonTop4} (hv : ∀ y, coll y = v ↔ y = v) (p : MvPolynomial NonTop4 K) :
    rename coll (aeval (fun w ↦ if w = v then (0 : MvPolynomial NonTop4 K) else X w) p) =
      aeval (fun w ↦ if w = v then (0 : MvPolynomial NonTop4 K) else X w) (rename coll p) := by
  classical
  refine MvPolynomial.funext fun g ↦ ?_
  rw [eval_rename, eval_aeval_eq, eval_aeval_eq, eval_rename]
  refine eval_eq_of_eq_on_vars fun w _ ↦ ?_
  by_cases hwv : w = v
  · subst hwv; simp [(hv w).mpr rfl]
  · have hne' : coll w ≠ v := fun he ↦ hwv ((hv w).mp he)
    simp [hwv, hne']

private theorem rename_pderiv_comm (coll : NonTop4 → NonTop4)
    {v : NonTop4} (hv : ∀ y, coll y = v ↔ y = v) (p : MvPolynomial NonTop4 K) :
    rename coll (pderiv v p) = pderiv v (rename coll p) := by
  classical
  have hcvv : coll v = v := (hv v).mpr rfl
  conv_lhs => rw [p.as_sum, map_sum, map_sum]
  conv_rhs => rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [pderiv_monomial, rename_monomial, rename_monomial, pderiv_monomial]
  have hdv : (Finsupp.mapDomain coll d) v = d v := by
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single v]
    · simp [hcvv]
    · intro x _ hxv
      rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h' ↦ absurd ((hv x).mp h') hxv)]
    · intro hv'; simp [Finsupp.notMem_support_iff.mp hv']
  rw [hdv]
  by_cases h0 : d v = 0
  · simp [h0]
  · congr 1
    refine congrArg monomial ?_
    have hadd : (d - Finsupp.single v 1) + Finsupp.single v 1 = d := by
      ext w; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hw : v = w
      · subst hw; simp only [ite_true]; omega
      · simp [hw]
    have hmd : Finsupp.mapDomain coll d =
        Finsupp.mapDomain coll (d - Finsupp.single v 1) + Finsupp.single v 1 := by
      conv_lhs => rw [← hadd]
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, hcvv]
    rw [hmd, add_tsub_cancel_right]

theorem clearOneSlot_comp_coll [Infinite K] {τ : Type*} [DecidableEq τ]
    (coll : NonTop4 → NonTop4) (f : NonTop4 → τ) (σ : NonTop4)
    (hcv : ∀ y, coll y = σ ↔ y = σ)
    (αg βg : MvPolynomial τ K) (R : MvPolynomial NonTop4 K) :
    clearOneSlot (f ∘ coll) σ αg βg R =
      clearOneSlot f σ αg βg (rename coll R) := by
  unfold clearOneSlot
  simp only [← rename_rename, rename_aeval_zero_comm coll hcv, rename_pderiv_comm coll hcv]

theorem clearTwoSlots_comp_coll [Infinite K] {τ : Type*} [DecidableEq τ]
    (coll : NonTop4 → NonTop4) (f : NonTop4 → τ) (σ₁ σ₂ : NonTop4)
    (hcv1 : ∀ y, coll y = σ₁ ↔ y = σ₁) (hcv2 : ∀ y, coll y = σ₂ ↔ y = σ₂)
    (αg βg : MvPolynomial τ K) (R : MvPolynomial NonTop4 K) :
    clearTwoSlots (f ∘ coll) σ₁ σ₂ αg βg R =
      clearTwoSlots f σ₁ σ₂ αg βg (rename coll R) := by
  unfold clearTwoSlots
  dsimp only
  simp only [← rename_rename, rename_aeval_zero_comm coll hcv1, rename_aeval_zero_comm coll hcv2,
    rename_pderiv_comm coll hcv1, rename_pderiv_comm coll hcv2]

private theorem degreeOf_linear_graph_eq_max'' {σ : Type*} [DecidableEq σ]
    {a b : MvPolynomial σ K} {y v : σ} (hyv : y ≠ v)
    (hya : y ∉ a.vars) (hyb : y ∉ b.vars) :
    (a * X y + b).degreeOf v = max (a.degreeOf v) (b.degreeOf v) := by
  classical
  have hdisj : Disjoint (a * X y).support b.support := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    have h1 : d y = 1 := by
      have hm := mem_support_iff.mp hd1
      rw [coeff_mul_X'] at hm
      split_ifs at hm with hge
      · have hge1 : 1 ≤ d y := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hge)
        have h0 : (d - Finsupp.single y 1 : σ →₀ ℕ) y = 0 := by
          by_contra hne
          exact hya ((mem_vars_iff_mem_support y).mpr
            ⟨d - Finsupp.single y 1, mem_support_iff.mpr hm, Finsupp.mem_support_iff.mpr hne⟩)
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at h0
        omega
      · exact absurd rfl hm
    have h0 : d y = 0 := by
      by_contra hne
      exact hyb ((mem_vars_iff_mem_support y).mpr ⟨d, hd2, Finsupp.mem_support_iff.mpr hne⟩)
    omega
  have hsupp : (a * X y + b).support = (a * X y).support ∪ b.support :=
    Finsupp.support_add_eq hdisj
  have hdeg_ax : (a * X y).degreeOf v = a.degreeOf v := by
    by_cases ha : a = 0
    · simp [ha]
    · rw [degreeOf_mul_eq ha (X_ne_zero y), degreeOf_X, ite_eq_right hyv.symm, add_zero]
  rw [degreeOf_eq_sup, hsupp, Finset.sup_union, ← degreeOf_eq_sup, ← degreeOf_eq_sup, hdeg_ax]

private theorem degreeOf_aeval_zero_le'' {σ : Type*} [DecidableEq σ]
    (s v : σ) (f : MvPolynomial σ K) :
    (aeval (fun w ↦ if w = s then (0 : MvPolynomial σ K) else X w) f).degreeOf v ≤ f.degreeOf v := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hex : ∃ d ∈ f.support, d = m := by
    by_contra hnot
    push Not at hnot
    have hcoeff : (aeval (fun w ↦ if w = s then (0 : MvPolynomial σ K) else X w) f).coeff m = 0 := by
      rw [f.as_sum, map_sum, coeff_sum]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [aeval_monomial]
      by_cases hds : d s = 0
      · have hprod : (d.prod fun w e ↦ (if w = s then (0 : MvPolynomial σ K) else X w) ^ e) =
            monomial d (1 : K) := by
          rw [monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
          refine Finset.prod_congr rfl fun w hw ↦ ?_
          have hws : w ≠ s := fun heq ↦ Finsupp.mem_support_iff.mp hw (heq ▸ hds)
          rw [ite_eq_right hws]
        rw [hprod, algebraMap_eq, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right (hnot d hd)]
      · have hprod0 : (d.prod fun w e ↦ (if w = s then (0 : MvPolynomial σ K) else X w) ^ e) = 0 := by
          rw [Finsupp.prod]
          exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hds) (by simp [zero_pow hds])
        rw [hprod0, mul_zero]; rfl
    exact (mem_support_iff.mp hm) hcoeff
  obtain ⟨d, hd, rfl⟩ := hex
  exact monomial_le_degreeOf v hd

private theorem notMem_vars_aeval_zero'' {σ : Type*} [DecidableEq σ]
    (s : σ) (f : MvPolynomial σ K) :
    s ∉ (aeval (fun w ↦ if w = s then (0 : MvPolynomial σ K) else X w) f).vars := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    intro hmem
    rcases Finset.mem_union.mp (vars_add_subset _ _ (by simpa [map_add] using hmem)) with h | h
    · exact hp h
    · exact hq h
  | mul_X p w ih =>
    intro hmem
    rw [map_mul, aeval_X] at hmem
    by_cases hws : w = s
    · subst hws; simp at hmem
    · rw [if_neg hws] at hmem
      rcases Finset.mem_union.mp (vars_mul _ _ hmem) with hp | hw'
      · exact ih hp
      · rw [vars_X] at hw'; exact hws (Finset.mem_singleton.mp hw').symm

private theorem clearOneSlot_id_degreeOf_le (σ v : NonTop4) (α₀ β₀ R : MvPolynomial NonTop4 K) :
    (clearOneSlot id σ α₀ β₀ R).degreeOf v ≤ max (α₀.degreeOf v) (β₀.degreeOf v) + R.degreeOf v := by
  unfold clearOneSlot
  simp only [rename_id, AlgHom.id_apply]
  refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le v _ _).trans ?_
    have h1 := degreeOf_aeval_zero_le'' σ v R
    have h2 : α₀.degreeOf v ≤ max (α₀.degreeOf v) (β₀.degreeOf v) := le_max_left _ _
    omega
  · refine (degreeOf_mul_le v _ _).trans ?_
    have h1 := degreeOf_pderiv_le' σ v R
    have h2 : β₀.degreeOf v ≤ max (α₀.degreeOf v) (β₀.degreeOf v) := le_max_right _ _
    omega

private theorem notMem_vars_clearOneSlot_id {σ : NonTop4} {α₀ β₀ R : MvPolynomial NonTop4 K}
    (hR : R.degreeOf σ ≤ 1) (hα : σ ∉ α₀.vars) (hβ : σ ∉ β₀.vars) :
    σ ∉ (clearOneSlot id σ α₀ β₀ R).vars := by
  unfold clearOneSlot
  simp only [rename_id, AlgHom.id_apply]
  intro hv
  rcases Finset.mem_union.mp (vars_sub_subset _ hv) with h1 | h2
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hb
    · exact hα ha
    · exact notMem_vars_aeval_zero'' σ R hb
  · rcases Finset.mem_union.mp (vars_mul _ _ h2) with ha | hb
    · exact hβ ha
    · exact notMem_vars_pderiv_of_degreeOf_le_one hR hb

/-- If `clearTwoSlots id σ₁ σ₂ α₀ β₀ R = 0` with `(α₀, β₀)` coprime, `α₀ ≠ 0`, `σ₁ ≠ σ₂`,
and `σ₂ ∉ α₀.vars ∪ β₀.vars`, then `(α₀ * X σ₂ + β₀) ∣ clearOneSlot id σ₁ α₀ β₀ R`. -/
theorem dvd_clearOneSlot_of_clearTwoSlots [Infinite K]
    {σ₁ σ₂ : NonTop4} (hne : σ₁ ≠ σ₂)
    {α₀ β₀ R : MvPolynomial NonTop4 K} (hα₀ : α₀ ≠ 0)
    (hcop₀ : ∀ q, q ∣ α₀ → q ∣ β₀ → IsUnit q)
    (hσ₂a : σ₂ ∉ α₀.vars) (hσ₂b : σ₂ ∉ β₀.vars)
    (hR1 : R.degreeOf σ₁ ≤ 1) (hR2 : R.degreeOf σ₂ ≤ 1)
    (hct : clearTwoSlots id σ₁ σ₂ α₀ β₀ R = 0) :
    (α₀ * X σ₂ + β₀) ∣ clearOneSlot id σ₁ α₀ β₀ R := by
  classical
  set H := clearOneSlot id σ₁ α₀ β₀ R
  have hH_deg : H.degreeOf σ₂ ≤ 1 := by
    have h1 := clearOneSlot_id_degreeOf_le σ₁ σ₂ α₀ β₀ R
    have hα0 : α₀.degreeOf σ₂ = 0 := by
      by_contra h'; exact hσ₂a (mem_vars_iff_degreeOf_ne_zero.mpr h')
    have hβ0 : β₀.degreeOf σ₂ = 0 := by
      by_contra h'; exact hσ₂b (mem_vars_iff_degreeOf_ne_zero.mpr h')
    rw [hα0, hβ0, max_self, zero_add] at h1
    exact h1.trans hR2
  have hcl : clearOneSlot id σ₂ α₀ β₀ H = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα₀ fun g hg ↦ ?_
    set z := -eval g β₀ / eval g α₀
    have hα_upd : eval (update g σ₂ z) α₀ = eval g α₀ := eval_update_of_notMem_vars hσ₂a _ _
    have hβ_upd : eval (update g σ₂ z) β₀ = eval g β₀ := eval_update_of_notMem_vars hσ₂b _ _
    have h1 := eval_clearOneSlot id σ₂ α₀ β₀ hH_deg g hg
    rw [Function.comp_id] at h1
    have h2 := eval_clearOneSlot id σ₁ α₀ β₀ hR1 (update g σ₂ z) (hα_upd ▸ hg)
    rw [Function.comp_id, hα_upd, hβ_upd] at h2
    have h3 := congrArg (MvPolynomial.eval g) hct
    rw [map_zero, eval_clearTwoSlots id hne α₀ β₀ hR1 hR2 g hg, Function.comp_id] at h3
    have hR0 : eval (update (update g σ₁ z) σ₂ z) R = 0 :=
      (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 hg)
    rw [h1, h2, update_comm hne.symm, hR0, mul_zero, mul_zero]
  unfold clearOneSlot at hcl
  simp only [rename_id, AlgHom.id_apply] at hcl
  exact dvd_of_linear_graph_rel hα₀ hcop₀ hH_deg (sub_eq_zero.mp hcl)

private theorem degreeOf_rename_tripleCollapse_u1_le {R : MvPolynomial NonTop4 K}
    (hR : ∀ v : NonTop4, R.degreeOf v ≤ 1) :
    (rename tripleCollapse R).degreeOf (w1Sub 1) ≤ 3 := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [mem_support_iff] at hm
  have hex : ∃ d ∈ R.support, Finsupp.mapDomain tripleCollapse d = m := by
    by_contra hnot
    push Not at hnot
    apply hm
    rw [R.as_sum, map_sum, coeff_sum]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [rename_monomial, coeff_monomial, ite_eq_right (hnot d hd)]
  obtain ⟨d, hd, rfl⟩ := hex
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  have hpre : ∀ x : NonTop4, tripleCollapse x = w1Sub 1 ↔
      x ∈ ({w1Sub 1, w1Sub 2, w1Sub 3} : Finset NonTop4) := by decide
  calc ∑ x ∈ d.support, (Finsupp.single (tripleCollapse x) (d x)) (w1Sub 1)
      ≤ ∑ x ∈ ({w1Sub 1, w1Sub 2, w1Sub 3} : Finset NonTop4), 1 := by
        calc ∑ x ∈ d.support, (Finsupp.single (tripleCollapse x) (d x)) (w1Sub 1)
            = ∑ x ∈ d.support.filter (fun x ↦ tripleCollapse x = w1Sub 1), d x := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ ↦ by rw [Finsupp.single_apply]
          _ ≤ ∑ x ∈ d.support.filter (fun x ↦ tripleCollapse x = w1Sub 1), 1 :=
              Finset.sum_le_sum fun x _ ↦ (monomial_le_degreeOf x hd).trans (hR x)
          _ ≤ ∑ x ∈ ({w1Sub 1, w1Sub 2, w1Sub 3} : Finset NonTop4), 1 :=
              Finset.sum_le_sum_of_subset fun x hx ↦ (hpre x).mp (Finset.mem_filter.mp hx).2
    _ = 3 := by decide

private theorem degreeOf_linear_graph_self {σ : Type*} [DecidableEq σ]
    {a b : MvPolynomial σ K} {y : σ} (ha : a ≠ 0) (hya : y ∉ a.vars) (hyb : y ∉ b.vars) :
    (a * X y + b).degreeOf y = 1 := by
  have ha0 : a.degreeOf y = 0 := by by_contra h'; exact hya (mem_vars_iff_degreeOf_ne_zero.mpr h')
  have hb0 : b.degreeOf y = 0 := by by_contra h'; exact hyb (mem_vars_iff_degreeOf_ne_zero.mpr h')
  have h1 : (a * X y).degreeOf y = 1 := by
    rw [degreeOf_mul_eq ha (X_ne_zero y), ha0, degreeOf_X]; simp
  have hle : (a * X y + b).degreeOf y ≤ 1 :=
    (degreeOf_add_le y _ _).trans (max_le (le_of_eq h1) (by omega))
  have hge : 1 ≤ (a * X y + b).degreeOf y := by
    by_contra hlt
    have h0 : (a * X y + b).degreeOf y = 0 := by omega
    have hnot : y ∉ (a * X y + b).vars := fun hv ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) h0
    have hpd : pderiv y (a * X y + b) = a := by
      rw [map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hya,
        pderiv_eq_zero_of_notMem_vars hyb]; simp
    rw [pderiv_eq_zero_of_notMem_vars hnot] at hpd
    exact ha hpd.symm
  omega

/-! ## 2. Unconditional `T₀`-Möbius reduction -/

set_option maxHeartbeats 1200000 in
/-- **Unconditional `T₀`-Möbius theorem for Class `(A-nc)`:**
Restricting the kernel-checked `Λ₂₃, Λ₁₃, Λ₁₂` identities to `T₀ = {u₁ = u₂ = u₃}` and using
`tripleAlive_y0` eliminates the Subcase-I / Subcase-II dichotomy for the Möbius reduction over
**every infinite field `K` of arbitrary characteristic**:
`f(U, W) = -β/α` is unconditionally Möbius in `W = w2Sub 1 2` alone, and on `T₀`,
`clearOneSlot id (w3Sub 0) α₀ β₀ (A|_{T₀}, B|_{T₀}) = Q₁ Q₂ Q₃ · (C_A, C_B)` with `(C_A, C_B) ≠ (0, 0)`. -/
theorem classAnc_mobius_and_t0_factor [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) :
    α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4) ∧
    β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4) ∧
    α.degreeOf (w2Sub 1 2 (by decide)) ≤ 1 ∧
    β.degreeOf (w2Sub 1 2 (by decide)) ≤ 1 ∧
    ∃ CA CB : MvPolynomial NonTop4 K,
      (CA ≠ 0 ∨ CB ≠ 0) ∧
      (∀ v ∈ ({w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4),
        v ∉ CA.vars ∧ v ∉ CB.vars) ∧
      CA.degreeOf (w1Sub 1) ≤ 1 ∧ CB.degreeOf (w1Sub 1) ≤ 1 ∧
      clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α) (rename shiftS1GraphEquiv β)
        (rename tripleCollapse (topASub P)) =
          (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
          (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
          (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CA ∧
      clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α) (rename shiftS1GraphEquiv β)
        (rename tripleCollapse (topBSub P)) =
          (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
          (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
          (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CB := by
  classical
  have hMA := h.multiAffine
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA v
  have hdeg_T0 (R : MvPolynomial NonTop4 K) (hR : ∀ u, R.degreeOf u ≤ 1)
      (v : NonTop4) (hcv : ∀ y, tripleCollapse y = v ↔ y = v) :
      (rename tripleCollapse R).degreeOf v ≤ 1 := by
    have hcvv : tripleCollapse v = v := (hcv v).mpr rfl
    have h1 := degreeOf_rename_le_of_unique_preimage tripleCollapse R v
      (fun x hx ↦ (hcv x).mp (hx.trans hcvv))
    rw [hcvv] at h1
    exact h1.trans (hR v)
  set α₀ := rename shiftS1GraphEquiv α
  set β₀ := rename shiftS1GraphEquiv β
  have hα₀_ne : α₀ ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ shiftS1GraphEquiv.injective)).mpr hα
  have hcop₀ : ∀ q, q ∣ α₀ → q ∣ β₀ → IsUnit q := coprime_rename_of_equiv shiftS1GraphEquiv hcop
  have hα₀_sub : α₀.vars ⊆ ({bSub, w1Sub 1} : Finset NonTop4) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv α hv)
    exact (by decide : ∀ u : NonTop4, u ∈ s1ClassAVars →
      shiftS1GraphEquiv u ∈ ({bSub, w1Sub 1} : Finset NonTop4)) u (hα_sub hu)
  have hβ₀_sub : β₀.vars ⊆ ({bSub, w1Sub 1} : Finset NonTop4) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv β hv)
    exact (by decide : ∀ u : NonTop4, u ∈ s1ClassAVars →
      shiftS1GraphEquiv u ∈ ({bSub, w1Sub 1} : Finset NonTop4)) u (hβ_sub hu)
  -- `A_T0, B_T0` and their `y₀`-cleared polynomials
  set AT := rename tripleCollapse (topASub P)
  set BT := rename tripleCollapse (topBSub P)
  set H0A := clearOneSlot id (w3Sub 0) α₀ β₀ AT
  set H0B := clearOneSlot id (w3Sub 0) α₀ β₀ BT
  -- Nonvanishing `H0A ≠ 0 ∨ H0B ≠ 0` from `tripleAlive_y0`
  have hH0_ne : H0A ≠ 0 ∨ H0B ≠ 0 := by
    have hw : rename tripleCollapse
        (topASub P * pderiv (w3Sub 0) (topBSub P) - topBSub P * pderiv (w3Sub 0) (topASub P)) ≠ 0 := by
      have hneg : topASub P * pderiv (w3Sub 0) (topBSub P) -
          topBSub P * pderiv (w3Sub 0) (topASub P) = -(wronskianSub P (w3Sub 0)) := by
        rw [wronskianSub]; ring
      rw [hneg, map_neg]
      exact neg_ne_zero.mpr (tripleAlive_y0 h)
    have hpair := clearOneSlot_pair_ne_zero tripleCollapse (w3Sub 0) (βg := β₀) hα₀_ne
      (hAdeg _) (hBdeg _) hw
    have hcompA := clearOneSlot_comp_coll tripleCollapse id (w3Sub 0) (by decide) α₀ β₀ (topASub P)
    have hcompB := clearOneSlot_comp_coll tripleCollapse id (w3Sub 0) (by decide) α₀ β₀ (topBSub P)
    rw [Function.id_comp] at hcompA hcompB
    rwa [hcompA, hcompB] at hpair
  -- Project `Λ₂₃, Λ₁₃, Λ₁₂` onto `T₀` via `rename tripleCollapse`
  obtain ⟨hΛ23A, hΛ23B⟩ :=
    s1_lambda23_clearTwoSlots_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  obtain ⟨hΛ13A, hΛ13B⟩ :=
    s1_lambda13_clearTwoSlots_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  obtain ⟨hΛ12A, hΛ12B⟩ :=
    s1_lambda12_clearTwoSlots_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  have hT0_clearTwo (σ : NonTop4) (hcv : ∀ y, tripleCollapse y = σ ↔ y = σ)
      (coll : NonTop4 → NonTop4) (hcs : tripleCollapse ∘ coll = tripleCollapse)
      (sh : NonTop4 → NonTop4)
      (hsh : ∀ v ∈ s1ClassAVars, tripleCollapse (sh v) = shiftS1GraphEquiv v)
      {R : MvPolynomial NonTop4 K}
      (hcl : clearTwoSlots coll (w3Sub 0) σ (rename sh α) (rename sh β) R = 0) :
      clearTwoSlots id (w3Sub 0) σ α₀ β₀ (rename tripleCollapse R) = 0 := by
    have h1 := congrArg (rename tripleCollapse) hcl
    rw [map_zero, rename_clearTwoSlots, hcs] at h1
    have hα_sh : rename tripleCollapse (rename sh α) = α₀ := by
      rw [rename_rename]; exact rename_eq_of_eq_on_vars fun v hv ↦ hsh v (hα_sub hv)
    have hβ_sh : rename tripleCollapse (rename sh β) = β₀ := by
      rw [rename_rename]; exact rename_eq_of_eq_on_vars fun v hv ↦ hsh v (hβ_sub hv)
    rw [hα_sh, hβ_sh] at h1
    have hcomp := clearTwoSlots_comp_coll tripleCollapse id (w3Sub 0) σ (by decide) hcv α₀ β₀ R
    rw [Function.id_comp] at hcomp
    rwa [hcomp] at h1
  set Q₁ := α₀ * X (w3Sub 1) + β₀
  set Q₂ := α₀ * X (w3Sub 2) + β₀
  set Q₃ := α₀ * X (w3Sub 3) + β₀
  -- `Q₁, Q₂, Q₃` are pairwise non-associate primes
  have hQ_irr (σ : NonTop4) (hσa : σ ∉ α₀.vars) (hσb : σ ∉ β₀.vars) :
      Irreducible (α₀ * X σ + β₀) :=
    irreducible_linear_graph hα₀_ne hσa hσb hcop₀
  have hQ1_irr : Irreducible Q₁ :=
    hQ_irr (w3Sub 1) (fun hv ↦ absurd (hα₀_sub hv) (by decide)) (fun hv ↦ absurd (hβ₀_sub hv) (by decide))
  have hQ2_irr : Irreducible Q₂ :=
    hQ_irr (w3Sub 2) (fun hv ↦ absurd (hα₀_sub hv) (by decide)) (fun hv ↦ absurd (hβ₀_sub hv) (by decide))
  have hQ3_irr : Irreducible Q₃ :=
    hQ_irr (w3Sub 3) (fun hv ↦ absurd (hα₀_sub hv) (by decide)) (fun hv ↦ absurd (hβ₀_sub hv) (by decide))
  have hQ_has (σ : NonTop4) (hσa : σ ∉ α₀.vars) (hσb : σ ∉ β₀.vars) :
      σ ∈ (α₀ * X σ + β₀).vars := by
    by_contra hnot
    have hpd := pderiv_eq_zero_of_notMem_vars hnot
    rw [map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hσa,
      pderiv_eq_zero_of_notMem_vars hσb] at hpd
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hpd
    exact hα₀_ne hpd
  have hQ_not_has (σ τ : NonTop4) (hne : τ ≠ σ) (hτa : τ ∉ α₀.vars) (hτb : τ ∉ β₀.vars) :
      τ ∉ (α₀ * X σ + β₀).vars := by
    intro hv
    rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h1 | h1
    · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h2 | h2
      · exact hτa h2
      · rw [vars_X] at h2; exact hne (Finset.mem_singleton.mp h2)
    · exact hτb h1
  have hQ2_prime : Prime Q₂ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ2_irr
  have hQ3_prime : Prime Q₃ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ3_irr
  have hQ2_not_Q1 : ¬ Q₂ ∣ Q₁ := fun hd ↦
    notMem_vars_of_dvd hQ1_irr.ne_zero hd
      (hQ_not_has (w3Sub 1) (w3Sub 2) (by decide)
        (fun hv ↦ absurd (hα₀_sub hv) (by decide)) (fun hv ↦ absurd (hβ₀_sub hv) (by decide)))
      (hQ_has (w3Sub 2)
        (fun hv ↦ absurd (hα₀_sub hv) (by decide)) (fun hv ↦ absurd (hβ₀_sub hv) (by decide)))
  have hQ3_not_Q1 : ¬ Q₃ ∣ Q₁ := fun hd ↦
    notMem_vars_of_dvd hQ1_irr.ne_zero hd
      (hQ_not_has (w3Sub 1) (w3Sub 3) (by decide)
        (fun hv ↦ absurd (hα₀_sub hv) (by decide)) (fun hv ↦ absurd (hβ₀_sub hv) (by decide)))
      (hQ_has (w3Sub 3)
        (fun hv ↦ absurd (hα₀_sub hv) (by decide)) (fun hv ↦ absurd (hβ₀_sub hv) (by decide)))
  have hQ3_not_Q2 : ¬ Q₃ ∣ Q₂ := fun hd ↦
    notMem_vars_of_dvd hQ2_irr.ne_zero hd
      (hQ_not_has (w3Sub 2) (w3Sub 3) (by decide)
        (fun hv ↦ absurd (hα₀_sub hv) (by decide)) (fun hv ↦ absurd (hβ₀_sub hv) (by decide)))
      (hQ_has (w3Sub 3)
        (fun hv ↦ absurd (hα₀_sub hv) (by decide)) (fun hv ↦ absurd (hβ₀_sub hv) (by decide)))
  have hQ3_not_Q12 : ¬ Q₃ ∣ Q₁ * Q₂ := fun hd ↦
    (hQ3_prime.dvd_or_dvd hd).elim hQ3_not_Q1 hQ3_not_Q2
  -- Show `Q₁ * Q₂ * Q₃` divides both `H0A` and `H0B`
  have hQ123_dvd_of (R : MvPolynomial NonTop4 K) (hR : ∀ u, R.degreeOf u ≤ 1)
      (h23 : clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1)
        (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) R = 0)
      (h13 : clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) R = 0)
      (h12 : clearTwoSlots h12Collapse (w3Sub 0) (w3Sub 3)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) R = 0) :
      Q₁ * Q₂ * Q₃ ∣ clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R) := by
    have hct1 := hT0_clearTwo (w3Sub 1) (by decide) pairCollapse23 (funext (by decide))
      shiftS1ToH23 (by decide) h23
    have hct2 := hT0_clearTwo (w3Sub 2) (by decide) h13Collapse (funext (by decide))
      shiftS1ToH13 (by decide) h13
    have hct3 := hT0_clearTwo (w3Sub 3) (by decide) h12Collapse (funext (by decide))
      shiftS1ToH13 (by decide) h12
    have hd1 : Q₁ ∣ clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R) :=
      dvd_clearOneSlot_of_clearTwoSlots (by decide) hα₀_ne hcop₀
        (fun hv ↦ absurd (hα₀_sub hv) (by decide)) (fun hv ↦ absurd (hβ₀_sub hv) (by decide))
        (hdeg_T0 R hR (w3Sub 0) (by decide)) (hdeg_T0 R hR (w3Sub 1) (by decide)) hct1
    have hd2 : Q₂ ∣ clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R) :=
      dvd_clearOneSlot_of_clearTwoSlots (by decide) hα₀_ne hcop₀
        (fun hv ↦ absurd (hα₀_sub hv) (by decide)) (fun hv ↦ absurd (hβ₀_sub hv) (by decide))
        (hdeg_T0 R hR (w3Sub 0) (by decide)) (hdeg_T0 R hR (w3Sub 2) (by decide)) hct2
    have hd3 : Q₃ ∣ clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R) :=
      dvd_clearOneSlot_of_clearTwoSlots (by decide) hα₀_ne hcop₀
        (fun hv ↦ absurd (hα₀_sub hv) (by decide)) (fun hv ↦ absurd (hβ₀_sub hv) (by decide))
        (hdeg_T0 R hR (w3Sub 0) (by decide)) (hdeg_T0 R hR (w3Sub 3) (by decide)) hct3
    obtain ⟨q₁, hq₁⟩ := hd1
    have hQ2_q1 : Q₂ ∣ q₁ := (hQ2_prime.dvd_or_dvd (hq₁ ▸ hd2)).resolve_left hQ2_not_Q1
    obtain ⟨q₂, hq₂⟩ := hQ2_q1
    have h12' : clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R) = Q₁ * Q₂ * q₂ := by
      rw [hq₁, hq₂]; ring
    have hQ3_q2 : Q₃ ∣ q₂ := (hQ3_prime.dvd_or_dvd (h12' ▸ hd3)).resolve_left hQ3_not_Q12
    obtain ⟨q₃, hq₃⟩ := hQ3_q2
    exact ⟨q₃, by rw [h12', hq₃]; ring⟩
  obtain ⟨CA, hCA_eq⟩ := hQ123_dvd_of (topASub P) hAdeg hΛ23A hΛ13A hΛ12A
  obtain ⟨CB, hCB_eq⟩ := hQ123_dvd_of (topBSub P) hBdeg hΛ23B hΛ13B hΛ12B
  -- Degree of `Q₁ * Q₂ * Q₃` in `bSub` and `w1Sub 1`
  have hQ_deg (v : NonTop4) (hv : v ∈ ({bSub, w1Sub 1} : Finset NonTop4)) :
      (Q₁ * Q₂ * Q₃).degreeOf v = 3 * max (α₀.degreeOf v) (β₀.degreeOf v) := by
    have hne1 : w3Sub 1 ≠ v := fun he ↦ absurd (he ▸ hv) (by decide)
    have hne2 : w3Sub 2 ≠ v := fun he ↦ absurd (he ▸ hv) (by decide)
    have hne3 : w3Sub 3 ≠ v := fun he ↦ absurd (he ▸ hv) (by decide)
    have h1 := degreeOf_linear_graph_eq_max'' (K := K) hne1
      (fun h' ↦ absurd (hα₀_sub h') (by decide)) (fun h' ↦ absurd (hβ₀_sub h') (by decide))
    have h2 := degreeOf_linear_graph_eq_max'' (K := K) hne2
      (fun h' ↦ absurd (hα₀_sub h') (by decide)) (fun h' ↦ absurd (hβ₀_sub h') (by decide))
    have h3 := degreeOf_linear_graph_eq_max'' (K := K) hne3
      (fun h' ↦ absurd (hα₀_sub h') (by decide)) (fun h' ↦ absurd (hβ₀_sub h') (by decide))
    rw [degreeOf_mul_eq (mul_ne_zero hQ1_irr.ne_zero hQ2_irr.ne_zero) hQ3_irr.ne_zero,
      degreeOf_mul_eq hQ1_irr.ne_zero hQ2_irr.ne_zero, h1, h2, h3]; omega
  -- From `H0A ≠ 0 ∨ H0B ≠ 0`, deduce `d₁ = 0` and `d₂ ≤ 1`
  have hd12 : max (α₀.degreeOf bSub) (β₀.degreeOf bSub) = 0 ∧
      max (α₀.degreeOf (w1Sub 1)) (β₀.degreeOf (w1Sub 1)) ≤ 1 := by
    have hfrom (R : MvPolynomial NonTop4 K) (hR : ∀ u, R.degreeOf u ≤ 1)
        (hHne : clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R) ≠ 0)
        (hdvd : Q₁ * Q₂ * Q₃ ∣ clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R)) :
        max (α₀.degreeOf bSub) (β₀.degreeOf bSub) = 0 ∧
          max (α₀.degreeOf (w1Sub 1)) (β₀.degreeOf (w1Sub 1)) ≤ 1 := by
      constructor
      · have hle := (degreeOf_dvd_le hHne hdvd bSub).trans
          (clearOneSlot_id_degreeOf_le (w3Sub 0) bSub α₀ β₀ (rename tripleCollapse R))
        rw [hQ_deg bSub (by decide)] at hle
        have hb1 : (rename tripleCollapse R).degreeOf bSub ≤ 1 := hdeg_T0 R hR bSub (by decide)
        omega
      · have hle := (degreeOf_dvd_le hHne hdvd (w1Sub 1)).trans
          (clearOneSlot_id_degreeOf_le (w3Sub 0) (w1Sub 1) α₀ β₀ (rename tripleCollapse R))
        rw [hQ_deg (w1Sub 1) (by decide)] at hle
        have hu3 : (rename tripleCollapse R).degreeOf (w1Sub 1) ≤ 3 :=
          degreeOf_rename_tripleCollapse_u1_le hR
        omega
    rcases hH0_ne with hA0 | hB0
    · exact hfrom (topASub P) hAdeg hA0 ⟨CA, hCA_eq⟩
    · exact hfrom (topBSub P) hBdeg hB0 ⟨CB, hCB_eq⟩
  -- Translate `d₁ = 0`, `d₂ ≤ 1` back to `α, β`
  have hα_u1 : α.degreeOf (w1Sub 1) = 0 := by
    have h1 : α₀.degreeOf (shiftS1GraphEquiv (w1Sub 1)) = α.degreeOf (w1Sub 1) :=
      degreeOf_rename_of_injective shiftS1GraphEquiv.injective (w1Sub 1)
    have h2 : shiftS1GraphEquiv (w1Sub 1) = bSub := by decide
    rw [h2] at h1; omega
  have hβ_u1 : β.degreeOf (w1Sub 1) = 0 := by
    have h1 : β₀.degreeOf (shiftS1GraphEquiv (w1Sub 1)) = β.degreeOf (w1Sub 1) :=
      degreeOf_rename_of_injective shiftS1GraphEquiv.injective (w1Sub 1)
    have h2 : shiftS1GraphEquiv (w1Sub 1) = bSub := by decide
    rw [h2] at h1; omega
  have hα_W : α.degreeOf (w2Sub 1 2 (by decide)) ≤ 1 := by
    have h1 : α₀.degreeOf (shiftS1GraphEquiv (w2Sub 1 2 (by decide))) =
        α.degreeOf (w2Sub 1 2 (by decide)) :=
      degreeOf_rename_of_injective shiftS1GraphEquiv.injective (w2Sub 1 2 (by decide))
    have h2 : shiftS1GraphEquiv (w2Sub 1 2 (by decide)) = w1Sub 1 := by decide
    rw [h2] at h1; omega
  have hβ_W : β.degreeOf (w2Sub 1 2 (by decide)) ≤ 1 := by
    have h1 : β₀.degreeOf (shiftS1GraphEquiv (w2Sub 1 2 (by decide))) =
        β.degreeOf (w2Sub 1 2 (by decide)) :=
      degreeOf_rename_of_injective shiftS1GraphEquiv.injective (w2Sub 1 2 (by decide))
    have h2 : shiftS1GraphEquiv (w2Sub 1 2 (by decide)) = w1Sub 1 := by decide
    rw [h2] at h1; omega
  have hα_subW : α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4) := by
    intro v hv
    rcases Finset.mem_insert.mp (hα_sub hv) with rfl | h2
    · exact absurd hα_u1 (mem_vars_iff_degreeOf_ne_zero.mp hv)
    · exact h2
  have hβ_subW : β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4) := by
    intro v hv
    rcases Finset.mem_insert.mp (hβ_sub hv) with rfl | h2
    · exact absurd hβ_u1 (mem_vars_iff_degreeOf_ne_zero.mp hv)
    · exact h2
  -- Properties of `CA, CB`
  have hCAB_ne : CA ≠ 0 ∨ CB ≠ 0 := by
    rcases hH0_ne with hA0 | hB0
    · change clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse (topASub P)) ≠ 0 at hA0
      rw [hCA_eq] at hA0
      exact Or.inl (right_ne_zero_of_mul hA0)
    · change clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse (topBSub P)) ≠ 0 at hB0
      rw [hCB_eq] at hB0
      exact Or.inr (right_ne_zero_of_mul hB0)
  -- Exact `d₂ = 1` (since `hnc` and `d₁ = 0`)
  have hd2_eq1 : max (α₀.degreeOf (w1Sub 1)) (β₀.degreeOf (w1Sub 1)) = 1 := by
    have hpos : 0 < max (α₀.degreeOf (w1Sub 1)) (β₀.degreeOf (w1Sub 1)) := by
      rcases hnc with ⟨v, hv⟩ | ⟨v, hv⟩
      · have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hv)
        subst hvW
        have h1 : α₀.degreeOf (shiftS1GraphEquiv (w2Sub 1 2 (by decide))) =
            α.degreeOf (w2Sub 1 2 (by decide)) :=
          degreeOf_rename_of_injective shiftS1GraphEquiv.injective _
        have h2 : shiftS1GraphEquiv (w2Sub 1 2 (by decide)) = w1Sub 1 := by decide
        rw [h2] at h1
        have hne := mem_vars_iff_degreeOf_ne_zero.mp hv
        omega
      · have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hv)
        subst hvW
        have h1 : β₀.degreeOf (shiftS1GraphEquiv (w2Sub 1 2 (by decide))) =
            β.degreeOf (w2Sub 1 2 (by decide)) :=
          degreeOf_rename_of_injective shiftS1GraphEquiv.injective _
        have h2 : shiftS1GraphEquiv (w2Sub 1 2 (by decide)) = w1Sub 1 := by decide
        rw [h2] at h1
        have hne := mem_vars_iff_degreeOf_ne_zero.mp hv
        omega
    omega
  have hQ123_ne : Q₁ * Q₂ * Q₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hQ1_irr.ne_zero hQ2_irr.ne_zero) hQ3_irr.ne_zero
  have hCR_props (R C_R : MvPolynomial NonTop4 K) (hR : ∀ u, R.degreeOf u ≤ 1)
      (hEq : clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R) = Q₁ * Q₂ * Q₃ * C_R) :
      (∀ v ∈ ({w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4), v ∉ C_R.vars) ∧
      C_R.degreeOf (w1Sub 1) ≤ 1 := by
    by_cases hC0 : C_R = 0
    · subst hC0; simp
    · have hH_ne : clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R) ≠ 0 :=
        hEq ▸ mul_ne_zero hQ123_ne hC0
      constructor
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact notMem_vars_of_dvd hH_ne ⟨Q₁ * Q₂ * Q₃, by rw [hEq, mul_comm]⟩
            (notMem_vars_clearOneSlot_id (hdeg_T0 R hR (w3Sub 0) (by decide))
              (fun h' ↦ absurd (hα₀_sub h') (by decide))
              (fun h' ↦ absurd (hβ₀_sub h') (by decide)))
        · have hdH : (clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R)).degreeOf (w3Sub 1) ≤ 1 := by
            have h1 := clearOneSlot_id_degreeOf_le (w3Sub 0) (w3Sub 1) α₀ β₀ (rename tripleCollapse R)
            have ha0 : α₀.degreeOf (w3Sub 1) = 0 := by
              by_contra h'; exact absurd (hα₀_sub (mem_vars_iff_degreeOf_ne_zero.mpr h')) (by decide)
            have hb0 : β₀.degreeOf (w3Sub 1) = 0 := by
              by_contra h'; exact absurd (hβ₀_sub (mem_vars_iff_degreeOf_ne_zero.mpr h')) (by decide)
            have hr1 := hdeg_T0 R hR (w3Sub 1) (by decide)
            omega
          have hdQ1 : Q₁.degreeOf (w3Sub 1) = 1 := degreeOf_linear_graph_self hα₀_ne
            (fun h' ↦ absurd (hα₀_sub h') (by decide)) (fun h' ↦ absurd (hβ₀_sub h') (by decide))
          have hm := degreeOf_mul_eq hQ123_ne hC0 (n := w3Sub 1)
          have hq123 : 1 ≤ (Q₁ * Q₂ * Q₃).degreeOf (w3Sub 1) := by
            rw [degreeOf_mul_eq (mul_ne_zero hQ1_irr.ne_zero hQ2_irr.ne_zero) hQ3_irr.ne_zero,
              degreeOf_mul_eq hQ1_irr.ne_zero hQ2_irr.ne_zero, hdQ1]; omega
          rw [← hEq] at hm
          intro hmem; have := mem_vars_iff_degreeOf_ne_zero.mp hmem; omega
        · have hdH : (clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R)).degreeOf (w3Sub 2) ≤ 1 := by
            have h1 := clearOneSlot_id_degreeOf_le (w3Sub 0) (w3Sub 2) α₀ β₀ (rename tripleCollapse R)
            have ha0 : α₀.degreeOf (w3Sub 2) = 0 := by
              by_contra h'; exact absurd (hα₀_sub (mem_vars_iff_degreeOf_ne_zero.mpr h')) (by decide)
            have hb0 : β₀.degreeOf (w3Sub 2) = 0 := by
              by_contra h'; exact absurd (hβ₀_sub (mem_vars_iff_degreeOf_ne_zero.mpr h')) (by decide)
            have hr1 := hdeg_T0 R hR (w3Sub 2) (by decide)
            omega
          have hdQ2 : Q₂.degreeOf (w3Sub 2) = 1 := degreeOf_linear_graph_self hα₀_ne
            (fun h' ↦ absurd (hα₀_sub h') (by decide)) (fun h' ↦ absurd (hβ₀_sub h') (by decide))
          have hm := degreeOf_mul_eq hQ123_ne hC0 (n := w3Sub 2)
          have hq123 : 1 ≤ (Q₁ * Q₂ * Q₃).degreeOf (w3Sub 2) := by
            rw [degreeOf_mul_eq (mul_ne_zero hQ1_irr.ne_zero hQ2_irr.ne_zero) hQ3_irr.ne_zero,
              degreeOf_mul_eq hQ1_irr.ne_zero hQ2_irr.ne_zero, hdQ2]; omega
          rw [← hEq] at hm
          intro hmem; have := mem_vars_iff_degreeOf_ne_zero.mp hmem; omega
        · have hdH : (clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R)).degreeOf (w3Sub 3) ≤ 1 := by
            have h1 := clearOneSlot_id_degreeOf_le (w3Sub 0) (w3Sub 3) α₀ β₀ (rename tripleCollapse R)
            have ha0 : α₀.degreeOf (w3Sub 3) = 0 := by
              by_contra h'; exact absurd (hα₀_sub (mem_vars_iff_degreeOf_ne_zero.mpr h')) (by decide)
            have hb0 : β₀.degreeOf (w3Sub 3) = 0 := by
              by_contra h'; exact absurd (hβ₀_sub (mem_vars_iff_degreeOf_ne_zero.mpr h')) (by decide)
            have hr1 := hdeg_T0 R hR (w3Sub 3) (by decide)
            omega
          have hdQ3 : Q₃.degreeOf (w3Sub 3) = 1 := degreeOf_linear_graph_self hα₀_ne
            (fun h' ↦ absurd (hα₀_sub h') (by decide)) (fun h' ↦ absurd (hβ₀_sub h') (by decide))
          have hm := degreeOf_mul_eq hQ123_ne hC0 (n := w3Sub 3)
          have hq123 : 1 ≤ (Q₁ * Q₂ * Q₃).degreeOf (w3Sub 3) := by
            rw [degreeOf_mul_eq (mul_ne_zero hQ1_irr.ne_zero hQ2_irr.ne_zero) hQ3_irr.ne_zero,
              hdQ3]; omega
          rw [← hEq] at hm
          intro hmem; have := mem_vars_iff_degreeOf_ne_zero.mp hmem; omega
      · have hm := degreeOf_mul_eq hQ123_ne hC0 (n := w1Sub 1)
        rw [← hEq, hQ_deg (w1Sub 1) (by decide), hd2_eq1] at hm
        have hle := clearOneSlot_id_degreeOf_le (w3Sub 0) (w1Sub 1) α₀ β₀ (rename tripleCollapse R)
        have hu3 := degreeOf_rename_tripleCollapse_u1_le hR
        omega
  have hCA_p := hCR_props (topASub P) CA hAdeg hCA_eq
  have hCB_p := hCR_props (topBSub P) CB hBdeg hCB_eq
  exact ⟨hα_subW, hβ_subW, hα_W, hβ_W, CA, CB, hCAB_ne,
    fun v hv ↦ ⟨hCA_p.1 v hv, hCB_p.1 v hv⟩, hCA_p.2, hCB_p.2, hCA_eq, hCB_eq⟩

/-! ## 3. `H₂₃` (`Λ'`) factorization `(M_A, M_B)` -/

def _p_GlobalO1LevelInf_LeafBetaH2T0Mobius_swapW12U2Fun (v : NonTop4) : NonTop4 :=
  if v = w2Sub 1 2 (by decide) then w1Sub 2
  else if v = w1Sub 2 then w2Sub 1 2 (by decide)
  else v

/-- Involution swapping `w2Sub 1 2` (`W`) and `w1Sub 2` (`u₂`). -/
def swapW12U2Equiv : NonTop4 ≃ NonTop4 where
  toFun := _p_GlobalO1LevelInf_LeafBetaH2T0Mobius_swapW12U2Fun
  invFun := _p_GlobalO1LevelInf_LeafBetaH2T0Mobius_swapW12U2Fun
  left_inv := by decide
  right_inv := by decide

/-- **Factorization on `Λ' = H₂₃ ∩ {y₀ = μ(u₂)}`:**
In Class `(A-nc)`, `clearOneSlot pairCollapse23 (w3Sub 0) α₂₃ β₂₃ (A, B) = Q₁(u₂, y₁) · (M_A, M_B)`
with `(M_A, M_B) ≠ (0, 0)`, `y₀, y₁ ∉ vars(M_A, M_B)`, and `M_A, M_B` multiaffine off `w1Sub 2`. -/
theorem classAnc_h23_lambdaPrime_factor [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {α β : MvPolynomial NonTop4 K} (hα : α ≠ 0)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_subW : α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hβ_subW : β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hΛ23A : clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topASub P) = 0)
    (hΛ23B : clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topBSub P) = 0) :
    ∃ MA MB : MvPolynomial NonTop4 K,
      (MA ≠ 0 ∨ MB ≠ 0) ∧
      w3Sub 0 ∉ MA.vars ∧ w3Sub 0 ∉ MB.vars ∧
      w3Sub 1 ∉ MA.vars ∧ w3Sub 1 ∉ MB.vars ∧
      w1Sub 3 ∉ MA.vars ∧ w1Sub 3 ∉ MB.vars ∧
      (∀ v : NonTop4, v ≠ w1Sub 2 → MA.degreeOf v ≤ 1 ∧ MB.degreeOf v ≤ 1) ∧
      clearOneSlot pairCollapse23 (w3Sub 0)
        (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topASub P) =
          (rename shiftS1ToH23 α * X (w3Sub 1) + rename shiftS1ToH23 β) * MA ∧
      clearOneSlot pairCollapse23 (w3Sub 0)
        (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topBSub P) =
          (rename shiftS1ToH23 α * X (w3Sub 1) + rename shiftS1ToH23 β) * MB := by
  classical
  have hMA := h.multiAffine
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA v
  set α₂₃ := rename shiftS1ToH23 α
  set β₂₃ := rename shiftS1ToH23 β
  have hα₂₃_eq : α₂₃ = rename swapW12U2Equiv α :=
    rename_eq_of_eq_on_vars fun v hv ↦ by
      have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hv)
      subst hvW; decide
  have hβ₂₃_eq : β₂₃ = rename swapW12U2Equiv β :=
    rename_eq_of_eq_on_vars fun v hv ↦ by
      have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hv)
      subst hvW; decide
  have hα₂₃_ne : α₂₃ ≠ 0 := by
    rw [hα₂₃_eq]
    exact (map_ne_zero_iff _ (rename_injective _ swapW12U2Equiv.injective)).mpr hα
  have hcop₂₃ : ∀ q, q ∣ α₂₃ → q ∣ β₂₃ → IsUnit q := by
    rw [hα₂₃_eq, hβ₂₃_eq]; exact coprime_rename_of_equiv swapW12U2Equiv hcop
  have hα₂₃_sub : α₂₃.vars ⊆ ({w1Sub 2} : Finset NonTop4) := by
    intro v hv
    rw [hα₂₃_eq] at hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename swapW12U2Equiv α hv)
    have huW : u = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hu)
    subst huW; decide
  have hβ₂₃_sub : β₂₃.vars ⊆ ({w1Sub 2} : Finset NonTop4) := by
    intro v hv
    rw [hβ₂₃_eq] at hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename swapW12U2Equiv β hv)
    have huW : u = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hu)
    subst huW; decide
  have hdeg_P (R : MvPolynomial NonTop4 K) (hR : ∀ u, R.degreeOf u ≤ 1)
      (v : NonTop4) (hcv : ∀ y, pairCollapse23 y = v ↔ y = v) :
      (rename pairCollapse23 R).degreeOf v ≤ 1 := by
    have hcvv : pairCollapse23 v = v := (hcv v).mpr rfl
    have h1 := degreeOf_rename_le_of_unique_preimage pairCollapse23 R v
      (fun x hx ↦ (hcv x).mp (hx.trans hcvv))
    rw [hcvv] at h1
    exact h1.trans (hR v)
  have hcomp_two (R : MvPolynomial NonTop4 K) :
      clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1) α₂₃ β₂₃ R =
        clearTwoSlots id (w3Sub 0) (w3Sub 1) α₂₃ β₂₃ (rename pairCollapse23 R) := by
    have h1 := clearTwoSlots_comp_coll pairCollapse23 id (w3Sub 0) (w3Sub 1)
      (by decide) (by decide) α₂₃ β₂₃ R
    rwa [Function.id_comp] at h1
  have hcomp_one (R : MvPolynomial NonTop4 K) :
      clearOneSlot pairCollapse23 (w3Sub 0) α₂₃ β₂₃ R =
        clearOneSlot id (w3Sub 0) α₂₃ β₂₃ (rename pairCollapse23 R) := by
    have h1 := clearOneSlot_comp_coll pairCollapse23 id (w3Sub 0) (by decide) α₂₃ β₂₃ R
    rwa [Function.id_comp] at h1
  rw [hcomp_two] at hΛ23A hΛ23B
  obtain ⟨MA, hMA_eq⟩ := dvd_clearOneSlot_of_clearTwoSlots (by decide) hα₂₃_ne hcop₂₃
    (fun hv ↦ absurd (hα₂₃_sub hv) (by decide)) (fun hv ↦ absurd (hβ₂₃_sub hv) (by decide))
    (hdeg_P (topASub P) hAdeg (w3Sub 0) (by decide))
    (hdeg_P (topASub P) hAdeg (w3Sub 1) (by decide)) hΛ23A
  obtain ⟨MB, hMB_eq⟩ := dvd_clearOneSlot_of_clearTwoSlots (by decide) hα₂₃_ne hcop₂₃
    (fun hv ↦ absurd (hα₂₃_sub hv) (by decide)) (fun hv ↦ absurd (hβ₂₃_sub hv) (by decide))
    (hdeg_P (topBSub P) hBdeg (w3Sub 0) (by decide))
    (hdeg_P (topBSub P) hBdeg (w3Sub 1) (by decide)) hΛ23B
  rw [← hcomp_one] at hMA_eq hMB_eq
  -- `(MA, MB) ≠ (0, 0)` from `pairAlive_y0`
  have hMAB_ne : MA ≠ 0 ∨ MB ≠ 0 := by
    have hw : rename pairCollapse23
        (topASub P * pderiv (w3Sub 0) (topBSub P) - topBSub P * pderiv (w3Sub 0) (topASub P)) ≠ 0 := by
      have hneg : topASub P * pderiv (w3Sub 0) (topBSub P) -
          topBSub P * pderiv (w3Sub 0) (topASub P) = -(wronskianSub P (w3Sub 0)) := by
        rw [wronskianSub]; ring
      rw [hneg, map_neg]
      exact neg_ne_zero.mpr (pairAlive_y0 h)
    rcases clearOneSlot_pair_ne_zero pairCollapse23 (w3Sub 0) (βg := β₂₃) hα₂₃_ne
        (hAdeg _) (hBdeg _) hw with hA0 | hB0
    · exact Or.inl (right_ne_zero_of_mul (hMA_eq ▸ hA0))
    · exact Or.inr (right_ne_zero_of_mul (hMB_eq ▸ hB0))
  set Q₁ := α₂₃ * X (w3Sub 1) + β₂₃
  have hQ₁_ne : Q₁ ≠ 0 :=
    (irreducible_linear_graph hα₂₃_ne
      (fun hv ↦ absurd (hα₂₃_sub hv) (by decide))
      (fun hv ↦ absurd (hβ₂₃_sub hv) (by decide)) hcop₂₃).ne_zero
  have hQ₁_deg1 : Q₁.degreeOf (w3Sub 1) = 1 :=
    degreeOf_linear_graph_self hα₂₃_ne
      (fun hv ↦ absurd (hα₂₃_sub hv) (by decide)) (fun hv ↦ absurd (hβ₂₃_sub hv) (by decide))
  have hM_props (R M_R : MvPolynomial NonTop4 K) (hR : ∀ u, R.degreeOf u ≤ 1)
      (hEq : clearOneSlot pairCollapse23 (w3Sub 0) α₂₃ β₂₃ R = Q₁ * M_R) :
      w3Sub 0 ∉ M_R.vars ∧ w3Sub 1 ∉ M_R.vars ∧ w1Sub 3 ∉ M_R.vars ∧
      (∀ v : NonTop4, v ≠ w1Sub 2 → M_R.degreeOf v ≤ 1) := by
    rw [hcomp_one] at hEq
    by_cases hM0 : M_R = 0
    · subst hM0; simp
    · have hH_ne : clearOneSlot id (w3Sub 0) α₂₃ β₂₃ (rename pairCollapse23 R) ≠ 0 :=
        hEq ▸ mul_ne_zero hQ₁_ne hM0
      have hdegH (v : NonTop4) (hv : v ≠ w1Sub 2) :
          (clearOneSlot id (w3Sub 0) α₂₃ β₂₃ (rename pairCollapse23 R)).degreeOf v ≤ 1 := by
        have h1 := clearOneSlot_id_degreeOf_le (w3Sub 0) v α₂₃ β₂₃ (rename pairCollapse23 R)
        have ha0 : α₂₃.degreeOf v = 0 := by
          by_contra h'; exact hv (Finset.mem_singleton.mp (hα₂₃_sub (mem_vars_iff_degreeOf_ne_zero.mpr h')))
        have hb0 : β₂₃.degreeOf v = 0 := by
          by_contra h'; exact hv (Finset.mem_singleton.mp (hβ₂₃_sub (mem_vars_iff_degreeOf_ne_zero.mpr h')))
        have hr1 : (rename pairCollapse23 R).degreeOf v ≤ 1 := by
          by_cases hv3 : v = w1Sub 3
          · subst hv3
            have hnot : w1Sub 3 ∉ (rename pairCollapse23 R).vars := fun hmem ↦ by
              obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (vars_rename pairCollapse23 R hmem)
              exact (by decide : ∀ u : NonTop4, pairCollapse23 u ≠ w1Sub 3) u hu
            have h0 : (rename pairCollapse23 R).degreeOf (w1Sub 3) = 0 := by
              by_contra h'; exact hnot (mem_vars_iff_degreeOf_ne_zero.mpr h')
            omega
          · exact hdeg_P R hR v (by
              have : ∀ v : NonTop4, v ≠ w1Sub 2 → v ≠ w1Sub 3 →
                  ∀ y, pairCollapse23 y = v ↔ y = v := by decide
              exact this v hv hv3)
        omega
      have hu3_not : w1Sub 3 ∉ M_R.vars := by
        have hH0 : (clearOneSlot id (w3Sub 0) α₂₃ β₂₃ (rename pairCollapse23 R)).degreeOf (w1Sub 3) = 0 := by
          have h1 := clearOneSlot_id_degreeOf_le (w3Sub 0) (w1Sub 3) α₂₃ β₂₃ (rename pairCollapse23 R)
          have ha0 : α₂₃.degreeOf (w1Sub 3) = 0 := by
            by_contra h'; exact absurd (hα₂₃_sub (mem_vars_iff_degreeOf_ne_zero.mpr h')) (by decide)
          have hb0 : β₂₃.degreeOf (w1Sub 3) = 0 := by
            by_contra h'; exact absurd (hβ₂₃_sub (mem_vars_iff_degreeOf_ne_zero.mpr h')) (by decide)
          have hnot : w1Sub 3 ∉ (rename pairCollapse23 R).vars := fun hmem ↦ by
            obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (vars_rename pairCollapse23 R hmem)
            exact (by decide : ∀ u : NonTop4, pairCollapse23 u ≠ w1Sub 3) u hu
          have hr0 : (rename pairCollapse23 R).degreeOf (w1Sub 3) = 0 := by
            by_contra h'; exact hnot (mem_vars_iff_degreeOf_ne_zero.mpr h')
          omega
        intro hmem
        have := degreeOf_dvd_le hH_ne ⟨Q₁, by rw [hEq, mul_comm]⟩ (w1Sub 3)
        have := mem_vars_iff_degreeOf_ne_zero.mp hmem
        omega
      refine ⟨?_, ?_, hu3_not,
        fun v hv ↦ (degreeOf_dvd_le hH_ne ⟨Q₁, by rw [hEq, mul_comm]⟩ v).trans (hdegH v hv)⟩
      · exact notMem_vars_of_dvd hH_ne ⟨Q₁, by rw [hEq, mul_comm]⟩
          (notMem_vars_clearOneSlot_id (hdeg_P R hR (w3Sub 0) (by decide))
            (fun hv ↦ absurd (hα₂₃_sub hv) (by decide))
            (fun hv ↦ absurd (hβ₂₃_sub hv) (by decide)))
      · have hm := degreeOf_mul_eq hQ₁_ne hM0 (n := w3Sub 1)
        rw [← hEq, hQ₁_deg1] at hm
        have hle := hdegH (w3Sub 1) (by decide)
        intro hmem; have := mem_vars_iff_degreeOf_ne_zero.mp hmem; omega
  have hMA_p := hM_props (topASub P) MA hAdeg hMA_eq
  have hMB_p := hM_props (topBSub P) MB hBdeg hMB_eq
  exact ⟨MA, MB, hMAB_ne, hMA_p.1, hMB_p.1, hMA_p.2.1, hMB_p.2.1, hMA_p.2.2.1, hMB_p.2.2.1,
    fun v hv ↦ ⟨hMA_p.2.2.2 v hv, hMB_p.2.2.2 v hv⟩, hMA_eq, hMB_eq⟩

/-- Pointwise evaluation formula on `Λ' = H₂₃ ∩ {y₀ = -β₂₃ / α₂₃}`:
at any `g : NonTop4 → K` with `g ∘ pairCollapse23 = g`, `eval g α₂₃ ≠ 0`, and
`g (w3Sub 0) = -eval g β₂₃ / eval g α₂₃`, `eval g α₂₃ * eval g R = eval g Q₁ * eval g M_R`. -/
theorem eval_h23_lambdaPrime_eq {R M_R α₂₃ β₂₃ : MvPolynomial NonTop4 K}
    (hR : R.degreeOf (w3Sub 0) ≤ 1)
    (hEq : clearOneSlot pairCollapse23 (w3Sub 0) α₂₃ β₂₃ R =
      (α₂₃ * X (w3Sub 1) + β₂₃) * M_R)
    (g : NonTop4 → K) (hpair : g ∘ pairCollapse23 = g)
    (hαg : eval g α₂₃ ≠ 0) (hy0 : g (w3Sub 0) = -eval g β₂₃ / eval g α₂₃) :
    eval g α₂₃ * eval g R = eval g (α₂₃ * X (w3Sub 1) + β₂₃) * eval g M_R := by
  have hev := congrArg (MvPolynomial.eval g) hEq
  rw [eval_clearOneSlot pairCollapse23 (w3Sub 0) α₂₃ β₂₃ hR g hαg,
    hpair, ← hy0, update_eq_self, map_mul] at hev
  exact hev

end LeafBetaH2T0Mobius

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
