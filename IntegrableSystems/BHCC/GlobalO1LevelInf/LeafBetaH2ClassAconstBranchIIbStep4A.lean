module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbStep23

/-!
# Leaf `(β)`, `H₂`, Class `(A-const)`, Branch `(II'b)`, Subcase 2B-2 — Phase 3B (`Step4A`)

Pure-kernel Lean formalization (arbitrary characteristic, `[Field K] [Infinite K]`,
zero `sorry` / `admit` / `native_decide`) of the **Diagonal Möbius Reduction `T_d`, Zariski
Density on `S₈`/`S'₈`, Direct 14-Monomial Pairing Lemma 7.1 (`(D₂₃)`, `(D₂₄)`, `(D₂₃^mB)`,
`(D₂₄^mB)`), and `s1Collapse4` Kills** (§7.1.3–7.1.4 & §7.2.3 of the accepted paper proof
`docs/conjectures/o1-leaf-beta-branch-iib-2b2.md`):

1. **Section 1 — General Diagonal Möbius Transform `diagMobiusOn`:**
   - Exact evaluation, multiaffinity, involution (`diagMobiusOn S (-d) (diagMobiusOn S d Q) = Q`),
     disjoint-support multiplicativity, irreducibility & full-support preservation, and
     non-vanishing Wronskians `pairWronskian F̂ Ĝ v ≠ 0` for every `v ∈ S₁₂`.
2. **Section 2 — Cross-Multiplied Consistency Transfer & Zariski Density on `S₈`/`S'₈`:**
   - Transfers `Consistent5` from `P` to the exact ratio identity
     `F̂(Ũ₂) Ĝ(Ũ_r) = F̂(Ũ_r) Ĝ(Ũ₂)` (`r = 3, 4`) on a nonempty Zariski-open locus `Ω₂`.
   - Proves Zariski density of `Ũ₂` on `S₈` (via `e₂₄ = L₄.y₂`) and `S'₈` (via `e₂₃ = L₃.y₂`).
3. **Section 3 — 4-Variable Multiaffine Expansion, Direct 14-Monomial Pairing & `s1Collapse4` Kills:**
   - Exports `monomial_mA_const_kill` and `monomial_mB_const_kill`.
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

section BranchIIbStep4A

variable {K : Type*} [Field K]

/-! ## 1. General Diagonal Möbius Transform `diagMobiusOn` & Irreducibility Preservation -/

/-- Diagonal Möbius transform `T_d^{(S)}(Q)(u) := (∏_{v ∈ S} (1 - d u_v)) Q(u_v / (1 - d u_v))`
on a finite variable subset `S`, defined directly as a multiaffine polynomial. -/
def diagMobiusOn {σ : Type*} [DecidableEq σ] (S : Finset σ) (d : K)
    (Q : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ m ∈ Q.support, C (Q.coeff m) *
    ∏ v ∈ S, if m v = 0 then (1 - C d * X v) else X v

theorem eval_diagMobiusOn {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Finset σ} (d : K)
    {Q : MvPolynomial σ K} (hQd : ∀ v, Q.degreeOf v ≤ 1) (hQS : Q.vars ⊆ S)
    (u : σ → K) (hu : ∀ v ∈ S, 1 - d * u v ≠ 0) :
    eval u (diagMobiusOn S d Q) =
      (∏ v ∈ S, (1 - d * u v)) * eval (fun v ↦ if v ∈ S then u v / (1 - d * u v) else u v) Q := by
  have hQsum : eval (fun v ↦ if v ∈ S then u v / (1 - d * u v) else u v) Q =
      ∑ m ∈ Q.support, Q.coeff m * ∏ v ∈ S, (u v / (1 - d * u v)) ^ m v := by
    conv_lhs => rw [Q.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [monomial_eq, map_mul, eval_C, Finsupp.prod, map_prod]
    congr 1
    have hsub : m.support ⊆ S := fun v hv ↦ hQS ((mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩)
    rw [← Finset.prod_subset hsub]
    · refine Finset.prod_congr rfl fun v hv ↦ by simp [hsub hv]
    · intro v _ hv; simp [Finsupp.notMem_support_iff.mp hv]
  rw [hQsum, Finset.mul_sum]
  unfold diagMobiusOn; rw [map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [map_mul, eval_C, map_prod]
  have hprod : (∏ v ∈ S, eval u (if m v = 0 then (1 - C d * X v) else X v)) =
      (∏ v ∈ S, (1 - d * u v)) * (∏ v ∈ S, (u v / (1 - d * u v)) ^ m v) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hle : m v ≤ 1 := (monomial_le_degreeOf v hm).trans (hQd v)
    by_cases hmv : m v = 0
    · simp [hmv]
    · have h1 : m v = 1 := by omega
      simp [h1, mul_div_cancel₀ _ (hu v hv)]
  rw [hprod]; ring

theorem vars_diagMobiusOn_subset {σ : Type*} [DecidableEq σ] (S : Finset σ) (d : K)
    (Q : MvPolynomial σ K) : (diagMobiusOn S d Q).vars ⊆ S := by
  intro v hv
  unfold diagMobiusOn at hv
  obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hv)
  rcases Finset.mem_union.mp (vars_mul _ _ hm) with hC | hP
  · simp [vars_C] at hC
  · obtain ⟨w, hwS, hw⟩ := Finset.mem_biUnion.mp (vars_prod _ hP)
    by_cases hmw : m w = 0
    · simp only [hmw, ↓reduceIte] at hw
      rcases Finset.mem_union.mp (vars_sub_subset _ hw) with h1 | h2
      · simp at h1
      · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h3 | h4
        · simp [vars_C] at h3
        · rw [vars_X] at h4; exact (Finset.mem_singleton.mp h4) ▸ hwS
    · simp only [hmw, ↓reduceIte, vars_X] at hw
      exact (Finset.mem_singleton.mp hw) ▸ hwS

theorem deg_le_one_diagMobiusOn {σ : Type*} [DecidableEq σ] (S : Finset σ) (d : K)
    (Q : MvPolynomial σ K) : ∀ v : σ, (diagMobiusOn S d Q).degreeOf v ≤ 1 := by
  intro v
  unfold diagMobiusOn
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun m _ ↦ ?_)
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add]
  by_cases hvS : v ∈ S
  · rw [← Finset.mul_prod_erase S _ hvS]
    refine (degreeOf_mul_le v _ _).trans ?_
    have hrest : (∏ w ∈ S.erase v, if m w = 0 then (1 - C d * X w : MvPolynomial σ K) else X w).degreeOf v = 0 := by
      refine degreeOf_eq_zero_of_notMem_vars fun hm ↦ ?_
      obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (vars_prod _ hm)
      have hne : w ≠ v := (Finset.mem_erase.mp hw).1
      by_cases hmw : m w = 0
      · simp only [hmw, ↓reduceIte] at hvw
        rcases Finset.mem_union.mp (vars_sub_subset _ hvw) with h1 | h2
        · simp at h1
        · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h3 | h4
          · simp [vars_C] at h3
          · rw [vars_X] at h4; exact hne (Finset.mem_singleton.mp h4).symm
      · simp only [hmw, ↓reduceIte, vars_X] at hvw
        exact hne (Finset.mem_singleton.mp hvw).symm
    rw [hrest, add_zero]
    by_cases hmv : m v = 0
    · simp only [hmv, ↓reduceIte]
      refine (degreeOf_sub_le v _ _).trans (max_le (by simp) ?_)
      refine (degreeOf_mul_le v _ _).trans ?_
      rw [degreeOf_C, zero_add, degreeOf_X_self]
    · simp only [hmv, ↓reduceIte, degreeOf_X_self, le_rfl]
  · have hnot : v ∉ (∏ w ∈ S, if m w = 0 then (1 - C d * X w : MvPolynomial σ K) else X w).vars := fun hm ↦ by
      obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (vars_prod _ hm)
      by_cases hmw : m w = 0
      · simp only [hmw, ↓reduceIte] at hvw
        rcases Finset.mem_union.mp (vars_sub_subset _ hvw) with h1 | h2
        · simp at h1
        · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h3 | h4
          · simp [vars_C] at h3
          · rw [vars_X] at h4; exact hvS ((Finset.mem_singleton.mp h4) ▸ hw)
      · simp only [hmw, ↓reduceIte, vars_X] at hvw
        exact hvS ((Finset.mem_singleton.mp hvw) ▸ hw)
    rw [degreeOf_eq_zero_of_notMem_vars hnot]; exact Nat.zero_le 1

theorem diagMobiusOn_neg [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ] (S : Finset σ) (d : K)
    {Q : MvPolynomial σ K} (hQd : ∀ v, Q.degreeOf v ≤ 1) (hQS : Q.vars ⊆ S) :
    diagMobiusOn S (-d) (diagMobiusOn S d Q) = Q := by
  have hprod_ne : (∏ v ∈ S, (1 + C d * X v : MvPolynomial σ K)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ h0 ↦ ?_
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0
    simp at hev
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun x hx ↦ ?_)
  rw [map_prod] at hx
  have hx1 : ∀ v ∈ S, 1 - (-d) * x v ≠ 0 := fun v hv ↦ by
    have h := (Finset.prod_ne_zero_iff.mp hx) v hv
    simp only [map_add, map_one, map_mul, eval_C, eval_X] at h
    simpa [sub_neg_eq_add] using h
  let u : σ → K := fun v ↦ if v ∈ S then x v / (1 + d * x v) else x v
  have hu1 : ∀ v ∈ S, 1 - d * u v ≠ 0 := fun v hv ↦ by
    have h1 : 1 + d * x v ≠ 0 := by simpa [sub_neg_eq_add] using hx1 v hv
    have heq : 1 - d * u v = 1 / (1 + d * x v) := by
      dsimp only [u]; simp only [hv, ↓reduceIte]; field_simp [h1]; ring
    rw [heq]; exact div_ne_zero one_ne_zero h1
  rw [map_sub, eval_diagMobiusOn (-d) (deg_le_one_diagMobiusOn S d Q) (vars_diagMobiusOn_subset S d Q) x hx1]
  have hu_eq : (fun v ↦ if v ∈ S then x v / (1 - -d * x v) else x v) = u := by
    ext v; dsimp only [u]; simp [sub_neg_eq_add]
  rw [hu_eq, eval_diagMobiusOn d hQd hQS u hu1]
  have hback : eval (fun v ↦ if v ∈ S then u v / (1 - d * u v) else u v) Q = eval x Q := by
    refine eval_congr_vars fun v hv ↦ ?_
    have hvS : v ∈ S := hQS hv
    have h1 : 1 + d * x v ≠ 0 := by simpa [sub_neg_eq_add] using hx1 v hvS
    have hden' : 1 - d * (x v / (1 + d * x v)) = 1 / (1 + d * x v) := by field_simp [h1]; ring
    dsimp only [u]; simp only [hvS, ↓reduceIte]; rw [hden', div_div_div_cancel_right₀ h1, div_one]
  rw [hback, ← mul_assoc, ← Finset.prod_mul_distrib]
  have h1prod : (∏ v ∈ S, (1 - -d * x v) * (1 - d * u v)) = 1 := by
    refine Finset.prod_eq_one fun v hv ↦ ?_
    have h1 : 1 + d * x v ≠ 0 := by simpa [sub_neg_eq_add] using hx1 v hv
    dsimp only [u]; simp only [hv, ↓reduceIte]; field_simp [h1]; ring
  rw [h1prod, one_mul, sub_self]

theorem diagMobiusOn_mul_disjoint [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S₁ S₂ : Finset σ} (hdisj : Disjoint S₁ S₂) (d : K)
    {Q₁ Q₂ : MvPolynomial σ K} (hQ₁d : ∀ v, Q₁.degreeOf v ≤ 1) (hQ₂d : ∀ v, Q₂.degreeOf v ≤ 1)
    (hQ₁S : Q₁.vars ⊆ S₁) (hQ₂S : Q₂.vars ⊆ S₂) :
    diagMobiusOn (S₁ ∪ S₂) d (Q₁ * Q₂) = diagMobiusOn S₁ d Q₁ * diagMobiusOn S₂ d Q₂ := by
  have hprod_ne : (∏ v ∈ S₁ ∪ S₂, (1 - C d * X v : MvPolynomial σ K)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ h0 ↦ ?_
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0
    simp at hev
  have hmul_deg : ∀ v, (Q₁ * Q₂).degreeOf v ≤ 1 := fun v ↦ by
    refine (degreeOf_mul_le v Q₁ Q₂).trans ?_
    by_cases hv1 : v ∈ S₁
    · have hv2 : v ∉ S₂ := Finset.disjoint_left.mp hdisj hv1
      rw [degreeOf_eq_zero_of_notMem_vars (fun hm ↦ hv2 (hQ₂S hm)), add_zero]; exact hQ₁d v
    · rw [degreeOf_eq_zero_of_notMem_vars (fun hm ↦ hv1 (hQ₁S hm)), zero_add]; exact hQ₂d v
  have hmul_vars : (Q₁ * Q₂).vars ⊆ S₁ ∪ S₂ := fun v hv ↦ by
    rcases Finset.mem_union.mp (vars_mul Q₁ Q₂ hv) with h1 | h2
    · exact Finset.mem_union_left _ (hQ₁S h1)
    · exact Finset.mem_union_right _ (hQ₂S h2)
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun u hu ↦ ?_)
  rw [map_prod] at hu
  have hu1 : ∀ v ∈ S₁ ∪ S₂, 1 - d * u v ≠ 0 := fun v hv ↦ by
    simpa [map_sub, map_one, map_mul, eval_C, eval_X] using (Finset.prod_ne_zero_iff.mp hu) v hv
  rw [map_sub, map_mul,
    eval_diagMobiusOn d hmul_deg hmul_vars u hu1,
    eval_diagMobiusOn d hQ₁d hQ₁S u (fun v hv ↦ hu1 v (Finset.mem_union_left _ hv)),
    eval_diagMobiusOn d hQ₂d hQ₂S u (fun v hv ↦ hu1 v (Finset.mem_union_right _ hv)),
    Finset.prod_union hdisj, map_mul]
  have heq1 : eval (fun v ↦ if v ∈ S₁ ∪ S₂ then u v / (1 - d * u v) else u v) Q₁ =
      eval (fun v ↦ if v ∈ S₁ then u v / (1 - d * u v) else u v) Q₁ :=
    eval_congr_vars fun v hv ↦ by simp [hQ₁S hv]
  have heq2 : eval (fun v ↦ if v ∈ S₁ ∪ S₂ then u v / (1 - d * u v) else u v) Q₂ =
      eval (fun v ↦ if v ∈ S₂ then u v / (1 - d * u v) else u v) Q₂ :=
    eval_congr_vars fun v hv ↦ by simp [hQ₂S hv]
  rw [heq1, heq2]; ring

theorem diagMobiusOn_C {σ : Type*} [DecidableEq σ] (S : Finset σ) (d c : K) :
    diagMobiusOn S d (C c) = C c * ∏ v ∈ S, (1 - C d * X v) := by
  by_cases hc : c = 0
  · subst hc; simp [diagMobiusOn]
  · classical
    unfold diagMobiusOn
    rw [MvPolynomial.support_C, if_neg hc, Finset.sum_singleton, coeff_zero_C]
    simp [Finsupp.zero_apply]

theorem diagMobiusOn_linear_add [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (S : Finset σ) (d : K) {Q₁ Q₂ : MvPolynomial σ K}
    (hQ₁d : ∀ v, Q₁.degreeOf v ≤ 1) (hQ₂d : ∀ v, Q₂.degreeOf v ≤ 1)
    (hQ₁S : Q₁.vars ⊆ S) (hQ₂S : Q₂.vars ⊆ S) :
    diagMobiusOn S d (Q₁ + Q₂) = diagMobiusOn S d Q₁ + diagMobiusOn S d Q₂ := by
  have hprod_ne : (∏ v ∈ S, (1 - C d * X v : MvPolynomial σ K)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ h0 ↦ ?_
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0; simp at hev
  have hadd_d : ∀ v, (Q₁ + Q₂).degreeOf v ≤ 1 := fun v ↦ (degreeOf_add_le v Q₁ Q₂).trans (max_le (hQ₁d v) (hQ₂d v))
  have hadd_S : (Q₁ + Q₂).vars ⊆ S := fun v hv ↦
    (Finset.mem_union.mp (vars_add_subset Q₁ Q₂ hv)).elim (fun h ↦ hQ₁S h) (fun h ↦ hQ₂S h)
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun u hu ↦ ?_)
  rw [map_prod] at hu
  have hu1 : ∀ v ∈ S, 1 - d * u v ≠ 0 := fun v hv ↦ by
    simpa [map_sub, map_one, map_mul, eval_C, eval_X] using (Finset.prod_ne_zero_iff.mp hu) v hv
  rw [map_sub, map_add, eval_diagMobiusOn d hadd_d hadd_S u hu1,
    eval_diagMobiusOn d hQ₁d hQ₁S u hu1, eval_diagMobiusOn d hQ₂d hQ₂S u hu1, map_add]; ring

/-- **Irreducibility and full support of `diagMobiusOn Finset.univ d P`** (§7.1.3 items 1–2). -/
theorem diagMobius_irred_fullSupport [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hirr : Irreducible P)
    (hsupp : ∀ v : Vertex 4, v ∈ P.vars) (d : K) :
    let P' := diagMobiusOn (Finset.univ : Finset (Vertex 4)) d P
    IsMultiAffine P' ∧ Irreducible P' ∧ ∀ v : Vertex 4, v ∈ P'.vars := by
  intro P'
  have hPd : ∀ v : Vertex 4, P.degreeOf v ≤ 1 := hMA
  have hP'd : IsMultiAffine P' := deg_le_one_diagMobiusOn Finset.univ d P
  have hP'ne : P' ≠ 0 := fun h0 ↦ by
    dsimp only [P'] at h0
    have hP0 : P = 0 := by
      rw [← diagMobiusOn_neg Finset.univ d hPd (Finset.subset_univ _), h0]; simp [diagMobiusOn]
    exact hirr.ne_zero hP0
  have hP'_not_unit : ¬IsUnit P' := fun hu ↦ by
    obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    dsimp only [P'] at hc
    have hP_eq : P = C c * ∏ v : Vertex 4, (1 + C d * X v) := by
      rw [← diagMobiusOn_neg Finset.univ d hPd (Finset.subset_univ _), hc, diagMobiusOn_C]
      congr 1; refine Finset.prod_congr rfl fun v _ ↦ by simp [sub_neg_eq_add]
    have h0 : (fun _ : Fin 4 ↦ false) ∈ P.vars := hsupp (fun _ ↦ false)
    by_cases hd : d = 0
    · rw [hP_eq, hd] at h0
      simp only [map_zero, zero_mul, add_zero, Finset.prod_const_one, mul_one, vars_C,
        Finset.notMem_empty] at h0
    · have hfac : P = (1 + C d * X (fun _ : Fin 4 ↦ false)) *
          (C c * ∏ v ∈ Finset.univ.erase (fun _ : Fin 4 ↦ false), (1 + C d * X v)) := by
        rw [hP_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ _)]; ring
      rcases hirr.isUnit_or_isUnit hfac with hu1 | hu2
      · obtain ⟨c1, _, hc1⟩ := isUnit_iff_eq_C_of_isReduced.mp hu1
        have hpd := congrArg (pderiv (fun _ : Fin 4 ↦ false)) hc1
        simp [pderiv_C, pderiv_X_self, hd] at hpd
      · obtain ⟨c2, _, hc2⟩ := isUnit_iff_eq_C_of_isReduced.mp hu2
        have htop_mem : top4V ∈ (Finset.univ.erase (fun _ : Fin 4 ↦ false)) := by decide
        have hev1 := congrArg (MvPolynomial.eval (fun w : Vertex 4 ↦ if w = top4V then -d⁻¹ else 0)) hc2
        have hev0 := congrArg (MvPolynomial.eval (fun _ : Vertex 4 ↦ (0 : K))) hc2
        simp only [eval_C, map_mul, map_prod, map_add, map_one, eval_X] at hev1 hev0
        have hprod1 : (∏ v ∈ Finset.univ.erase (fun _ : Fin 4 ↦ false),
            (1 + d * if v = top4V then -d⁻¹ else 0)) = 0 :=
          Finset.prod_eq_zero htop_mem (by simp [mul_inv_cancel₀ hd])
        rw [hprod1, mul_zero] at hev1
        have hprod0 : (∏ v ∈ Finset.univ.erase (fun _ : Fin 4 ↦ false), (1 + d * (0 : K))) = 1 :=
          Finset.prod_eq_one fun _ _ ↦ by ring
        rw [hprod0, mul_one] at hev0
        have hc0 : c = 0 := by rw [hev0, ← hev1]
        rw [hc0, map_zero, zero_mul] at hP_eq; exact hirr.ne_zero hP_eq
  -- Irreducibility of `P'`:
  have hP'_irred : Irreducible P' := by
    refine ⟨hP'_not_unit, fun Q₁ Q₂ hmul ↦ ?_⟩
    have hQ₁ne : Q₁ ≠ 0 := fun h0 ↦ hP'ne (by rw [hmul, h0, zero_mul])
    have hQ₂ne : Q₂ ≠ 0 := fun h0 ↦ hP'ne (by rw [hmul, h0, mul_zero])
    have hQ₁d : ∀ v, Q₁.degreeOf v ≤ 1 := fun v ↦ by
      have h1 := hP'd v; rw [hmul, degreeOf_mul_eq hQ₁ne hQ₂ne (n := v)] at h1; omega
    have hQ₂d : ∀ v, Q₂.degreeOf v ≤ 1 := fun v ↦ by
      have h1 := hP'd v; rw [hmul, degreeOf_mul_eq hQ₁ne hQ₂ne (n := v)] at h1; omega
    have hdisj : Disjoint Q₁.vars Q₂.vars := Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      have h1 := hP'd v; rw [hmul, degreeOf_mul_eq hQ₁ne hQ₂ne (n := v)] at h1
      have hd1 : Q₁.degreeOf v ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hv1
      have hd2 : Q₂.degreeOf v ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hv2
      omega
    let R := Finset.univ \ (Q₁.vars ∪ Q₂.vars)
    have hRdisj : Disjoint R (Q₁.vars ∪ Q₂.vars) := Finset.sdiff_disjoint
    have hunion : R ∪ (Q₁.vars ∪ Q₂.vars) = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
    have hP_fac : P = (diagMobiusOn R (-d) 1 * diagMobiusOn Q₁.vars (-d) Q₁) * diagMobiusOn Q₂.vars (-d) Q₂ := by
      have hinv := diagMobiusOn_neg Finset.univ d hPd (Finset.subset_univ _)
      rw [show diagMobiusOn Finset.univ d P = P' from rfl, hmul, ← hunion] at hinv
      rw [show Q₁ * Q₂ = 1 * (Q₁ * Q₂) from (one_mul _).symm,
        diagMobiusOn_mul_disjoint hRdisj (-d) (fun _ ↦ by simp) (fun v ↦ by rw [← hmul]; exact hP'd v)
          (by simp) (vars_mul Q₁ Q₂),
        diagMobiusOn_mul_disjoint hdisj (-d) hQ₁d hQ₂d Finset.Subset.rfl Finset.Subset.rfl] at hinv
      linear_combination -hinv
    -- Helper: if `diagMobiusOn Q.vars (-d) Q` is a unit, then `Q` is a unit (otherwise `Q.vars` is nonempty → `v ∉ P.vars`)!
    have hnot_unit_transfer (Q : MvPolynomial (Vertex 4) K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
        (hQ_not_unit : ¬IsUnit Q) (hQ_fac : ∃ H : MvPolynomial (Vertex 4) K, P = H * diagMobiusOn Q.vars (-d) Q ∧
          Disjoint H.vars Q.vars) : ¬IsUnit (diagMobiusOn Q.vars (-d) Q) := fun hu ↦ by
      obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
      have hQ_vars_ne : Q.vars.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have htot0 : Q.totalDegree = 0 := by
          rw [MvPolynomial.totalDegree]
          exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ by
            have hm0 : m = 0 := Finsupp.support_eq_empty.mp
              (Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
                have : v ∈ Q.vars := (mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩
                rw [hempty] at this; exact Finset.notMem_empty v this)
            simp [hm0])
        have hQ_C : Q = C (Q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp htot0
        have hc0 : Q.coeff 0 ≠ 0 := fun h0 ↦ by
          rw [h0, map_zero] at hQ_C; rw [hQ_C] at hu; simp [diagMobiusOn] at hu
        exact hQ_not_unit (by rw [hQ_C]; exact (IsUnit.mk0 (Q.coeff 0) hc0).map C)
      obtain ⟨v, hv⟩ := hQ_vars_ne
      obtain ⟨H, hPH, hHdisj⟩ := hQ_fac
      have hv_not_P : v ∉ P.vars := fun hm ↦ by
        rw [hPH, hc] at hm
        rcases Finset.mem_union.mp (vars_mul H (C c) hm) with hH | hC
        · exact Finset.disjoint_left.mp hHdisj hH hv
        · simp [vars_C] at hC
      exact hv_not_P (hsupp v)
    by_contra hnot; push Not at hnot
    obtain ⟨hnu1, hnu2⟩ := hnot
    have hnu_T2 : ¬IsUnit (diagMobiusOn Q₂.vars (-d) Q₂) :=
      hnot_unit_transfer Q₂ hQ₂d hnu2 ⟨diagMobiusOn R (-d) 1 * diagMobiusOn Q₁.vars (-d) Q₁, hP_fac,
        Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
          rcases Finset.mem_union.mp (vars_mul _ _ hv1) with hR | h1
          · exact (Finset.mem_sdiff.mp (vars_diagMobiusOn_subset R (-d) 1 hR)).2 (Finset.mem_union_right _ hv2)
          · exact Finset.disjoint_left.mp hdisj (vars_diagMobiusOn_subset Q₁.vars (-d) Q₁ h1) hv2⟩
    have hnu_T1 : ¬IsUnit (diagMobiusOn Q₁.vars (-d) Q₁) :=
      hnot_unit_transfer Q₁ hQ₁d hnu1 ⟨diagMobiusOn R (-d) 1 * diagMobiusOn Q₂.vars (-d) Q₂, by linear_combination hP_fac,
        Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
          rcases Finset.mem_union.mp (vars_mul _ _ hv1) with hR | h2
          · exact (Finset.mem_sdiff.mp (vars_diagMobiusOn_subset R (-d) 1 hR)).2 (Finset.mem_union_left _ hv2)
          · exact Finset.disjoint_left.mp hdisj hv2 (vars_diagMobiusOn_subset Q₂.vars (-d) Q₂ h2)⟩
    rcases hirr.isUnit_or_isUnit hP_fac with hu1 | hu2
    · exact hnu_T1 (isUnit_of_mul_isUnit_right hu1)
    · exact hnu_T2 hu2
  -- Full support of `P'`:
  have hP'_supp : ∀ v : Vertex 4, v ∈ P'.vars := fun v ↦ by
    by_contra hv
    let P₀ := evalZeroVar v P
    let P₁ := pderiv v P
    have hP_dec : P = P₀ + X v * P₁ := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hPd v); linear_combination h1
    have hP₀d : ∀ w, P₀.degreeOf w ≤ 1 := deg_le_one_ez hPd v
    have hP₁d : ∀ w, P₁.degreeOf w ≤ 1 := deg_le_one_pd hPd v
    have hP₀S : P₀.vars ⊆ Finset.univ.erase v := fun w hw ↦
      Finset.mem_erase.mpr ⟨fun h ↦ by subst h; exact notMem_vars_evalZeroVar w P hw, Finset.mem_univ w⟩
    have hP₁S : P₁.vars ⊆ Finset.univ.erase v := fun w hw ↦
      Finset.mem_erase.mpr ⟨fun h ↦ by subst h; exact notMem_vars_pderiv_of_degreeOf_le_one (hPd w) hw, Finset.mem_univ w⟩
    have hP'_exp : P' = (1 - C d * X v) * diagMobiusOn (Finset.univ.erase v) d P₀ +
        X v * diagMobiusOn (Finset.univ.erase v) d P₁ := by
      have hunion : {v} ∪ Finset.univ.erase v = (Finset.univ : Finset (Vertex 4)) := by
        ext w; simp
      have hdisj : Disjoint ({v} : Finset (Vertex 4)) (Finset.univ.erase v) := by simp
      have h1 : diagMobiusOn Finset.univ d (P₀ + X v * P₁) =
          diagMobiusOn Finset.univ d P₀ + diagMobiusOn Finset.univ d (X v * P₁) :=
        diagMobiusOn_linear_add Finset.univ d hP₀d (fun w ↦ by
          by_cases hw : w = v
          · subst hw
            refine (degreeOf_mul_le w _ _).trans ?_
            rw [degreeOf_X_self, degreeOf_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hPd w))]
          · refine (degreeOf_mul_le w _ _).trans ?_
            rw [AllMinusAllDeg.degreeOf_X_of_ne (Ne.symm hw), zero_add]; exact hP₁d w)
          (Finset.subset_univ _) (Finset.subset_univ _)
      have hP'eq : P' = diagMobiusOn Finset.univ d P₀ + diagMobiusOn Finset.univ d (X v * P₁) := by
        dsimp only [P']; rw [hP_dec]; exact h1
      rw [hP'eq]; conv_lhs => rw [← hunion]
      have hm0 : diagMobiusOn ({v} ∪ Finset.univ.erase v) d (1 * P₀) =
          diagMobiusOn {v} d 1 * diagMobiusOn (Finset.univ.erase v) d P₀ :=
        diagMobiusOn_mul_disjoint hdisj d (fun _ ↦ by simp) hP₀d (by simp) hP₀S
      have hm1 : diagMobiusOn ({v} ∪ Finset.univ.erase v) d (X v * P₁) =
          diagMobiusOn {v} d (X v) * diagMobiusOn (Finset.univ.erase v) d P₁ :=
        diagMobiusOn_mul_disjoint hdisj d (fun w ↦ by
          by_cases hw : w = v
          · subst hw; simp [degreeOf_X_self]
          · simp [AllMinusAllDeg.degreeOf_X_of_ne (Ne.symm hw)]) hP₁d (by simp) hP₁S
      rw [one_mul] at hm0; rw [hm0, hm1]
      have hd1 : diagMobiusOn {v} d (1 : MvPolynomial (Vertex 4) K) = 1 - C d * X v := by
        rw [show (1 : MvPolynomial (Vertex 4) K) = C 1 from rfl, diagMobiusOn_C]; simp
      have hdX : diagMobiusOn {v} d (X v : MvPolynomial (Vertex 4) K) = X v := by
        unfold diagMobiusOn; rw [support_X, Finset.sum_singleton, coeff_X]; simp
      rw [hd1, hdX]
    have hpd0 : pderiv v P' = 0 := pderiv_eq_zero_of_notMem_vars hv
    rw [hP'_exp, map_add, Derivation.leibniz, Derivation.leibniz, map_sub, pderiv_one,
      Derivation.leibniz, pderiv_C, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars (fun hm ↦ (Finset.mem_erase.mp (vars_diagMobiusOn_subset _ d P₀ hm)).1 rfl),
      pderiv_eq_zero_of_notMem_vars (fun hm ↦ (Finset.mem_erase.mp (vars_diagMobiusOn_subset _ d P₁ hm)).1 rfl)] at hpd0
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero, mul_one, zero_sub] at hpd0
    have hT_eq : diagMobiusOn (Finset.univ.erase v) d P₁ = diagMobiusOn (Finset.univ.erase v) d (C d * P₀) := by
      have hCmul : diagMobiusOn (Finset.univ.erase v) d (C d * P₀) = C d * diagMobiusOn (Finset.univ.erase v) d P₀ := by
        unfold diagMobiusOn
        by_cases hd : d = 0
        · subst hd; simp
        · rw [Finset.mul_sum]
          have hsupp_eq : (C d * P₀).support = P₀.support := by
            ext m; simp [MvPolynomial.mem_support_iff, coeff_C_mul, hd]
          rw [hsupp_eq]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [coeff_C_mul, map_mul, mul_assoc]
      rw [hCmul]; linear_combination hpd0
    have hP1_eq : P₁ = C d * P₀ := by
      have hinv := congrArg (diagMobiusOn (Finset.univ.erase v) (-d)) hT_eq
      rw [diagMobiusOn_neg _ d hP₁d hP₁S,
        diagMobiusOn_neg _ d (fun w ↦ (degreeOf_mul_le w _ _).trans (by rw [degreeOf_C, zero_add]; exact hP₀d w))
          (fun w hw ↦ hP₀S ((Finset.mem_union.mp (vars_mul _ _ hw)).resolve_left (by simp [vars_C])))] at hinv
      exact hinv
    have hP_fac : P = (1 + C d * X v) * P₀ := by rw [hP_dec, hP1_eq]; ring
    by_cases hd : d = 0
    · rw [hd, map_zero, zero_mul] at hP1_eq
      have hv_not : v ∉ P.vars := by
        rw [hP_dec, hP1_eq, mul_zero, add_zero]; exact notMem_vars_evalZeroVar v P
      exact hv_not (hsupp v)
    · rcases hirr.isUnit_or_isUnit hP_fac with hu1 | hu2
      · obtain ⟨c1, _, hc1⟩ := isUnit_iff_eq_C_of_isReduced.mp hu1
        have hpd := congrArg (pderiv v) hc1
        simp [pderiv_C, pderiv_X_self, hd] at hpd
      · obtain ⟨c2, _, hc2⟩ := isUnit_iff_eq_C_of_isReduced.mp hu2
        have hw_ne : ∃ w : Vertex 4, w ≠ v := ⟨if v = top4V then (fun _ ↦ false) else top4V, by
          by_cases h : v = top4V
          · simp [h]; decide
          · simp [h, Ne.symm h]⟩
        obtain ⟨w, hw⟩ := hw_ne
        have hw_not : w ∉ P.vars := by
          rw [hP_fac, hc2]
          intro hm; rcases Finset.mem_union.mp (vars_mul _ _ hm) with h1 | h2
          · rcases Finset.mem_union.mp (vars_add_subset _ _ h1) with h3 | h4
            · simp at h3
            · rcases Finset.mem_union.mp (vars_mul _ _ h4) with h5 | h6
              · simp [vars_C] at h5
              · rw [vars_X] at h6; exact hw (Finset.mem_singleton.mp h6)
          · simp [vars_C] at h2
        exact hw_not (hsupp w)
  exact ⟨hP'd, hP'_irred, hP'_supp⟩

/-- The 12-variable support `S₁₂ := NonTop4 \ {y₀, y₁, w₂₃}`! -/
def S12 : Finset NonTop4 :=
  ((Finset.univ : Finset NonTop4).erase (w3Sub 0)).erase (w3Sub 1) |>.erase w23SubB

/-- Helper: if `P' = X top4V * A' + B'` is multiaffine, irreducible, and has full support,
with `(A', B') = (w₂₃ G, y₀ y₁ F)` or `(y₁ G, y₀ w₂₃ F)` (`F, G ∈ K[S₁₂]` multiaffine nonzero),
then **`pairWronskian F G v ≠ 0` for EVERY `v ∈ S₁₂`**! -/
theorem pairWronskian_ne_zero_of_monomial_irred [Infinite K] {P' : MvPolynomial (Vertex 4) K}
    (hMA' : IsMultiAffine P') (hirr : Irreducible P') (hsupp : ∀ v : Vertex 4, v ∈ P'.vars)
    {F G : MvPolynomial NonTop4 K} (hF : ∀ v, F.degreeOf v ≤ 1) (hG : ∀ v, G.degreeOf v ≤ 1)
    (hFne : F ≠ 0) (hGne : G ≠ 0) (_hFS : F.vars ⊆ S12) (_hGS : G.vars ⊆ S12)
    (hP'_form :
      (topASub P' = X w23SubB * G ∧ topBSub P' = X (w3Sub 0) * X (w3Sub 1) * F) ∨
      (topASub P' = X (w3Sub 1) * G ∧ topBSub P' = X (w3Sub 0) * X w23SubB * F))
    (v : NonTop4) (hv : v ∈ S12) :
    pairWronskian F G v ≠ 0 := by
  intro hWv
  have hP'_dec : P' = X top4V * rename Subtype.val (topASub P') + rename Subtype.val (topBSub P') :=
    topASub_eq_rename_inv hMA'
  -- First note `v ∈ F.vars ∨ v ∈ G.vars` (else `v.1 ∉ P'.vars`, contradicting `hsupp v.1`):
  have hv_mem : v ∈ F.vars ∨ v ∈ G.vars := by
    by_contra hnot; push Not at hnot
    have hv_not_P' : v.1 ∉ P'.vars := by
      have hv_ne_top : v.1 ≠ top4V := v.2
      have hv_ne_y0 : v ≠ w3Sub 0 := fun h ↦ by subst h; simp [S12] at hv
      have hv_ne_y1 : v ≠ w3Sub 1 := fun h ↦ by subst h; simp [S12] at hv
      have hv_ne_w23 : v ≠ w23SubB := fun h ↦ by subst h; simp [S12] at hv
      rw [hP'_dec]
      intro hm
      rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with hA | hB
      · rcases Finset.mem_union.mp (vars_mul _ _ hA) with htop | hA'
        · rw [vars_X] at htop; exact hv_ne_top (Finset.mem_singleton.mp htop)
        · obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp (vars_rename Subtype.val (topASub P') hA')
          have huv' : u = v := Subtype.ext huv
          subst huv'
          rcases hP'_form with ⟨hAeq, _⟩ | ⟨hAeq, _⟩
          · rw [hAeq] at hu
            rcases Finset.mem_union.mp (vars_mul _ _ hu) with h1 | h2
            · rw [vars_X] at h1; exact hv_ne_w23 (Finset.mem_singleton.mp h1)
            · exact hnot.2 h2
          · rw [hAeq] at hu
            rcases Finset.mem_union.mp (vars_mul _ _ hu) with h1 | h2
            · rw [vars_X] at h1; exact hv_ne_y1 (Finset.mem_singleton.mp h1)
            · exact hnot.2 h2
      · obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp (vars_rename Subtype.val (topBSub P') hB)
        have huv' : u = v := Subtype.ext huv
        subst huv'
        rcases hP'_form with ⟨_, hBeq⟩ | ⟨_, hBeq⟩
        · rw [hBeq] at hu
          rcases Finset.mem_union.mp (vars_mul _ _ hu) with h1 | h2
          · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h3 | h4
            · rw [vars_X] at h3; exact hv_ne_y0 (Finset.mem_singleton.mp h3)
            · rw [vars_X] at h4; exact hv_ne_y1 (Finset.mem_singleton.mp h4)
          · exact hnot.1 h2
        · rw [hBeq] at hu
          rcases Finset.mem_union.mp (vars_mul _ _ hu) with h1 | h2
          · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h3 | h4
            · rw [vars_X] at h3; exact hv_ne_y0 (Finset.mem_singleton.mp h3)
            · rw [vars_X] at h4; exact hv_ne_w23 (Finset.mem_singleton.mp h4)
          · exact hnot.1 h2
    exact hv_not_P' (hsupp v.1)
  -- Helper: no non-unit `q : MvPolynomial NonTop4 K` can divide BOTH `F` and `G`!
  have hcoprime (q : MvPolynomial NonTop4 K) (hq_nu : ¬IsUnit q) (hqF : q ∣ F) (hqG : q ∣ G) : False := by
    obtain ⟨F', hF'⟩ := hqF; obtain ⟨G', hG'⟩ := hqG
    have hq_dvd : rename Subtype.val q ∣ P' := by
      rw [hP'_dec]
      rcases hP'_form with ⟨hAeq, hBeq⟩ | ⟨hAeq, hBeq⟩
      · rw [hAeq, hBeq, hF', hG']
        refine ⟨X top4V * rename Subtype.val (X w23SubB * G') + rename Subtype.val (X (w3Sub 0) * X (w3Sub 1) * F'), ?_⟩
        simp only [map_mul]; ring
      · rw [hAeq, hBeq, hF', hG']
        refine ⟨X top4V * rename Subtype.val (X (w3Sub 1) * G') + rename Subtype.val (X (w3Sub 0) * X w23SubB * F'), ?_⟩
        simp only [map_mul]; ring
    obtain ⟨H, hPH⟩ := hq_dvd
    rcases hirr.isUnit_or_isUnit hPH with hu1 | hu2
    · obtain ⟨c, hcu, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu1
      have hqC : q = C c := MvPolynomial.rename_injective Subtype.val Subtype.val_injective (by simpa using hc)
      exact hq_nu (hqC ▸ hcu.map C)
    · obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu2
      have htop_not : top4V ∉ P'.vars := by
        rw [hPH, hc]; intro hm
        rcases Finset.mem_union.mp (vars_mul _ _ hm) with h1 | h2
        · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (vars_rename Subtype.val q h1)
          exact u.2 hu
        · simp [vars_C] at h2
      exact htop_not (hsupp top4V)
  -- Helper: from `Q₁ * pderiv v Q₂ = Q₂ * pderiv v Q₁` with `v ∈ Q₂.vars` (so `pderiv v Q₂ ≠ 0`),
  -- find an irreducible factor `q ∣ Q₂` with `v ∈ q.vars`; then `q ∤ pderiv v Q₂` so `q ∣ Q₁`!
  have hkill_of_mem {Q₁ Q₂ : MvPolynomial NonTop4 K} (hQ₂d : Q₂.degreeOf v ≤ 1)
      (_hQ₁ne : Q₁ ≠ 0) (hQ₂ne : Q₂ ≠ 0) (hv2 : v ∈ Q₂.vars)
      (hrel : Q₁ * pderiv v Q₂ = Q₂ * pderiv v Q₁)
      (hcop : ∀ q, ¬IsUnit q → q ∣ Q₁ → q ∣ Q₂ → False) : False := by
    have hpd2_ne : pderiv v Q₂ ≠ 0 := fun h0 ↦ by
      have hdec := eq_X_mul_pderiv_add_evalZeroVar hQ₂d
      rw [h0, mul_zero, zero_add] at hdec
      exact notMem_vars_evalZeroVar v Q₂ (hdec ▸ hv2)
    -- In the UFD `MvPolynomial NonTop4 K`, factor `Q₂` into irreducibles; at least one factor `q` has `v ∈ q.vars`!
    obtain ⟨f, hfirr, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors Q₂ hQ₂ne
    have hex_q : ∃ q ∈ f, v ∈ q.vars := by
      by_contra hnot; push Not at hnot
      have hprod_not : v ∉ f.prod.vars := by
        have hind : ∀ s : Multiset (MvPolynomial NonTop4 K), (∀ q ∈ s, v ∉ q.vars) → v ∉ s.prod.vars := by
          intro s
          induction s using Multiset.induction_on with
          | empty => intro _; simp
          | cons a s ih =>
            intro hs
            rw [Multiset.prod_cons]
            exact notMem_vars_mul_of_notMem (hs a (Multiset.mem_cons_self a s))
              (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))
        exact hind f hnot
      obtain ⟨u, hu⟩ := hassoc
      obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
      have hQ2_not : v ∉ Q₂.vars := by
        rw [← hu, hc]; exact notMem_vars_mul_of_notMem hprod_not (by simp [vars_C])
      exact hQ2_not hv2
    obtain ⟨q, hqf, hvq⟩ := hex_q
    have hq_irred : Irreducible q := (hfirr q hqf).irreducible
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irred
    have hq_dvd_Q2 : q ∣ Q₂ := (Multiset.dvd_prod hqf).trans hassoc.dvd
    have hq_dvd_mul : q ∣ Q₁ * pderiv v Q₂ := by rw [hrel]; exact dvd_mul_of_dvd_left hq_dvd_Q2 _
    rcases hq_prime.dvd_or_dvd hq_dvd_mul with hq1 | hqpd
    · exact hcop q hq_irred.not_isUnit hq1 hq_dvd_Q2
    · obtain ⟨R, hR⟩ := hqpd
      have hRne : R ≠ 0 := fun h0 ↦ hpd2_ne (by rw [hR, h0, mul_zero])
      have hdeg0 : (pderiv v Q₂).degreeOf v = 0 :=
        degreeOf_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one hQ₂d)
      rw [hR, degreeOf_mul_eq hq_irred.ne_zero hRne (n := v)] at hdeg0
      have hq_deg0 : q.degreeOf v = 0 := by omega
      exact (mem_vars_iff_degreeOf_ne_zero.mp hvq) hq_deg0
  -- Derive `F * pderiv v G = G * pderiv v F` from `pairWronskian F G v = 0` and apply `hkill_of_mem`!
  have hFG_rel : F * pderiv v G = G * pderiv v F := by
    unfold pairWronskian at hWv; linear_combination -hWv
  rcases hv_mem with hvF | hvG
  · exact hkill_of_mem (hF v) hGne hFne hvF hFG_rel.symm (fun q hnu hqG hqF ↦ hcoprime q hnu hqF hqG)
  · exact hkill_of_mem (hG v) hFne hGne hvG hFG_rel hcoprime

/-! ## 2. Cross-Multiplied Consistency Transfer & Arbitrary-Degree Zariski Density on `S₈`/`S'₈` -/

/-- For any multiaffine `P`, `P' := diagMobiusOn Finset.univ d P` has
`topASub P' = diagMobiusOn Finset.univ d (topASub P - C d * topBSub P)` and
`topBSub P' = diagMobiusOn Finset.univ d (topBSub P)`. -/
theorem diagMobiusOn_topAB [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (d : K) :
    let P' := diagMobiusOn (Finset.univ : Finset (Vertex 4)) d P
    topASub P' = diagMobiusOn (Finset.univ : Finset NonTop4) d (topASub P - C d * topBSub P) ∧
    topBSub P' = diagMobiusOn (Finset.univ : Finset NonTop4) d (topBSub P) := by
  intro P'
  have hMA' : IsMultiAffine P' := deg_le_one_diagMobiusOn Finset.univ d P
  have hP_dec := topASub_eq_rename_inv hMA
  have hP'_dec := topASub_eq_rename_inv hMA'
  have hAd : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := degreeOf_topASub_le_one hMA
  have hBd : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := degreeOf_topBSub_le_one hMA
  have hABd : ∀ v : NonTop4, (topASub P - C d * topBSub P).degreeOf v ≤ 1 := fun v ↦
    (degreeOf_sub_le v _ _).trans (max_le (hAd v) ((degreeOf_mul_le v _ _).trans (by
      rw [degreeOf_C, zero_add]; exact hBd v)))
  have hprod_ne : (∏ v : NonTop4, (1 - C d * X v : MvPolynomial NonTop4 K)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ h0 ↦ ?_
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0; simp at hev
  -- Key evaluation identity for any `uN : NonTop4 → K` with `1 - d * uN v ≠ 0` and any `t : K` with `1 - d * t ≠ 0`:
  have hev_main (uN : NonTop4 → K) (huN : ∀ v : NonTop4, 1 - d * uN v ≠ 0)
      (t : K) (ht : 1 - d * t ≠ 0) :
      t * eval uN (topASub P') + eval uN (topBSub P') =
        t * eval uN (diagMobiusOn Finset.univ d (topASub P - C d * topBSub P)) +
        eval uN (diagMobiusOn Finset.univ d (topBSub P)) := by
    let u : Vertex 4 → K := fun w ↦ if hw : w = top4V then t else uN ⟨w, hw⟩
    have hu : ∀ w ∈ (Finset.univ : Finset (Vertex 4)), 1 - d * u w ≠ 0 := fun w _ ↦ by
      dsimp only [u]; split_ifs with hw
      · exact ht
      · exact huN ⟨w, hw⟩
    have hcomp_u : u ∘ Subtype.val = uN := by
      ext v; dsimp only [Function.comp, u]; simp [v.2]
    have hLHS : eval u P' = t * eval uN (topASub P') + eval uN (topBSub P') := by
      conv_lhs => rw [hP'_dec]
      rw [map_add, map_mul, eval_X, eval_rename, eval_rename, hcomp_u]
      simp [u]
    have hprod_split : (∏ w : Vertex 4, (1 - d * u w)) = (1 - d * t) * ∏ v : NonTop4, (1 - d * uN v) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ top4V)]
      have htop : 1 - d * u top4V = 1 - d * t := by simp [u]
      rw [htop]
      exact congrArg ((1 - d * t) * ·) (Finset.prod_bij (fun w hw ↦ ⟨w, (Finset.mem_erase.mp hw).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun v _ ↦ ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩, rfl⟩)
        (fun w hw ↦ by simp [u, (Finset.mem_erase.mp hw).1]))
    have hcomp_x : (fun w ↦ if w ∈ (Finset.univ : Finset (Vertex 4)) then u w / (1 - d * u w) else u w) ∘
        Subtype.val = fun v : NonTop4 ↦ if v ∈ (Finset.univ : Finset NonTop4) then uN v / (1 - d * uN v) else uN v := by
      ext v; simp [Function.comp, u, v.2]
    have hRHS : eval u P' =
        t * eval uN (diagMobiusOn Finset.univ d (topASub P - C d * topBSub P)) +
        eval uN (diagMobiusOn Finset.univ d (topBSub P)) := by
      dsimp only [P']
      rw [eval_diagMobiusOn d hMA (Finset.subset_univ _) u hu, hprod_split]
      conv_lhs => rw [hP_dec]
      rw [map_add, map_mul, eval_X, eval_rename, eval_rename, hcomp_x,
        eval_diagMobiusOn d hABd (Finset.subset_univ _) uN (fun v _ ↦ huN v),
        eval_diagMobiusOn d hBd (Finset.subset_univ _) uN (fun v _ ↦ huN v),
        map_sub, map_mul, eval_C]
      have hut : (if top4V ∈ (Finset.univ : Finset (Vertex 4)) then u top4V / (1 - d * u top4V) else u top4V) =
          t / (1 - d * t) := by simp [u]
      rw [hut]; field_simp [ht]; ring
    exact hLHS.symm.trans hRHS
  have hBeq : topBSub P' = diagMobiusOn Finset.univ d (topBSub P) := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun uN huN ↦ ?_)
    rw [map_prod] at huN
    have hu1 : ∀ v : NonTop4, 1 - d * uN v ≠ 0 := fun v ↦ by
      simpa [map_sub, map_one, map_mul, eval_C, eval_X] using (Finset.prod_ne_zero_iff.mp huN) v (Finset.mem_univ v)
    have h0 := hev_main uN hu1 0 (by simp)
    rw [map_sub]; linear_combination h0
  have hAeq : topASub P' = diagMobiusOn Finset.univ d (topASub P - C d * topBSub P) := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun uN huN ↦ ?_)
    rw [map_prod] at huN
    have hu1 : ∀ v : NonTop4, 1 - d * uN v ≠ 0 := fun v ↦ by
      simpa [map_sub, map_one, map_mul, eval_C, eval_X] using (Finset.prod_ne_zero_iff.mp huN) v (Finset.mem_univ v)
    obtain ⟨t, ht0, ht1⟩ : ∃ t : K, t ≠ 0 ∧ 1 - d * t ≠ 0 := by
      have hne : (X () * (1 - C d * X ()) : MvPolynomial Unit K) ≠ 0 := by
        refine mul_ne_zero (X_ne_zero ()) fun h0 ↦ ?_
        have h := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0; simp at h
      obtain ⟨f, hf⟩ := exists_eval_ne_zero_of_ne_zero hne
      simp only [map_mul, eval_X, map_sub, map_one, eval_C] at hf
      exact ⟨f (), left_ne_zero_of_mul hf, right_ne_zero_of_mul hf⟩
    have h1 := hev_main uN hu1 t ht1
    rw [hBeq] at h1
    have h2 : t * (eval uN (topASub P') - eval uN (diagMobiusOn Finset.univ d (topASub P - C d * topBSub P))) = 0 := by
      linear_combination h1
    rw [map_sub]; exact (mul_eq_zero.mp h2).resolve_left ht0
  exact ⟨hAeq, hBeq⟩

/-- Exact diagonal Möbius expansion in Case `(mA-const)`:
`B = y₀ y₁ (1 + d w₂₃) F`, `A = w₂₃ (1 + d y₀)(1 + d y₁) G + d B`
yields `topASub P' = w₂₃ * F̂_G` and `topBSub P' = y₀ * y₁ * F̂`. -/
theorem diagMobiusOn_mA_form [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (d : K) {F G : MvPolynomial NonTop4 K}
    (hF : ∀ v, F.degreeOf v ≤ 1) (hG : ∀ v, G.degreeOf v ≤ 1)
    (hFS : F.vars ⊆ S12) (hGS : G.vars ⊆ S12)
    (hB : topBSub P = X (w3Sub 0) * X (w3Sub 1) * (1 + C d * X w23SubB) * F)
    (hA : topASub P = X w23SubB * (1 + C d * X (w3Sub 0)) * (1 + C d * X (w3Sub 1)) * G + C d * topBSub P) :
    let P' := diagMobiusOn (Finset.univ : Finset (Vertex 4)) d P
    topASub P' = X w23SubB * diagMobiusOn S12 d G ∧
    topBSub P' = X (w3Sub 0) * X (w3Sub 1) * diagMobiusOn S12 d F := by
  intro P'
  obtain ⟨hA', hB'⟩ := diagMobiusOn_topAB hMA d
  have hprod_ne : (∏ v : NonTop4, (1 - C d * X v : MvPolynomial NonTop4 K)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ h0 ↦ ?_
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0; simp at hev
  have hsplit_prod (u : NonTop4 → K) :
      (∏ v : NonTop4, (1 - d * u v)) =
        (1 - d * u (w3Sub 0)) * (1 - d * u (w3Sub 1)) * (1 - d * u w23SubB) *
        ∏ v ∈ S12, (1 - d * u v) := by
    have h1 : w23SubB ∈ ((Finset.univ : Finset NonTop4).erase (w3Sub 0)).erase (w3Sub 1) := by decide
    have h2 : w3Sub 1 ∈ (Finset.univ : Finset NonTop4).erase (w3Sub 0) := by decide
    unfold S12
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (w3Sub 0)),
      ← Finset.mul_prod_erase _ _ h2, ← Finset.mul_prod_erase _ _ h1]
    ring
  have hAd : ∀ v : NonTop4, (topASub P - C d * topBSub P).degreeOf v ≤ 1 := fun v ↦
    (degreeOf_sub_le v _ _).trans (max_le (degreeOf_topASub_le_one hMA v)
      ((degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact degreeOf_topBSub_le_one hMA v)))
  have hAeq : topASub P' = X w23SubB * diagMobiusOn S12 d G := by
    rw [hA']
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun u hu ↦ ?_)
    rw [map_prod] at hu
    have hu1 : ∀ v : NonTop4, 1 - d * u v ≠ 0 := fun v ↦ by
      simpa [map_sub, map_one, map_mul, eval_C, eval_X] using (Finset.prod_ne_zero_iff.mp hu) v (Finset.mem_univ v)
    rw [map_sub, map_mul, eval_X,
      eval_diagMobiusOn d hAd (Finset.subset_univ _) u (fun v _ ↦ hu1 v),
      eval_diagMobiusOn d hG hGS u (fun v _ ↦ hu1 v), hsplit_prod u]
    have hsub_eq : topASub P - C d * topBSub P = X w23SubB * (1 + C d * X (w3Sub 0)) * (1 + C d * X (w3Sub 1)) * G := by
      rw [hA]; ring
    rw [hsub_eq, map_mul, map_mul, map_mul, map_add, map_add, map_one, map_mul, map_mul, eval_C, eval_X, eval_X, eval_X]
    have hGcongr : eval (fun v ↦ if v ∈ (Finset.univ : Finset NonTop4) then u v / (1 - d * u v) else u v) G =
        eval (fun v ↦ if v ∈ S12 then u v / (1 - d * u v) else u v) G :=
      eval_congr_vars fun v hv ↦ by simp [hGS hv]
    rw [hGcongr]; simp only [Finset.mem_univ, ↓reduceIte]
    have h0 := hu1 (w3Sub 0); have h1 := hu1 (w3Sub 1); have h2 := hu1 w23SubB
    field_simp [h0, h1, h2]; ring
  have hBeq : topBSub P' = X (w3Sub 0) * X (w3Sub 1) * diagMobiusOn S12 d F := by
    rw [hB']
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun u hu ↦ ?_)
    rw [map_prod] at hu
    have hu1 : ∀ v : NonTop4, 1 - d * u v ≠ 0 := fun v ↦ by
      simpa [map_sub, map_one, map_mul, eval_C, eval_X] using (Finset.prod_ne_zero_iff.mp hu) v (Finset.mem_univ v)
    rw [map_sub, map_mul, map_mul, eval_X, eval_X,
      eval_diagMobiusOn d (degreeOf_topBSub_le_one hMA) (Finset.subset_univ _) u (fun v _ ↦ hu1 v),
      eval_diagMobiusOn d hF hFS u (fun v _ ↦ hu1 v), hsplit_prod u,
      hB, map_mul, map_mul, map_mul, map_add, map_one, map_mul, eval_C, eval_X, eval_X, eval_X]
    have hFcongr : eval (fun v ↦ if v ∈ (Finset.univ : Finset NonTop4) then u v / (1 - d * u v) else u v) F =
        eval (fun v ↦ if v ∈ S12 then u v / (1 - d * u v) else u v) F :=
      eval_congr_vars fun v hv ↦ by simp [hFS hv]
    rw [hFcongr]; simp only [Finset.mem_univ, ↓reduceIte]
    have h0 := hu1 (w3Sub 0); have h1 := hu1 (w3Sub 1); have h2 := hu1 w23SubB
    field_simp [h0, h1, h2]; ring
  exact ⟨hAeq, hBeq⟩

/-- Exact diagonal Möbius expansion in Case `(mB-const)`:
`B = y₀ w₂₃ (1 + d y₁) F`, `A = y₁ (1 + d y₀)(1 + d w₂₃) G + d B`
yields `topASub P' = y₁ * Ĝ` and `topBSub P' = y₀ * w₂₃ * F̂`. -/
theorem diagMobiusOn_mB_form [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (d : K) {F G : MvPolynomial NonTop4 K}
    (hF : ∀ v, F.degreeOf v ≤ 1) (hG : ∀ v, G.degreeOf v ≤ 1)
    (hFS : F.vars ⊆ S12) (hGS : G.vars ⊆ S12)
    (hB : topBSub P = X (w3Sub 0) * X w23SubB * (1 + C d * X (w3Sub 1)) * F)
    (hA : topASub P = X (w3Sub 1) * (1 + C d * X (w3Sub 0)) * (1 + C d * X w23SubB) * G + C d * topBSub P) :
    let P' := diagMobiusOn (Finset.univ : Finset (Vertex 4)) d P
    topASub P' = X (w3Sub 1) * diagMobiusOn S12 d G ∧
    topBSub P' = X (w3Sub 0) * X w23SubB * diagMobiusOn S12 d F := by
  intro P'
  obtain ⟨hA', hB'⟩ := diagMobiusOn_topAB hMA d
  have hprod_ne : (∏ v : NonTop4, (1 - C d * X v : MvPolynomial NonTop4 K)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ h0 ↦ ?_
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0; simp at hev
  have hsplit_prod (u : NonTop4 → K) :
      (∏ v : NonTop4, (1 - d * u v)) =
        (1 - d * u (w3Sub 0)) * (1 - d * u (w3Sub 1)) * (1 - d * u w23SubB) *
        ∏ v ∈ S12, (1 - d * u v) := by
    have h1 : w23SubB ∈ ((Finset.univ : Finset NonTop4).erase (w3Sub 0)).erase (w3Sub 1) := by decide
    have h2 : w3Sub 1 ∈ (Finset.univ : Finset NonTop4).erase (w3Sub 0) := by decide
    unfold S12
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (w3Sub 0)),
      ← Finset.mul_prod_erase _ _ h2, ← Finset.mul_prod_erase _ _ h1]
    ring
  have hAd : ∀ v : NonTop4, (topASub P - C d * topBSub P).degreeOf v ≤ 1 := fun v ↦
    (degreeOf_sub_le v _ _).trans (max_le (degreeOf_topASub_le_one hMA v)
      ((degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact degreeOf_topBSub_le_one hMA v)))
  have hAeq : topASub P' = X (w3Sub 1) * diagMobiusOn S12 d G := by
    rw [hA']
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun u hu ↦ ?_)
    rw [map_prod] at hu
    have hu1 : ∀ v : NonTop4, 1 - d * u v ≠ 0 := fun v ↦ by
      simpa [map_sub, map_one, map_mul, eval_C, eval_X] using (Finset.prod_ne_zero_iff.mp hu) v (Finset.mem_univ v)
    rw [map_sub, map_mul, eval_X,
      eval_diagMobiusOn d hAd (Finset.subset_univ _) u (fun v _ ↦ hu1 v),
      eval_diagMobiusOn d hG hGS u (fun v _ ↦ hu1 v), hsplit_prod u]
    have hsub_eq : topASub P - C d * topBSub P = X (w3Sub 1) * (1 + C d * X (w3Sub 0)) * (1 + C d * X w23SubB) * G := by
      rw [hA]; ring
    rw [hsub_eq, map_mul, map_mul, map_mul, map_add, map_add, map_one, map_mul, map_mul, eval_C, eval_X, eval_X, eval_X]
    have hGcongr : eval (fun v ↦ if v ∈ (Finset.univ : Finset NonTop4) then u v / (1 - d * u v) else u v) G =
        eval (fun v ↦ if v ∈ S12 then u v / (1 - d * u v) else u v) G :=
      eval_congr_vars fun v hv ↦ by simp [hGS hv]
    rw [hGcongr]; simp only [Finset.mem_univ, ↓reduceIte]
    have h0 := hu1 (w3Sub 0); have h1 := hu1 (w3Sub 1); have h2 := hu1 w23SubB
    field_simp [h0, h1, h2]; ring
  have hBeq : topBSub P' = X (w3Sub 0) * X w23SubB * diagMobiusOn S12 d F := by
    rw [hB']
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun u hu ↦ ?_)
    rw [map_prod] at hu
    have hu1 : ∀ v : NonTop4, 1 - d * u v ≠ 0 := fun v ↦ by
      simpa [map_sub, map_one, map_mul, eval_C, eval_X] using (Finset.prod_ne_zero_iff.mp hu) v (Finset.mem_univ v)
    rw [map_sub, map_mul, map_mul, eval_X, eval_X,
      eval_diagMobiusOn d (degreeOf_topBSub_le_one hMA) (Finset.subset_univ _) u (fun v _ ↦ hu1 v),
      eval_diagMobiusOn d hF hFS u (fun v _ ↦ hu1 v), hsplit_prod u,
      hB, map_mul, map_mul, map_mul, map_add, map_one, map_mul, eval_C, eval_X, eval_X, eval_X]
    have hFcongr : eval (fun v ↦ if v ∈ (Finset.univ : Finset NonTop4) then u v / (1 - d * u v) else u v) F =
        eval (fun v ↦ if v ∈ S12 then u v / (1 - d * u v) else u v) F :=
      eval_congr_vars fun v hv ↦ by simp [hFS hv]
    rw [hFcongr]; simp only [Finset.mem_univ, ↓reduceIte]
    have h0 := hu1 (w3Sub 0); have h1 := hu1 (w3Sub 1); have h2 := hu1 w23SubB
    field_simp [h0, h1, h2]; ring
  exact ⟨hAeq, hBeq⟩

/-- Preservation of `s1Collapse4` annihilation under `diagMobiusOn S12 d` (§7.1.3 item 4). -/
theorem rename_s1Collapse4_diagMobiusOn_eq_zero [Infinite K] (d : K)
    {F : MvPolynomial NonTop4 K} (hFd : ∀ v, F.degreeOf v ≤ 1) (hFS : F.vars ⊆ S12)
    (hFs1 : rename s1Collapse4 F = 0) :
    rename s1Collapse4 (diagMobiusOn S12 d F) = 0 := by
  have hprod_ne : (∏ v ∈ S12, (1 - C d * X (s1Collapse4 v) : MvPolynomial NonTop4 K)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ h0 ↦ ?_
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0; simp at hev
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun u hu ↦ ?_
  rw [map_prod] at hu
  have hu1 : ∀ v ∈ S12, 1 - d * (u ∘ s1Collapse4) v ≠ 0 := fun v hv ↦ by
    simpa [map_sub, map_one, map_mul, eval_C, eval_X, Function.comp] using (Finset.prod_ne_zero_iff.mp hu) v hv
  rw [eval_rename, eval_diagMobiusOn d hFd hFS (u ∘ s1Collapse4) hu1]
  have hF0 : eval (fun v ↦ if v ∈ S12 then (u ∘ s1Collapse4) v / (1 - d * (u ∘ s1Collapse4) v) else (u ∘ s1Collapse4) v) F = 0 := by
    have hcongr : eval (fun v ↦ if v ∈ S12 then (u ∘ s1Collapse4) v / (1 - d * (u ∘ s1Collapse4) v) else (u ∘ s1Collapse4) v) F =
        eval ((fun w ↦ u w / (1 - d * u w)) ∘ s1Collapse4) F :=
      eval_congr_vars fun v hv ↦ by simp [hFS hv, Function.comp]
    rw [hcongr, ← eval_rename, hFs1, map_zero]
  rw [hF0, mul_zero]

/-- **Cross-multiplied consistency transfer** from `P` to `P' := diagMobiusOn Finset.univ d P`
on the `Ω₂` lower-guard locus (NO upper guards or `Consistent5 P'` needed; §7.1.3 item 3). -/
theorem cross_upperProf_diagMobius [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (d : K) (u : InitialData 4 K)
    (hu1 : ∀ w : InitialVertex 4, 1 - d * u w ≠ 0)
    (huA' : ∀ m : Fin 5, eval (u ∘ lowerInitSub m) (topASub (diagMobiusOn Finset.univ d P)) ≠ 0)
    (huAB' : ∀ m : Fin 5, eval (u ∘ lowerInitSub m)
      (topASub (diagMobiusOn Finset.univ d P) + C d * topBSub (diagMobiusOn Finset.univ d P)) ≠ 0)
    (r₁ r₂ : Fin 5) :
    let P' := diagMobiusOn (Finset.univ : Finset (Vertex 4)) d P
    eval (upperProf P' u r₁) (topBSub P') * eval (upperProf P' u r₂) (topASub P') =
      eval (upperProf P' u r₂) (topBSub P') * eval (upperProf P' u r₁) (topASub P') := by
  intro P'
  have hMA := h.multiAffine
  have hMA' : IsMultiAffine P' := deg_le_one_diagMobiusOn Finset.univ d P
  obtain ⟨hA', hB'⟩ := diagMobiusOn_topAB hMA d
  have hAd : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := degreeOf_topASub_le_one hMA
  have hBd : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := degreeOf_topBSub_le_one hMA
  have hABd : ∀ v : NonTop4, (topASub P - C d * topBSub P).degreeOf v ≤ 1 := fun v ↦
    (degreeOf_sub_le v _ _).trans (max_le (hAd v) ((degreeOf_mul_le v _ _).trans (by
      rw [degreeOf_C, zero_add]; exact hBd v)))
  let x : InitialData 4 K := fun w ↦ u w / (1 - d * u w)
  have hlower_rel (m : Fin 5) :
      let Dm := ∏ v : NonTop4, (1 - d * u (lowerInitSub m v))
      Dm ≠ 0 ∧
      eval (u ∘ lowerInitSub m) (topBSub P') = Dm * eval (x ∘ lowerInitSub m) (topBSub P) ∧
      eval (u ∘ lowerInitSub m) (topASub P') =
        Dm * (eval (x ∘ lowerInitSub m) (topASub P) - d * eval (x ∘ lowerInitSub m) (topBSub P)) := by
    intro Dm
    have hDm_ne : Dm ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦ hu1 (lowerInitSub m v)
    have hx_eq : (fun v : NonTop4 ↦ if v ∈ (Finset.univ : Finset NonTop4) then
        (u ∘ lowerInitSub m) v / (1 - d * (u ∘ lowerInitSub m) v) else (u ∘ lowerInitSub m) v) =
        x ∘ lowerInitSub m := by ext v; simp [x, Function.comp]
    have hBe : eval (u ∘ lowerInitSub m) (topBSub P') = Dm * eval (x ∘ lowerInitSub m) (topBSub P) := by
      rw [hB', eval_diagMobiusOn d hBd (Finset.subset_univ _) (u ∘ lowerInitSub m) (fun v _ ↦ hu1 _), hx_eq]; rfl
    have hAe : eval (u ∘ lowerInitSub m) (topASub P') =
        Dm * (eval (x ∘ lowerInitSub m) (topASub P) - d * eval (x ∘ lowerInitSub m) (topBSub P)) := by
      rw [hA', eval_diagMobiusOn d hABd (Finset.subset_univ _) (u ∘ lowerInitSub m) (fun v _ ↦ hu1 _),
        hx_eq, map_sub, map_mul, eval_C]; rfl
    exact ⟨hDm_ne, hBe, hAe⟩
  have hxA : ∀ m : Fin 5, eval x (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
    obtain ⟨hDm, hBe, hAe⟩ := hlower_rel m
    have hsum : eval (u ∘ lowerInitSub m) (topASub P' + C d * topBSub P') =
        (∏ v : NonTop4, (1 - d * u (lowerInitSub m v))) * eval (x ∘ lowerInitSub m) (topASub P) := by
      rw [map_add, map_mul, eval_C, hAe, hBe]; ring
    have hne := huAB' m
    rw [hsum] at hne
    rw [lowerA4_eq_rename_topASub hMA, eval_rename]
    exact right_ne_zero_of_mul hne
  have hZ_rel (m : Fin 5) :
      1 - d * lowerZ P' id u m ≠ 0 ∧
      lowerZ P id x m = lowerZ P' id u m / (1 - d * lowerZ P' id u m) := by
    obtain ⟨hDm, hBe, hAe⟩ := hlower_rel m
    have hAx_ne : eval (x ∘ lowerInitSub m) (topASub P) ≠ 0 := by
      have h1 := hxA m; rw [lowerA4_eq_rename_topASub hMA, eval_rename] at h1; exact h1
    have hA'_ne : eval (u ∘ lowerInitSub m) (topASub P') ≠ 0 := huA' m
    have hAB'_ne : eval (u ∘ lowerInitSub m) (topASub P') + d * eval (u ∘ lowerInitSub m) (topBSub P') ≠ 0 := by
      simpa [map_add, map_mul, eval_C] using huAB' m
    rw [lowerZ_id_eq hMA x m, lowerZ_id_eq hMA' u m]
    have hden_eq : 1 - d * (-eval (u ∘ lowerInitSub m) (topBSub P') / eval (u ∘ lowerInitSub m) (topASub P')) =
        (eval (u ∘ lowerInitSub m) (topASub P') + d * eval (u ∘ lowerInitSub m) (topBSub P')) /
          eval (u ∘ lowerInitSub m) (topASub P') := by
      field_simp [hA'_ne]; ring
    have h1_ne : 1 - d * (-eval (u ∘ lowerInitSub m) (topBSub P') / eval (u ∘ lowerInitSub m) (topASub P')) ≠ 0 := by
      rw [hden_eq]; exact div_ne_zero hAB'_ne hA'_ne
    refine ⟨h1_ne, ?_⟩
    have hAe_ne : eval (x ∘ lowerInitSub m) (topASub P) - d * eval (x ∘ lowerInitSub m) (topBSub P) ≠ 0 :=
      right_ne_zero_of_mul (hAe ▸ hA'_ne)
    have hsum' : (∏ v : NonTop4, (1 - d * u (lowerInitSub m v))) *
          (eval (x ∘ lowerInitSub m) (topASub P) - d * eval (x ∘ lowerInitSub m) (topBSub P)) +
        d * ((∏ v : NonTop4, (1 - d * u (lowerInitSub m v))) * eval (x ∘ lowerInitSub m) (topBSub P)) =
        (∏ v : NonTop4, (1 - d * u (lowerInitSub m v))) * eval (x ∘ lowerInitSub m) (topASub P) := by ring
    rw [hden_eq, hAe, hBe, hsum', div_div_div_cancel_right₀ (mul_ne_zero hDm hAe_ne), neg_div,
      neg_div, mul_div_mul_left _ _ hDm]
  have hU_rel (r : Fin 5) (v : NonTop4) :
      1 - d * upperProf P' u r v ≠ 0 ∧
      upperProf P x r v = upperProf P' u r v / (1 - d * upperProf P' u r v) := by
    by_cases hw : Cube.weight (Fin.insertNth r true v.1) < 4
    · rw [upperProf_of_lt P x r v hw, upperProf_of_lt P' u r v hw]
      exact ⟨hu1 _, rfl⟩
    · obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt r v hw
      rw [heq, upperProf_upSlot P x hne, upperProf_upSlot P' u hne]
      exact hZ_rel _
  have hU_eval (r : Fin 5) :
      let Dr := ∏ v : NonTop4, (1 - d * upperProf P' u r v)
      eval (upperProf P' u r) (topBSub P') = Dr * eval (upperProf P x r) (topBSub P) ∧
      eval (upperProf P' u r) (topASub P') =
        Dr * (eval (upperProf P x r) (topASub P) - d * eval (upperProf P x r) (topBSub P)) := by
    intro Dr
    have hxU : (fun v : NonTop4 ↦ if v ∈ (Finset.univ : Finset NonTop4) then
        upperProf P' u r v / (1 - d * upperProf P' u r v) else upperProf P' u r v) =
        upperProf P x r := by ext v; simp [(hU_rel r v).2]
    have hBe : eval (upperProf P' u r) (topBSub P') = Dr * eval (upperProf P x r) (topBSub P) := by
      rw [hB', eval_diagMobiusOn d hBd (Finset.subset_univ _) (upperProf P' u r) (fun v _ ↦ (hU_rel r v).1), hxU]
    have hAe : eval (upperProf P' u r) (topASub P') =
        Dr * (eval (upperProf P x r) (topASub P) - d * eval (upperProf P x r) (topBSub P)) := by
      rw [hA', eval_diagMobiusOn d hABd (Finset.subset_univ _) (upperProf P' u r) (fun v _ ↦ (hU_rel r v).1),
        hxU, map_sub, map_mul, eval_C]
    exact ⟨hBe, hAe⟩
  have hcross := cross_upperProf h x r₁ r₂ hxA
  obtain ⟨hB1, hA1⟩ := hU_eval r₁
  obtain ⟨hB2, hA2⟩ := hU_eval r₂
  rw [hB1, hA1, hB2, hA2]
  linear_combination (∏ v : NonTop4, (1 - d * upperProf P' u r₁ v)) *
    (∏ v : NonTop4, (1 - d * upperProf P' u r₂ v)) * hcross

/-- Pullback of `clearedUpperEval_ne_zero` from `P` to `P' := diagMobiusOn Finset.univ d P`
for any nonzero multiaffine `G ∈ K[S₁₂]`! -/
theorem clearedUpperEval_diagMobius_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (d : K) {G : MvPolynomial NonTop4 K}
    (hGd : ∀ v, G.degreeOf v ≤ 1) (hGne : G ≠ 0) (hGS : G.vars ⊆ S12)
    (hAB_ne : topASub P - C d * topBSub P ≠ 0) (r : Fin 5) :
    clearedUpperEval (diagMobiusOn (Finset.univ : Finset (Vertex 4)) d P) r (diagMobiusOn S12 d G) ≠ 0 := by
  intro h0
  set P' := diagMobiusOn (Finset.univ : Finset (Vertex 4)) d P
  have hMA := h.multiAffine
  have hMA' : IsMultiAffine P' := deg_le_one_diagMobiusOn Finset.univ d P
  obtain ⟨hA', hB'⟩ := diagMobiusOn_topAB hMA d
  have hAd : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := degreeOf_topASub_le_one hMA
  have hBd : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := degreeOf_topBSub_le_one hMA
  have hABd : ∀ v : NonTop4, (topASub P - C d * topBSub P).degreeOf v ≤ 1 := fun v ↦
    (degreeOf_sub_le v _ _).trans (max_le (hAd v) ((degreeOf_mul_le v _ _).trans (by
      rw [degreeOf_C, zero_add]; exact hBd v)))
  have hprod_ne : (∏ w : InitialVertex 4, (1 + C d * X w : MvPolynomial (InitialVertex 4) K)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun w _ hw ↦ ?_
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) hw; simp at hev
  have hL_ne : (∏ m : Fin 5, rename (lowerInitSub m) (topASub P) *
      rename (lowerInitSub m) (topASub P - C d * topBSub P)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ mul_ne_zero
      (rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg h))
      (rename_lowerInitSub_ne_zero m hAB_ne)
  have hGcl_ne : clearedUpperEval P r G ≠ 0 := clearedUpperEval_ne_zero h r hGd hGne
  obtain ⟨x, hx⟩ := exists_eval_ne_zero_of_ne_zero (mul_ne_zero (mul_ne_zero hprod_ne hL_ne) hGcl_ne)
  simp only [map_mul, map_prod, eval_rename] at hx
  have hx1 : ∀ w : InitialVertex 4, 1 + d * x w ≠ 0 := fun w ↦ by
    have h1 := (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hx))) w (Finset.mem_univ w)
    simpa [map_add, map_one, map_mul, eval_C, eval_X] using h1
  have hxA : ∀ m : Fin 5, eval (x ∘ lowerInitSub m) (topASub P) ≠ 0 := fun m ↦
    left_ne_zero_of_mul ((Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hx))) m (Finset.mem_univ m))
  have hxAB : ∀ m : Fin 5, eval (x ∘ lowerInitSub m) (topASub P - C d * topBSub P) ≠ 0 := fun m ↦
    right_ne_zero_of_mul ((Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hx))) m (Finset.mem_univ m))
  have hxGcl : eval x (clearedUpperEval P r G) ≠ 0 := right_ne_zero_of_mul hx
  have hxA_la : ∀ m : Fin 5, eval x (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA, eval_rename]; exact hxA m
  rw [eval_clearedUpperEval r hGd x (fun k _ ↦ hxA_la k)] at hxGcl
  have hxGU_ne : eval (upperProf P x r) G ≠ 0 := right_ne_zero_of_mul hxGcl
  -- Invert `u w := x w / (1 + d * x w)`:
  let u : InitialData 4 K := fun w ↦ x w / (1 + d * x w)
  have hu1 : ∀ w : InitialVertex 4, 1 - d * u w ≠ 0 := fun w ↦ by
    have h1 := hx1 w
    have heq : 1 - d * u w = 1 / (1 + d * x w) := by dsimp only [u]; field_simp [h1]; ring
    rw [heq]; exact div_ne_zero one_ne_zero h1
  have hu_back : ∀ w : InitialVertex 4, u w / (1 - d * u w) = x w := fun w ↦ by
    have h1 := hx1 w
    have hden' : 1 - d * (x w / (1 + d * x w)) = 1 / (1 + d * x w) := by field_simp [h1]; ring
    dsimp only [u]; rw [hden', div_div_div_cancel_right₀ h1, div_one]
  have huA' : ∀ m : Fin 5, eval (u ∘ lowerInitSub m) (topASub P') ≠ 0 := fun m ↦ by
    rw [hA', eval_diagMobiusOn d hABd (Finset.subset_univ _) (u ∘ lowerInitSub m) (fun v _ ↦ hu1 _)]
    have hxf : (fun v : NonTop4 ↦ if v ∈ (Finset.univ : Finset NonTop4) then
        (u ∘ lowerInitSub m) v / (1 - d * (u ∘ lowerInitSub m) v) else (u ∘ lowerInitSub m) v) = x ∘ lowerInitSub m := by
      ext v; simp [Function.comp, hu_back]
    rw [hxf]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hu1 _) (hxAB m)
  have hZ_rel (m : Fin 5) :
      1 - d * lowerZ P' id u m ≠ 0 ∧
      lowerZ P id x m = lowerZ P' id u m / (1 - d * lowerZ P' id u m) := by
    have hDm : (∏ v : NonTop4, (1 - d * u (lowerInitSub m v))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v _ ↦ hu1 _
    have hxf : (fun v : NonTop4 ↦ if v ∈ (Finset.univ : Finset NonTop4) then
        (u ∘ lowerInitSub m) v / (1 - d * (u ∘ lowerInitSub m) v) else (u ∘ lowerInitSub m) v) = x ∘ lowerInitSub m := by
      ext v; simp [Function.comp, hu_back]
    have hAe : eval (u ∘ lowerInitSub m) (topASub P') =
        (∏ v : NonTop4, (1 - d * u (lowerInitSub m v))) *
          (eval (x ∘ lowerInitSub m) (topASub P) - d * eval (x ∘ lowerInitSub m) (topBSub P)) := by
      rw [hA', eval_diagMobiusOn d hABd (Finset.subset_univ _) (u ∘ lowerInitSub m) (fun v _ ↦ hu1 _),
        hxf, map_sub, map_mul, eval_C]; rfl
    have hBe : eval (u ∘ lowerInitSub m) (topBSub P') =
        (∏ v : NonTop4, (1 - d * u (lowerInitSub m v))) * eval (x ∘ lowerInitSub m) (topBSub P) := by
      rw [hB', eval_diagMobiusOn d hBd (Finset.subset_univ _) (u ∘ lowerInitSub m) (fun v _ ↦ hu1 _), hxf]; rfl
    have hsim : (∏ v : NonTop4, (1 - d * u (lowerInitSub m v))) *
          (eval (x ∘ lowerInitSub m) (topASub P) - d * eval (x ∘ lowerInitSub m) (topBSub P)) +
        d * ((∏ v : NonTop4, (1 - d * u (lowerInitSub m v))) * eval (x ∘ lowerInitSub m) (topBSub P)) =
        (∏ v : NonTop4, (1 - d * u (lowerInitSub m v))) * eval (x ∘ lowerInitSub m) (topASub P) := by ring
    have hAB'_ne : eval (u ∘ lowerInitSub m) (topASub P') + d * eval (u ∘ lowerInitSub m) (topBSub P') ≠ 0 := by
      rw [hAe, hBe, hsim]; exact mul_ne_zero hDm (hxA m)
    rw [lowerZ_id_eq hMA x m, lowerZ_id_eq hMA' u m]
    have hA'_m := huA' m
    have hAe_ne : eval (x ∘ lowerInitSub m) (topASub P) - d * eval (x ∘ lowerInitSub m) (topBSub P) ≠ 0 :=
      right_ne_zero_of_mul (hAe ▸ hA'_m)
    have hden_eq : 1 - d * (-eval (u ∘ lowerInitSub m) (topBSub P') / eval (u ∘ lowerInitSub m) (topASub P')) =
        (eval (u ∘ lowerInitSub m) (topASub P') + d * eval (u ∘ lowerInitSub m) (topBSub P')) /
          eval (u ∘ lowerInitSub m) (topASub P') := by field_simp [hA'_m]; ring
    refine ⟨by rw [hden_eq]; exact div_ne_zero hAB'_ne hA'_m, ?_⟩
    rw [hden_eq, hAe, hBe, hsim, div_div_div_cancel_right₀ (mul_ne_zero hDm hAe_ne), neg_div,
      neg_div, mul_div_mul_left _ _ hDm]
  have hU_rel (v : NonTop4) :
      1 - d * upperProf P' u r v ≠ 0 ∧
      upperProf P x r v = upperProf P' u r v / (1 - d * upperProf P' u r v) := by
    by_cases hw : Cube.weight (Fin.insertNth r true v.1) < 4
    · rw [upperProf_of_lt P x r v hw, upperProf_of_lt P' u r v hw]
      exact ⟨hu1 _, (hu_back _).symm⟩
    · obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt r v hw
      rw [heq, upperProf_upSlot P x hne, upperProf_upSlot P' u hne]
      exact hZ_rel _
  have huA'_la : ∀ m : Fin 5, eval u (lowerA4 (polyFn P') m) ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA', eval_rename]; exact huA' m
  have hev0 := congrArg (MvPolynomial.eval u) h0
  rw [map_zero, eval_clearedUpperEval r (deg_le_one_diagMobiusOn S12 d G) u (fun k _ ↦ huA'_la k),
    eval_diagMobiusOn d hGd hGS (upperProf P' u r) (fun v _ ↦ (hU_rel v).1)] at hev0
  have hGeq : eval (fun v ↦ if v ∈ S12 then upperProf P' u r v / (1 - d * upperProf P' u r v) else upperProf P' u r v) G =
      eval (upperProf P x r) G := eval_congr_vars fun v hv ↦ by simp [hGS hv, (hU_rel v).2]
  rw [hGeq] at hev0
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ huA'_la k)
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ ↦ (hU_rel v).1) hxGU_ne) hev0

/-- The 8-variable supports `S₈`, `S'₈`, and their 4-variable intersection `S₄`. -/
def S8 : Finset NonTop4 :=
  {bSubB, w1Sub 0, w1Sub 1, w1Sub 2, w01SubB, w02SubB, w12SubB, w3Sub 3}

def S8' : Finset NonTop4 :=
  {bSubB, w1Sub 0, w1Sub 1, w1Sub 3, w01SubB, w03SubB, w13SubB, w3Sub 2}

def S4 : Finset NonTop4 :=
  {bSubB, w1Sub 0, w1Sub 1, w01SubB}

/-- **Arbitrary-degree Zariski density of `upperProf P' u 2` on `S_sub` (`S₈` or `S'₈`)**:
if `H ∈ K[S_sub]` (of ANY degree!) vanishes at `upperProf P' u 2` on `{eval u guard ≠ 0}`,
and varying the single edge `e_var = lowerInitSub m_idx (w3Sub 2)` freezes all 7 direct coordinates
of `U₂` on `S_sub \ {y_slot}` while moving `U₂.y_slot = Z_{m_idx}` via a non-degenerate Möbius
transformation (`pairWronskian F̂ Ĝ (w3Sub 2) ≠ 0`), then **`H = 0`**! -/
theorem eq_zero_of_eval_upperProf2_eq_zero [Infinite K]
    {P' : MvPolynomial (Vertex 4) K} (hMA' : IsMultiAffine P')
    {F G : MvPolynomial NonTop4 K} (hF : ∀ v, F.degreeOf v ≤ 1) (hG : ∀ v, G.degreeOf v ≤ 1)
    (hFS : F.vars ⊆ S12) (hGS : G.vars ⊆ S12) (hWy2 : pairWronskian F G (w3Sub 2) ≠ 0)
    (m_idx : Fin 5) (hm2 : m_idx ≠ 2) (e_var : InitialVertex 4)
    (y_slot : NonTop4) (S_sub : Finset NonTop4)
    (hup : upSlot 2 m_idx = y_slot)
    (he_slot : lowerInitSub m_idx (w3Sub 2) = e_var)
    (hdir_lt : ∀ v ∈ S_sub.erase y_slot, Cube.weight (Fin.insertNth 2 true v.1) < 4)
    (hdir_ne_e : ∀ v ∈ S_sub.erase y_slot, ∀ hw : Cube.weight (Fin.insertNth 2 true v.1) < 4,
      (⟨Fin.insertNth 2 true v.1, hw⟩ : InitialVertex 4) ≠ e_var)
    (hZ_mobius : ∃ (c_num c_den : MvPolynomial (InitialVertex 4) K),
      c_num ≠ 0 ∧ c_den ≠ 0 ∧ e_var ∉ c_num.vars ∧ e_var ∉ c_den.vars ∧
      ∀ (a : InitialData 4 K), eval a (rename (lowerInitSub m_idx) (topASub P')) ≠ 0 →
        eval (a ∘ lowerInitSub m_idx) G ≠ 0 →
        eval a c_num ≠ 0 → eval a c_den ≠ 0 →
        lowerZ P' id a m_idx = (eval a c_num / eval a c_den) *
          eval (a ∘ lowerInitSub m_idx) F / eval (a ∘ lowerInitSub m_idx) G)
    {guard : MvPolynomial (InitialVertex 4) K} (hguard : guard ≠ 0)
    (hguard_A : ∀ a : InitialData 4 K, eval a guard ≠ 0 → eval (a ∘ lowerInitSub m_idx) (topASub P') ≠ 0)
    (hguard_G : ∀ a : InitialData 4 K, eval a guard ≠ 0 → eval (a ∘ lowerInitSub m_idx) G ≠ 0)
    {H : MvPolynomial NonTop4 K} (hHS : H.vars ⊆ S_sub)
    (heq : ∀ a : InitialData 4 K, eval a guard ≠ 0 → eval (upperProf P' a 2) H = 0) :
    H = 0 := by
  by_contra hHne
  obtain ⟨c_num, c_den, hc_num_ne, hc_den_ne, hc_num_not_e, hc_den_not_e, hZ_eq⟩ := hZ_mobius
  -- View `H` as a univariate polynomial in `y_slot` with coefficients in `K[S_sub.erase y_slot]`:
  let Q : Polynomial (MvPolynomial NonTop4 K) :=
    ∑ m ∈ H.support,
      Polynomial.C (C (H.coeff m) * ∏ v ∈ m.support.erase y_slot, (X v : MvPolynomial NonTop4 K) ^ m v) *
        Polynomial.X ^ m y_slot
  have hQ_eval (a : NonTop4 → K) : Polynomial.eval (a y_slot) (Q.map (eval a)) = eval a H := by
    dsimp only [Q]
    rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
    conv_rhs => rw [H.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      monomial_eq, map_mul, eval_C, map_mul, eval_C, Finsupp.prod, map_prod, map_prod]
    by_cases hy : y_slot ∈ m.support
    · rw [← Finset.mul_prod_erase m.support _ hy, map_pow, eval_X]; ring
    · have hy0 : m y_slot = 0 := Finsupp.notMem_support_iff.mp hy
      rw [Finset.erase_eq_of_notMem hy, hy0, pow_zero, mul_one]
  have hQ_coeff_vars : ∀ j : ℕ, (Q.coeff j).vars ⊆ S_sub.erase y_slot := by
    intro j v hv
    dsimp only [Q] at hv
    rw [Polynomial.finsetSum_coeff] at hv
    obtain ⟨m, hm, hvm⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hv)
    rw [Polynomial.coeff_C_mul_X_pow] at hvm
    split_ifs at hvm with hmj
    · rcases Finset.mem_union.mp (vars_mul _ _ hvm) with hC | hP
      · simp [vars_C] at hC
      · obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (vars_prod _ hP)
        have hvw' : v = w := by
          have := vars_pow (X w : MvPolynomial NonTop4 K) (m w) hvw
          rw [vars_X] at this; exact Finset.mem_singleton.mp this
        subst hvw'
        obtain ⟨hne, hwS⟩ := Finset.mem_erase.mp hw
        exact Finset.mem_erase.mpr ⟨hne, hHS ((mem_vars_iff_mem_support v).mpr ⟨m, hm, hwS⟩)⟩
    · simp at hvm
  have hQ_ne : Q ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hHne
    have h1 := hQ_eval a
    rw [h0, Polynomial.map_zero, Polynomial.eval_zero] at h1
    exact ha h1.symm
  obtain ⟨k, hHk_ne⟩ : ∃ k : ℕ, Q.coeff k ≠ 0 := by
    by_contra hall; push Not at hall; exact hQ_ne (Polynomial.ext fun j ↦ by simpa using hall j)
  let Hk : MvPolynomial NonTop4 K := Q.coeff k
  have hHk_vars : Hk.vars ⊆ S_sub.erase y_slot := hQ_coeff_vars k
  -- Direct polynomial representation of `Hk` on `U₂`:
  let Hk_dir : MvPolynomial (InitialVertex 4) K :=
    eval₂ C (fun v : NonTop4 ↦
      if hw : Cube.weight (Fin.insertNth 2 true v.1) < 4 then X ⟨Fin.insertNth 2 true v.1, hw⟩ else 0) Hk
  have hHk_dir_eval (a : InitialData 4 K) : eval a Hk_dir = eval (upperProf P' a 2) Hk := by
    dsimp only [Hk_dir]; rw [eval_eval₂]; change eval₂ _ _ _ = eval₂ (RingHom.id K) _ _
    refine eval₂_congr_vars (by ext; simp) fun v hv ↦ ?_
    have hw := hdir_lt v (hHk_vars hv)
    simp [hw, upperProf_of_lt P' a 2 v hw]
  have hHk_dir_ne : Hk_dir ≠ 0 := by
    intro h0
    obtain ⟨b, hb⟩ := exists_eval_ne_zero_of_ne_zero hHk_ne
    let a : InitialData 4 K := fun w ↦
      if hv : ∃ v : NonTop4, Fin.insertNth 2 true v.1 = w.1 then b (Classical.choose hv) else 0
    have hev0 := congrArg (MvPolynomial.eval a) h0
    rw [map_zero, hHk_dir_eval a] at hev0
    have heq_b : eval (upperProf P' a 2) Hk = eval b Hk := by
      refine eval_congr_vars fun v hv ↦ ?_
      have hw := hdir_lt v (hHk_vars hv)
      rw [upperProf_of_lt P' a 2 v hw]
      have hex : ∃ u : NonTop4, Fin.insertNth 2 true u.1 = (⟨Fin.insertNth 2 true v.1, hw⟩ : InitialVertex 4).1 :=
        ⟨v, rfl⟩
      dsimp only [a]; simp only [hex, ↓reduceDIte]
      have hch : Classical.choose hex = v := Subtype.ext (insertNth_bool_injective 2 true (Classical.choose_spec hex))
      rw [hch]
    exact hb (heq_b.symm.trans hev0)
  -- Pick ONE generic point `a₀` where `guard`, `c_num`, `c_den`, `Hk_dir`, and `W_{y₂}(F, G)(L_{m_idx})` all don't vanish!
  have hW_ne : rename (lowerInitSub m_idx) (pairWronskian F G (w3Sub 2)) ≠ 0 :=
    rename_lowerInitSub_ne_zero m_idx hWy2
  obtain ⟨a₀, ha₀⟩ := exists_eval_ne_zero_of_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hguard hc_num_ne) hc_den_ne) hHk_dir_ne) hW_ne)
  rw [map_mul, map_mul, map_mul, map_mul] at ha₀
  have ha₀_guard : eval a₀ guard ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha₀)))
  have ha₀_cnum : eval a₀ c_num ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha₀)))
  have ha₀_cden : eval a₀ c_den ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha₀))
  have ha₀_c : eval a₀ c_num / eval a₀ c_den ≠ 0 := div_ne_zero ha₀_cnum ha₀_cden
  have ha₀_Hk : eval (upperProf P' a₀ 2) Hk ≠ 0 := by
    rw [← hHk_dir_eval a₀]; exact right_ne_zero_of_mul (left_ne_zero_of_mul ha₀)
  have ha₀_W : eval (a₀ ∘ lowerInitSub m_idx) (pairWronskian F G (w3Sub 2)) ≠ 0 := by
    rw [← eval_rename]; exact right_ne_zero_of_mul ha₀
  -- Define the nonzero univariate polynomial `p(T) := Q.map (eval (upperProf P' a₀ 2)) ∈ K[T]`:
  let p : Polynomial K := Q.map (eval (upperProf P' a₀ 2))
  have hp_ne : p ≠ 0 := fun h0 ↦ ha₀_Hk (by
    have := congrArg (fun r : Polynomial K ↦ r.coeff k) h0
    simpa [p, Hk] using this)
  -- Define the nonzero univariate guard `q_g(T) := guard(update a₀ e_var T) ∈ K[T]`:
  let q_g : Polynomial K :=
    MvPolynomial.aeval (fun w ↦ if w = e_var then Polynomial.X else Polynomial.C (a₀ w)) guard
  have hqg_eval (t : K) : Polynomial.eval t q_g = eval (update a₀ e_var t) guard :=
    eval_aeval_update a₀ e_var t guard
  have hqg_ne : q_g ≠ 0 := fun h0 ↦ ha₀_guard (by
    have := hqg_eval (a₀ e_var); rw [h0, Polynomial.eval_zero, update_eq_self] at this; exact this.symm)
  -- For EVERY `t : K` with `q_g.eval t ≠ 0`, `z(t) := lowerZ P' id (update a₀ e_var t) m_idx` is a root of `p`:
  have hz_root (t : K) (ht : Polynomial.eval t q_g ≠ 0) :
      Polynomial.eval (lowerZ P' id (update a₀ e_var t) m_idx) p = 0 := by
    have hgt : eval (update a₀ e_var t) guard ≠ 0 := by rwa [← hqg_eval t]
    have hHt : eval (upperProf P' (update a₀ e_var t) 2) H = 0 := heq _ hgt
    have hmap_eq : Q.map (eval (upperProf P' (update a₀ e_var t) 2)) = p := by
      dsimp only [p]
      refine Polynomial.ext fun j ↦ ?_
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      refine eval_congr_vars fun v hv ↦ ?_
      have hvS : v ∈ S_sub.erase y_slot := hQ_coeff_vars j hv
      have hw := hdir_lt v hvS
      rw [upperProf_of_lt P' (update a₀ e_var t) 2 v hw, upperProf_of_lt P' a₀ 2 v hw,
        update_of_ne (hdir_ne_e v hvS hw)]
    have hzt : upperProf P' (update a₀ e_var t) 2 y_slot = lowerZ P' id (update a₀ e_var t) m_idx := by
      rw [← hup, upperProf_upSlot P' (update a₀ e_var t) hm2]
    rw [← hzt, ← hmap_eq, hQ_eval, hHt]
  -- Express `z(t)` as a non-degenerate Möbius function `c₀ * (f₀ + f₁ t) / (g₀ + g₁ t)`!
  let aL : NonTop4 → K := a₀ ∘ lowerInitSub m_idx
  let f₀ : K := eval aL (evalZeroVar (w3Sub 2) F)
  let f₁ : K := eval aL (pderiv (w3Sub 2) F)
  let g₀ : K := eval aL (evalZeroVar (w3Sub 2) G)
  let g₁ : K := eval aL (pderiv (w3Sub 2) G)
  let c₀ : K := eval a₀ c_num / eval a₀ c_den
  have hdet_ne : f₁ * g₀ - f₀ * g₁ ≠ 0 := by
    have hW_eq : eval aL (pairWronskian F G (w3Sub 2)) = f₁ * g₀ - f₀ * g₁ := by
      rw [pairWronskian_eq_pderiv_evalZeroVar (hF (w3Sub 2)) (hG (w3Sub 2)), map_sub, map_mul, map_mul]
    intro h0; apply ha₀_W; dsimp only [aL] at hW_eq; rw [hW_eq]; exact h0
  have hFG_t (t : K) :
      eval ((update a₀ e_var t) ∘ lowerInitSub m_idx) F = f₀ + f₁ * t ∧
      eval ((update a₀ e_var t) ∘ lowerInitSub m_idx) G = g₀ + g₁ * t := by
    have hcomp : (update a₀ e_var t) ∘ lowerInitSub m_idx = update aL (w3Sub 2) t :=
      comp_update_lowerInitSub_eq m_idx e_var (w3Sub 2) he_slot.symm a₀ t
    rw [hcomp]
    constructor
    · conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hF (w3Sub 2))]
      rw [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hF (w3Sub 2))),
        eval_update_of_notMem_vars (notMem_vars_evalZeroVar (w3Sub 2) F)]
      dsimp only [f₀, f₁]; ring
    · conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hG (w3Sub 2))]
      rw [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hG (w3Sub 2))),
        eval_update_of_notMem_vars (notMem_vars_evalZeroVar (w3Sub 2) G)]
      dsimp only [g₀, g₁]; ring
  have hz_eq_t (t : K) (ht : Polynomial.eval t q_g ≠ 0) :
      lowerZ P' id (update a₀ e_var t) m_idx = c₀ * (f₀ + f₁ * t) / (g₀ + g₁ * t) ∧
      g₀ + g₁ * t ≠ 0 := by
    have hgt : eval (update a₀ e_var t) guard ≠ 0 := by rwa [← hqg_eval t]
    have hcn : eval (update a₀ e_var t) c_num = eval a₀ c_num := eval_update_of_notMem_vars hc_num_not_e a₀ t
    have hcd : eval (update a₀ e_var t) c_den = eval a₀ c_den := eval_update_of_notMem_vars hc_den_not_e a₀ t
    have hAt : eval (update a₀ e_var t) (rename (lowerInitSub m_idx) (topASub P')) ≠ 0 := by
      rw [eval_rename]; exact hguard_A _ hgt
    have hGt : eval ((update a₀ e_var t) ∘ lowerInitSub m_idx) G ≠ 0 := hguard_G _ hgt
    obtain ⟨hFt, hGt_eq⟩ := hFG_t t
    refine ⟨?_, hGt_eq ▸ hGt⟩
    rw [hZ_eq _ hAt hGt (hcn ▸ ha₀_cnum) (hcd ▸ ha₀_cden), hcn, hcd, hFt, hGt_eq]
  -- `z` maps the infinite set `{t : K | t ∉ q_g.roots.toFinset}` injectively into the finite set `p.roots.toFinset`!
  classical
  let S_good : Set K := {t : K | t ∉ q_g.roots.toFinset}
  have hS_inf : S_good.Infinite := (Finset.finite_toSet q_g.roots.toFinset).infinite_compl
  have hmaps : Set.MapsTo (fun t ↦ lowerZ P' id (update a₀ e_var t) m_idx) S_good (p.roots.toFinset : Set K) := by
    intro t ht
    have hqg_t : Polynomial.eval t q_g ≠ 0 := fun h0 ↦
      ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqg_ne).mpr h0))
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr (hz_root t hqg_t))
  have hinj : Set.InjOn (fun t ↦ lowerZ P' id (update a₀ e_var t) m_idx) S_good := by
    intro t₁ ht₁ t₂ ht₂ heqz
    have hqg1 : Polynomial.eval t₁ q_g ≠ 0 := fun h0 ↦
      ht₁ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqg_ne).mpr h0))
    have hqg2 : Polynomial.eval t₂ q_g ≠ 0 := fun h0 ↦
      ht₂ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqg_ne).mpr h0))
    obtain ⟨hz1, hg1⟩ := hz_eq_t t₁ hqg1
    obtain ⟨hz2, hg2⟩ := hz_eq_t t₂ hqg2
    dsimp only at heqz; rw [hz1, hz2] at heqz
    have hcross : c₀ * (f₀ + f₁ * t₁) * (g₀ + g₁ * t₂) = c₀ * (f₀ + f₁ * t₂) * (g₀ + g₁ * t₁) := by
      have := (div_eq_div_iff hg1 hg2).mp heqz; linear_combination this
    have hfac : c₀ * (f₁ * g₀ - f₀ * g₁) * (t₁ - t₂) = 0 := by linear_combination hcross
    have hsub0 : t₁ - t₂ = 0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero ha₀_c hdet_ne)
    exact sub_eq_zero.mp hsub0
  exact (hS_inf.image hinj).not_finite ((Finset.finite_toSet p.roots.toFinset).subset (hmaps.image_subset))

/-! ## 3. 4-Variable Multiaffine Expansion, Unified 14-Monomial Pairing & `s1Collapse4` Kills -/

/-- Select either `pderiv v Q` (`true`) or `evalZeroVar v Q` (`false`). -/
def bitOp (v : NonTop4) (b : Bool) (Q : MvPolynomial NonTop4 K) : MvPolynomial NonTop4 K :=
  if b then pderiv v Q else evalZeroVar v Q

theorem bitOp_deg {v : NonTop4} (b : Bool) {Q : MvPolynomial NonTop4 K} (hQ : ∀ w, Q.degreeOf w ≤ 1) :
    ∀ w, (bitOp v b Q).degreeOf w ≤ 1 := by
  cases b
  · exact deg_le_one_ez hQ v
  · exact deg_le_one_pd hQ v

theorem bitOp_notMem_self {v : NonTop4} (b : Bool) {Q : MvPolynomial NonTop4 K} (hQv : Q.degreeOf v ≤ 1) :
    v ∉ (bitOp v b Q).vars := by
  cases b
  · exact notMem_vars_evalZeroVar v Q
  · exact notMem_vars_pderiv_of_degreeOf_le_one hQv

theorem bitOp_notMem_of_notMem {v u : NonTop4} (b : Bool) {Q : MvPolynomial NonTop4 K} (hQu : u ∉ Q.vars) :
    u ∉ (bitOp v b Q).vars := by
  cases b
  · exact notMem_vars_ez_of_notMem Q v u hQu
  · exact notMem_vars_pd_of_notMem Q v u hQu

theorem eq_sum_bitOp [Infinite K] {v : NonTop4} {Q : MvPolynomial NonTop4 K} (hQv : Q.degreeOf v ≤ 1) :
    Q = ∑ b : Bool, (if b then X v else 1) * bitOp v b Q := by
  rw [Fintype.sum_bool]
  simp only [bitOp, ↓reduceIte, Bool.false_eq_true, one_mul]
  exact eq_X_mul_pderiv_add_evalZeroVar hQv

/-- Coefficient of `v₁^{b1} v₂^{b2} v₃^{b3} v₄^{b4}` in a multiaffine polynomial `Q`. -/
def coeff4 (v₁ v₂ v₃ v₄ : NonTop4) (Q : MvPolynomial NonTop4 K)
    (b1 b2 b3 b4 : Bool) : MvPolynomial NonTop4 K :=
  bitOp v₄ b4 (bitOp v₃ b3 (bitOp v₂ b2 (bitOp v₁ b1 Q)))

theorem coeff4_deg (v₁ v₂ v₃ v₄ : NonTop4) {Q : MvPolynomial NonTop4 K} (hQ : ∀ w, Q.degreeOf w ≤ 1)
    (b1 b2 b3 b4 : Bool) :
    ∀ w, (coeff4 v₁ v₂ v₃ v₄ Q b1 b2 b3 b4).degreeOf w ≤ 1 :=
  bitOp_deg (v := v₄) b4 (bitOp_deg (v := v₃) b3 (bitOp_deg (v := v₂) b2 (bitOp_deg (v := v₁) b1 hQ)))

theorem coeff4_vars_subset (v₁ v₂ v₃ v₄ : NonTop4) {S : Finset NonTop4}
    {Q : MvPolynomial NonTop4 K} (hQ : ∀ w, Q.degreeOf w ≤ 1) (hQS : Q.vars ⊆ S)
    (b1 b2 b3 b4 : Bool) :
    (coeff4 v₁ v₂ v₃ v₄ Q b1 b2 b3 b4).vars ⊆ (((S.erase v₁).erase v₂).erase v₃).erase v₄ := by
  have h1d := bitOp_deg (v := v₁) b1 hQ
  have h2d := bitOp_deg (v := v₂) b2 h1d
  have h3d := bitOp_deg (v := v₃) b3 h2d
  intro w hw
  have hne4 : w ≠ v₄ := fun h ↦ bitOp_notMem_self b4 (h3d v₄) (h ▸ hw)
  have hne3 : w ≠ v₃ := fun h ↦ bitOp_notMem_of_notMem b4 (bitOp_notMem_self b3 (h2d v₃)) (h ▸ hw)
  have hne2 : w ≠ v₂ := fun h ↦
    bitOp_notMem_of_notMem b4 (bitOp_notMem_of_notMem b3 (bitOp_notMem_self b2 (h1d v₂))) (h ▸ hw)
  have hne1 : w ≠ v₁ := fun h ↦
    bitOp_notMem_of_notMem b4 (bitOp_notMem_of_notMem b3 (bitOp_notMem_of_notMem b2 (bitOp_notMem_self b1 (hQ v₁)))) (h ▸ hw)
  have hwS : w ∈ S := by
    by_contra hnot
    exact bitOp_notMem_of_notMem b4 (bitOp_notMem_of_notMem b3
      (bitOp_notMem_of_notMem b2 (bitOp_notMem_of_notMem b1 (fun hm ↦ hnot (hQS hm))))) hw
  simp [Finset.mem_erase, hne4, hne3, hne2, hne1, hwS]

theorem eq_sum_coeff4 [Infinite K] (v₁ v₂ v₃ v₄ : NonTop4) {Q : MvPolynomial NonTop4 K} (hQ : ∀ w, Q.degreeOf w ≤ 1) :
    Q = ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool,
      (if b1 then X v₁ else 1) * (if b2 then X v₂ else 1) *
      (if b3 then X v₃ else 1) * (if b4 then X v₄ else 1) *
      coeff4 v₁ v₂ v₃ v₄ Q b1 b2 b3 b4 := by
  conv_lhs => rw [eq_sum_bitOp (hQ v₁)]
  refine Finset.sum_congr rfl fun b1 _ ↦ ?_
  have h1d := bitOp_deg (v := v₁) b1 hQ
  conv_lhs => rw [eq_sum_bitOp (h1d v₂), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b2 _ ↦ ?_
  have h2d := bitOp_deg (v := v₂) b2 h1d
  conv_lhs => rw [eq_sum_bitOp (h2d v₃), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b3 _ ↦ ?_
  have h3d := bitOp_deg (v := v₃) b3 h2d
  conv_lhs => rw [eq_sum_bitOp (h3d v₄), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b4 _ ↦ ?_
  unfold coeff4; ring

/-- Exponent triple `(deg_s, deg_t, deg_u)` of `u * s^{b1} t^{b2} u^{b3} (-s t r / u)^{b4}`
in `K[s, t, u]`: 14 unique singletons + the single collision `(1,1,0,0) ↔ (0,0,1,1) ↦ (1,1,1)`! -/
private def exp14 (b1 b2 b3 b4 : Bool) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ match i with
    | 0 => (if b1 then 1 else 0) + (if b4 then 1 else 0)
    | 1 => (if b2 then 1 else 0) + (if b4 then 1 else 0)
    | 2 => (if b3 then 1 else 0) + (if b4 then 0 else 1)

private theorem exp14_eq_iff (b1 b2 b3 b4 c1 c2 c3 c4 : Bool) :
    exp14 b1 b2 b3 b4 = exp14 c1 c2 c3 c4 ↔
      (b1 = c1 ∧ b2 = c2 ∧ b3 = c3 ∧ b4 = c4) ∨
      (b1 = true ∧ b2 = true ∧ b3 = false ∧ b4 = false ∧
       c1 = false ∧ c2 = false ∧ c3 = true ∧ c4 = true) ∨
      (b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = true ∧
       c1 = true ∧ c2 = true ∧ c3 = false ∧ c4 = false) := by
  have heq : exp14 b1 b2 b3 b4 = exp14 c1 c2 c3 c4 ↔
      ∀ i : Fin 3, exp14 b1 b2 b3 b4 i = exp14 c1 c2 c3 c4 i := by
    constructor
    · intro h i; rw [h]
    · intro h; exact Finsupp.ext h
  rw [heq]
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;>
    simp [exp14, Fin.forall_fin_succ]

/-- **Pure 3-variable 14-monomial pairing lemma** over ANY infinite field `K` (arbitrary characteristic):
if `∑_{b ∈ {0,1}⁴} s^{b1} t^{b2} u^{b3} (-s t r / u)^{b4} h(b) = 0` on a nonempty Zariski-open subset
`{eval (s, t, u) G_stu ≠ 0 ∧ u ≠ 0}`, then:
1. All 14 non-pairing coefficients `h(b)` vanish (`(b1,b2,b3,b4) ∉ {(1,1,0,0), (0,0,1,1)}`), and
2. `h(1,1,0,0) = r * h(0,0,1,1)`. -/
theorem poly14_vanish [Infinite K] {r : K} (hr : r ≠ 0) (h : Bool → Bool → Bool → Bool → K)
    {G_stu : MvPolynomial (Fin 3) K} (hGne : G_stu ≠ 0)
    (heq : ∀ (s t u : K), eval (fun i : Fin 3 ↦ match i with | 0 => s | 1 => t | 2 => u) G_stu ≠ 0 →
      u ≠ 0 →
      (∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool,
        (if b1 then s else 1) * (if b2 then t else 1) *
        (if b3 then u else 1) * (if b4 then -s * t * r / u else 1) * h b1 b2 b3 b4) = 0) :
    (∀ b1 b2 b3 b4 : Bool,
      ¬(b1 = true ∧ b2 = true ∧ b3 = false ∧ b4 = false) →
      ¬(b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = true) →
      h b1 b2 b3 b4 = 0) ∧
    h true true false false = r * h false false true true := by
  let P3 : MvPolynomial (Fin 3) K :=
    ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool,
      monomial (exp14 b1 b2 b3 b4) ((if b4 then -r else 1) * h b1 b2 b3 b4)
  have hP3_zero : P3 = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hGne (X_ne_zero (2 : Fin 3))) fun x hx ↦ ?_
    rw [map_mul] at hx
    have hGx : eval x G_stu ≠ 0 := left_ne_zero_of_mul hx
    have hx2 : x 2 ≠ 0 := by simpa [eval_X] using right_ne_zero_of_mul hx
    have hx_eq : (fun i : Fin 3 ↦ match i with | 0 => x 0 | 1 => x 1 | 2 => x 2) = x := by
      ext i; fin_cases i <;> rfl
    have hmain := heq (x 0) (x 1) (x 2) (hx_eq.symm ▸ hGx) hx2
    have hmul : eval x P3 = x 2 *
        (∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool,
          (if b1 then x 0 else 1) * (if b2 then x 1 else 1) *
          (if b3 then x 2 else 1) * (if b4 then -x 0 * x 1 * r / x 2 else 1) * h b1 b2 b3 b4) := by
      dsimp only [P3]
      simp only [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b1 _ ↦ Finset.sum_congr rfl fun b2 _ ↦
        Finset.sum_congr rfl fun b3 _ ↦ Finset.sum_congr rfl fun b4 _ ↦ ?_
      rw [eval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fin.prod_univ_three]
      cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
        simp [exp14] <;> field_simp [hx2] <;> ring
    rw [hmul, hmain, mul_zero]
  have hcoeff_sum (m : Fin 3 →₀ ℕ) :
      (∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool,
        if exp14 b1 b2 b3 b4 = m then (if b4 then -r else 1) * h b1 b2 b3 b4 else 0) = 0 := by
    have h0 := congrArg (fun p : MvPolynomial (Fin 3) K ↦ p.coeff m) hP3_zero
    dsimp only [P3] at h0
    simp only [coeff_sum, coeff_monomial, map_zero] at h0
    exact h0
  constructor
  · intro c1 c2 c3 c4 hne1 hne2
    have hm := hcoeff_sum (exp14 c1 c2 c3 c4)
    simp only [exp14_eq_iff, Fintype.sum_bool] at hm
    have hterm : (if c4 then -r else 1) * h c1 c2 c3 c4 = 0 := by
      cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;>
        first
        | exact absurd ⟨rfl, rfl, rfl, rfl⟩ hne1
        | exact absurd ⟨rfl, rfl, rfl, rfl⟩ hne2
        | simpa using hm
    cases c4
    · simpa using hterm
    · simp only [↓reduceIte] at hterm
      exact (mul_eq_zero.mp hterm).resolve_left (neg_ne_zero.mpr hr)
  · have hm := hcoeff_sum (exp14 true true false false)
    simp only [exp14_eq_iff, Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false,
      and_self, and_false, false_and, or_self, or_false, false_or, ↓reduceIte,
      one_mul, zero_add, add_zero] at hm
    linear_combination hm

/-- Helper: `lowerZ P' id (update a e t) m = lowerZ P' id a m` whenever `e.1 m = true`
(since every vertex of `lowerInitSub m` has bit `m = false`). -/
theorem lowerZ_update_of_bit_true [Infinite K] {P' : MvPolynomial (Vertex 4) K}
    (hMA' : IsMultiAffine P') {m : Fin 5} {e : InitialVertex 4} (he : e.1 m = true)
    (a : InitialData 4 K) (t : K) :
    lowerZ P' id (update a e t) m = lowerZ P' id a m := by
  have hcomp : update a e t ∘ lowerInitSub m = a ∘ lowerInitSub m := by
    ext v; dsimp only [Function.comp]
    have hne : lowerInitSub m v ≠ e := fun h ↦ by
      have hbit := congrArg (fun w : InitialVertex 4 ↦ w.1 m) h
      simp only [lowerInitSub, lowerInit, Fin.insertNth_apply_same (α := fun _ ↦ Bool), he] at hbit
      exact Bool.false_ne_true hbit
    exact update_of_ne hne t a
  rw [lowerZ_id_eq hMA', lowerZ_id_eq hMA', hcomp]

/-- Helper: `upperProf P' (update a e t) r v = upperProf P' a r v` when `e` does not hit
`v`'s direct vertex (if weight < 4) and has bit `missCoord = true` (if weight ≥ 4). -/
theorem upperProf_update_of_avoid [Infinite K] {P' : MvPolynomial (Vertex 4) K}
    (hMA' : IsMultiAffine P') {r : Fin 5} {e : InitialVertex 4} {v : NonTop4}
    (hdir : ∀ hw : Cube.weight (Fin.insertNth r true v.1) < 4,
      (⟨Fin.insertNth r true v.1, hw⟩ : InitialVertex 4) ≠ e)
    (hsol : ¬Cube.weight (Fin.insertNth r true v.1) < 4 →
      e.1 (missCoord (Fin.insertNth r true v.1)) = true)
    (a : InitialData 4 K) (t : K) :
    upperProf P' (update a e t) r v = upperProf P' a r v := by
  by_cases hw : Cube.weight (Fin.insertNth r true v.1) < 4
  · rw [upperProf_of_lt P' (update a e t) r v hw, upperProf_of_lt P' a r v hw, update_of_ne (hdir hw)]
  · obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt r v hw
    rw [heq, upperProf_upSlot P' (update a e t) hne, upperProf_upSlot P' a hne]
    exact lowerZ_update_of_bit_true hMA' (hsol hw) a t

/-- **Unified 14-Monomial Pairing Support Theorem** (covers ALL FOUR of `(D₂₃)`, `(D₂₄)`,
`(D₂₃^mB)`, `(D₂₄^mB)` from Lemma 7.1 and §7.2.3!):
shows `F` is supported solely on `{v₁ v₂, v₃ v₄}` over `K[S_base]`! -/
theorem pairing14_support_eq [Infinite K] {P' : MvPolynomial (Vertex 4) K}
    {F G : MvPolynomial NonTop4 K} (hF : ∀ v, F.degreeOf v ≤ 1) (hG : ∀ v, G.degreeOf v ≤ 1)
    (hFS : F.vars ⊆ S12) (hGS : G.vars ⊆ S12)
    (hW_all : ∀ v ∈ S12, pairWronskian F G v ≠ 0)
    (r_face : Fin 5) (S_base : Finset NonTop4) (v₁ v₂ v₃ v₄ : NonTop4)
    (sV tV uV e_move : InitialVertex 4)
    (hv1_S12 : v₁ ∈ S12) (hv1_not_base : v₁ ∉ S_base)
    (hS_sub : (((S12.erase v₁).erase v₂).erase v₃).erase v₄ ⊆ S_base)
    (he_slot : lowerInitSub r_face (w3Sub 2) = e_move)
    {guard : MvPolynomial (InitialVertex 4) K} (hguard : guard ≠ 0)
    (hcross : ∀ a : InitialData 4 K, eval a guard ≠ 0 →
      eval (upperProf P' a 2) F * eval (upperProf P' a r_face) G =
        eval (upperProf P' a r_face) F * eval (upperProf P' a 2) G)
    (hG_Ur_ne : ∀ a : InitialData 4 K, eval a guard ≠ 0 → eval (upperProf P' a r_face) G ≠ 0)
    (hF_Lr_ne : ∀ a : InitialData 4 K, eval a guard ≠ 0 → eval (a ∘ lowerInitSub r_face) F ≠ 0)
    (hG_Lr_ne : ∀ a : InitialData 4 K, eval a guard ≠ 0 → eval (a ∘ lowerInitSub r_face) G ≠ 0)
    (hU_r_indep_stu : ∀ (a : InitialData 4 K) (s t u : K) (v : NonTop4), v ∈ S12 →
      upperProf P' (update (update (update a sV s) tV t) uV u) r_face v = upperProf P' a r_face v)
    (hL_r_indep_stu : ∀ (a : InitialData 4 K) (s t u : K) (v : NonTop4), v ∈ S12 →
      (update (update (update a sV s) tV t) uV u ∘ lowerInitSub r_face) v = (a ∘ lowerInitSub r_face) v)
    (hU2_base_indep_stu : ∀ (a : InitialData 4 K) (s t u : K) (v : NonTop4), v ∈ S_base →
      upperProf P' (update (update (update a sV s) tV t) uV u) 2 v = upperProf P' a 2 v)
    (hU2_base_indep_e : ∀ (a : InitialData 4 K) (t : K) (v : NonTop4), v ∈ S_base →
      upperProf P' (update a e_move t) 2 v = upperProf P' a 2 v)
    (hU2_v1234 : ∀ (a : InitialData 4 K) (s t u : K), u ≠ 0 →
      eval (a ∘ lowerInitSub r_face) G ≠ 0 →
      upperProf P' (update (update (update a sV s) tV t) uV u) 2 v₁ = s ∧
      upperProf P' (update (update (update a sV s) tV t) uV u) 2 v₂ = t ∧
      upperProf P' (update (update (update a sV s) tV t) uV u) 2 v₃ = u ∧
      upperProf P' (update (update (update a sV s) tV t) uV u) 2 v₄ =
        -s * t * (eval (a ∘ lowerInitSub r_face) F / eval (a ∘ lowerInitSub r_face) G) / u)
    (hzd : ∀ (g_extra : MvPolynomial (InitialVertex 4) K), g_extra ≠ 0 →
      ∀ H : MvPolynomial NonTop4 K, H.vars ⊆ S_base →
      (∀ a : InitialData 4 K, eval a (guard * g_extra) ≠ 0 → eval (upperProf P' a 2) H = 0) → H = 0) :
    F = X v₁ * X v₂ * coeff4 v₁ v₂ v₃ v₄ F true true false false +
        X v₃ * X v₄ * coeff4 v₁ v₂ v₃ v₄ F false false true true := by
  have hzd1 (H : MvPolynomial NonTop4 K) (hHS : H.vars ⊆ S_base)
      (heq : ∀ a : InitialData 4 K, eval a guard ≠ 0 → eval (upperProf P' a 2) H = 0) : H = 0 :=
    hzd 1 one_ne_zero H hHS fun a ha ↦ heq a (by simpa using ha)
  let Fc := coeff4 v₁ v₂ v₃ v₄ F
  let Gc := coeff4 v₁ v₂ v₃ v₄ G
  have hFc_vars (b1 b2 b3 b4 : Bool) : (Fc b1 b2 b3 b4).vars ⊆ S_base :=
    (coeff4_vars_subset v₁ v₂ v₃ v₄ hF hFS b1 b2 b3 b4).trans hS_sub
  have hGc_vars (b1 b2 b3 b4 : Bool) : (Gc b1 b2 b3 b4).vars ⊆ S_base :=
    (coeff4_vars_subset v₁ v₂ v₃ v₄ hG hGS b1 b2 b3 b4).trans hS_sub
  -- Step 1: At EVERY `a₀` with `eval a₀ guard ≠ 0`, sweep `(s, t, u)` at `(sV, tV, uV)` via `poly14_vanish`!
  have hpoint (a₀ : InitialData 4 K) (ha₀ : eval a₀ guard ≠ 0) :
      (∀ b1 b2 b3 b4 : Bool,
        ¬(b1 = true ∧ b2 = true ∧ b3 = false ∧ b4 = false) →
        ¬(b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = true) →
        eval (upperProf P' a₀ r_face) G * eval (upperProf P' a₀ 2) (Fc b1 b2 b3 b4) =
          eval (upperProf P' a₀ r_face) F * eval (upperProf P' a₀ 2) (Gc b1 b2 b3 b4)) ∧
      eval (a₀ ∘ lowerInitSub r_face) G *
        (eval (upperProf P' a₀ r_face) G * eval (upperProf P' a₀ 2) (Fc true true false false) -
         eval (upperProf P' a₀ r_face) F * eval (upperProf P' a₀ 2) (Gc true true false false)) =
      eval (a₀ ∘ lowerInitSub r_face) F *
        (eval (upperProf P' a₀ r_face) G * eval (upperProf P' a₀ 2) (Fc false false true true) -
         eval (upperProf P' a₀ r_face) F * eval (upperProf P' a₀ 2) (Gc false false true true)) := by
    let FL := eval (a₀ ∘ lowerInitSub r_face) F
    let G_L := eval (a₀ ∘ lowerInitSub r_face) G
    have hFL_ne : FL ≠ 0 := hF_Lr_ne a₀ ha₀
    have hGL_ne : G_L ≠ 0 := hG_Lr_ne a₀ ha₀
    let r_val : K := FL / G_L
    have hr_ne : r_val ≠ 0 := div_ne_zero hFL_ne hGL_ne
    let h_fn : Bool → Bool → Bool → Bool → K := fun b1 b2 b3 b4 ↦
      eval (upperProf P' a₀ r_face) G * eval (upperProf P' a₀ 2) (Fc b1 b2 b3 b4) -
      eval (upperProf P' a₀ r_face) F * eval (upperProf P' a₀ 2) (Gc b1 b2 b3 b4)
    -- Construct the 3-variable polynomial `G_stu(s, t, u) := guard(update (update (update a₀ sV s) tV t) uV u)`:
    let G_stu : MvPolynomial (Fin 3) K :=
      eval₂ C (fun w : InitialVertex 4 ↦
        if w = uV then X 2 else if w = tV then X 1 else if w = sV then X 0 else C (a₀ w)) guard
    have hGstu_eval (s t u : K) :
        eval (fun i : Fin 3 ↦ match i with | 0 => s | 1 => t | 2 => u) G_stu =
          eval (update (update (update a₀ sV s) tV t) uV u) guard := by
      dsimp only [G_stu]; rw [eval_eval₂]; change eval₂ _ _ _ = eval₂ (RingHom.id K) _ _
      refine eval₂_congr_vars (by ext c; simp) fun w _ ↦ ?_
      by_cases hu : w = uV
      · subst hu; simp
      · by_cases ht : w = tV
        · subst ht; simp [hu]
        · by_cases hs : w = sV
          · subst hs; simp [hu, ht]
          · simp [hu, ht, hs]
    have hGstu_ne : G_stu ≠ 0 := fun h0 ↦ ha₀ (by
      have h1 := hGstu_eval (a₀ sV) (a₀ tV) (a₀ uV)
      rw [h0, map_zero, update_eq_self, update_eq_self, update_eq_self] at h1
      exact h1.symm)
    have hvan := poly14_vanish hr_ne h_fn hGstu_ne fun s t u hGstu hu ↦ by
      have hg_stu : eval (update (update (update a₀ sV s) tV t) uV u) guard ≠ 0 := by
        rwa [← hGstu_eval s t u]
      have hcr := hcross _ hg_stu
      have hUr_F : eval (upperProf P' (update (update (update a₀ sV s) tV t) uV u) r_face) F =
          eval (upperProf P' a₀ r_face) F :=
        eval_congr_vars fun v hv ↦ hU_r_indep_stu a₀ s t u v (hFS hv)
      have hUr_G : eval (upperProf P' (update (update (update a₀ sV s) tV t) uV u) r_face) G =
          eval (upperProf P' a₀ r_face) G :=
        eval_congr_vars fun v hv ↦ hU_r_indep_stu a₀ s t u v (hGS hv)
      obtain ⟨hv1, hv2, hv3, hv4⟩ := hU2_v1234 a₀ s t u hu hGL_ne
      have hU2_F : eval (upperProf P' (update (update (update a₀ sV s) tV t) uV u) 2) F =
          ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool,
            (if b1 then s else 1) * (if b2 then t else 1) *
            (if b3 then u else 1) * (if b4 then -s * t * r_val / u else 1) *
            eval (upperProf P' a₀ 2) (Fc b1 b2 b3 b4) := by
        conv_lhs => rw [eq_sum_coeff4 v₁ v₂ v₃ v₄ hF]
        simp only [map_sum, map_mul]
        refine Finset.sum_congr rfl fun b1 _ ↦ Finset.sum_congr rfl fun b2 _ ↦
          Finset.sum_congr rfl fun b3 _ ↦ Finset.sum_congr rfl fun b4 _ ↦ ?_
        have hce : eval (upperProf P' (update (update (update a₀ sV s) tV t) uV u) 2) (Fc b1 b2 b3 b4) =
            eval (upperProf P' a₀ 2) (Fc b1 b2 b3 b4) :=
          eval_congr_vars fun v hv ↦ hU2_base_indep_stu a₀ s t u v (hFc_vars b1 b2 b3 b4 hv)
        rw [hce]
        cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
          simp [hv1, hv2, hv3, hv4, r_val, FL, G_L]
      have hU2_G : eval (upperProf P' (update (update (update a₀ sV s) tV t) uV u) 2) G =
          ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool,
            (if b1 then s else 1) * (if b2 then t else 1) *
            (if b3 then u else 1) * (if b4 then -s * t * r_val / u else 1) *
            eval (upperProf P' a₀ 2) (Gc b1 b2 b3 b4) := by
        conv_lhs => rw [eq_sum_coeff4 v₁ v₂ v₃ v₄ hG]
        simp only [map_sum, map_mul]
        refine Finset.sum_congr rfl fun b1 _ ↦ Finset.sum_congr rfl fun b2 _ ↦
          Finset.sum_congr rfl fun b3 _ ↦ Finset.sum_congr rfl fun b4 _ ↦ ?_
        have hce : eval (upperProf P' (update (update (update a₀ sV s) tV t) uV u) 2) (Gc b1 b2 b3 b4) =
            eval (upperProf P' a₀ 2) (Gc b1 b2 b3 b4) :=
          eval_congr_vars fun v hv ↦ hU2_base_indep_stu a₀ s t u v (hGc_vars b1 b2 b3 b4 hv)
        rw [hce]
        cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
          simp [hv1, hv2, hv3, hv4, r_val, FL, G_L]
      have hdiff : eval (upperProf P' a₀ r_face) G * eval (upperProf P' (update (update (update a₀ sV s) tV t) uV u) 2) F -
          eval (upperProf P' a₀ r_face) F * eval (upperProf P' (update (update (update a₀ sV s) tV t) uV u) 2) G = 0 := by
        rw [← hUr_F, ← hUr_G]; linear_combination hcr
      rw [hU2_F, hU2_G, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib] at hdiff
      refine Eq.trans ?_ hdiff
      refine Finset.sum_congr rfl fun b1 _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b2 _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b3 _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b4 _ ↦ ?_
      dsimp only [h_fn]; ring
    refine ⟨fun b1 b2 b3 b4 h1 h2 ↦ sub_eq_zero.mp (hvan.1 b1 b2 b3 b4 h1 h2), ?_⟩
    have hpair := hvan.2
    dsimp only [h_fn, r_val, FL, G_L] at hpair
    have := congrArg (fun z : K ↦ G_L * z) hpair
    dsimp only [G_L] at this
    rw [← mul_assoc, mul_div_cancel₀ _ hGL_ne] at this
    linear_combination this
  -- Step 2: Rule out `Gc b1 b2 b3 b4 ≠ 0` for any non-pairing `(b1, b2, b3, b4)`!
  have hGc_zero (b1 b2 b3 b4 : Bool)
      (hne1 : ¬(b1 = true ∧ b2 = true ∧ b3 = false ∧ b4 = false))
      (hne2 : ¬(b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = true)) :
      Gc b1 b2 b3 b4 = 0 := by
    by_contra hGI_ne
    let FI := Fc b1 b2 b3 b4
    let GI := Gc b1 b2 b3 b4
    have hvars_det (p q : MvPolynomial NonTop4 K) (hp : p.vars ⊆ S_base) (hq : q.vars ⊆ S_base) :
        (p * GI - FI * q).vars ⊆ S_base := fun v hv ↦ by
      rcases Finset.mem_union.mp (vars_sub_subset _ hv) with h1 | h2
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h3 | h4
        · exact hp h3
        · exact hGc_vars b1 b2 b3 b4 h4
      · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h3 | h4
        · exact hFc_vars b1 b2 b3 b4 h3
        · exact hq h4
    -- For all 14 non-pairing `J`: `Fc J * GI = FI * Gc J` via Zariski density of `U₂` on `S_base`!
    have hdet_nonpair (c1 c2 c3 c4 : Bool)
        (hc1 : ¬(c1 = true ∧ c2 = true ∧ c3 = false ∧ c4 = false))
        (hc2 : ¬(c1 = false ∧ c2 = false ∧ c3 = true ∧ c4 = true)) :
        Fc c1 c2 c3 c4 * GI = FI * Gc c1 c2 c3 c4 := by
      refine sub_eq_zero.mp (hzd1 _ (hvars_det _ _ (hFc_vars c1 c2 c3 c4) (hGc_vars c1 c2 c3 c4)) fun a ha ↦ ?_)
      have hI := (hpoint a ha).1 b1 b2 b3 b4 hne1 hne2
      have hJ := (hpoint a ha).1 c1 c2 c3 c4 hc1 hc2
      have hGUr := hG_Ur_ne a ha
      have hmul : eval (upperProf P' a r_face) G * eval (upperProf P' a 2) (Fc c1 c2 c3 c4 * GI - FI * Gc c1 c2 c3 c4) = 0 := by
        simp only [map_sub, map_mul]; dsimp only [FI, GI]
        linear_combination eval (upperProf P' a 2) GI * hJ - eval (upperProf P' a 2) (Gc c1 c2 c3 c4) * hI
      exact (mul_eq_zero.mp hmul).resolve_left hGUr
    -- Pairing relation multiplied by `GI(U₂)`:
    let D11 := Fc true true false false * GI - FI * Gc true true false false
    let D00 := Fc false false true true * GI - FI * Gc false false true true
    have hD_rel (a : InitialData 4 K) (ha : eval a guard ≠ 0) :
        eval (a ∘ lowerInitSub r_face) G * eval (upperProf P' a 2) D11 =
          eval (a ∘ lowerInitSub r_face) F * eval (upperProf P' a 2) D00 := by
      have hI := (hpoint a ha).1 b1 b2 b3 b4 hne1 hne2
      have hP := (hpoint a ha).2
      have hGUr := hG_Ur_ne a ha
      have hmul : eval (upperProf P' a r_face) G *
          (eval (a ∘ lowerInitSub r_face) G * eval (upperProf P' a 2) D11 -
           eval (a ∘ lowerInitSub r_face) F * eval (upperProf P' a 2) D00) = 0 := by
        dsimp only [D11, D00, FI, GI]; simp only [map_sub, map_mul]
        linear_combination eval (upperProf P' a 2) GI * hP +
          (eval (a ∘ lowerInitSub r_face) F * eval (upperProf P' a 2) (Gc false false true true) -
           eval (a ∘ lowerInitSub r_face) G * eval (upperProf P' a 2) (Gc true true false false)) * hI
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hGUr)
    by_cases hD00 : D00 = 0
    · -- Subcase 1: `D00 = 0` → `D11 = 0` → `F * GI = FI * G` → `pairWronskian F G v₁ = 0`, contradiction!
      have hD11 : D11 = 0 := hzd1 D11 (hvars_det _ _ (hFc_vars true true false false) (hGc_vars true true false false)) fun a ha ↦ by
        have h1 := hD_rel a ha
        rw [hD00, map_zero, mul_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left (hG_Lr_ne a ha)
      have hFG_mul : F * GI = FI * G := by
        conv_lhs => rw [eq_sum_coeff4 v₁ v₂ v₃ v₄ hF, Finset.sum_mul]
        conv_rhs => rw [eq_sum_coeff4 v₁ v₂ v₃ v₄ hG, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c1 _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun c2 _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun c3 _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun c4 _ ↦ ?_
        have hJ : Fc c1 c2 c3 c4 * GI = FI * Gc c1 c2 c3 c4 := by
          by_cases hc1 : c1 = true ∧ c2 = true ∧ c3 = false ∧ c4 = false
          · obtain ⟨rfl, rfl, rfl, rfl⟩ := hc1; exact sub_eq_zero.mp hD11
          · by_cases hc2 : c1 = false ∧ c2 = false ∧ c3 = true ∧ c4 = true
            · obtain ⟨rfl, rfl, rfl, rfl⟩ := hc2; exact sub_eq_zero.mp hD00
            · exact hdet_nonpair c1 c2 c3 c4 hc1 hc2
        dsimp only [Fc, Gc] at hJ
        linear_combination ((if c1 then X v₁ else 1) * (if c2 then X v₂ else 1) *
          (if c3 then X v₃ else 1) * (if c4 then X v₄ else 1)) * hJ
      have hpd := congrArg (pderiv v₁) hFG_mul
      have hGI_v1 : v₁ ∉ GI.vars := fun hm ↦ hv1_not_base (hGc_vars b1 b2 b3 b4 hm)
      have hFI_v1 : v₁ ∉ FI.vars := fun hm ↦ hv1_not_base (hFc_vars b1 b2 b3 b4 hm)
      rw [Derivation.leibniz, Derivation.leibniz,
        pderiv_eq_zero_of_notMem_vars hGI_v1, pderiv_eq_zero_of_notMem_vars hFI_v1] at hpd
      simp only [smul_eq_mul, mul_zero, zero_add, add_zero] at hpd
      have hW0 : GI * pairWronskian F G v₁ = 0 := by
        unfold pairWronskian
        linear_combination G * hpd - pderiv v₁ G * hFG_mul
      exact hW_all v₁ hv1_S12 ((mul_eq_zero.mp hW0).resolve_left hGI_ne)
    · -- Subcase 2: `D00 ≠ 0` → vary `e_move = L_{r_face}.y₂` to kill `pairWronskian F G (w3Sub 2)`!
      have hWy2_ne : pairWronskian F G (w3Sub 2) ≠ 0 := hW_all (w3Sub 2) (by decide)
      have hW_ren_ne : rename (lowerInitSub r_face) (pairWronskian F G (w3Sub 2)) ≠ 0 :=
        rename_lowerInitSub_ne_zero r_face hWy2_ne
      have hD00_vars : D00.vars ⊆ S_base := hvars_det _ _ (hFc_vars false false true true) (hGc_vars false false true true)
      have hD11_vars : D11.vars ⊆ S_base := hvars_det _ _ (hFc_vars true true false false) (hGc_vars true true false false)
      have hex_a0 : ∃ a₀ : InitialData 4 K,
          eval a₀ guard ≠ 0 ∧
          eval (a₀ ∘ lowerInitSub r_face) (pairWronskian F G (w3Sub 2)) ≠ 0 ∧
          eval (upperProf P' a₀ 2) D00 ≠ 0 := by
        by_contra hnone; push Not at hnone
        apply hD00
        refine hzd (rename (lowerInitSub r_face) (pairWronskian F G (w3Sub 2))) hW_ren_ne D00 hD00_vars fun a ha ↦ ?_
        rw [map_mul, eval_rename] at ha
        exact hnone a (left_ne_zero_of_mul ha) (right_ne_zero_of_mul ha)
      obtain ⟨a₀, ha₀_g, ha₀_W, ha₀_D00⟩ := hex_a0
      -- Sweep `t := a e_move` in `G(L_r) * D11(U₂) = F(L_r) * D00(U₂)` (`D11(U₂), D00(U₂)` are constant in `t`!):
      let aL : NonTop4 → K := a₀ ∘ lowerInitSub r_face
      let f₀ : K := eval aL (evalZeroVar (w3Sub 2) F)
      let f₁ : K := eval aL (pderiv (w3Sub 2) F)
      let g₀ : K := eval aL (evalZeroVar (w3Sub 2) G)
      let g₁ : K := eval aL (pderiv (w3Sub 2) G)
      let c₁ : K := eval (upperProf P' a₀ 2) D11
      let c₀ : K := eval (upperProf P' a₀ 2) D00
      let q_g : Polynomial K :=
        MvPolynomial.aeval (fun w ↦ if w = e_move then Polynomial.X else Polynomial.C (a₀ w)) guard
      have hqg_eval (t : K) : Polynomial.eval t q_g = eval (update a₀ e_move t) guard :=
        eval_aeval_update a₀ e_move t guard
      have hqg_ne : q_g ≠ 0 := fun h0 ↦ ha₀_g (by
        have := hqg_eval (a₀ e_move); rw [h0, Polynomial.eval_zero, update_eq_self] at this; exact this.symm)
      let linP : Polynomial K := Polynomial.C (c₁ * g₀ - c₀ * f₀) + Polynomial.C (c₁ * g₁ - c₀ * f₁) * Polynomial.X
      have hlin_zero : linP = 0 := poly_eq_zero_of_eval_zero_outside linP q_g hqg_ne fun t ht ↦ by
        have hgt : eval (update a₀ e_move t) guard ≠ 0 := by rwa [← hqg_eval t]
        have hrel := hD_rel (update a₀ e_move t) hgt
        have hD11t : eval (upperProf P' (update a₀ e_move t) 2) D11 = c₁ :=
          eval_congr_vars fun v hv ↦ hU2_base_indep_e a₀ t v (hD11_vars hv)
        have hD00t : eval (upperProf P' (update a₀ e_move t) 2) D00 = c₀ :=
          eval_congr_vars fun v hv ↦ hU2_base_indep_e a₀ t v (hD00_vars hv)
        have hcomp : (update a₀ e_move t) ∘ lowerInitSub r_face = update aL (w3Sub 2) t :=
          comp_update_lowerInitSub_eq r_face e_move (w3Sub 2) he_slot.symm a₀ t
        have hFt : eval ((update a₀ e_move t) ∘ lowerInitSub r_face) F = f₀ + f₁ * t := by
          rw [hcomp]; conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hF (w3Sub 2))]
          rw [map_add, map_mul, eval_X, update_self,
            eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hF (w3Sub 2))),
            eval_update_of_notMem_vars (notMem_vars_evalZeroVar (w3Sub 2) F)]
          dsimp only [f₀, f₁]; ring
        have hGt : eval ((update a₀ e_move t) ∘ lowerInitSub r_face) G = g₀ + g₁ * t := by
          rw [hcomp]; conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hG (w3Sub 2))]
          rw [map_add, map_mul, eval_X, update_self,
            eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hG (w3Sub 2))),
            eval_update_of_notMem_vars (notMem_vars_evalZeroVar (w3Sub 2) G)]
          dsimp only [g₀, g₁]; ring
        rw [hD11t, hD00t, hFt, hGt] at hrel
        simp only [linP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        linear_combination hrel
      have hc0 : c₁ * g₀ - c₀ * f₀ = 0 := by
        have := congrArg (fun p : Polynomial K ↦ p.coeff 0) hlin_zero; simpa [linP] using this
      have hc1 : c₁ * g₁ - c₀ * f₁ = 0 := by
        have := congrArg (fun p : Polynomial K ↦ p.coeff 1) hlin_zero; simpa [linP] using this
      have hW_eq : eval aL (pairWronskian F G (w3Sub 2)) = f₁ * g₀ - f₀ * g₁ := by
        rw [pairWronskian_eq_pderiv_evalZeroVar (hF (w3Sub 2)) (hG (w3Sub 2)), map_sub, map_mul, map_mul]
      have hW0 : c₀ * eval aL (pairWronskian F G (w3Sub 2)) = 0 := by
        rw [hW_eq]; linear_combination g₁ * hc0 - g₀ * hc1
      exact ha₀_W ((mul_eq_zero.mp hW0).resolve_left ha₀_D00)
  -- Step 3: For all 14 non-pairing `I`, `Gc I = 0 → Fc I = 0` via Zariski density of `U₂` on `S_base`!
  have hFc_zero (b1 b2 b3 b4 : Bool)
      (hne1 : ¬(b1 = true ∧ b2 = true ∧ b3 = false ∧ b4 = false))
      (hne2 : ¬(b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = true)) :
      Fc b1 b2 b3 b4 = 0 := by
    refine hzd1 (Fc b1 b2 b3 b4) (hFc_vars b1 b2 b3 b4) fun a ha ↦ ?_
    have h1 := (hpoint a ha).1 b1 b2 b3 b4 hne1 hne2
    rw [hGc_zero b1 b2 b3 b4 hne1 hne2, map_zero, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (hG_Ur_ne a ha)
  -- Step 4: Substitute all 14 zero coefficients into `eq_sum_coeff4`!
  conv_lhs => rw [eq_sum_coeff4 v₁ v₂ v₃ v₄ hF]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, mul_one]
  rw [show coeff4 v₁ v₂ v₃ v₄ F true true true true = 0 from hFc_zero true true true true (by decide) (by decide),
    show coeff4 v₁ v₂ v₃ v₄ F true true true false = 0 from hFc_zero true true true false (by decide) (by decide),
    show coeff4 v₁ v₂ v₃ v₄ F true true false true = 0 from hFc_zero true true false true (by decide) (by decide),
    show coeff4 v₁ v₂ v₃ v₄ F true false true true = 0 from hFc_zero true false true true (by decide) (by decide),
    show coeff4 v₁ v₂ v₃ v₄ F true false true false = 0 from hFc_zero true false true false (by decide) (by decide),
    show coeff4 v₁ v₂ v₃ v₄ F true false false true = 0 from hFc_zero true false false true (by decide) (by decide),
    show coeff4 v₁ v₂ v₃ v₄ F true false false false = 0 from hFc_zero true false false false (by decide) (by decide),
    show coeff4 v₁ v₂ v₃ v₄ F false true true true = 0 from hFc_zero false true true true (by decide) (by decide),
    show coeff4 v₁ v₂ v₃ v₄ F false true true false = 0 from hFc_zero false true true false (by decide) (by decide),
    show coeff4 v₁ v₂ v₃ v₄ F false true false true = 0 from hFc_zero false true false true (by decide) (by decide),
    show coeff4 v₁ v₂ v₃ v₄ F false true false false = 0 from hFc_zero false true false false (by decide) (by decide),
    show coeff4 v₁ v₂ v₃ v₄ F false false true false = 0 from hFc_zero false false true false (by decide) (by decide),
    show coeff4 v₁ v₂ v₃ v₄ F false false false true = 0 from hFc_zero false false false true (by decide) (by decide),
    show coeff4 v₁ v₂ v₃ v₄ F false false false false = 0 from hFc_zero false false false false (by decide) (by decide)]
  ring

/-- Helper: if `M₁₁ F₁₁ + M₁₂ y₃ F₁₂ + M₂₁ y₂ F₂₁ + M₂₂ y₂ y₃ F₂₂ = 0` with `y₂, y₃` absent from
all `M_{ij}, F_{ij}` and every `M_{ij} ≠ 0`, then `F₁₁ = F₁₂ = F₂₁ = F₂₂ = 0`. -/
private theorem four_term_y2y3_kill {M11 M12 M21 M22 F11 F12 F21 F22 : MvPolynomial NonTop4 K}
    (hM11 : M11 ≠ 0) (hM12 : M12 ≠ 0) (hM21 : M21 ≠ 0) (hM22 : M22 ≠ 0)
    (hno2 : ∀ Q ∈ ([M11, M12, M21, M22, F11, F12, F21, F22] : List (MvPolynomial NonTop4 K)), w3Sub 2 ∉ Q.vars)
    (hno3 : ∀ Q ∈ ([M11, M12, M21, M22, F11, F12, F21, F22] : List (MvPolynomial NonTop4 K)), w3Sub 3 ∉ Q.vars)
    (hsum : M11 * F11 + M12 * X (w3Sub 3) * F12 + M21 * X (w3Sub 2) * F21 +
      M22 * X (w3Sub 2) * X (w3Sub 3) * F22 = 0) :
    F11 = 0 ∧ F12 = 0 ∧ F21 = 0 ∧ F22 = 0 := by
  have hez (v : NonTop4) (Q : MvPolynomial NonTop4 K) (h : v ∉ Q.vars) : evalZeroVar v Q = Q := by
    unfold evalZeroVar
    conv_rhs => rw [← aeval_X_left_apply (R := K) Q]
    refine aeval_congr_vars fun w hw ↦ by
      have hne : w ≠ v := fun heq ↦ h (heq ▸ hw)
      simp [hne]
  have hpd (v : NonTop4) (Q : MvPolynomial NonTop4 K) (h : v ∉ Q.vars) : pderiv v Q = 0 :=
    pderiv_eq_zero_of_notMem_vars h
  have h23 : w3Sub 2 ≠ w3Sub 3 := by decide
  have hez2X3 : evalZeroVar (w3Sub 2) (X (w3Sub 3) : MvPolynomial NonTop4 K) = X (w3Sub 3) := by
    simp [evalZeroVar, h23.symm]
  have hez3X2 : evalZeroVar (w3Sub 3) (X (w3Sub 2) : MvPolynomial NonTop4 K) = X (w3Sub 2) := by
    simp [evalZeroVar, h23]
  have hez_self (v : NonTop4) : evalZeroVar v (X v : MvPolynomial NonTop4 K) = 0 := by
    simp [evalZeroVar]
  -- Evaluate at `y₂ = 0` (`evalZeroVar (w3Sub 2)`):
  have h0y2 := congrArg (evalZeroVar (w3Sub 2)) hsum
  simp only [map_zero, map_add, map_mul, hez_self, hez2X3,
    hez (w3Sub 2) M11 (hno2 _ (by simp)), hez (w3Sub 2) M12 (hno2 _ (by simp)),
    hez (w3Sub 2) M21 (hno2 _ (by simp)), hez (w3Sub 2) M22 (hno2 _ (by simp)),
    hez (w3Sub 2) F11 (hno2 _ (by simp)), hez (w3Sub 2) F12 (hno2 _ (by simp)),
    hez (w3Sub 2) F21 (hno2 _ (by simp)), hez (w3Sub 2) F22 (hno2 _ (by simp)),
    mul_zero, zero_mul, add_zero] at h0y2
  -- Evaluate `h0y2` at `y₃ = 0`:
  have h00 := congrArg (evalZeroVar (w3Sub 3)) h0y2
  simp only [map_zero, map_add, map_mul, hez_self,
    hez (w3Sub 3) M11 (hno3 _ (by simp)), hez (w3Sub 3) M12 (hno3 _ (by simp)),
    hez (w3Sub 3) F11 (hno3 _ (by simp)), hez (w3Sub 3) F12 (hno3 _ (by simp)),
    mul_zero, zero_mul, add_zero] at h00
  have hF11 : F11 = 0 := (mul_eq_zero.mp h00).resolve_left hM11
  -- Differentiate `h0y2` in `y₃`:
  have h01 := congrArg (pderiv (w3Sub 3)) h0y2
  rw [map_zero, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
    hpd (w3Sub 3) M11 (hno3 _ (by simp)), hpd (w3Sub 3) F11 (hno3 _ (by simp)),
    hpd (w3Sub 3) M12 (hno3 _ (by simp)), hpd (w3Sub 3) F12 (hno3 _ (by simp)),
    pderiv_X_self] at h01
  simp only [smul_eq_mul, mul_zero, zero_mul, zero_add, add_zero, mul_one] at h01
  have hF12 : F12 = 0 := (mul_eq_zero.mp h01).resolve_right hM12
  -- Differentiate `hsum` in `y₂`:
  have h1y2 := congrArg (pderiv (w3Sub 2)) hsum
  rw [map_zero, map_add, map_add, map_add,
    Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
    Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
    hpd (w3Sub 2) M11 (hno2 _ (by simp)), hpd (w3Sub 2) F11 (hno2 _ (by simp)),
    hpd (w3Sub 2) M12 (hno2 _ (by simp)), hpd (w3Sub 2) F12 (hno2 _ (by simp)),
    hpd (w3Sub 2) M21 (hno2 _ (by simp)), hpd (w3Sub 2) F21 (hno2 _ (by simp)),
    hpd (w3Sub 2) M22 (hno2 _ (by simp)), hpd (w3Sub 2) F22 (hno2 _ (by simp)),
    pderiv_X_self, pderiv_X_of_ne h23.symm] at h1y2
  simp only [smul_eq_mul, mul_zero, zero_mul, zero_add, add_zero, mul_one] at h1y2
  -- Evaluate `h1y2` at `y₃ = 0`:
  have h10 := congrArg (evalZeroVar (w3Sub 3)) h1y2
  simp only [map_zero, map_add, map_mul, hez_self,
    hez (w3Sub 3) M21 (hno3 _ (by simp)), hez (w3Sub 3) M22 (hno3 _ (by simp)),
    hez (w3Sub 3) F21 (hno3 _ (by simp)), hez (w3Sub 3) F22 (hno3 _ (by simp)),
    mul_zero, zero_mul, add_zero] at h10
  have hF21 : F21 = 0 := (mul_eq_zero.mp h10).resolve_right hM21
  -- Differentiate `h1y2` in `y₃`:
  have h11 := congrArg (pderiv (w3Sub 3)) h1y2
  rw [map_zero, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
    hpd (w3Sub 3) M21 (hno3 _ (by simp)), hpd (w3Sub 3) F21 (hno3 _ (by simp)),
    hpd (w3Sub 3) M22 (hno3 _ (by simp)), hpd (w3Sub 3) F22 (hno3 _ (by simp)),
    pderiv_X_self] at h11
  simp only [smul_eq_mul, mul_zero, zero_mul, zero_add, add_zero, mul_one] at h11
  have hF22 : F22 = 0 := (mul_eq_zero.mp h11).resolve_right hM22
  exact ⟨hF11, hF12, hF21, hF22⟩

/-- Helper: `rename s1Collapse4 Q = Q` whenever `Q.vars ⊆ S4` (since `s1Collapse4` fixes `S4`). -/
private theorem rename_s1Collapse4_of_vars_S4 {Q : MvPolynomial NonTop4 K} (hQ : Q.vars ⊆ S4) :
    rename s1Collapse4 Q = Q := by
  have hfix : ∀ v ∈ S4, s1Collapse4 v = v := by decide
  rw [rename_eq]
  conv_rhs => rw [← aeval_X_left_apply (R := K) Q]
  exact aeval_congr_vars fun v hv ↦ by simp [hfix v (hQ hv)]

/-- Helper: `Q = X a₁ * X a₂ * X b₁ * X b₂ * F₁₁ + ...` from two disjoint 2-term pairing
decompositions of a multiaffine `Q ∈ K[S₁₂]`! -/
private theorem four_term_decomp_of_two_pairings {Q : MvPolynomial NonTop4 K}
    (hQ : ∀ v, Q.degreeOf v ≤ 1) (hQS : Q.vars ⊆ S12)
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : NonTop4)
    (hdisj : ∀ u ∈ ({a₁, a₂, a₃, a₄} : Finset NonTop4), u ∉ ({b₁, b₂, b₃, b₄} : Finset NonTop4))
    (hS4 : ∀ v ∈ S12, v ∉ ({a₁, a₂, a₃, a₄} : Finset NonTop4) → v ∉ ({b₁, b₂, b₃, b₄} : Finset NonTop4) → v ∈ S4)
    (hP1 : Q = X a₁ * X a₂ * coeff4 a₁ a₂ a₃ a₄ Q true true false false +
               X a₃ * X a₄ * coeff4 a₁ a₂ a₃ a₄ Q false false true true)
    (hP2 : Q = X b₁ * X b₂ * coeff4 b₁ b₂ b₃ b₄ Q true true false false +
               X b₃ * X b₄ * coeff4 b₁ b₂ b₃ b₄ Q false false true true) :
    ∃ F11 F12 F21 F22 : MvPolynomial NonTop4 K,
      F11.vars ⊆ S4 ∧ F12.vars ⊆ S4 ∧ F21.vars ⊆ S4 ∧ F22.vars ⊆ S4 ∧
      Q = X a₁ * X a₂ * X b₁ * X b₂ * F11 + X a₁ * X a₂ * X b₃ * X b₄ * F12 +
          X a₃ * X a₄ * X b₁ * X b₂ * F21 + X a₃ * X a₄ * X b₃ * X b₄ * F22 := by
  -- Apply `coeff4 b₁ b₂ b₃ b₄` to `Q` and use `hP1` (since `a_i ∉ {b_j}`, `bitOp b_j` commutes with `X a_i *`):
  have hbit_mul {v u : NonTop4} (hne : u ≠ v) (b : Bool) (R : MvPolynomial NonTop4 K) :
      bitOp v b (X u * R) = X u * bitOp v b R := by
    cases b
    · simp [bitOp, evalZeroVar, hne]
    · simp only [bitOp, ↓reduceIte, Derivation.leibniz, pderiv_X_of_ne hne, smul_eq_mul, mul_zero, add_zero]
  have hbit_add (v : NonTop4) (b : Bool) (R₁ R₂ : MvPolynomial NonTop4 K) :
      bitOp v b (R₁ + R₂) = bitOp v b R₁ + bitOp v b R₂ := by
    cases b <;> simp [bitOp, map_add]
  have hc4_mul_a (u₁ u₂ : NonTop4) (hu1 : u₁ ∈ ({a₁, a₂, a₃, a₄} : Finset NonTop4))
      (hu2 : u₂ ∈ ({a₁, a₂, a₃, a₄} : Finset NonTop4)) (R : MvPolynomial NonTop4 K) (c1 c2 c3 c4 : Bool) :
      coeff4 b₁ b₂ b₃ b₄ (X u₁ * X u₂ * R) c1 c2 c3 c4 = X u₁ * X u₂ * coeff4 b₁ b₂ b₃ b₄ R c1 c2 c3 c4 := by
    have h1 := hdisj u₁ hu1; have h2 := hdisj u₂ hu2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
    unfold coeff4
    rw [mul_assoc, hbit_mul h1.1, hbit_mul h2.1, hbit_mul h1.2.1, hbit_mul h2.2.1,
      hbit_mul h1.2.2.1, hbit_mul h2.2.2.1, hbit_mul h1.2.2.2, hbit_mul h2.2.2.2, mul_assoc]
  have hc4_add (R₁ R₂ : MvPolynomial NonTop4 K) (c1 c2 c3 c4 : Bool) :
      coeff4 b₁ b₂ b₃ b₄ (R₁ + R₂) c1 c2 c3 c4 =
        coeff4 b₁ b₂ b₃ b₄ R₁ c1 c2 c3 c4 + coeff4 b₁ b₂ b₃ b₄ R₂ c1 c2 c3 c4 := by
    unfold coeff4; simp only [hbit_add]
  let Q1 := coeff4 a₁ a₂ a₃ a₄ Q true true false false
  let Q2 := coeff4 a₁ a₂ a₃ a₄ Q false false true true
  let F11 := coeff4 b₁ b₂ b₃ b₄ Q1 true true false false
  let F12 := coeff4 b₁ b₂ b₃ b₄ Q1 false false true true
  let F21 := coeff4 b₁ b₂ b₃ b₄ Q2 true true false false
  let F22 := coeff4 b₁ b₂ b₃ b₄ Q2 false false true true
  have hQ1v : Q1.vars ⊆ (((S12.erase a₁).erase a₂).erase a₃).erase a₄ := coeff4_vars_subset _ _ _ _ hQ hQS _ _ _ _
  have hQ2v : Q2.vars ⊆ (((S12.erase a₁).erase a₂).erase a₃).erase a₄ := coeff4_vars_subset _ _ _ _ hQ hQS _ _ _ _
  have hQ1d : ∀ v, Q1.degreeOf v ≤ 1 := coeff4_deg _ _ _ _ hQ _ _ _ _
  have hQ2d : ∀ v, Q2.degreeOf v ≤ 1 := coeff4_deg _ _ _ _ hQ _ _ _ _
  have hsubS4 {R : MvPolynomial NonTop4 K} (hRd : ∀ v, R.degreeOf v ≤ 1)
      (hRv : R.vars ⊆ (((S12.erase a₁).erase a₂).erase a₃).erase a₄) (c1 c2 c3 c4 : Bool) :
      (coeff4 b₁ b₂ b₃ b₄ R c1 c2 c3 c4).vars ⊆ S4 := fun v hv ↦ by
    have h1 := coeff4_vars_subset b₁ b₂ b₃ b₄ hRd hRv c1 c2 c3 c4 hv
    simp only [Finset.mem_erase] at h1
    exact hS4 v h1.2.2.2.2.2.2.2.2
      (by simp [h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1])
      (by simp [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1])
  have hB1 : coeff4 b₁ b₂ b₃ b₄ Q true true false false = X a₁ * X a₂ * F11 + X a₃ * X a₄ * F21 := by
    conv_lhs => rw [hP1]
    rw [hc4_add, hc4_mul_a a₁ a₂ (by simp) (by simp), hc4_mul_a a₃ a₄ (by simp) (by simp)]
  have hB2 : coeff4 b₁ b₂ b₃ b₄ Q false false true true = X a₁ * X a₂ * F12 + X a₃ * X a₄ * F22 := by
    conv_lhs => rw [hP1]
    rw [hc4_add, hc4_mul_a a₁ a₂ (by simp) (by simp), hc4_mul_a a₃ a₄ (by simp) (by simp)]
  refine ⟨F11, F12, F21, F22, hsubS4 hQ1d hQ1v _ _ _ _, hsubS4 hQ1d hQ1v _ _ _ _,
    hsubS4 hQ2d hQ2v _ _ _ _, hsubS4 hQ2d hQ2v _ _ _ _, ?_⟩
  rw [hP2, hB1, hB2]; ring

set_option maxHeartbeats 800000 in
/-- **Closing Case `(mA-const)` (§7.1.3–7.1.4):**
`B = y₀ y₁ (1 + d w₂₃) F`, `A = w₂₃ (1 + d y₀)(1 + d y₁) G + d B` (`F, G ∈ K[S₁₂]` multiaffine
nonzero) is impossible for any `AllDegCandidate P` with `rename s1Collapse4 (topBSub P) = 0`! -/
theorem monomial_mA_const_kill [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    {F G : MvPolynomial NonTop4 K} (hF : ∀ v, F.degreeOf v ≤ 1) (hG : ∀ v, G.degreeOf v ≤ 1)
    (hFne : F ≠ 0) (hGne : G ≠ 0) (hFS : F.vars ⊆ S12) (hGS : G.vars ⊆ S12)
    (d : K)
    (hB : topBSub P = X (w3Sub 0) * X (w3Sub 1) * (1 + C d * X w23SubB) * F)
    (hA : topASub P = X w23SubB * (1 + C d * X (w3Sub 0)) * (1 + C d * X (w3Sub 1)) * G + C d * topBSub P) :
    False := by
  have hMA := h.multiAffine
  set P' := diagMobiusOn (Finset.univ : Finset (Vertex 4)) d P
  set Fh := diagMobiusOn S12 d F
  set Gh := diagMobiusOn S12 d G
  obtain ⟨hMA', hIrr', hSupp'⟩ := diagMobius_irred_fullSupport hMA h.irreducible h.fullSupport d
  obtain ⟨hA', hB'⟩ := diagMobiusOn_mA_form hMA d hF hG hFS hGS hB hA
  have hFhd : ∀ v, Fh.degreeOf v ≤ 1 := deg_le_one_diagMobiusOn S12 d F
  have hGhd : ∀ v, Gh.degreeOf v ≤ 1 := deg_le_one_diagMobiusOn S12 d G
  have hFhS : Fh.vars ⊆ S12 := vars_diagMobiusOn_subset S12 d F
  have hGhS : Gh.vars ⊆ S12 := vars_diagMobiusOn_subset S12 d G
  have hFh_ne : Fh ≠ 0 := fun h0 ↦ hFne (by dsimp only [Fh] at h0; rw [← diagMobiusOn_neg S12 d hF hFS, h0]; simp [diagMobiusOn])
  have hGh_ne : Gh ≠ 0 := fun h0 ↦ hGne (by dsimp only [Gh] at h0; rw [← diagMobiusOn_neg S12 d hG hGS, h0]; simp [diagMobiusOn])
  have hW_all : ∀ v ∈ S12, pairWronskian Fh Gh v ≠ 0 := fun v hv ↦
    pairWronskian_ne_zero_of_monomial_irred hMA' hIrr' hSupp' hFhd hGhd hFh_ne hGh_ne hFhS hGhS
      (Or.inl ⟨hA', hB'⟩) v hv
  -- Derive `rename s1Collapse4 Fh = 0` from `hBs1`:
  have hFs1 : rename s1Collapse4 F = 0 := by
    rw [hB, map_mul, map_mul, map_mul, map_add, map_one, map_mul, rename_C, rename_X, rename_X, rename_X] at hBs1
    have h1ne : (1 + C d * X (s1Collapse4 w23SubB) : MvPolynomial NonTop4 K) ≠ 0 := fun h0 ↦ by
      have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0; simp at hev
    exact (mul_eq_zero.mp hBs1).resolve_left (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) h1ne)
  have hFhs1 : rename s1Collapse4 Fh = 0 := rename_s1Collapse4_diagMobiusOn_eq_zero d hF hFS hFs1
  -- Nonvanishing of `topASub P'`, `topBSub P'`, `topASub P' + C d * topBSub P'`, `topASub P - C d * topBSub P`:
  have hA'_ne : topASub P' ≠ 0 := by rw [hA']; exact mul_ne_zero (X_ne_zero _) hGh_ne
  have hB'_ne : topBSub P' ≠ 0 := by rw [hB']; exact mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) hFh_ne
  have hAB'_ne : topASub P' + C d * topBSub P' ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (evalZeroVar (w3Sub 0)) h0
    rw [hA', hB', map_zero, map_add, map_mul, map_mul, map_mul, map_mul] at h0'
    have hy0_0 : evalZeroVar (w3Sub 0) (X (w3Sub 0) : MvPolynomial NonTop4 K) = 0 := by simp [evalZeroVar]
    have hw23_0 : evalZeroVar (w3Sub 0) (X w23SubB : MvPolynomial NonTop4 K) = X w23SubB := by
      simp [evalZeroVar, (by decide : w23SubB ≠ w3Sub 0)]
    have hGh_0 : evalZeroVar (w3Sub 0) Gh = Gh := by
      unfold evalZeroVar; conv_rhs => rw [← aeval_X_left_apply (R := K) Gh]
      exact aeval_congr_vars fun v hv ↦ by
        have hne : v ≠ w3Sub 0 := fun h ↦ by subst h; exact absurd (hGhS hv) (by decide)
        simp [hne]
    rw [hy0_0, hw23_0, hGh_0, zero_mul, zero_mul, mul_zero, add_zero] at h0'
    exact mul_ne_zero (X_ne_zero _) hGh_ne h0'
  have hAB_ne : topASub P - C d * topBSub P ≠ 0 := by
    have hsub : topASub P - C d * topBSub P = X w23SubB * (1 + C d * X (w3Sub 0)) * (1 + C d * X (w3Sub 1)) * G := by
      rw [hA]; ring
    rw [hsub]
    have h1ne (v : NonTop4) : (1 + C d * X v : MvPolynomial NonTop4 K) ≠ 0 := fun h0 ↦ by
      have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0; simp at hev
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero _) (h1ne _)) (h1ne _)) hGne
  -- Build the single nonzero guard `guard`:
  let guard : MvPolynomial (InitialVertex 4) K :=
    (∏ w : InitialVertex 4, (1 - C d * X w)) *
    (∏ m : Fin 5, rename (lowerInitSub m) (topASub P') *
      rename (lowerInitSub m) (topASub P' + C d * topBSub P') *
      rename (lowerInitSub m) (topBSub P')) *
    X e01V * clearedUpperEval P' 3 Gh * clearedUpperEval P' 4 Gh
  have hguard_ne : guard ≠ 0 := by
    have hprod1 : (∏ w : InitialVertex 4, (1 - C d * X w : MvPolynomial (InitialVertex 4) K)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun w _ hw ↦ by
        have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) hw; simp at hev
    have hprod2 : (∏ m : Fin 5, rename (lowerInitSub m) (topASub P') *
        rename (lowerInitSub m) (topASub P' + C d * topBSub P') *
        rename (lowerInitSub m) (topBSub P')) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ ↦ mul_ne_zero (mul_ne_zero
        (rename_lowerInitSub_ne_zero m hA'_ne) (rename_lowerInitSub_ne_zero m hAB'_ne))
        (rename_lowerInitSub_ne_zero m hB'_ne)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hprod1 hprod2) (X_ne_zero _))
      (clearedUpperEval_diagMobius_ne_zero h d hG hGne hGS hAB_ne 3))
      (clearedUpperEval_diagMobius_ne_zero h d hG hGne hGS hAB_ne 4)
  -- Unpack `eval a guard ≠ 0`:
  have hunpack (a : InitialData 4 K) (ha : eval a guard ≠ 0) :
      (∀ w : InitialVertex 4, 1 - d * a w ≠ 0) ∧
      (∀ m : Fin 5, eval (a ∘ lowerInitSub m) (topASub P') ≠ 0 ∧
        eval (a ∘ lowerInitSub m) (topASub P' + C d * topBSub P') ≠ 0 ∧
        eval (a ∘ lowerInitSub m) (topBSub P') ≠ 0 ∧
        eval (a ∘ lowerInitSub m) Gh ≠ 0 ∧
        eval (a ∘ lowerInitSub m) Fh ≠ 0) ∧
      a e01V ≠ 0 ∧
      eval (upperProf P' a 3) Gh ≠ 0 ∧
      eval (upperProf P' a 4) Gh ≠ 0 := by
    dsimp only [guard] at ha
    rw [map_mul, map_mul, map_mul, map_mul] at ha
    have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
    have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
    have h3 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
    have h4 := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
    have h5 := right_ne_zero_of_mul ha
    rw [map_prod] at h1 h2
    have hu1 : ∀ w, 1 - d * a w ≠ 0 := fun w ↦ by
      simpa [map_sub, map_one, map_mul, eval_C, eval_X] using (Finset.prod_ne_zero_iff.mp h1) w (Finset.mem_univ w)
    have huL : ∀ m : Fin 5, eval (a ∘ lowerInitSub m) (topASub P') ≠ 0 ∧
        eval (a ∘ lowerInitSub m) (topASub P' + C d * topBSub P') ≠ 0 ∧
        eval (a ∘ lowerInitSub m) (topBSub P') ≠ 0 ∧
        eval (a ∘ lowerInitSub m) Gh ≠ 0 ∧ eval (a ∘ lowerInitSub m) Fh ≠ 0 := fun m ↦ by
      have hm := (Finset.prod_ne_zero_iff.mp h2) m (Finset.mem_univ m)
      simp only [map_mul, eval_rename] at hm
      have hmA := left_ne_zero_of_mul (left_ne_zero_of_mul hm)
      have hmAB := right_ne_zero_of_mul (left_ne_zero_of_mul hm)
      have hmB := right_ne_zero_of_mul hm
      have hmG : eval (a ∘ lowerInitSub m) Gh ≠ 0 := by
        rw [hA', map_mul] at hmA; exact right_ne_zero_of_mul hmA
      have hmF : eval (a ∘ lowerInitSub m) Fh ≠ 0 := by
        rw [hB', map_mul, map_mul] at hmB; exact right_ne_zero_of_mul hmB
      exact ⟨hmA, hmAB, hmB, hmG, hmF⟩
    have haA'_la : ∀ m : Fin 5, eval a (lowerA4 (polyFn P') m) ≠ 0 := fun m ↦ by
      rw [lowerA4_eq_rename_topASub hMA', eval_rename]; exact (huL m).1
    rw [eval_clearedUpperEval 3 hGhd a (fun k _ ↦ haA'_la k)] at h4
    rw [eval_clearedUpperEval 4 hGhd a (fun k _ ↦ haA'_la k)] at h5
    exact ⟨hu1, huL, by simpa [eval_X] using h3, right_ne_zero_of_mul h4, right_ne_zero_of_mul h5⟩
  -- Ratio identity `Fh(U₂) Gh(U_r) = Fh(U_r) Gh(U₂)` for `r ∈ {3, 4}` on `eval a guard ≠ 0`:
  have hcross_FG (r : Fin 5) (hr : r = 3 ∨ r = 4) (a : InitialData 4 K) (ha : eval a guard ≠ 0) :
      eval (upperProf P' a 2) Fh * eval (upperProf P' a r) Gh =
        eval (upperProf P' a r) Fh * eval (upperProf P' a 2) Gh := by
    obtain ⟨hu1, huL, he01, _, _⟩ := hunpack a ha
    have hcr := cross_upperProf_diagMobius h d a hu1 (fun m ↦ (huL m).1) (fun m ↦ (huL m).2.1) 2 r
    dsimp only at hcr; rw [hA', hB'] at hcr; simp only [map_mul, eval_X] at hcr
    have hZ0_2 : upperProf P' a 2 (w3Sub 0) = lowerZ P' id a 0 := by
      rw [show w3Sub 0 = upSlot 2 0 from by decide, upperProf_upSlot P' a (by decide)]
    have hZ1_2 : upperProf P' a 2 (w3Sub 1) = lowerZ P' id a 1 := by
      rw [show w3Sub 1 = upSlot 2 1 from by decide, upperProf_upSlot P' a (by decide)]
    have hW_2 : upperProf P' a 2 w23SubB = a e01V :=
      upperProf_eq_of_lt_eq P' a 2 w23SubB e01V (by decide) (by decide)
    have hZ0_r : upperProf P' a r (w3Sub 0) = lowerZ P' id a 0 := by
      rcases hr with rfl | rfl
      · rw [show w3Sub 0 = upSlot 3 0 from by decide, upperProf_upSlot P' a (by decide)]
      · rw [show w3Sub 0 = upSlot 4 0 from by decide, upperProf_upSlot P' a (by decide)]
    have hZ1_r : upperProf P' a r (w3Sub 1) = lowerZ P' id a 1 := by
      rcases hr with rfl | rfl
      · rw [show w3Sub 1 = upSlot 3 1 from by decide, upperProf_upSlot P' a (by decide)]
      · rw [show w3Sub 1 = upSlot 4 1 from by decide, upperProf_upSlot P' a (by decide)]
    have hW_r : upperProf P' a r w23SubB = a e01V := by
      rcases hr with rfl | rfl
      · exact upperProf_eq_of_lt_eq P' a 3 w23SubB e01V (by decide) (by decide)
      · exact upperProf_eq_of_lt_eq P' a 4 w23SubB e01V (by decide) (by decide)
    have hZ_ne (m : Fin 5) : lowerZ P' id a m ≠ 0 := by
      rw [lowerZ_id_eq hMA' a m]; exact div_ne_zero (neg_ne_zero.mpr (huL m).2.2.1) (huL m).1
    rw [hZ0_2, hZ1_2, hW_2, hZ0_r, hZ1_r, hW_r] at hcr
    have hfac : (lowerZ P' id a 0 * lowerZ P' id a 1 * a e01V) *
        (eval (upperProf P' a 2) Fh * eval (upperProf P' a r) Gh -
         eval (upperProf P' a r) Fh * eval (upperProf P' a 2) Gh) = 0 := by linear_combination hcr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero (hZ_ne 0) (hZ_ne 1)) he01))
  -- Exact formula for `lowerZ P' id a m` in Case `mA`:
  have hZ_mA (m : Fin 5) (a : InitialData 4 K)
      (hAm : eval (a ∘ lowerInitSub m) (topASub P') ≠ 0) :
      lowerZ P' id a m =
        -(a (lowerInitSub m (w3Sub 0)) * a (lowerInitSub m (w3Sub 1)) / a (lowerInitSub m w23SubB)) *
          (eval (a ∘ lowerInitSub m) Fh / eval (a ∘ lowerInitSub m) Gh) := by
    rw [hA'] at hAm
    rw [lowerZ_id_eq hMA' a m, hA', hB']
    simp only [map_mul, eval_X, Function.comp] at hAm ⊢
    have h1 := left_ne_zero_of_mul hAm; have h2 := right_ne_zero_of_mul hAm
    dsimp only [Fh, Gh] at h2 ⊢
    field_simp [h1, h2]
  -- Helper: case split on `v ∈ S12` without relying on `Decidable` over `NonTop4`:
  have hS12_cases : ∀ v ∈ S12,
      v = bSubB ∨ v = w1Sub 0 ∨ v = w1Sub 1 ∨ v = w1Sub 2 ∨ v = w1Sub 3 ∨
      v = w01SubB ∨ v = w02SubB ∨ v = w03SubB ∨ v = w12SubB ∨ v = w13SubB ∨
      v = w3Sub 2 ∨ v = w3Sub 3 := by
    intro v hv
    have hv_eq : v.1 = fun i ↦ if i = 0 then v.1 0 else if i = 1 then v.1 1 else if i = 2 then v.1 2 else v.1 3 := by
      ext i; fin_cases i <;> rfl
    have hbool : ∀ b0 b1 b2 b3 : Bool,
        let w : Vertex 4 := fun i ↦ if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3
        w ≠ top4V → w ≠ (w3Sub 0).1 → w ≠ (w3Sub 1).1 → w ≠ w23SubB.1 →
        w = bSubB.1 ∨ w = (w1Sub 0).1 ∨ w = (w1Sub 1).1 ∨ w = (w1Sub 2).1 ∨ w = (w1Sub 3).1 ∨
        w = w01SubB.1 ∨ w = w02SubB.1 ∨ w = w03SubB.1 ∨ w = w12SubB.1 ∨ w = w13SubB.1 ∨
        w = (w3Sub 2).1 ∨ w = (w3Sub 3).1 := by
      intro b0 b1 b2 b3; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    have hne : v.1 ≠ (w3Sub 0).1 ∧ v.1 ≠ (w3Sub 1).1 ∧ v.1 ≠ w23SubB.1 := by
      simp only [S12, Finset.mem_erase] at hv
      exact ⟨fun h ↦ hv.2.2.1 (Subtype.ext h), fun h ↦ hv.2.1 (Subtype.ext h), fun h ↦ hv.1 (Subtype.ext h)⟩
    rcases hbool (v.1 0) (v.1 1) (v.1 2) (v.1 3) (hv_eq ▸ v.2) (hv_eq ▸ hne.1) (hv_eq ▸ hne.2.1) (hv_eq ▸ hne.2.2) with
      h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl (Subtype.ext (hv_eq.trans h))
    · exact Or.inr (Or.inl (Subtype.ext (hv_eq.trans h)))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext (hv_eq.trans h))))))))))))
  -- Zariski density of `U₂` on `S₈` (via `e24V = L₄.y₂`):
  have hzd_S8 (g_extra : MvPolynomial (InitialVertex 4) K) (hg : g_extra ≠ 0)
      (H : MvPolynomial NonTop4 K) (hHS : H.vars ⊆ S8)
      (heq : ∀ a : InitialData 4 K, eval a (guard * g_extra) ≠ 0 → eval (upperProf P' a 2) H = 0) : H = 0 := by
    refine eq_zero_of_eval_upperProf2_eq_zero hMA' hFhd hGhd hFhS hGhS (hW_all (w3Sub 2) (by decide))
      4 (by decide) e24V (w3Sub 3) S8 (by decide) (by decide)
      (fun v hv ↦ by
        simp only [S8, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact absurd rfl hv.1)
      (fun v hv hw ↦ by
        simp only [S8, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · intro h'; exact absurd (show Fin.insertNth 2 true bSubB.1 = e24V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true (w1Sub 0).1 = e24V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true (w1Sub 1).1 = e24V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true (w1Sub 2).1 = e24V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true w01SubB.1 = e24V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true w02SubB.1 = e24V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true w12SubB.1 = e24V.1 from congrArg Subtype.val h') (by decide)
        · exact absurd rfl hv.1)
      ⟨-(X e04V * X e14V), X vAV, neg_ne_zero.mpr (mul_ne_zero (X_ne_zero _) (X_ne_zero _)), X_ne_zero _,
        fun hm ↦ by
          rw [vars_neg] at hm
          rcases Finset.mem_union.mp (vars_mul _ _ hm) with h1 | h2
          · rw [vars_X] at h1; exact absurd (Finset.mem_singleton.mp h1) (by decide)
          · rw [vars_X] at h2; exact absurd (Finset.mem_singleton.mp h2) (by decide),
        fun hm ↦ by rw [vars_X] at hm; exact absurd (Finset.mem_singleton.mp hm) (by decide),
        fun a hA4 hG4 _ hvA ↦ by
          rw [eval_rename] at hA4
          rw [hZ_mA 4 a hA4, show lowerInitSub 4 (w3Sub 0) = e04V from by decide,
            show lowerInitSub 4 (w3Sub 1) = e14V from by decide,
            show lowerInitSub 4 w23SubB = vAV from by decide]
          simp only [map_neg, map_mul, eval_X] at hvA ⊢; field_simp [hvA, hG4]⟩
      (mul_ne_zero hguard_ne hg)
      (fun a ha ↦ ((hunpack a (left_ne_zero_of_mul (by rwa [map_mul] at ha))).2.1 4).1)
      (fun a ha ↦ ((hunpack a (left_ne_zero_of_mul (by rwa [map_mul] at ha))).2.1 4).2.2.2.1)
      hHS heq
  -- Zariski density of `U₂` on `S'₈` (via `e23V = L₃.y₂`):
  have hzd_S8' (g_extra : MvPolynomial (InitialVertex 4) K) (hg : g_extra ≠ 0)
      (H : MvPolynomial NonTop4 K) (hHS : H.vars ⊆ S8')
      (heq : ∀ a : InitialData 4 K, eval a (guard * g_extra) ≠ 0 → eval (upperProf P' a 2) H = 0) : H = 0 := by
    refine eq_zero_of_eval_upperProf2_eq_zero hMA' hFhd hGhd hFhS hGhS (hW_all (w3Sub 2) (by decide))
      3 (by decide) e23V (w3Sub 2) S8' (by decide) (by decide)
      (fun v hv ↦ by
        simp only [S8', Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact absurd rfl hv.1)
      (fun v hv hw ↦ by
        simp only [S8', Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · intro h'; exact absurd (show Fin.insertNth 2 true bSubB.1 = e23V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true (w1Sub 0).1 = e23V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true (w1Sub 1).1 = e23V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true (w1Sub 3).1 = e23V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true w01SubB.1 = e23V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true w03SubB.1 = e23V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true w13SubB.1 = e23V.1 from congrArg Subtype.val h') (by decide)
        · exact absurd rfl hv.1)
      ⟨-(X e03V * X e13V), X w23_3V, neg_ne_zero.mpr (mul_ne_zero (X_ne_zero _) (X_ne_zero _)), X_ne_zero _,
        fun hm ↦ by
          rw [vars_neg] at hm
          rcases Finset.mem_union.mp (vars_mul _ _ hm) with h1 | h2
          · rw [vars_X] at h1; exact absurd (Finset.mem_singleton.mp h1) (by decide)
          · rw [vars_X] at h2; exact absurd (Finset.mem_singleton.mp h2) (by decide),
        fun hm ↦ by rw [vars_X] at hm; exact absurd (Finset.mem_singleton.mp hm) (by decide),
        fun a hA3 hG3 _ hw23 ↦ by
          rw [eval_rename] at hA3
          rw [hZ_mA 3 a hA3, show lowerInitSub 3 (w3Sub 0) = e03V from by decide,
            show lowerInitSub 3 (w3Sub 1) = e13V from by decide,
            show lowerInitSub 3 w23SubB = w23_3V from by decide]
          simp only [map_neg, map_mul, eval_X] at hw23 ⊢; field_simp [hw23, hG3]⟩
      (mul_ne_zero hguard_ne hg)
      (fun a ha ↦ ((hunpack a (left_ne_zero_of_mul (by rwa [map_mul] at ha))).2.1 3).1)
      (fun a ha ↦ ((hunpack a (left_ne_zero_of_mul (by rwa [map_mul] at ha))).2.1 3).2.2.2.1)
      hHS heq
  -- Direct `(D₂₃)` via `pairing14_support_eq`:
  have hD23 : Fh = X w13SubB * X w03SubB * coeff4 w13SubB w03SubB (w1Sub 3) (w3Sub 2) Fh true true false false +
      X (w1Sub 3) * X (w3Sub 2) * coeff4 w13SubB w03SubB (w1Sub 3) (w3Sub 2) Fh false false true true := by
    have hU3_avoid (e : InitialVertex 4) (he : e = e03V ∨ e = e13V ∨ e = w23_3V)
        (a : InitialData 4 K) (t : K) (v : NonTop4) (hv : v ∈ S12) :
        upperProf P' (update a e t) 3 v = upperProf P' a 3 v := by
      refine upperProf_update_of_avoid hMA' (fun hw h' ↦ ?_) (fun hw ↦ ?_) a t
      · have hbit := congrArg (fun w : InitialVertex 4 ↦ w.1 3) h'
        have he3 : e.1 3 = false := by rcases he with rfl | rfl | rfl <;> decide
        simp [he3] at hbit
      · rcases hS12_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (try exact absurd (by decide) hw) <;>
          (rcases he with rfl | rfl | rfl <;> decide)
    have hL3_avoid (e : InitialVertex 4) (he : e = e03V ∨ e = e13V ∨ e = w23_3V)
        (a : InitialData 4 K) (t : K) (v : NonTop4) (hv : v ∈ S12) :
        (update a e t ∘ lowerInitSub 3) v = (a ∘ lowerInitSub 3) v := by
      dsimp only [Function.comp]
      have hne : lowerInitSub 3 v ≠ e := fun h' ↦ by
        rcases hS12_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rcases he with rfl | rfl | rfl <;> exact absurd h' (by decide))
      exact update_of_ne hne t a
    have hU2_S8_avoid (e : InitialVertex 4) (he : e = e03V ∨ e = e13V ∨ e = w23_3V ∨ e = e23V)
        (a : InitialData 4 K) (t : K) (v : NonTop4) (hv : v ∈ S8) :
        upperProf P' (update a e t) 2 v = upperProf P' a 2 v := by
      refine upperProf_update_of_avoid hMA' (fun hw h' ↦ ?_) (fun hw ↦ ?_) a t
      · have hbit := congrArg (fun w : InitialVertex 4 ↦ w.1 4) h'
        dsimp only at hbit
        have he4 : e.1 4 = true := by rcases he with rfl | rfl | rfl | rfl <;> decide
        rw [he4] at hbit
        simp only [S8, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact absurd hbit (by decide)
      · simp only [S8, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (try exact absurd (by decide) hw) <;>
          (rcases he with rfl | rfl | rfl | rfl <;> decide)
    refine pairing14_support_eq hFhd hGhd hFhS hGhS hW_all 3 S8 w13SubB w03SubB (w1Sub 3) (w3Sub 2)
      e03V e13V w23_3V e23V (by decide) (by decide)
      (fun v hv ↦ by
        simp only [Finset.mem_erase] at hv
        rcases hS12_cases v hv.2.2.2.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hv.1 | exact absurd rfl hv.2.1 | exact absurd rfl hv.2.2.1 | exact absurd rfl hv.2.2.2.1 | decide)
      (by decide) hguard_ne (hcross_FG 3 (Or.inl rfl))
      (fun a ha ↦ (hunpack a ha).2.2.2.1) (fun a ha ↦ ((hunpack a ha).2.1 3).2.2.2.2)
      (fun a ha ↦ ((hunpack a ha).2.1 3).2.2.2.1)
      (fun a s t u v hv ↦ by
        rw [hU3_avoid w23_3V (Or.inr (Or.inr rfl)) _ u v hv,
          hU3_avoid e13V (Or.inr (Or.inl rfl)) _ t v hv, hU3_avoid e03V (Or.inl rfl) _ s v hv])
      (fun a s t u v hv ↦ by
        rw [hL3_avoid w23_3V (Or.inr (Or.inr rfl)) _ u v hv,
          hL3_avoid e13V (Or.inr (Or.inl rfl)) _ t v hv, hL3_avoid e03V (Or.inl rfl) _ s v hv])
      (fun a s t u v hv ↦ by
        rw [hU2_S8_avoid w23_3V (Or.inr (Or.inr (Or.inl rfl))) _ u v hv,
          hU2_S8_avoid e13V (Or.inr (Or.inl rfl)) _ t v hv, hU2_S8_avoid e03V (Or.inl rfl) _ s v hv])
      (fun a t v hv ↦ hU2_S8_avoid e23V (Or.inr (Or.inr (Or.inr rfl))) a t v hv)
      (fun a s t u hu hGL3 ↦ by
        let astu := update (update (update a e03V s) e13V t) w23_3V u
        have h1 : upperProf P' astu 2 w13SubB = s := by
          rw [upperProf_eq_of_lt_eq P' astu 2 w13SubB e03V (by decide) (by decide)]
          dsimp only [astu]; simp [update_of_ne (by decide : e03V ≠ w23_3V), update_of_ne (by decide : e03V ≠ e13V)]
        have h2 : upperProf P' astu 2 w03SubB = t := by
          rw [upperProf_eq_of_lt_eq P' astu 2 w03SubB e13V (by decide) (by decide)]
          dsimp only [astu]; simp [update_of_ne (by decide : e13V ≠ w23_3V)]
        have h3 : upperProf P' astu 2 (w1Sub 3) = u := by
          rw [upperProf_eq_of_lt_eq P' astu 2 (w1Sub 3) w23_3V (by decide) (by decide)]
          dsimp only [astu]; simp
        have hF3 : eval (astu ∘ lowerInitSub 3) Fh = eval (a ∘ lowerInitSub 3) Fh :=
          eval_congr_vars fun v hv ↦ by
            dsimp only [astu]
            rw [hL3_avoid w23_3V (Or.inr (Or.inr rfl)) _ u v (hFhS hv),
              hL3_avoid e13V (Or.inr (Or.inl rfl)) _ t v (hFhS hv),
              hL3_avoid e03V (Or.inl rfl) _ s v (hFhS hv)]
        have hG3 : eval (astu ∘ lowerInitSub 3) Gh = eval (a ∘ lowerInitSub 3) Gh :=
          eval_congr_vars fun v hv ↦ by
            dsimp only [astu]
            rw [hL3_avoid w23_3V (Or.inr (Or.inr rfl)) _ u v (hGhS hv),
              hL3_avoid e13V (Or.inr (Or.inl rfl)) _ t v (hGhS hv),
              hL3_avoid e03V (Or.inl rfl) _ s v (hGhS hv)]
        have hA3_ne : eval (astu ∘ lowerInitSub 3) (topASub P') ≠ 0 := by
          rw [hA', map_mul, eval_X, Function.comp, show lowerInitSub 3 w23SubB = w23_3V from by decide, hG3]
          have : astu w23_3V = u := by dsimp only [astu]; simp
          rw [this]; exact mul_ne_zero hu hGL3
        have h4 : upperProf P' astu 2 (w3Sub 2) =
            -s * t * (eval (a ∘ lowerInitSub 3) Fh / eval (a ∘ lowerInitSub 3) Gh) / u := by
          rw [show w3Sub 2 = upSlot 2 3 from by decide, upperProf_upSlot P' astu (by decide),
            hZ_mA 3 astu hA3_ne, hF3, hG3,
            show lowerInitSub 3 (w3Sub 0) = e03V from by decide,
            show lowerInitSub 3 (w3Sub 1) = e13V from by decide,
            show lowerInitSub 3 w23SubB = w23_3V from by decide]
          have hs' : astu e03V = s := by
            dsimp only [astu]; simp [update_of_ne (by decide : e03V ≠ w23_3V), update_of_ne (by decide : e03V ≠ e13V)]
          have ht' : astu e13V = t := by
            dsimp only [astu]; simp [update_of_ne (by decide : e13V ≠ w23_3V)]
          have hu' : astu w23_3V = u := by dsimp only [astu]; simp
          rw [hs', ht', hu']; field_simp [hu, hGL3]
        exact ⟨h1, h2, h3, h4⟩)
      hzd_S8
  -- Direct `(D₂₄)` via `pairing14_support_eq`:
  have hD24 : Fh = X w12SubB * X w02SubB * coeff4 w12SubB w02SubB (w1Sub 2) (w3Sub 3) Fh true true false false +
      X (w1Sub 2) * X (w3Sub 3) * coeff4 w12SubB w02SubB (w1Sub 2) (w3Sub 3) Fh false false true true := by
    have hU4_avoid (e : InitialVertex 4) (he : e = e04V ∨ e = e14V ∨ e = vAV)
        (a : InitialData 4 K) (t : K) (v : NonTop4) (hv : v ∈ S12) :
        upperProf P' (update a e t) 4 v = upperProf P' a 4 v := by
      refine upperProf_update_of_avoid hMA' (fun hw h' ↦ ?_) (fun hw ↦ ?_) a t
      · have hbit := congrArg (fun w : InitialVertex 4 ↦ w.1 4) h'
        have he4 : e.1 4 = false := by rcases he with rfl | rfl | rfl <;> decide
        simp [he4] at hbit
      · rcases hS12_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (try exact absurd (by decide) hw) <;>
          (rcases he with rfl | rfl | rfl <;> decide)
    have hL4_avoid (e : InitialVertex 4) (he : e = e04V ∨ e = e14V ∨ e = vAV)
        (a : InitialData 4 K) (t : K) (v : NonTop4) (hv : v ∈ S12) :
        (update a e t ∘ lowerInitSub 4) v = (a ∘ lowerInitSub 4) v := by
      dsimp only [Function.comp]
      have hne : lowerInitSub 4 v ≠ e := fun h' ↦ by
        rcases hS12_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rcases he with rfl | rfl | rfl <;> exact absurd h' (by decide))
      exact update_of_ne hne t a
    have hU2_S8'_avoid (e : InitialVertex 4) (he : e = e04V ∨ e = e14V ∨ e = vAV ∨ e = e24V)
        (a : InitialData 4 K) (t : K) (v : NonTop4) (hv : v ∈ S8') :
        upperProf P' (update a e t) 2 v = upperProf P' a 2 v := by
      refine upperProf_update_of_avoid hMA' (fun hw h' ↦ ?_) (fun hw ↦ ?_) a t
      · have hbit := congrArg (fun w : InitialVertex 4 ↦ w.1 3) h'
        dsimp only at hbit
        have he3 : e.1 3 = true := by rcases he with rfl | rfl | rfl | rfl <;> decide
        rw [he3] at hbit
        simp only [S8', Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact absurd hbit (by decide)
      · simp only [S8', Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (try exact absurd (by decide) hw) <;>
          (rcases he with rfl | rfl | rfl | rfl <;> decide)
    refine pairing14_support_eq hFhd hGhd hFhS hGhS hW_all 4 S8' w12SubB w02SubB (w1Sub 2) (w3Sub 3)
      e04V e14V vAV e24V (by decide) (by decide)
      (fun v hv ↦ by
        simp only [Finset.mem_erase] at hv
        rcases hS12_cases v hv.2.2.2.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hv.1 | exact absurd rfl hv.2.1 | exact absurd rfl hv.2.2.1 | exact absurd rfl hv.2.2.2.1 | decide)
      (by decide) hguard_ne (hcross_FG 4 (Or.inr rfl))
      (fun a ha ↦ (hunpack a ha).2.2.2.2) (fun a ha ↦ ((hunpack a ha).2.1 4).2.2.2.2)
      (fun a ha ↦ ((hunpack a ha).2.1 4).2.2.2.1)
      (fun a s t u v hv ↦ by
        rw [hU4_avoid vAV (Or.inr (Or.inr rfl)) _ u v hv,
          hU4_avoid e14V (Or.inr (Or.inl rfl)) _ t v hv, hU4_avoid e04V (Or.inl rfl) _ s v hv])
      (fun a s t u v hv ↦ by
        rw [hL4_avoid vAV (Or.inr (Or.inr rfl)) _ u v hv,
          hL4_avoid e14V (Or.inr (Or.inl rfl)) _ t v hv, hL4_avoid e04V (Or.inl rfl) _ s v hv])
      (fun a s t u v hv ↦ by
        rw [hU2_S8'_avoid vAV (Or.inr (Or.inr (Or.inl rfl))) _ u v hv,
          hU2_S8'_avoid e14V (Or.inr (Or.inl rfl)) _ t v hv, hU2_S8'_avoid e04V (Or.inl rfl) _ s v hv])
      (fun a t v hv ↦ hU2_S8'_avoid e24V (Or.inr (Or.inr (Or.inr rfl))) a t v hv)
      (fun a s t u hu hGL4 ↦ by
        let astu := update (update (update a e04V s) e14V t) vAV u
        have h1 : upperProf P' astu 2 w12SubB = s := by
          rw [upperProf_eq_of_lt_eq P' astu 2 w12SubB e04V (by decide) (by decide)]
          dsimp only [astu]; simp [update_of_ne (by decide : e04V ≠ vAV), update_of_ne (by decide : e04V ≠ e14V)]
        have h2 : upperProf P' astu 2 w02SubB = t := by
          rw [upperProf_eq_of_lt_eq P' astu 2 w02SubB e14V (by decide) (by decide)]
          dsimp only [astu]; simp [update_of_ne (by decide : e14V ≠ vAV)]
        have h3 : upperProf P' astu 2 (w1Sub 2) = u := by
          rw [upperProf_eq_of_lt_eq P' astu 2 (w1Sub 2) vAV (by decide) (by decide)]
          dsimp only [astu]; simp
        have hF4 : eval (astu ∘ lowerInitSub 4) Fh = eval (a ∘ lowerInitSub 4) Fh :=
          eval_congr_vars fun v hv ↦ by
            dsimp only [astu]
            rw [hL4_avoid vAV (Or.inr (Or.inr rfl)) _ u v (hFhS hv),
              hL4_avoid e14V (Or.inr (Or.inl rfl)) _ t v (hFhS hv),
              hL4_avoid e04V (Or.inl rfl) _ s v (hFhS hv)]
        have hG4 : eval (astu ∘ lowerInitSub 4) Gh = eval (a ∘ lowerInitSub 4) Gh :=
          eval_congr_vars fun v hv ↦ by
            dsimp only [astu]
            rw [hL4_avoid vAV (Or.inr (Or.inr rfl)) _ u v (hGhS hv),
              hL4_avoid e14V (Or.inr (Or.inl rfl)) _ t v (hGhS hv),
              hL4_avoid e04V (Or.inl rfl) _ s v (hGhS hv)]
        have hA4_ne : eval (astu ∘ lowerInitSub 4) (topASub P') ≠ 0 := by
          rw [hA', map_mul, eval_X, Function.comp, show lowerInitSub 4 w23SubB = vAV from by decide, hG4]
          have : astu vAV = u := by dsimp only [astu]; simp
          rw [this]; exact mul_ne_zero hu hGL4
        have h4 : upperProf P' astu 2 (w3Sub 3) =
            -s * t * (eval (a ∘ lowerInitSub 4) Fh / eval (a ∘ lowerInitSub 4) Gh) / u := by
          rw [show w3Sub 3 = upSlot 2 4 from by decide, upperProf_upSlot P' astu (by decide),
            hZ_mA 4 astu hA4_ne, hF4, hG4,
            show lowerInitSub 4 (w3Sub 0) = e04V from by decide,
            show lowerInitSub 4 (w3Sub 1) = e14V from by decide,
            show lowerInitSub 4 w23SubB = vAV from by decide]
          have hs' : astu e04V = s := by
            dsimp only [astu]; simp [update_of_ne (by decide : e04V ≠ vAV), update_of_ne (by decide : e04V ≠ e14V)]
          have ht' : astu e14V = t := by
            dsimp only [astu]; simp [update_of_ne (by decide : e14V ≠ vAV)]
          have hu' : astu vAV = u := by dsimp only [astu]; simp
          rw [hs', ht', hu']; field_simp [hu, hGL4]
        exact ⟨h1, h2, h3, h4⟩)
      hzd_S8'
  -- Combine `(D₂₃)` and `(D₂₄)` into 4-term expansion over `S₄` and kill via `hFhs1`!
  obtain ⟨F11, F12, F21, F22, h11v, h12v, h21v, h22v, hFh4⟩ :=
    four_term_decomp_of_two_pairings hFhd hFhS
      w13SubB w03SubB (w1Sub 3) (w3Sub 2) w12SubB w02SubB (w1Sub 2) (w3Sub 3)
      (by intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
          rcases hu with rfl | rfl | rfl | rfl <;> decide)
      (fun v hv h1 h2 ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
        rcases hS12_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl h1.1 | exact absurd rfl h1.2.1 | exact absurd rfl h1.2.2.1 | exact absurd rfl h1.2.2.2 |
                  exact absurd rfl h2.1 | exact absurd rfl h2.2.1 | exact absurd rfl h2.2.2.1 | exact absurd rfl h2.2.2.2 | decide)
      hD23 hD24
  rw [hFh4, map_add, map_add, map_add] at hFhs1
  simp only [map_mul, rename_X, rename_s1Collapse4_of_vars_S4 h11v, rename_s1Collapse4_of_vars_S4 h12v,
    rename_s1Collapse4_of_vars_S4 h21v, rename_s1Collapse4_of_vars_S4 h22v,
    show s1Collapse4 w13SubB = w12SubB from by decide,
    show s1Collapse4 w03SubB = w03SubB from by decide,
    show s1Collapse4 (w1Sub 3) = w1Sub 1 from by decide,
    show s1Collapse4 (w3Sub 2) = w3Sub 2 from by decide,
    show s1Collapse4 w12SubB = w12SubB from by decide,
    show s1Collapse4 w02SubB = w02SubB from by decide,
    show s1Collapse4 (w1Sub 2) = w1Sub 1 from by decide,
    show s1Collapse4 (w3Sub 3) = w3Sub 3 from by decide] at hFhs1
  let M11 : MvPolynomial NonTop4 K := X w12SubB * X w03SubB * X w12SubB * X w02SubB
  let M12 : MvPolynomial NonTop4 K := X w12SubB * X w03SubB * X (w1Sub 1)
  let M21 : MvPolynomial NonTop4 K := X (w1Sub 1) * X w12SubB * X w02SubB
  let M22 : MvPolynomial NonTop4 K := X (w1Sub 1) * X (w1Sub 1)
  have hsum : M11 * F11 + M12 * X (w3Sub 3) * F12 + M21 * X (w3Sub 2) * F21 +
      M22 * X (w3Sub 2) * X (w3Sub 3) * F22 = 0 := by
    dsimp only [M11, M12, M21, M22]; linear_combination hFhs1
  have hnot_y {v : NonTop4} (hv : v ∈ S4) : v ≠ w3Sub 2 ∧ v ≠ w3Sub 3 := by
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide
  have hnot_M (u : NonTop4) (hu : u = w3Sub 2 ∨ u = w3Sub 3) :
      u ∉ M11.vars ∧ u ∉ M12.vars ∧ u ∉ M21.vars ∧ u ∉ M22.vars := by
    have hX (w : NonTop4) (hne : u ≠ w) : u ∉ (X w : MvPolynomial NonTop4 K).vars := by
      rw [vars_X]; exact fun hm ↦ hne (Finset.mem_singleton.mp hm)
    have h1 : u ≠ w12SubB := by rcases hu with rfl | rfl <;> decide
    have h2 : u ≠ w03SubB := by rcases hu with rfl | rfl <;> decide
    have h3 : u ≠ w02SubB := by rcases hu with rfl | rfl <;> decide
    have h4 : u ≠ w1Sub 1 := by rcases hu with rfl | rfl <;> decide
    refine ⟨notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem (hX _ h1) (hX _ h2)) (hX _ h1)) (hX _ h3),
      notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem (hX _ h1) (hX _ h2)) (hX _ h4),
      notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem (hX _ h4) (hX _ h1)) (hX _ h3),
      notMem_vars_mul_of_notMem (hX _ h4) (hX _ h4)⟩
  obtain ⟨hF11, hF12, hF21, hF22⟩ := four_term_y2y3_kill
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (X_ne_zero _)) (X_ne_zero _))
    (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (X_ne_zero _))
    (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (X_ne_zero _))
    (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
    (fun Q hQ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hnot_M _ (Or.inl rfl)).1
      · exact (hnot_M _ (Or.inl rfl)).2.1
      · exact (hnot_M _ (Or.inl rfl)).2.2.1
      · exact (hnot_M _ (Or.inl rfl)).2.2.2
      · exact fun hm ↦ (hnot_y (h11v hm)).1 rfl
      · exact fun hm ↦ (hnot_y (h12v hm)).1 rfl
      · exact fun hm ↦ (hnot_y (h21v hm)).1 rfl
      · exact fun hm ↦ (hnot_y (h22v hm)).1 rfl)
    (fun Q hQ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hnot_M _ (Or.inr rfl)).1
      · exact (hnot_M _ (Or.inr rfl)).2.1
      · exact (hnot_M _ (Or.inr rfl)).2.2.1
      · exact (hnot_M _ (Or.inr rfl)).2.2.2
      · exact fun hm ↦ (hnot_y (h11v hm)).2 rfl
      · exact fun hm ↦ (hnot_y (h12v hm)).2 rfl
      · exact fun hm ↦ (hnot_y (h21v hm)).2 rfl
      · exact fun hm ↦ (hnot_y (h22v hm)).2 rfl)
    hsum
  apply hFh_ne
  rw [hFh4, hF11, hF12, hF21, hF22]; ring

set_option maxHeartbeats 800000 in
/-- **Closing Case `(mB-const)` (§7.2.3):**
`B = y₀ w₂₃ (1 + d y₁) F`, `A = y₁ (1 + d y₀)(1 + d w₂₃) G + d B` (`F, G ∈ K[S₁₂]` multiaffine
nonzero) is impossible for any `AllDegCandidate P` with `rename s1Collapse4 (topBSub P) = 0`! -/
theorem monomial_mB_const_kill [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    {F G : MvPolynomial NonTop4 K} (hF : ∀ v, F.degreeOf v ≤ 1) (hG : ∀ v, G.degreeOf v ≤ 1)
    (hFne : F ≠ 0) (hGne : G ≠ 0) (hFS : F.vars ⊆ S12) (hGS : G.vars ⊆ S12)
    (d : K)
    (hB : topBSub P = X (w3Sub 0) * X w23SubB * (1 + C d * X (w3Sub 1)) * F)
    (hA : topASub P = X (w3Sub 1) * (1 + C d * X (w3Sub 0)) * (1 + C d * X w23SubB) * G + C d * topBSub P) :
    False := by
  have hMA := h.multiAffine
  set P' := diagMobiusOn (Finset.univ : Finset (Vertex 4)) d P
  set Fh := diagMobiusOn S12 d F
  set Gh := diagMobiusOn S12 d G
  obtain ⟨hMA', hIrr', hSupp'⟩ := diagMobius_irred_fullSupport hMA h.irreducible h.fullSupport d
  obtain ⟨hA', hB'⟩ := diagMobiusOn_mB_form hMA d hF hG hFS hGS hB hA
  have hFhd : ∀ v, Fh.degreeOf v ≤ 1 := deg_le_one_diagMobiusOn S12 d F
  have hGhd : ∀ v, Gh.degreeOf v ≤ 1 := deg_le_one_diagMobiusOn S12 d G
  have hFhS : Fh.vars ⊆ S12 := vars_diagMobiusOn_subset S12 d F
  have hGhS : Gh.vars ⊆ S12 := vars_diagMobiusOn_subset S12 d G
  have hFh_ne : Fh ≠ 0 := fun h0 ↦ hFne (by dsimp only [Fh] at h0; rw [← diagMobiusOn_neg S12 d hF hFS, h0]; simp [diagMobiusOn])
  have hGh_ne : Gh ≠ 0 := fun h0 ↦ hGne (by dsimp only [Gh] at h0; rw [← diagMobiusOn_neg S12 d hG hGS, h0]; simp [diagMobiusOn])
  have hW_all : ∀ v ∈ S12, pairWronskian Fh Gh v ≠ 0 := fun v hv ↦
    pairWronskian_ne_zero_of_monomial_irred hMA' hIrr' hSupp' hFhd hGhd hFh_ne hGh_ne hFhS hGhS
      (Or.inr ⟨hA', hB'⟩) v hv
  have hFs1 : rename s1Collapse4 F = 0 := by
    rw [hB, map_mul, map_mul, map_mul, map_add, map_one, map_mul, rename_C, rename_X, rename_X, rename_X] at hBs1
    have h1ne : (1 + C d * X (s1Collapse4 (w3Sub 1)) : MvPolynomial NonTop4 K) ≠ 0 := fun h0 ↦ by
      have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0; simp at hev
    exact (mul_eq_zero.mp hBs1).resolve_left (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) h1ne)
  have hFhs1 : rename s1Collapse4 Fh = 0 := rename_s1Collapse4_diagMobiusOn_eq_zero d hF hFS hFs1
  have hA'_ne : topASub P' ≠ 0 := by rw [hA']; exact mul_ne_zero (X_ne_zero _) hGh_ne
  have hB'_ne : topBSub P' ≠ 0 := by rw [hB']; exact mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) hFh_ne
  have hAB'_ne : topASub P' + C d * topBSub P' ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (evalZeroVar (w3Sub 0)) h0
    rw [hA', hB', map_zero, map_add, map_mul, map_mul, map_mul, map_mul] at h0'
    have hy0_0 : evalZeroVar (w3Sub 0) (X (w3Sub 0) : MvPolynomial NonTop4 K) = 0 := by simp [evalZeroVar]
    have hy1_0 : evalZeroVar (w3Sub 0) (X (w3Sub 1) : MvPolynomial NonTop4 K) = X (w3Sub 1) := by
      simp [evalZeroVar, (by decide : w3Sub 1 ≠ w3Sub 0)]
    have hGh_0 : evalZeroVar (w3Sub 0) Gh = Gh := by
      unfold evalZeroVar; conv_rhs => rw [← aeval_X_left_apply (R := K) Gh]
      exact aeval_congr_vars fun v hv ↦ by
        have hne : v ≠ w3Sub 0 := fun h ↦ by subst h; exact absurd (hGhS hv) (by decide)
        simp [hne]
    rw [hy0_0, hy1_0, hGh_0, zero_mul, zero_mul, mul_zero, add_zero] at h0'
    exact mul_ne_zero (X_ne_zero _) hGh_ne h0'
  have hAB_ne : topASub P - C d * topBSub P ≠ 0 := by
    have hsub : topASub P - C d * topBSub P = X (w3Sub 1) * (1 + C d * X (w3Sub 0)) * (1 + C d * X w23SubB) * G := by
      rw [hA]; ring
    rw [hsub]
    have h1ne (v : NonTop4) : (1 + C d * X v : MvPolynomial NonTop4 K) ≠ 0 := fun h0 ↦ by
      have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0; simp at hev
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero _) (h1ne _)) (h1ne _)) hGne
  let guard : MvPolynomial (InitialVertex 4) K :=
    (∏ w : InitialVertex 4, (1 - C d * X w)) *
    (∏ m : Fin 5, rename (lowerInitSub m) (topASub P') *
      rename (lowerInitSub m) (topASub P' + C d * topBSub P') *
      rename (lowerInitSub m) (topBSub P')) *
    X e01V * clearedUpperEval P' 3 Gh * clearedUpperEval P' 4 Gh
  have hguard_ne : guard ≠ 0 := by
    have hprod1 : (∏ w : InitialVertex 4, (1 - C d * X w : MvPolynomial (InitialVertex 4) K)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun w _ hw ↦ by
        have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) hw; simp at hev
    have hprod2 : (∏ m : Fin 5, rename (lowerInitSub m) (topASub P') *
        rename (lowerInitSub m) (topASub P' + C d * topBSub P') *
        rename (lowerInitSub m) (topBSub P')) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ ↦ mul_ne_zero (mul_ne_zero
        (rename_lowerInitSub_ne_zero m hA'_ne) (rename_lowerInitSub_ne_zero m hAB'_ne))
        (rename_lowerInitSub_ne_zero m hB'_ne)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hprod1 hprod2) (X_ne_zero _))
      (clearedUpperEval_diagMobius_ne_zero h d hG hGne hGS hAB_ne 3))
      (clearedUpperEval_diagMobius_ne_zero h d hG hGne hGS hAB_ne 4)
  have hunpack (a : InitialData 4 K) (ha : eval a guard ≠ 0) :
      (∀ w : InitialVertex 4, 1 - d * a w ≠ 0) ∧
      (∀ m : Fin 5, eval (a ∘ lowerInitSub m) (topASub P') ≠ 0 ∧
        eval (a ∘ lowerInitSub m) (topASub P' + C d * topBSub P') ≠ 0 ∧
        eval (a ∘ lowerInitSub m) (topBSub P') ≠ 0 ∧
        eval (a ∘ lowerInitSub m) Gh ≠ 0 ∧
        eval (a ∘ lowerInitSub m) Fh ≠ 0) ∧
      a e01V ≠ 0 ∧
      eval (upperProf P' a 3) Gh ≠ 0 ∧
      eval (upperProf P' a 4) Gh ≠ 0 := by
    dsimp only [guard] at ha
    rw [map_mul, map_mul, map_mul, map_mul] at ha
    have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
    have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
    have h3 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
    have h4 := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
    have h5 := right_ne_zero_of_mul ha
    rw [map_prod] at h1 h2
    have hu1 : ∀ w, 1 - d * a w ≠ 0 := fun w ↦ by
      simpa [map_sub, map_one, map_mul, eval_C, eval_X] using (Finset.prod_ne_zero_iff.mp h1) w (Finset.mem_univ w)
    have huL : ∀ m : Fin 5, eval (a ∘ lowerInitSub m) (topASub P') ≠ 0 ∧
        eval (a ∘ lowerInitSub m) (topASub P' + C d * topBSub P') ≠ 0 ∧
        eval (a ∘ lowerInitSub m) (topBSub P') ≠ 0 ∧
        eval (a ∘ lowerInitSub m) Gh ≠ 0 ∧ eval (a ∘ lowerInitSub m) Fh ≠ 0 := fun m ↦ by
      have hm := (Finset.prod_ne_zero_iff.mp h2) m (Finset.mem_univ m)
      simp only [map_mul, eval_rename] at hm
      have hmA := left_ne_zero_of_mul (left_ne_zero_of_mul hm)
      have hmAB := right_ne_zero_of_mul (left_ne_zero_of_mul hm)
      have hmB := right_ne_zero_of_mul hm
      have hmG : eval (a ∘ lowerInitSub m) Gh ≠ 0 := by
        rw [hA', map_mul] at hmA; exact right_ne_zero_of_mul hmA
      have hmF : eval (a ∘ lowerInitSub m) Fh ≠ 0 := by
        rw [hB', map_mul, map_mul] at hmB; exact right_ne_zero_of_mul hmB
      exact ⟨hmA, hmAB, hmB, hmG, hmF⟩
    have haA'_la : ∀ m : Fin 5, eval a (lowerA4 (polyFn P') m) ≠ 0 := fun m ↦ by
      rw [lowerA4_eq_rename_topASub hMA', eval_rename]; exact (huL m).1
    rw [eval_clearedUpperEval 3 hGhd a (fun k _ ↦ haA'_la k)] at h4
    rw [eval_clearedUpperEval 4 hGhd a (fun k _ ↦ haA'_la k)] at h5
    exact ⟨hu1, huL, by simpa [eval_X] using h3, right_ne_zero_of_mul h4, right_ne_zero_of_mul h5⟩
  have hcross_FG (r : Fin 5) (hr : r = 3 ∨ r = 4) (a : InitialData 4 K) (ha : eval a guard ≠ 0) :
      eval (upperProf P' a 2) Fh * eval (upperProf P' a r) Gh =
        eval (upperProf P' a r) Fh * eval (upperProf P' a 2) Gh := by
    obtain ⟨hu1, huL, he01, _, _⟩ := hunpack a ha
    have hcr := cross_upperProf_diagMobius h d a hu1 (fun m ↦ (huL m).1) (fun m ↦ (huL m).2.1) 2 r
    dsimp only at hcr; rw [hA', hB'] at hcr; simp only [map_mul, eval_X] at hcr
    have hZ0_2 : upperProf P' a 2 (w3Sub 0) = lowerZ P' id a 0 := by
      rw [show w3Sub 0 = upSlot 2 0 from by decide, upperProf_upSlot P' a (by decide)]
    have hZ1_2 : upperProf P' a 2 (w3Sub 1) = lowerZ P' id a 1 := by
      rw [show w3Sub 1 = upSlot 2 1 from by decide, upperProf_upSlot P' a (by decide)]
    have hW_2 : upperProf P' a 2 w23SubB = a e01V :=
      upperProf_eq_of_lt_eq P' a 2 w23SubB e01V (by decide) (by decide)
    have hZ0_r : upperProf P' a r (w3Sub 0) = lowerZ P' id a 0 := by
      rcases hr with rfl | rfl
      · rw [show w3Sub 0 = upSlot 3 0 from by decide, upperProf_upSlot P' a (by decide)]
      · rw [show w3Sub 0 = upSlot 4 0 from by decide, upperProf_upSlot P' a (by decide)]
    have hZ1_r : upperProf P' a r (w3Sub 1) = lowerZ P' id a 1 := by
      rcases hr with rfl | rfl
      · rw [show w3Sub 1 = upSlot 3 1 from by decide, upperProf_upSlot P' a (by decide)]
      · rw [show w3Sub 1 = upSlot 4 1 from by decide, upperProf_upSlot P' a (by decide)]
    have hW_r : upperProf P' a r w23SubB = a e01V := by
      rcases hr with rfl | rfl
      · exact upperProf_eq_of_lt_eq P' a 3 w23SubB e01V (by decide) (by decide)
      · exact upperProf_eq_of_lt_eq P' a 4 w23SubB e01V (by decide) (by decide)
    have hZ_ne (m : Fin 5) : lowerZ P' id a m ≠ 0 := by
      rw [lowerZ_id_eq hMA' a m]; exact div_ne_zero (neg_ne_zero.mpr (huL m).2.2.1) (huL m).1
    rw [hZ0_2, hZ1_2, hW_2, hZ0_r, hZ1_r, hW_r] at hcr
    have hfac : (lowerZ P' id a 0 * lowerZ P' id a 1 * a e01V) *
        (eval (upperProf P' a 2) Fh * eval (upperProf P' a r) Gh -
         eval (upperProf P' a r) Fh * eval (upperProf P' a 2) Gh) = 0 := by linear_combination hcr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero (hZ_ne 0) (hZ_ne 1)) he01))
  have hZ_mB (m : Fin 5) (a : InitialData 4 K)
      (hAm : eval (a ∘ lowerInitSub m) (topASub P') ≠ 0) :
      lowerZ P' id a m =
        -(a (lowerInitSub m (w3Sub 0)) * a (lowerInitSub m w23SubB) / a (lowerInitSub m (w3Sub 1))) *
          (eval (a ∘ lowerInitSub m) Fh / eval (a ∘ lowerInitSub m) Gh) := by
    rw [hA'] at hAm
    rw [lowerZ_id_eq hMA' a m, hA', hB']
    simp only [map_mul, eval_X, Function.comp] at hAm ⊢
    have h1 := left_ne_zero_of_mul hAm; have h2 := right_ne_zero_of_mul hAm
    dsimp only [Fh, Gh] at h2 ⊢
    field_simp [h1, h2]
  have hS12_cases : ∀ v ∈ S12,
      v = bSubB ∨ v = w1Sub 0 ∨ v = w1Sub 1 ∨ v = w1Sub 2 ∨ v = w1Sub 3 ∨
      v = w01SubB ∨ v = w02SubB ∨ v = w03SubB ∨ v = w12SubB ∨ v = w13SubB ∨
      v = w3Sub 2 ∨ v = w3Sub 3 := by
    intro v hv
    have hv_eq : v.1 = fun i ↦ if i = 0 then v.1 0 else if i = 1 then v.1 1 else if i = 2 then v.1 2 else v.1 3 := by
      ext i; fin_cases i <;> rfl
    have hbool : ∀ b0 b1 b2 b3 : Bool,
        let w : Vertex 4 := fun i ↦ if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3
        w ≠ top4V → w ≠ (w3Sub 0).1 → w ≠ (w3Sub 1).1 → w ≠ w23SubB.1 →
        w = bSubB.1 ∨ w = (w1Sub 0).1 ∨ w = (w1Sub 1).1 ∨ w = (w1Sub 2).1 ∨ w = (w1Sub 3).1 ∨
        w = w01SubB.1 ∨ w = w02SubB.1 ∨ w = w03SubB.1 ∨ w = w12SubB.1 ∨ w = w13SubB.1 ∨
        w = (w3Sub 2).1 ∨ w = (w3Sub 3).1 := by
      intro b0 b1 b2 b3; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    have hne : v.1 ≠ (w3Sub 0).1 ∧ v.1 ≠ (w3Sub 1).1 ∧ v.1 ≠ w23SubB.1 := by
      simp only [S12, Finset.mem_erase] at hv
      exact ⟨fun h ↦ hv.2.2.1 (Subtype.ext h), fun h ↦ hv.2.1 (Subtype.ext h), fun h ↦ hv.1 (Subtype.ext h)⟩
    rcases hbool (v.1 0) (v.1 1) (v.1 2) (v.1 3) (hv_eq ▸ v.2) (hv_eq ▸ hne.1) (hv_eq ▸ hne.2.1) (hv_eq ▸ hne.2.2) with
      h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl (Subtype.ext (hv_eq.trans h))
    · exact Or.inr (Or.inl (Subtype.ext (hv_eq.trans h)))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hv_eq.trans h))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext (hv_eq.trans h))))))))))))
  have hzd_S8 (g_extra : MvPolynomial (InitialVertex 4) K) (hg : g_extra ≠ 0)
      (H : MvPolynomial NonTop4 K) (hHS : H.vars ⊆ S8)
      (heq : ∀ a : InitialData 4 K, eval a (guard * g_extra) ≠ 0 → eval (upperProf P' a 2) H = 0) : H = 0 := by
    refine eq_zero_of_eval_upperProf2_eq_zero hMA' hFhd hGhd hFhS hGhS (hW_all (w3Sub 2) (by decide))
      4 (by decide) e24V (w3Sub 3) S8 (by decide) (by decide)
      (fun v hv ↦ by
        simp only [S8, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact absurd rfl hv.1)
      (fun v hv hw ↦ by
        simp only [S8, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · intro h'; exact absurd (show Fin.insertNth 2 true bSubB.1 = e24V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true (w1Sub 0).1 = e24V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true (w1Sub 1).1 = e24V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true (w1Sub 2).1 = e24V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true w01SubB.1 = e24V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true w02SubB.1 = e24V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true w12SubB.1 = e24V.1 from congrArg Subtype.val h') (by decide)
        · exact absurd rfl hv.1)
      ⟨-(X e04V * X vAV), X e14V, neg_ne_zero.mpr (mul_ne_zero (X_ne_zero _) (X_ne_zero _)), X_ne_zero _,
        fun hm ↦ by
          rw [vars_neg] at hm
          rcases Finset.mem_union.mp (vars_mul _ _ hm) with h1 | h2
          · rw [vars_X] at h1; exact absurd (Finset.mem_singleton.mp h1) (by decide)
          · rw [vars_X] at h2; exact absurd (Finset.mem_singleton.mp h2) (by decide),
        fun hm ↦ by rw [vars_X] at hm; exact absurd (Finset.mem_singleton.mp hm) (by decide),
        fun a hA4 hG4 _ he14 ↦ by
          rw [eval_rename] at hA4
          rw [hZ_mB 4 a hA4, show lowerInitSub 4 (w3Sub 0) = e04V from by decide,
            show lowerInitSub 4 (w3Sub 1) = e14V from by decide,
            show lowerInitSub 4 w23SubB = vAV from by decide]
          simp only [map_neg, map_mul, eval_X] at he14 ⊢; field_simp [he14, hG4]⟩
      (mul_ne_zero hguard_ne hg)
      (fun a ha ↦ ((hunpack a (left_ne_zero_of_mul (by rwa [map_mul] at ha))).2.1 4).1)
      (fun a ha ↦ ((hunpack a (left_ne_zero_of_mul (by rwa [map_mul] at ha))).2.1 4).2.2.2.1)
      hHS heq
  have hzd_S8' (g_extra : MvPolynomial (InitialVertex 4) K) (hg : g_extra ≠ 0)
      (H : MvPolynomial NonTop4 K) (hHS : H.vars ⊆ S8')
      (heq : ∀ a : InitialData 4 K, eval a (guard * g_extra) ≠ 0 → eval (upperProf P' a 2) H = 0) : H = 0 := by
    refine eq_zero_of_eval_upperProf2_eq_zero hMA' hFhd hGhd hFhS hGhS (hW_all (w3Sub 2) (by decide))
      3 (by decide) e23V (w3Sub 2) S8' (by decide) (by decide)
      (fun v hv ↦ by
        simp only [S8', Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact absurd rfl hv.1)
      (fun v hv hw ↦ by
        simp only [S8', Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · intro h'; exact absurd (show Fin.insertNth 2 true bSubB.1 = e23V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true (w1Sub 0).1 = e23V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true (w1Sub 1).1 = e23V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true (w1Sub 3).1 = e23V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true w01SubB.1 = e23V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true w03SubB.1 = e23V.1 from congrArg Subtype.val h') (by decide)
        · intro h'; exact absurd (show Fin.insertNth 2 true w13SubB.1 = e23V.1 from congrArg Subtype.val h') (by decide)
        · exact absurd rfl hv.1)
      ⟨-(X e03V * X w23_3V), X e13V, neg_ne_zero.mpr (mul_ne_zero (X_ne_zero _) (X_ne_zero _)), X_ne_zero _,
        fun hm ↦ by
          rw [vars_neg] at hm
          rcases Finset.mem_union.mp (vars_mul _ _ hm) with h1 | h2
          · rw [vars_X] at h1; exact absurd (Finset.mem_singleton.mp h1) (by decide)
          · rw [vars_X] at h2; exact absurd (Finset.mem_singleton.mp h2) (by decide),
        fun hm ↦ by rw [vars_X] at hm; exact absurd (Finset.mem_singleton.mp hm) (by decide),
        fun a hA3 hG3 _ he13 ↦ by
          rw [eval_rename] at hA3
          rw [hZ_mB 3 a hA3, show lowerInitSub 3 (w3Sub 0) = e03V from by decide,
            show lowerInitSub 3 (w3Sub 1) = e13V from by decide,
            show lowerInitSub 3 w23SubB = w23_3V from by decide]
          simp only [map_neg, map_mul, eval_X] at he13 ⊢; field_simp [he13, hG3]⟩
      (mul_ne_zero hguard_ne hg)
      (fun a ha ↦ ((hunpack a (left_ne_zero_of_mul (by rwa [map_mul] at ha))).2.1 3).1)
      (fun a ha ↦ ((hunpack a (left_ne_zero_of_mul (by rwa [map_mul] at ha))).2.1 3).2.2.2.1)
      hHS heq
  -- Direct `(D₂₃^mB)` via `pairing14_support_eq`:
  have hD23 : Fh = X w13SubB * X (w1Sub 3) * coeff4 w13SubB (w1Sub 3) w03SubB (w3Sub 2) Fh true true false false +
      X w03SubB * X (w3Sub 2) * coeff4 w13SubB (w1Sub 3) w03SubB (w3Sub 2) Fh false false true true := by
    have hU3_avoid (e : InitialVertex 4) (he : e = e03V ∨ e = w23_3V ∨ e = e13V)
        (a : InitialData 4 K) (t : K) (v : NonTop4) (hv : v ∈ S12) :
        upperProf P' (update a e t) 3 v = upperProf P' a 3 v := by
      refine upperProf_update_of_avoid hMA' (fun hw h' ↦ ?_) (fun hw ↦ ?_) a t
      · have hbit := congrArg (fun w : InitialVertex 4 ↦ w.1 3) h'
        have he3 : e.1 3 = false := by rcases he with rfl | rfl | rfl <;> decide
        simp [he3] at hbit
      · rcases hS12_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (try exact absurd (by decide) hw) <;>
          (rcases he with rfl | rfl | rfl <;> decide)
    have hL3_avoid (e : InitialVertex 4) (he : e = e03V ∨ e = w23_3V ∨ e = e13V)
        (a : InitialData 4 K) (t : K) (v : NonTop4) (hv : v ∈ S12) :
        (update a e t ∘ lowerInitSub 3) v = (a ∘ lowerInitSub 3) v := by
      dsimp only [Function.comp]
      have hne : lowerInitSub 3 v ≠ e := fun h' ↦ by
        rcases hS12_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rcases he with rfl | rfl | rfl <;> exact absurd h' (by decide))
      exact update_of_ne hne t a
    have hU2_S8_avoid (e : InitialVertex 4) (he : e = e03V ∨ e = w23_3V ∨ e = e13V ∨ e = e23V)
        (a : InitialData 4 K) (t : K) (v : NonTop4) (hv : v ∈ S8) :
        upperProf P' (update a e t) 2 v = upperProf P' a 2 v := by
      refine upperProf_update_of_avoid hMA' (fun hw h' ↦ ?_) (fun hw ↦ ?_) a t
      · have hbit := congrArg (fun w : InitialVertex 4 ↦ w.1 4) h'
        dsimp only at hbit
        have he4 : e.1 4 = true := by rcases he with rfl | rfl | rfl | rfl <;> decide
        rw [he4] at hbit
        simp only [S8, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact absurd hbit (by decide)
      · simp only [S8, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (try exact absurd (by decide) hw) <;>
          (rcases he with rfl | rfl | rfl | rfl <;> decide)
    refine pairing14_support_eq hFhd hGhd hFhS hGhS hW_all 3 S8 w13SubB (w1Sub 3) w03SubB (w3Sub 2)
      e03V w23_3V e13V e23V (by decide) (by decide)
      (fun v hv ↦ by
        simp only [Finset.mem_erase] at hv
        rcases hS12_cases v hv.2.2.2.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hv.1 | exact absurd rfl hv.2.1 | exact absurd rfl hv.2.2.1 | exact absurd rfl hv.2.2.2.1 | decide)
      (by decide) hguard_ne (hcross_FG 3 (Or.inl rfl))
      (fun a ha ↦ (hunpack a ha).2.2.2.1) (fun a ha ↦ ((hunpack a ha).2.1 3).2.2.2.2)
      (fun a ha ↦ ((hunpack a ha).2.1 3).2.2.2.1)
      (fun a s t u v hv ↦ by
        rw [hU3_avoid e13V (Or.inr (Or.inr rfl)) _ u v hv,
          hU3_avoid w23_3V (Or.inr (Or.inl rfl)) _ t v hv, hU3_avoid e03V (Or.inl rfl) _ s v hv])
      (fun a s t u v hv ↦ by
        rw [hL3_avoid e13V (Or.inr (Or.inr rfl)) _ u v hv,
          hL3_avoid w23_3V (Or.inr (Or.inl rfl)) _ t v hv, hL3_avoid e03V (Or.inl rfl) _ s v hv])
      (fun a s t u v hv ↦ by
        rw [hU2_S8_avoid e13V (Or.inr (Or.inr (Or.inl rfl))) _ u v hv,
          hU2_S8_avoid w23_3V (Or.inr (Or.inl rfl)) _ t v hv, hU2_S8_avoid e03V (Or.inl rfl) _ s v hv])
      (fun a t v hv ↦ hU2_S8_avoid e23V (Or.inr (Or.inr (Or.inr rfl))) a t v hv)
      (fun a s t u hu hGL3 ↦ by
        let astu := update (update (update a e03V s) w23_3V t) e13V u
        have h1 : upperProf P' astu 2 w13SubB = s := by
          rw [upperProf_eq_of_lt_eq P' astu 2 w13SubB e03V (by decide) (by decide)]
          dsimp only [astu]; simp [update_of_ne (by decide : e03V ≠ e13V), update_of_ne (by decide : e03V ≠ w23_3V)]
        have h2 : upperProf P' astu 2 (w1Sub 3) = t := by
          rw [upperProf_eq_of_lt_eq P' astu 2 (w1Sub 3) w23_3V (by decide) (by decide)]
          dsimp only [astu]; simp [update_of_ne (by decide : w23_3V ≠ e13V)]
        have h3 : upperProf P' astu 2 w03SubB = u := by
          rw [upperProf_eq_of_lt_eq P' astu 2 w03SubB e13V (by decide) (by decide)]
          dsimp only [astu]; simp
        have hF3 : eval (astu ∘ lowerInitSub 3) Fh = eval (a ∘ lowerInitSub 3) Fh :=
          eval_congr_vars fun v hv ↦ by
            dsimp only [astu]
            rw [hL3_avoid e13V (Or.inr (Or.inr rfl)) _ u v (hFhS hv),
              hL3_avoid w23_3V (Or.inr (Or.inl rfl)) _ t v (hFhS hv),
              hL3_avoid e03V (Or.inl rfl) _ s v (hFhS hv)]
        have hG3 : eval (astu ∘ lowerInitSub 3) Gh = eval (a ∘ lowerInitSub 3) Gh :=
          eval_congr_vars fun v hv ↦ by
            dsimp only [astu]
            rw [hL3_avoid e13V (Or.inr (Or.inr rfl)) _ u v (hGhS hv),
              hL3_avoid w23_3V (Or.inr (Or.inl rfl)) _ t v (hGhS hv),
              hL3_avoid e03V (Or.inl rfl) _ s v (hGhS hv)]
        have hA3_ne : eval (astu ∘ lowerInitSub 3) (topASub P') ≠ 0 := by
          rw [hA', map_mul, eval_X, Function.comp, show lowerInitSub 3 (w3Sub 1) = e13V from by decide, hG3]
          have : astu e13V = u := by dsimp only [astu]; simp
          rw [this]; exact mul_ne_zero hu hGL3
        have h4 : upperProf P' astu 2 (w3Sub 2) =
            -s * t * (eval (a ∘ lowerInitSub 3) Fh / eval (a ∘ lowerInitSub 3) Gh) / u := by
          rw [show w3Sub 2 = upSlot 2 3 from by decide, upperProf_upSlot P' astu (by decide),
            hZ_mB 3 astu hA3_ne, hF3, hG3,
            show lowerInitSub 3 (w3Sub 0) = e03V from by decide,
            show lowerInitSub 3 (w3Sub 1) = e13V from by decide,
            show lowerInitSub 3 w23SubB = w23_3V from by decide]
          have hs' : astu e03V = s := by
            dsimp only [astu]; simp [update_of_ne (by decide : e03V ≠ e13V), update_of_ne (by decide : e03V ≠ w23_3V)]
          have ht' : astu w23_3V = t := by
            dsimp only [astu]; simp [update_of_ne (by decide : w23_3V ≠ e13V)]
          have hu' : astu e13V = u := by dsimp only [astu]; simp
          rw [hs', ht', hu']; field_simp [hu, hGL3]
        exact ⟨h1, h2, h3, h4⟩)
      hzd_S8
  -- Direct `(D₂₄^mB)` via `pairing14_support_eq`:
  have hD24 : Fh = X w12SubB * X (w1Sub 2) * coeff4 w12SubB (w1Sub 2) w02SubB (w3Sub 3) Fh true true false false +
      X w02SubB * X (w3Sub 3) * coeff4 w12SubB (w1Sub 2) w02SubB (w3Sub 3) Fh false false true true := by
    have hU4_avoid (e : InitialVertex 4) (he : e = e04V ∨ e = vAV ∨ e = e14V)
        (a : InitialData 4 K) (t : K) (v : NonTop4) (hv : v ∈ S12) :
        upperProf P' (update a e t) 4 v = upperProf P' a 4 v := by
      refine upperProf_update_of_avoid hMA' (fun hw h' ↦ ?_) (fun hw ↦ ?_) a t
      · have hbit := congrArg (fun w : InitialVertex 4 ↦ w.1 4) h'
        have he4 : e.1 4 = false := by rcases he with rfl | rfl | rfl <;> decide
        simp [he4] at hbit
      · rcases hS12_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (try exact absurd (by decide) hw) <;>
          (rcases he with rfl | rfl | rfl <;> decide)
    have hL4_avoid (e : InitialVertex 4) (he : e = e04V ∨ e = vAV ∨ e = e14V)
        (a : InitialData 4 K) (t : K) (v : NonTop4) (hv : v ∈ S12) :
        (update a e t ∘ lowerInitSub 4) v = (a ∘ lowerInitSub 4) v := by
      dsimp only [Function.comp]
      have hne : lowerInitSub 4 v ≠ e := fun h' ↦ by
        rcases hS12_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rcases he with rfl | rfl | rfl <;> exact absurd h' (by decide))
      exact update_of_ne hne t a
    have hU2_S8'_avoid (e : InitialVertex 4) (he : e = e04V ∨ e = vAV ∨ e = e14V ∨ e = e24V)
        (a : InitialData 4 K) (t : K) (v : NonTop4) (hv : v ∈ S8') :
        upperProf P' (update a e t) 2 v = upperProf P' a 2 v := by
      refine upperProf_update_of_avoid hMA' (fun hw h' ↦ ?_) (fun hw ↦ ?_) a t
      · have hbit := congrArg (fun w : InitialVertex 4 ↦ w.1 3) h'
        dsimp only at hbit
        have he3 : e.1 3 = true := by rcases he with rfl | rfl | rfl | rfl <;> decide
        rw [he3] at hbit
        simp only [S8', Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact absurd hbit (by decide)
      · simp only [S8', Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (try exact absurd (by decide) hw) <;>
          (rcases he with rfl | rfl | rfl | rfl <;> decide)
    refine pairing14_support_eq hFhd hGhd hFhS hGhS hW_all 4 S8' w12SubB (w1Sub 2) w02SubB (w3Sub 3)
      e04V vAV e14V e24V (by decide) (by decide)
      (fun v hv ↦ by
        simp only [Finset.mem_erase] at hv
        rcases hS12_cases v hv.2.2.2.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hv.1 | exact absurd rfl hv.2.1 | exact absurd rfl hv.2.2.1 | exact absurd rfl hv.2.2.2.1 | decide)
      (by decide) hguard_ne (hcross_FG 4 (Or.inr rfl))
      (fun a ha ↦ (hunpack a ha).2.2.2.2) (fun a ha ↦ ((hunpack a ha).2.1 4).2.2.2.2)
      (fun a ha ↦ ((hunpack a ha).2.1 4).2.2.2.1)
      (fun a s t u v hv ↦ by
        rw [hU4_avoid e14V (Or.inr (Or.inr rfl)) _ u v hv,
          hU4_avoid vAV (Or.inr (Or.inl rfl)) _ t v hv, hU4_avoid e04V (Or.inl rfl) _ s v hv])
      (fun a s t u v hv ↦ by
        rw [hL4_avoid e14V (Or.inr (Or.inr rfl)) _ u v hv,
          hL4_avoid vAV (Or.inr (Or.inl rfl)) _ t v hv, hL4_avoid e04V (Or.inl rfl) _ s v hv])
      (fun a s t u v hv ↦ by
        rw [hU2_S8'_avoid e14V (Or.inr (Or.inr (Or.inl rfl))) _ u v hv,
          hU2_S8'_avoid vAV (Or.inr (Or.inl rfl)) _ t v hv, hU2_S8'_avoid e04V (Or.inl rfl) _ s v hv])
      (fun a t v hv ↦ hU2_S8'_avoid e24V (Or.inr (Or.inr (Or.inr rfl))) a t v hv)
      (fun a s t u hu hGL4 ↦ by
        let astu := update (update (update a e04V s) vAV t) e14V u
        have h1 : upperProf P' astu 2 w12SubB = s := by
          rw [upperProf_eq_of_lt_eq P' astu 2 w12SubB e04V (by decide) (by decide)]
          dsimp only [astu]; simp [update_of_ne (by decide : e04V ≠ e14V), update_of_ne (by decide : e04V ≠ vAV)]
        have h2 : upperProf P' astu 2 (w1Sub 2) = t := by
          rw [upperProf_eq_of_lt_eq P' astu 2 (w1Sub 2) vAV (by decide) (by decide)]
          dsimp only [astu]; simp [update_of_ne (by decide : vAV ≠ e14V)]
        have h3 : upperProf P' astu 2 w02SubB = u := by
          rw [upperProf_eq_of_lt_eq P' astu 2 w02SubB e14V (by decide) (by decide)]
          dsimp only [astu]; simp
        have hF4 : eval (astu ∘ lowerInitSub 4) Fh = eval (a ∘ lowerInitSub 4) Fh :=
          eval_congr_vars fun v hv ↦ by
            dsimp only [astu]
            rw [hL4_avoid e14V (Or.inr (Or.inr rfl)) _ u v (hFhS hv),
              hL4_avoid vAV (Or.inr (Or.inl rfl)) _ t v (hFhS hv),
              hL4_avoid e04V (Or.inl rfl) _ s v (hFhS hv)]
        have hG4 : eval (astu ∘ lowerInitSub 4) Gh = eval (a ∘ lowerInitSub 4) Gh :=
          eval_congr_vars fun v hv ↦ by
            dsimp only [astu]
            rw [hL4_avoid e14V (Or.inr (Or.inr rfl)) _ u v (hGhS hv),
              hL4_avoid vAV (Or.inr (Or.inl rfl)) _ t v (hGhS hv),
              hL4_avoid e04V (Or.inl rfl) _ s v (hGhS hv)]
        have hA4_ne : eval (astu ∘ lowerInitSub 4) (topASub P') ≠ 0 := by
          rw [hA', map_mul, eval_X, Function.comp, show lowerInitSub 4 (w3Sub 1) = e14V from by decide, hG4]
          have : astu e14V = u := by dsimp only [astu]; simp
          rw [this]; exact mul_ne_zero hu hGL4
        have h4 : upperProf P' astu 2 (w3Sub 3) =
            -s * t * (eval (a ∘ lowerInitSub 4) Fh / eval (a ∘ lowerInitSub 4) Gh) / u := by
          rw [show w3Sub 3 = upSlot 2 4 from by decide, upperProf_upSlot P' astu (by decide),
            hZ_mB 4 astu hA4_ne, hF4, hG4,
            show lowerInitSub 4 (w3Sub 0) = e04V from by decide,
            show lowerInitSub 4 (w3Sub 1) = e14V from by decide,
            show lowerInitSub 4 w23SubB = vAV from by decide]
          have hs' : astu e04V = s := by
            dsimp only [astu]; simp [update_of_ne (by decide : e04V ≠ e14V), update_of_ne (by decide : e04V ≠ vAV)]
          have ht' : astu vAV = t := by
            dsimp only [astu]; simp [update_of_ne (by decide : vAV ≠ e14V)]
          have hu' : astu e14V = u := by dsimp only [astu]; simp
          rw [hs', ht', hu']; field_simp [hu, hGL4]
        exact ⟨h1, h2, h3, h4⟩)
      hzd_S8'
  -- Combine `(D₂₃^mB)` and `(D₂₄^mB)` into 4-term expansion over `S₄` and kill via `hFhs1`!
  obtain ⟨F11, F12, F21, F22, h11v, h12v, h21v, h22v, hFh4⟩ :=
    four_term_decomp_of_two_pairings hFhd hFhS
      w13SubB (w1Sub 3) w03SubB (w3Sub 2) w12SubB (w1Sub 2) w02SubB (w3Sub 3)
      (by intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
          rcases hu with rfl | rfl | rfl | rfl <;> decide)
      (fun v hv h1 h2 ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
        rcases hS12_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl h1.1 | exact absurd rfl h1.2.1 | exact absurd rfl h1.2.2.1 | exact absurd rfl h1.2.2.2 |
                  exact absurd rfl h2.1 | exact absurd rfl h2.2.1 | exact absurd rfl h2.2.2.1 | exact absurd rfl h2.2.2.2 | decide)
      hD23 hD24
  rw [hFh4, map_add, map_add, map_add] at hFhs1
  simp only [map_mul, rename_X, rename_s1Collapse4_of_vars_S4 h11v, rename_s1Collapse4_of_vars_S4 h12v,
    rename_s1Collapse4_of_vars_S4 h21v, rename_s1Collapse4_of_vars_S4 h22v,
    show s1Collapse4 w13SubB = w12SubB from by decide,
    show s1Collapse4 w03SubB = w03SubB from by decide,
    show s1Collapse4 (w1Sub 3) = w1Sub 1 from by decide,
    show s1Collapse4 (w3Sub 2) = w3Sub 2 from by decide,
    show s1Collapse4 w12SubB = w12SubB from by decide,
    show s1Collapse4 w02SubB = w02SubB from by decide,
    show s1Collapse4 (w1Sub 2) = w1Sub 1 from by decide,
    show s1Collapse4 (w3Sub 3) = w3Sub 3 from by decide] at hFhs1
  let M11 : MvPolynomial NonTop4 K := X w12SubB * X (w1Sub 1) * X w12SubB * X (w1Sub 1)
  let M12 : MvPolynomial NonTop4 K := X w12SubB * X (w1Sub 1) * X w02SubB
  let M21 : MvPolynomial NonTop4 K := X w03SubB * X w12SubB * X (w1Sub 1)
  let M22 : MvPolynomial NonTop4 K := X w03SubB * X w02SubB
  have hsum : M11 * F11 + M12 * X (w3Sub 3) * F12 + M21 * X (w3Sub 2) * F21 +
      M22 * X (w3Sub 2) * X (w3Sub 3) * F22 = 0 := by
    dsimp only [M11, M12, M21, M22]; linear_combination hFhs1
  have hnot_y {v : NonTop4} (hv : v ∈ S4) : v ≠ w3Sub 2 ∧ v ≠ w3Sub 3 := by
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide
  have hnot_M (u : NonTop4) (hu : u = w3Sub 2 ∨ u = w3Sub 3) :
      u ∉ M11.vars ∧ u ∉ M12.vars ∧ u ∉ M21.vars ∧ u ∉ M22.vars := by
    have hX (w : NonTop4) (hne : u ≠ w) : u ∉ (X w : MvPolynomial NonTop4 K).vars := by
      rw [vars_X]; exact fun hm ↦ hne (Finset.mem_singleton.mp hm)
    have h1 : u ≠ w12SubB := by rcases hu with rfl | rfl <;> decide
    have h2 : u ≠ w03SubB := by rcases hu with rfl | rfl <;> decide
    have h3 : u ≠ w02SubB := by rcases hu with rfl | rfl <;> decide
    have h4 : u ≠ w1Sub 1 := by rcases hu with rfl | rfl <;> decide
    refine ⟨notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem (hX _ h1) (hX _ h4)) (hX _ h1)) (hX _ h4),
      notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem (hX _ h1) (hX _ h4)) (hX _ h3),
      notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem (hX _ h2) (hX _ h1)) (hX _ h4),
      notMem_vars_mul_of_notMem (hX _ h2) (hX _ h3)⟩
  obtain ⟨hF11, hF12, hF21, hF22⟩ := four_term_y2y3_kill
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (X_ne_zero _)) (X_ne_zero _))
    (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (X_ne_zero _))
    (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (X_ne_zero _))
    (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
    (fun Q hQ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hnot_M _ (Or.inl rfl)).1
      · exact (hnot_M _ (Or.inl rfl)).2.1
      · exact (hnot_M _ (Or.inl rfl)).2.2.1
      · exact (hnot_M _ (Or.inl rfl)).2.2.2
      · exact fun hm ↦ (hnot_y (h11v hm)).1 rfl
      · exact fun hm ↦ (hnot_y (h12v hm)).1 rfl
      · exact fun hm ↦ (hnot_y (h21v hm)).1 rfl
      · exact fun hm ↦ (hnot_y (h22v hm)).1 rfl)
    (fun Q hQ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hnot_M _ (Or.inr rfl)).1
      · exact (hnot_M _ (Or.inr rfl)).2.1
      · exact (hnot_M _ (Or.inr rfl)).2.2.1
      · exact (hnot_M _ (Or.inr rfl)).2.2.2
      · exact fun hm ↦ (hnot_y (h11v hm)).2 rfl
      · exact fun hm ↦ (hnot_y (h12v hm)).2 rfl
      · exact fun hm ↦ (hnot_y (h21v hm)).2 rfl
      · exact fun hm ↦ (hnot_y (h22v hm)).2 rfl)
    hsum
  apply hFh_ne
  rw [hFh4, hF11, hF12, hF21, hF22]; ring

end BranchIIbStep4A

end
end IntegrableSystems.BHCC.GlobalO1LevelInf
