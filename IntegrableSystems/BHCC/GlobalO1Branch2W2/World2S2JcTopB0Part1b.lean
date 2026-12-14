module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcTopB0Part1

/-!
# World II Subcase S2 (`G ≡ 0`, `Q ∈ J_c`) with `topB(Q) = 0`: Part 1b (Theorem 3 Shared Sweep Engine & Step 3.1)

Pure-kernel formalization of the shared Step 3.1(3)/3.2B(3) sweep engine and Step 3.1 of
`docs/conjectures/o1-s2-jc-topb0-proof.md` (accepted in `20261202-O1-s2-jc-topb0-r3`) over
**every infinite field `K` of arbitrary characteristic**:

- **Section 0:** Shared UFD / divisibility / degree-`≤ 2` elimination / pair-collapse / pullback
  / hypersurface Möbius-peeling helpers.
- **Section 1:** Shared Step 3.1(3) / Step 3.2B(3) full-rank sweep engine
  `false_of_sweep_upper0_on_le2_factor` (Claim A + Lemma-3.0 `|D| ≥ 2` shortcut +
  `{w₂ - w₃, w₀ - w₁}` private-variable sweep) + maximal-weight factor selector
  `exists_max_weight_le2_wLow_factor` and `not_dvd_lower_of_max_weight`.
- **Section 2 (Step 3.1):** `not_dvd_y1_y2_Bhat` (elimination of `B = y₀ y₁ y₂ y₃ · B''`).

Steps 3.2A, 3.2B, and top-level Theorem 3 (`not_dvd_y1_and_not_dvd_y2_Bhat`) follow in
`World2S2JcTopB0Part1c.lean`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc
open IntegrableSystems.BHCC.GlobalO1LevelInf

noncomputable section

section TopB0Part1b

variable {K : Type*} [Field K]

/-! ## Section 0. Shared Algebraic, Pair-Collapse, and Face-Pullback Helpers -/

theorem notMem_vars_iff_degreeOf_eq_zero {σ : Type*} [DecidableEq σ] {v : σ}
    {F : MvPolynomial σ K} : v ∉ F.vars ↔ F.degreeOf v = 0 := by
  rw [← not_iff_not, not_not, mem_vars_iff_degreeOf_ne_zero]

theorem isUnit_C_of_ne_zero {σ : Type*} {c : K} (hc : c ≠ 0) :
    IsUnit (C c : MvPolynomial σ K) :=
  (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

theorem rename_congr_on_vars {σ τ : Type*} [DecidableEq σ] {f g : σ → τ}
    {F : MvPolynomial σ K} (h : ∀ u ∈ F.vars, f u = g u) :
    rename f F = rename g F := by
  conv_lhs => rw [F.as_sum, map_sum]
  conv_rhs => rw [F.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [monomial_eq, map_mul, map_mul, rename_C, rename_C, Finsupp.prod, map_prod, map_prod]
  congr 1; refine Finset.prod_congr rfl fun u hu ↦ ?_
  rw [map_pow, map_pow, rename_X, rename_X, h u ((mem_vars_iff_mem_support u).mpr ⟨m, hm, hu⟩)]

theorem pderiv_mul' {σ : Type*} [DecidableEq σ] (v : σ) (F G : MvPolynomial σ K) :
    pderiv v (F * G) = F * pderiv v G + G * pderiv v F :=
  Derivation.leibniz _ F G

theorem upperInitMap_val_of_le2 (r : Fin 5) (u : NonTop4) (hw : Cube.weight u.1 ≤ 2) :
    upperInitMap r u = ⟨Fin.insertNth r true u.1, upperInitMap_weight_lt4 r u hw⟩ :=
  dif_pos (upperInitMap_weight_lt4 r u hw)

theorem degreeOf_rename_upperInitMap_le {r : Fin 5} {P : MvPolynomial NonTop4 K}
    (hwt : ∀ u ∈ P.vars, Cube.weight u.1 ≤ 2) (hdeg : ∀ u : NonTop4, P.degreeOf u ≤ 1)
    (w : InitialVertex 4) :
    (rename (upperInitMap r) P).degreeOf w ≤ 1 := by
  by_cases hw : ∃ u ∈ P.vars, upperInitMap r u = w
  · obtain ⟨u, hu, rfl⟩ := hw
    rw [degreeOf_rename_upperInitMap hwt hu]; exact hdeg u
  · have hnot : w ∉ (rename (upperInitMap r) P).vars := fun hm ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap r) P hm)
      exact hw ⟨u, hu, heq⟩
    rw [notMem_vars_iff_degreeOf_eq_zero.mp hnot]; exact Nat.zero_le 1

/-- `evalZeroVar` distributes over multiplication. -/
theorem evalZeroVar_mul {σ : Type*} [DecidableEq σ] (v : σ) (F G : MvPolynomial σ K) :
    evalZeroVar v (F * G) = evalZeroVar v F * evalZeroVar v G :=
  map_mul _ F G

/-- `evalZeroVar` distributes over addition. -/
theorem evalZeroVar_add {σ : Type*} [DecidableEq σ] (v : σ) (F G : MvPolynomial σ K) :
    evalZeroVar v (F + G) = evalZeroVar v F + evalZeroVar v G :=
  map_add _ F G

/-- `evalZeroVar v F = F` whenever `v ∉ F.vars`. -/
theorem evalZeroVar_eq_self_of_notMem_vars [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {v : σ} {F : MvPolynomial σ K} (hv : v ∉ F.vars) :
    evalZeroVar v F = F := by
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial σ K)) one_ne_zero fun a _ ↦ ?_)
  rw [map_sub, eval_evalZeroVar, eval_update_of_notMem hv, sub_self]

/-- `evalZeroVar` preserves `vars` inclusion. -/
theorem vars_evalZeroVar_subset {σ : Type*} [DecidableEq σ] (v : σ) (F : MvPolynomial σ K) :
    (evalZeroVar v F).vars ⊆ F.vars := fun u hu ↦
  mem_vars_iff_degreeOf_ne_zero.mpr fun h0 ↦
    mem_vars_iff_degreeOf_ne_zero.mp hu
      (Nat.eq_zero_of_le_zero ((degreeOf_evalZeroVar_le v u F).trans (le_of_eq h0)))

/-- If `F * G` does not depend on `v` and `F ≠ 0`, then `G` does not depend on `v`. -/
theorem notMem_vars_of_mul_notMem_vars [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {v : σ} {F G : MvPolynomial σ K} (hF : F ≠ 0) (hvF : v ∉ F.vars) (hvFG : v ∉ (F * G).vars) :
    v ∉ G.vars := by
  have h1 : F * evalZeroVar v G = F * G := by
    calc F * evalZeroVar v G = evalZeroVar v F * evalZeroVar v G := by
          rw [evalZeroVar_eq_self_of_notMem_vars hvF]
      _ = evalZeroVar v (F * G) := (evalZeroVar_mul v F G).symm
      _ = F * G := evalZeroVar_eq_self_of_notMem_vars hvFG
  have hG : evalZeroVar v G = G := mul_left_cancel₀ hF h1
  rw [← hG]; exact notMem_vars_evalZeroVar v G

/-- If `v ∈ P.vars` and `P ∣ F` with `v ∉ F.vars`, then `F = 0`. -/
theorem eq_zero_of_dvd_of_mem_vars_notMem [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {v : σ} {P F : MvPolynomial σ K} (hPv : v ∈ P.vars) (hFv : v ∉ F.vars) (hdvd : P ∣ F) :
    F = 0 := by
  by_contra hFne
  have hPdeg : 1 ≤ P.degreeOf v := Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hPv)
  have hFdeg : F.degreeOf v = 0 := notMem_vars_iff_degreeOf_eq_zero.mp hFv
  have hle : P.degreeOf v ≤ F.degreeOf v := degreeOf_dvd_le hFne hdvd v
  omega

/-- A multiaffine polynomial `F` is squarefree: no irreducible divides `F` twice. -/
theorem not_sq_dvd_of_degreeOf_le_one [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P F : MvPolynomial σ K} (hF : F ≠ 0) (hFdeg : ∀ v : σ, F.degreeOf v ≤ 1)
    (hP : Irreducible P) : ¬ (P * P ∣ F) := by
  intro hdvd
  have hPne : P ≠ 0 := hP.ne_zero
  have hPvars : P.vars.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hC : P = C (P.coeff 0) := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial σ K)) one_ne_zero fun a _ ↦ ?_)
      rw [map_sub, eval_C]
      have h0 : eval a P = eval 0 P := by
        refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
        rw [hemp] at hv; exact False.elim (Finset.notMem_empty v hv)
      rw [h0, MvPolynomial.eval_zero, constantCoeff_eq, sub_self]
    have hne : P.coeff 0 ≠ 0 := fun hc ↦ hPne (by rw [hC, hc, map_zero])
    exact hP.not_isUnit (by rw [hC]; exact isUnit_C_of_ne_zero hne)
  obtain ⟨v, hv⟩ := hPvars
  have hPdeg : 1 ≤ P.degreeOf v := Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hv)
  have hdeg_le := degreeOf_dvd_le hF hdvd v
  have hPP_deg : 2 ≤ (P * P).degreeOf v := by
    have hP1 : P.degreeOf v = 1 := le_antisymm ((degreeOf_dvd_le hF (dvd_of_mul_right_dvd hdvd) v).trans (hFdeg v)) hPdeg
    have hPe := eq_X_mul_pderiv_add_evalZeroVar (le_of_eq hP1)
    have hp1_ne : pderiv v P ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, zero_add] at hPe
      exact notMem_vars_evalZeroVar v P (hPe ▸ hv)
    have hsq_ne : (pderiv v P) * (pderiv v P) ≠ 0 := mul_ne_zero hp1_ne hp1_ne
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hsq_ne
    have hmv : m v = 0 := by
      by_contra hne
      have hmem : v ∈ ((pderiv v P) * (pderiv v P)).vars :=
        (mem_vars_iff_mem_support v).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩
      have hsub := MvPolynomial.vars_mul (pderiv v P) (pderiv v P) hmem
      exact notMem_vars_pderiv_of_degreeOf_le_one (le_of_eq hP1)
        ((Finset.mem_union.mp hsub).elim id id)
    have hcoeff : (P * P).coeff (m + Finsupp.single v 2) = ((pderiv v P) * (pderiv v P)).coeff m := by
      set p₁ := pderiv v P
      set p₀ := evalZeroVar v P
      have hnp₁ : v ∉ p₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (le_of_eq hP1)
      have hnp₀ : v ∉ p₀.vars := notMem_vars_evalZeroVar v P
      have hPP : P * P = X v ^ 2 * (p₁ * p₁) + X v * (2 * p₁ * p₀) + p₀ * p₀ := by
        rw [hPe]; ring
      rw [hPP, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
      have hzero_v (H : MvPolynomial σ K) (hnv : v ∉ H.vars) (d : σ →₀ ℕ) (hd : d v ≠ 0) :
          H.coeff d = 0 := by
        by_contra hc
        exact hnv ((mem_vars_iff_mem_support v).mpr ⟨d, MvPolynomial.mem_support_iff.mpr hc, Finsupp.mem_support_iff.mpr hd⟩)
      have ht3 : (p₀ * p₀).coeff (m + Finsupp.single v 2) = 0 := by
        refine hzero_v _ (fun hmem ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hmem)).elim hnp₀ hnp₀) _ ?_
        simp [hmv]
      have ht2 : (X v * (2 * p₁ * p₀)).coeff (m + Finsupp.single v 2) = 0 := by
        have heq : m + Finsupp.single v 2 = (m + Finsupp.single v 1) + Finsupp.single v 1 := by
          ext u; by_cases hu : u = v <;> simp [hu]
        rw [heq, mul_comm, coeff_mul_X]
        refine hzero_v _ (fun hmem ↦ ?_) _ (by simp [hmv])
        have hsub1 := MvPolynomial.vars_mul (2 * p₁) p₀ hmem
        rcases Finset.mem_union.mp hsub1 with h1 | h2
        · have hsub2 := MvPolynomial.vars_mul (2 : MvPolynomial σ K) p₁ h1
          rcases Finset.mem_union.mp hsub2 with h2' | h3
          · rw [show (2 : MvPolynomial σ K) = C (2 : K) from (map_ofNat C 2).symm, MvPolynomial.vars_C] at h2'
            exact Finset.notMem_empty v h2'
          · exact hnp₁ h3
        · exact hnp₀ h2
      have ht1 : (X v ^ 2 * (p₁ * p₁)).coeff (m + Finsupp.single v 2) = (p₁ * p₁).coeff m := by
        have hre : X v ^ 2 * (p₁ * p₁) = (p₁ * p₁) * X v * X v := by ring
        have heq : m + Finsupp.single v 2 = (m + Finsupp.single v 1) + Finsupp.single v 1 := by
          ext u; by_cases hu : u = v <;> simp [hu]
        rw [hre, heq, coeff_mul_X, coeff_mul_X]
      rw [ht1, ht2, ht3, add_zero, add_zero]
    have hmem2 : m + Finsupp.single v 2 ∈ (P * P).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact MvPolynomial.mem_support_iff.mp hm)
    have hle2 : ((m + Finsupp.single v 2 : σ →₀ ℕ) v) ≤ (P * P).degreeOf v := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun d : σ →₀ ℕ ↦ d v) hmem2
    simp [hmv] at hle2; exact hle2
  have := hFdeg v; omega

/-- If `F` is multiaffine and `P, Q` are non-associated irreducibles both dividing `F`, then
`P.vars` and `Q.vars` are disjoint. -/
theorem disjoint_vars_of_not_associated_dvd_multiaffine [Infinite K] {σ : Type*} [Fintype σ]
    [DecidableEq σ] {P Q F : MvPolynomial σ K} (hF : F ≠ 0) (hFdeg : ∀ v : σ, F.degreeOf v ≤ 1)
    (hP : Irreducible P) (hQ : Irreducible Q) (hPQ : ¬ Associated P Q)
    (hPF : P ∣ F) (hQF : Q ∣ F) :
    Disjoint P.vars Q.vars := by
  rw [Finset.disjoint_left]
  intro v hvP hvQ
  have hP_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP
  have hQ_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ
  obtain ⟨H, hFH⟩ := hPF
  have hQH : Q ∣ H := (hQ_prime.dvd_or_dvd (hFH ▸ hQF)).resolve_left fun hQP ↦
    hPQ ((hQ.associated_of_dvd hP hQP).symm)
  obtain ⟨H', hHH'⟩ := hQH
  have hPQF : P * Q ∣ F := ⟨H', by rw [hFH, hHH']; ring⟩
  have hPdeg : P.degreeOf v = 1 :=
    le_antisymm ((degreeOf_dvd_le hF ⟨H, hFH⟩ v).trans (hFdeg v))
      (Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hvP))
  have hQdeg : Q.degreeOf v = 1 :=
    le_antisymm ((degreeOf_dvd_le hF hQF v).trans (hFdeg v))
      (Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hvQ))
  have hPe := eq_X_mul_pderiv_add_evalZeroVar (le_of_eq hPdeg)
  have hQe := eq_X_mul_pderiv_add_evalZeroVar (le_of_eq hQdeg)
  have hp1_ne : pderiv v P ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_add] at hPe; exact notMem_vars_evalZeroVar v P (hPe ▸ hvP)
  have hq1_ne : pderiv v Q ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_add] at hQe; exact notMem_vars_evalZeroVar v Q (hQe ▸ hvQ)
  have hprod_ne : pderiv v P * pderiv v Q ≠ 0 := mul_ne_zero hp1_ne hq1_ne
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hprod_ne
  have hnp1 : v ∉ (pderiv v P).vars := notMem_vars_pderiv_of_degreeOf_le_one (le_of_eq hPdeg)
  have hnq1 : v ∉ (pderiv v Q).vars := notMem_vars_pderiv_of_degreeOf_le_one (le_of_eq hQdeg)
  have hnp0 : v ∉ (evalZeroVar v P).vars := notMem_vars_evalZeroVar v P
  have hnq0 : v ∉ (evalZeroVar v Q).vars := notMem_vars_evalZeroVar v Q
  have hmv : m v = 0 := by
    by_contra hne
    have hmem : v ∈ (pderiv v P * pderiv v Q).vars :=
      (mem_vars_iff_mem_support v).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩
    exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hmem)).elim hnp1 hnq1
  have hzero_v (R : MvPolynomial σ K) (hnv : v ∉ R.vars) (d : σ →₀ ℕ) (hd : d v ≠ 0) :
      R.coeff d = 0 := by
    by_contra hc
    exact hnv ((mem_vars_iff_mem_support v).mpr ⟨d, MvPolynomial.mem_support_iff.mpr hc, Finsupp.mem_support_iff.mpr hd⟩)
  have hcoeff : (P * Q).coeff (m + Finsupp.single v 2) = (pderiv v P * pderiv v Q).coeff m := by
    set p₁ := pderiv v P; set p₀ := evalZeroVar v P
    set q₁ := pderiv v Q; set q₀ := evalZeroVar v Q
    have hPQeq : P * Q = X v ^ 2 * (p₁ * q₁) + X v * (p₁ * q₀ + p₀ * q₁) + p₀ * q₀ := by
      rw [hPe, hQe]; ring
    rw [hPQeq, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
    have ht3 : (p₀ * q₀).coeff (m + Finsupp.single v 2) = 0 :=
      hzero_v _ (fun hmem ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hmem)).elim hnp0 hnq0)
        _ (by simp [hmv])
    have ht2 : (X v * (p₁ * q₀ + p₀ * q₁)).coeff (m + Finsupp.single v 2) = 0 := by
      have heq : m + Finsupp.single v 2 = (m + Finsupp.single v 1) + Finsupp.single v 1 := by
        ext u; by_cases hu : u = v <;> simp [hu]
      rw [heq, mul_comm, coeff_mul_X]
      refine hzero_v _ (fun hmem ↦ ?_) _ (by simp [hmv])
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hmem) with h1 | h2
      · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1)).elim hnp1 hnq0
      · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2)).elim hnp0 hnq1
    have ht1 : (X v ^ 2 * (p₁ * q₁)).coeff (m + Finsupp.single v 2) = (p₁ * q₁).coeff m := by
      have hre : X v ^ 2 * (p₁ * q₁) = (p₁ * q₁) * X v * X v := by ring
      have heq : m + Finsupp.single v 2 = (m + Finsupp.single v 1) + Finsupp.single v 1 := by
        ext u; by_cases hu : u = v <;> simp [hu]
      rw [hre, heq, coeff_mul_X, coeff_mul_X]
    rw [ht1, ht2, ht3, add_zero, add_zero]
  have hmem2 : m + Finsupp.single v 2 ∈ (P * Q).support :=
    MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact MvPolynomial.mem_support_iff.mp hm)
  have hle2 : 2 ≤ (P * Q).degreeOf v := by
    have h1 : ((m + Finsupp.single v 2 : σ →₀ ℕ) v) ≤ (P * Q).degreeOf v := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun d : σ →₀ ℕ ↦ d v) hmem2
    simp [hmv] at h1; exact h1
  have hleF := (degreeOf_dvd_le hF hPQF v).trans (hFdeg v)
  omega

/-- If `F` is squarefree (multiaffine) and every irreducible factor of `F` divides `G`, then
`F ∣ G`. -/
theorem dvd_of_irred_dvd_of_multiaffine [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {F G : MvPolynomial σ K} (hF : F ≠ 0) (hFdeg : ∀ v : σ, F.degreeOf v ≤ 1)
    (hdiv : ∀ R : MvPolynomial σ K, Irreducible R → R ∣ F → R ∣ G) :
    F ∣ G := by
  classical
  obtain ⟨s, hs_prime, hs_ass⟩ := UniqueFactorizationMonoid.exists_prime_factors F hF
  suffices h : s.prod ∣ G from hs_ass.symm.dvd.trans h
  have hnodup : ∀ a ∈ s, ∀ b ∈ s.erase a, ¬ Associated a b := by
    intro a ha b hb hass
    have hba : a * b ∣ F := by
      have h1 : a * b ∣ s.prod := by
        rw [← Multiset.cons_erase ha, Multiset.prod_cons]
        exact mul_dvd_mul_left a (Multiset.dvd_prod hb)
      exact h1.trans hs_ass.dvd
    have haa : a * a ∣ F := (mul_dvd_mul_left a hass.dvd).trans hba
    exact not_sq_dvd_of_degreeOf_le_one hF hFdeg (hs_prime a ha).irreducible haa
  have hall : ∀ a ∈ s, a ∣ G := fun a ha ↦
    hdiv a (hs_prime a ha).irreducible ((Multiset.dvd_prod ha).trans hs_ass.dvd)
  clear hs_ass hF hFdeg hdiv
  have hprime_dvd_prod : ∀ {p : MvPolynomial σ K} (hp : Prime p) (u : Multiset (MvPolynomial σ K)),
      p ∣ u.prod → ∃ b ∈ u, p ∣ b := by
    intro p hp u
    induction u using Multiset.induction_on with
    | empty => intro hd; exact absurd (isUnit_of_dvd_one hd) hp.not_unit
    | cons x t ih =>
      rw [Multiset.prod_cons]; intro hd
      rcases hp.dvd_or_dvd hd with h1 | h2
      · exact ⟨x, Multiset.mem_cons_self x t, h1⟩
      · obtain ⟨b, hb, hpb⟩ := ih h2
        exact ⟨b, Multiset.mem_cons_of_mem hb, hpb⟩
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons]
    have ha_prime : Prime a := hs_prime a (Multiset.mem_cons_self a t)
    have hax_ne : ∀ x ∈ t, x ≠ a := fun x hx hxa ↦
      hnodup a (Multiset.mem_cons_self a t) x (by rw [Multiset.erase_cons_head]; exact hx) (hxa ▸ Associated.refl a)
    have ht_dvd : t.prod ∣ G := ih
      (fun b hb ↦ hs_prime b (Multiset.mem_cons_of_mem hb))
      (fun x hx y hy hass ↦ hnodup x (Multiset.mem_cons_of_mem hx) y
        (by
          rw [Multiset.erase_cons_tail _ (hax_ne x hx).symm]
          exact Multiset.mem_cons_of_mem hy) hass)
      (fun b hb ↦ hall b (Multiset.mem_cons_of_mem hb))
    obtain ⟨H, hGH⟩ := ht_dvd
    have haG : a ∣ t.prod * H := hGH ▸ hall a (Multiset.mem_cons_self a t)
    have ha_not_t : ¬ a ∣ t.prod := by
      intro hdiv_t
      obtain ⟨b, hb, hab⟩ := hprime_dvd_prod ha_prime t hdiv_t
      have hass : Associated a b := ha_prime.irreducible.associated_of_dvd
        (hs_prime b (Multiset.mem_cons_of_mem hb)).irreducible hab
      exact hnodup a (Multiset.mem_cons_self a t) b (by rw [Multiset.erase_cons_head]; exact hb) hass
    obtain ⟨H', hHH'⟩ := (ha_prime.dvd_or_dvd haG).resolve_left ha_not_t
    exact ⟨H', by rw [hGH, hHH']; ring⟩

/-- A linear difference `X u - X v` (`u ≠ v`) is irreducible. -/
theorem irreducible_X_sub_X [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {u v : σ} (huv : u ≠ v) :
    Irreducible (X u - X v : MvPolynomial σ K) := by
  have hdeg : (X u - X v : MvPolynomial σ K).totalDegree = 1 := by
    refine le_antisymm ?_ ?_
    · exact (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
    · have hcoeff : (X u - X v : MvPolynomial σ K).coeff (Finsupp.single u 1) = 1 := by
        rw [coeff_sub, coeff_X, coeff_X, if_pos rfl, if_neg]
        · ring
        · intro heq
          have h1 := congrArg (fun f : σ →₀ ℕ ↦ f u) heq
          simp [Finsupp.single_apply, huv] at h1
      have hmem : Finsupp.single u 1 ∈ (X u - X v : MvPolynomial σ K).support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
      have hle := Finset.le_sup (f := fun d : σ →₀ ℕ ↦ d.sum fun _ e ↦ e) hmem
      simpa [totalDegree] using hle
  have hne : (X u - X v : MvPolynomial σ K) ≠ 0 := by
    intro h0; rw [h0, totalDegree_zero] at hdeg; exact zero_ne_one hdeg
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have hC := eq_C_of_isUnit hu
    rw [hC, totalDegree_C] at hdeg; exact zero_ne_one hdeg
  · have ha : a ≠ 0 := fun h0 ↦ hne (by rw [hab, h0, zero_mul])
    have hb : b ≠ 0 := fun h0 ↦ hne (by rw [hab, h0, mul_zero])
    have hsum : a.totalDegree + b.totalDegree = 1 := by
      rw [← hdeg, hab, totalDegree_mul_of_isDomain ha hb]
    have hcase : a.totalDegree = 0 ∨ b.totalDegree = 0 := by omega
    rcases hcase with ha0 | hb0
    · left
      rw [totalDegree_eq_zero_iff_eq_C.mp ha0]
      exact isUnit_C_of_ne_zero fun h0 ↦ ha (by rw [totalDegree_eq_zero_iff_eq_C.mp ha0, h0, map_zero])
    · right
      rw [totalDegree_eq_zero_iff_eq_C.mp hb0]
      exact isUnit_C_of_ne_zero fun h0 ↦ hb (by rw [totalDegree_eq_zero_iff_eq_C.mp hb0, h0, map_zero])

/-- Pair-collapse map `v ↦ u` (identity elsewhere). -/
def pairCollapse {σ : Type*} [DecidableEq σ] (u v : σ) (w : σ) : σ :=
  if w = v then u else w

/-- `rename (pairCollapse u v) F = 0 ↔ (X u - X v) ∣ F` (for `u ≠ v`). -/
theorem rename_pairCollapse_eq_zero_iff_sub_dvd [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {u v : σ} (huv : u ≠ v) (F : MvPolynomial σ K) :
    rename (pairCollapse u v) F = 0 ↔ (X u - X v : MvPolynomial σ K) ∣ F := by
  constructor
  · intro h0
    have hdeg : (X u - X v : MvPolynomial σ K).degreeOf v = 1 := by
      refine le_antisymm ?_ ?_
      · exact (degreeOf_sub_le _ _ _).trans (max_le
          (by rw [MvPolynomial.degreeOf_X_of_ne huv.symm]; exact Nat.zero_le 1)
          (by rw [degreeOf_X]; simp))
      · have hc : (X u - X v : MvPolynomial σ K).coeff (Finsupp.single v 1) = -1 := by
          rw [coeff_sub, coeff_X, coeff_X, if_pos rfl, if_neg]
          · ring
          · intro heq
            have h1 := congrArg (fun f : σ →₀ ℕ ↦ f v) heq
            simp [Finsupp.single_apply, huv.symm] at h1
        have hm : Finsupp.single v 1 ∈ (X u - X v : MvPolynomial σ K).support :=
          MvPolynomial.mem_support_iff.mpr (by rw [hc]; exact neg_ne_zero.mpr one_ne_zero)
        have hle : ((Finsupp.single v 1 : σ →₀ ℕ) v) ≤ (X u - X v : MvPolynomial σ K).degreeOf v := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Finset.le_sup (f := fun d : σ →₀ ℕ ↦ d v) hm
        simpa using hle
    refine dvd_of_irred_degreeOf_eq_one_of_eval_zero (irreducible_X_sub_X huv) hdeg fun a ha ↦ ?_
    rw [map_sub, eval_X, eval_X, sub_eq_zero] at ha
    have harg : a = a ∘ pairCollapse u v := by
      funext w; dsimp only [Function.comp_apply, pairCollapse]
      by_cases hw : w = v
      · subst hw; rw [if_pos rfl, ha]
      · rw [if_neg hw]
    rw [harg, ← eval_rename, h0, map_zero]
  · rintro ⟨H, rfl⟩
    rw [map_mul, map_sub, rename_X, rename_X]
    simp [pairCollapse, huv]

/-- **Degree-1 Elimination Lemma:** if `q = p₀ + X w * p₁` (`w ∉ p₀.vars, p₁.vars`, `p₁ ≠ 0`)
divides `f₀ + X w * f₁` (`w ∉ f₀.vars, f₁.vars`), then `p₁ * f₀ = p₀ * f₁`. -/
theorem elim_linear_dvd [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {w : σ} {p₀ p₁ f₀ f₁ : MvPolynomial σ K}
    (hp₀ : w ∉ p₀.vars) (hp₁ : w ∉ p₁.vars) (hf₀ : w ∉ f₀.vars) (hf₁ : w ∉ f₁.vars)
    (hp₁_ne : p₁ ≠ 0)
    (hdvd : (p₀ + X w * p₁) ∣ (f₀ + X w * f₁)) :
    p₁ * f₀ = p₀ * f₁ := by
  have hid : p₁ * (f₀ + X w * f₁) = (p₁ * f₀ - p₀ * f₁) + (p₀ + X w * p₁) * f₁ := by ring
  have hdvd2 : (p₀ + X w * p₁) ∣ (p₁ * f₀ - p₀ * f₁) := by
    have h1 : (p₀ + X w * p₁) ∣ p₁ * (f₀ + X w * f₁) := dvd_mul_of_dvd_right hdvd p₁
    rw [hid] at h1
    exact (dvd_add_left (dvd_mul_right _ _)).mp h1
  have hnot : w ∉ (p₁ * f₀ - p₀ * f₁).vars := fun hmem ↦ by
    rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hmem) with h1 | h2
    · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1)).elim hp₁ hf₀
    · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2)).elim hp₀ hf₁
  have hmem : w ∈ (p₀ + X w * p₁).vars := by
    refine mem_vars_iff_degreeOf_ne_zero.mpr fun h0 ↦ hp₁_ne ?_
    have hpd := MvPolynomial.pderiv_eq_zero_of_notMem_vars
      (notMem_vars_iff_degreeOf_eq_zero.mpr h0)
    rw [map_add, pderiv_mul', pderiv_X_self, mul_one,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars hp₀,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars hp₁, mul_zero, zero_add, zero_add] at hpd
    exact hpd
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_mem_vars_notMem hmem hnot hdvd2)

/-- **Degree-2 Elimination Lemma:** if `q = p₀ + X w * p₁` (`w ∉ p₀.vars, p₁.vars`, `p₁ ≠ 0`)
divides `c₀ + X w * c₁ + X w ^ 2 * c₂` (`w ∉ c₀, c₁, c₂`), then
`p₁^2 * c₀ - p₀ * p₁ * c₁ + p₀^2 * c₂ = 0`. -/
theorem elim_quad_dvd [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {w : σ} {p₀ p₁ c₀ c₁ c₂ : MvPolynomial σ K}
    (hp₀ : w ∉ p₀.vars) (hp₁ : w ∉ p₁.vars)
    (hc₀ : w ∉ c₀.vars) (hc₁ : w ∉ c₁.vars) (hc₂ : w ∉ c₂.vars)
    (hp₁_ne : p₁ ≠ 0)
    (hdvd : (p₀ + X w * p₁) ∣ (c₀ + X w * c₁ + X w ^ 2 * c₂)) :
    p₁ ^ 2 * c₀ - p₀ * p₁ * c₁ + p₀ ^ 2 * c₂ = 0 := by
  have hid : p₁ ^ 2 * (c₀ + X w * c₁ + X w ^ 2 * c₂) =
      (p₁ ^ 2 * c₀ - p₀ * p₁ * c₁ + p₀ ^ 2 * c₂) +
        (p₀ + X w * p₁) * (p₁ * c₁ + (X w * p₁ - p₀) * c₂) := by ring
  have hdvd2 : (p₀ + X w * p₁) ∣ (p₁ ^ 2 * c₀ - p₀ * p₁ * c₁ + p₀ ^ 2 * c₂) := by
    have h1 := dvd_mul_of_dvd_right hdvd (p₁ ^ 2)
    rw [hid] at h1
    exact (dvd_add_left (dvd_mul_right _ _)).mp h1
  have hnp1sq : w ∉ (p₁ ^ 2).vars := fun hm ↦ by
    rw [sq] at hm; exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim hp₁ hp₁
  have hnp0sq : w ∉ (p₀ ^ 2).vars := fun hm ↦ by
    rw [sq] at hm; exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim hp₀ hp₀
  have hnot : w ∉ (p₁ ^ 2 * c₀ - p₀ * p₁ * c₁ + p₀ ^ 2 * c₂).vars := fun hm ↦ by
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm) with h1 | h2
    · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h1) with h11 | h12
      · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h11)).elim hnp1sq hc₀
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h12) with h121 | h122
        · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h121)).elim hp₀ hp₁
        · exact hc₁ h122
    · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2)).elim hnp0sq hc₂
  have hmem : w ∈ (p₀ + X w * p₁).vars := by
    refine mem_vars_iff_degreeOf_ne_zero.mpr fun h0 ↦ hp₁_ne ?_
    have hpd := MvPolynomial.pderiv_eq_zero_of_notMem_vars
      (notMem_vars_iff_degreeOf_eq_zero.mpr h0)
    rw [map_add, pderiv_mul', pderiv_X_self, mul_one,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars hp₀,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars hp₁, mul_zero, zero_add, zero_add] at hpd
    exact hpd
  exact eq_zero_of_dvd_of_mem_vars_notMem hmem hnot hdvd2

/-- Factoring out the maximal power of `X u - X v` from any nonzero polynomial `F`. -/
theorem exists_sub_pow_mul_not_dvd [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {u v : σ} (huv : u ≠ v) {F : MvPolynomial σ K} (hF : F ≠ 0) :
    ∃ (e : ℕ) (M : MvPolynomial σ K),
      F = (X u - X v) ^ e * M ∧ ¬ ((X u - X v : MvPolynomial σ K) ∣ M) := by
  suffices ∀ n : ℕ, ∀ G : MvPolynomial σ K, G ≠ 0 → G.degreeOf u ≤ n →
      ∃ (e : ℕ) (M : MvPolynomial σ K),
        G = (X u - X v) ^ e * M ∧ ¬ ((X u - X v : MvPolynomial σ K) ∣ M) from
    this (F.degreeOf u) F hF le_rfl
  intro n
  induction n with
  | zero =>
    intro G hG hdeg
    refine ⟨0, G, by simp, fun hdvd ↦ ?_⟩
    have hmem : u ∈ (X u - X v : MvPolynomial σ K).vars := by
      refine mem_vars_iff_degreeOf_ne_zero.mpr fun h0 ↦ ?_
      have hpd := MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_iff_degreeOf_eq_zero.mpr h0)
      rw [map_sub, pderiv_X_self, pderiv_X_of_ne huv, sub_zero] at hpd
      exact one_ne_zero hpd
    have hnot : u ∉ G.vars := notMem_vars_iff_degreeOf_eq_zero.mpr (Nat.eq_zero_of_le_zero hdeg)
    exact hG (eq_zero_of_dvd_of_mem_vars_notMem hmem hnot hdvd)
  | succ n ih =>
    intro G hG hdeg
    by_cases hdvd : (X u - X v : MvPolynomial σ K) ∣ G
    · obtain ⟨H, hGH⟩ := hdvd
      have hH : H ≠ 0 := fun h0 ↦ hG (by rw [hGH, h0, mul_zero])
      have hdegH : H.degreeOf u ≤ n := by
        -- `G = (X u - X v) * H` ⇒ `G.degreeOf u = H.degreeOf u + 1`!
        have hlt : H.degreeOf u < G.degreeOf u := by
          -- Coefficient of highest `u`-degree term of `H`:
          set d := H.degreeOf u
          have hex : ∃ m ∈ H.support, m u = d := by
            have hne : H.support.Nonempty := MvPolynomial.support_nonempty.mpr hH
            obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image H.support (fun m ↦ m u) hne
            refine ⟨m, hm, le_antisymm ?_ ?_⟩
            · dsimp only [d]; rw [MvPolynomial.degreeOf_eq_sup]
              exact Finset.le_sup (f := fun m : σ →₀ ℕ ↦ m u) hm
            · dsimp only [d]; rw [MvPolynomial.degreeOf_eq_sup]
              exact Finset.sup_le fun m' hm' ↦ hmax m' hm'
          obtain ⟨m, hm, hmu⟩ := hex
          have hcoeff : G.coeff (m + Finsupp.single u 1) = H.coeff m := by
            rw [hGH, sub_mul, coeff_sub, mul_comm (X u), coeff_mul_X, mul_comm (X v)]
            have hzero : (H * X v).coeff (m + Finsupp.single u 1) = 0 := by
              by_cases hmv : 1 ≤ m v
              · have heq : m + Finsupp.single u 1 =
                    (m + Finsupp.single u 1 - Finsupp.single v 1) + Finsupp.single v 1 := by
                  ext w
                  by_cases hwv : w = v
                  · subst hwv; simp [huv.symm]; omega
                  · simp [hwv]
                rw [heq, coeff_mul_X]
                by_contra hc
                have hmem : m + Finsupp.single u 1 - Finsupp.single v 1 ∈ H.support :=
                  MvPolynomial.mem_support_iff.mpr hc
                have hle : ((m + Finsupp.single u 1 - Finsupp.single v 1 : σ →₀ ℕ) u) ≤ d := by
                  dsimp only [d]; rw [MvPolynomial.degreeOf_eq_sup]
                  exact Finset.le_sup (f := fun k : σ →₀ ℕ ↦ k u) hmem
                simp [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply, huv, hmu] at hle
              · have hnot : v ∉ (m + Finsupp.single u 1).support := fun hmem_supp ↦ by
                  have hne0 : (m + Finsupp.single u 1 : σ →₀ ℕ) v ≠ 0 := Finsupp.mem_support_iff.mp hmem_supp
                  simp [Finsupp.add_apply, Finsupp.single_apply, huv.symm] at hne0
                  omega
                rw [MvPolynomial.coeff_mul_X', if_neg hnot]
            rw [hzero, sub_zero]
          have hmG : m + Finsupp.single u 1 ∈ G.support :=
            MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact MvPolynomial.mem_support_iff.mp hm)
          have hle : ((m + Finsupp.single u 1 : σ →₀ ℕ) u) ≤ G.degreeOf u := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun k : σ →₀ ℕ ↦ k u) hmG
          simp [Finsupp.add_apply, Finsupp.single_apply, hmu] at hle; omega
        omega
      obtain ⟨e, M, hHM, hMnd⟩ := ih H hH hdegH
      exact ⟨e + 1, M, by rw [hGH, hHM, pow_succ']; ring, hMnd⟩
    · exact ⟨0, G, by simp, hdvd⟩

/-- Pulling back a polynomial along an injective renaming preserves divisibility. -/
theorem dvd_of_rename_dvd_rename_of_injOn [Infinite K] {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ] {f : σ → τ} {P F : MvPolynomial σ K}
    (hP : P ≠ 0) (hinj : ∀ u ∈ P.vars ∪ F.vars, ∀ v ∈ P.vars ∪ F.vars, f u = f v → u = v)
    (hdvd : rename f P ∣ rename f F) :
    P ∣ F := by
  classical
  by_cases hF : F = 0
  · rw [hF]; exact dvd_zero P
  obtain ⟨H, hFH⟩ := hdvd
  -- Every variable of `H` must lie in `f '' (P.vars ∪ F.vars)` (else kill it via `evalZeroVar`? Wait:
  -- `rename f P * H = rename f F`, so any `w ∉ f '' (P.vars ∪ F.vars)` is absent from `rename f P`
  -- and from `rename f F`, hence absent from `H` by `notMem_vars_of_mul_notMem_vars`!).
  have hPf_ne : rename f P ≠ 0 := by
    intro h0
    let S := {u : σ // u ∈ P.vars}
    obtain ⟨P', hP'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := P)
      (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
    have hinjP : Injective (fun u : S ↦ f u.1) := fun a b hab ↦
      Subtype.ext (hinj a.1 (Finset.mem_union_left _ a.2) b.1 (Finset.mem_union_left _ b.2) hab)
    rw [← hP', rename_rename] at h0
    have hP'0 := rename_injective _ hinjP (h0.trans (map_zero _).symm)
    exact hP (by rw [← hP', hP'0, map_zero])
  have hH_sub : ∀ w ∈ H.vars, ∃ u ∈ P.vars ∪ F.vars, f u = w := by
    intro w hw
    by_contra hnot
    have hnotP : w ∉ (rename f P).vars := fun hm ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename f P hm)
      exact hnot ⟨u, Finset.mem_union_left _ hu, rfl⟩
    have hnotF : w ∉ (rename f F).vars := fun hm ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename f F hm)
      exact hnot ⟨u, Finset.mem_union_right _ hu, rfl⟩
    exact notMem_vars_of_mul_notMem_vars hPf_ne hnotP (hFH ▸ hnotF) hw
  let S := {u : σ // u ∈ P.vars ∪ F.vars}
  have hinjS : Injective (fun u : S ↦ f u.1) := fun a b hab ↦
    Subtype.ext (hinj a.1 a.2 b.1 b.2 hab)
  obtain ⟨H', hH'⟩ := exists_rename_eq_of_vars_subset (K := K) hinjS (p := H)
    (fun w hw ↦ let ⟨u, hu, heq⟩ := hH_sub w hw; ⟨⟨u, hu⟩, heq⟩)
  obtain ⟨P', hP'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := P)
    (fun u hu ↦ ⟨⟨u, Finset.mem_union_left _ hu⟩, rfl⟩)
  obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := F)
    (fun u hu ↦ ⟨⟨u, Finset.mem_union_right _ hu⟩, rfl⟩)
  have hmul : rename (fun u : S ↦ f u.1) F' = rename (fun u : S ↦ f u.1) (P' * H') := by
    have hcomp : (fun u : S ↦ f u.1) = f ∘ (Subtype.val : S → σ) := rfl
    rw [map_mul, hH', hcomp, ← rename_rename, ← rename_rename, hP', hF', hFH]
  have heqS : F' = P' * H' := rename_injective _ hinjS hmul
  refine ⟨rename Subtype.val H', ?_⟩
  calc F = rename Subtype.val F' := hF'.symm
    _ = rename Subtype.val (P' * H') := congrArg _ heqS
    _ = P * rename Subtype.val H' := by rw [map_mul, hP']

/-- Specializing the 4 weight-3 variables of `F : MvPolynomial NonTop4 K` to `z : Fin 4 → K`. -/
def evalW3 (z : Fin 4 → K) (F : MvPolynomial NonTop4 K) : MvPolynomial NonTop4 K :=
  aeval (fun u : NonTop4 ↦
    if u = w3Sub 0 then C (z 0)
    else if u = w3Sub 1 then C (z 1)
    else if u = w3Sub 2 then C (z 2)
    else if u = w3Sub 3 then C (z 3)
    else X u) F

theorem eval_evalW3 (g : NonTop4 → K) (z : Fin 4 → K) (F : MvPolynomial NonTop4 K) :
    eval g (evalW3 z F) = eval (updW3 g z) F := by
  unfold evalW3
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p u ih =>
    simp only [map_mul, aeval_X, eval_X, ih, updW3]
    split_ifs <;> simp

theorem vars_evalW3_le2 (z : Fin 4 → K) (F : MvPolynomial NonTop4 K) :
    ∀ u ∈ (evalW3 z F).vars, Cube.weight u.1 ≤ 2 := by
  intro u hu
  by_contra hgt
  have hw3 : Cube.weight u.1 = 3 := by
    have hlt : Cube.weight u.1 < 4 := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u
    omega
  have hmem : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 :=
    (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
      v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
  -- `u` is not in the vars of `evalW3 z F` because `evalW3 z F` maps every `w3Sub q` to a constant!
  have hnot : ∀ G : MvPolynomial NonTop4 K, u ∉ (evalW3 z G).vars := by
    intro G
    unfold evalW3
    induction G using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      rw [map_add]; exact fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm)).elim hp hq
    | mul_X p v ih =>
      rw [map_mul, aeval_X]
      refine fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim ih fun hv ↦ ?_
      split_ifs at hv with h0 h1 h2 h3
      · simp at hv
      · simp at hv
      · simp at hv
      · simp at hv
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hv
        subst hv
        rcases hmem with rfl | rfl | rfl | rfl <;> contradiction
  exact hnot F hu

/-- Specializing one variable `w` to a constant `c : K`. -/
def evalOneVar {σ : Type*} [DecidableEq σ] (w : σ) (c : K) (F : MvPolynomial σ K) :
    MvPolynomial σ K :=
  aeval (update (X : σ → MvPolynomial σ K) w (C c)) F

theorem eval_evalOneVar {σ : Type*} [DecidableEq σ] (w : σ) (c : K) (a : σ → K)
    (F : MvPolynomial σ K) :
    eval a (evalOneVar w c F) = eval (update a w c) F := by
  unfold evalOneVar
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p u ih =>
    simp only [map_mul, aeval_X, eval_X, ih]
    by_cases hu : u = w
    · subst hu; simp
    · simp [update_of_ne hu]

theorem evalOneVar_eq_C_mul_pderiv_add [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {w : σ} {F : MvPolynomial σ K} (hFw : F.degreeOf w ≤ 1) (c : K) :
    evalOneVar w c F = C c * pderiv w F + evalZeroVar w F := by
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial σ K)) one_ne_zero fun a _ ↦ ?_)
  rw [map_sub, map_add, map_mul, eval_C, eval_evalOneVar, eval_update_linear hFw a c]
  ring

theorem degreeOf_evalOneVar_le [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {w : σ} {F : MvPolynomial σ K} (hFw : F.degreeOf w ≤ 1) (c : K) (u : σ) :
    (evalOneVar w c F).degreeOf u ≤ F.degreeOf u := by
  rw [evalOneVar_eq_C_mul_pderiv_add hFw]
  refine (degreeOf_add_le _ _ _).trans (max_le ?_ (degreeOf_evalZeroVar_le w u F))
  exact (degreeOf_mul_le _ _ _).trans (by
    rw [degreeOf_C, zero_add]; exact degreeOf_pderiv_le w u F)

theorem dvd_of_dvd_evalOneVar_01 [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {w : σ} {P F : MvPolynomial σ K} (hFw : F.degreeOf w ≤ 1)
    (h0 : P ∣ evalOneVar w 0 F) (h1 : P ∣ evalOneVar w 1 F) :
    P ∣ F := by
  rw [evalOneVar_eq_C_mul_pderiv_add hFw, map_zero, zero_mul, zero_add] at h0
  rw [evalOneVar_eq_C_mul_pderiv_add hFw, map_one, one_mul] at h1
  have hp : P ∣ pderiv w F := (dvd_add_left h0).mp h1
  rw [eq_X_mul_pderiv_add_evalZeroVar hFw]
  exact dvd_add (dvd_mul_of_dvd_right hp _) h0

/-- If `P` divides `evalW3 z F` for ALL `z : Fin 4 → K` and `F` is multiaffine, then `P ∣ F`. -/
theorem dvd_of_dvd_evalW3_forall [Infinite K] {P F : MvPolynomial NonTop4 K}
    (hFdeg : ∀ u : NonTop4, F.degreeOf u ≤ 1)
    (hdvd : ∀ z : Fin 4 → K, P ∣ evalW3 z F) :
    P ∣ F := by
  have heq (z : Fin 4 → K) :
      evalW3 z F = evalOneVar (w3Sub 0) (z 0) (evalOneVar (w3Sub 1) (z 1)
        (evalOneVar (w3Sub 2) (z 2) (evalOneVar (w3Sub 3) (z 3) F))) := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_)
    rw [map_sub, eval_evalW3, eval_evalOneVar, eval_evalOneVar, eval_evalOneVar, eval_evalOneVar,
      updW3_eq_updates]
    have hupd : update (update (update (update g (w3Sub 3) (z 3)) (w3Sub 2) (z 2)) (w3Sub 1) (z 1)) (w3Sub 0) (z 0) =
        update (update (update (update g (w3Sub 0) (z 0)) (w3Sub 1) (z 1)) (w3Sub 2) (z 2)) (w3Sub 3) (z 3) := by
      funext u
      by_cases h0 : u = w3Sub 0; · subst h0; simp [(by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
      by_cases h1 : u = w3Sub 1; · subst h1; simp [(by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
      by_cases h2 : u = w3Sub 2; · subst h2; simp [(by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
      by_cases h3 : u = w3Sub 3; · subst h3; simp [(by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
      simp [h0, h1, h2, h3]
    rw [hupd, sub_self]
  have h123 : ∀ z₁ z₂ z₃ : K, P ∣ evalOneVar (w3Sub 1) z₁ (evalOneVar (w3Sub 2) z₂ (evalOneVar (w3Sub 3) z₃ F)) := by
    intro z₁ z₂ z₃
    have d3 : ∀ u, (evalOneVar (w3Sub 3) z₃ F).degreeOf u ≤ 1 := fun u ↦ (degreeOf_evalOneVar_le (hFdeg _) _ _).trans (hFdeg u)
    have d2 : ∀ u, (evalOneVar (w3Sub 2) z₂ (evalOneVar (w3Sub 3) z₃ F)).degreeOf u ≤ 1 := fun u ↦ (degreeOf_evalOneVar_le (d3 _) _ _).trans (d3 u)
    have d1 : (evalOneVar (w3Sub 1) z₁ (evalOneVar (w3Sub 2) z₂ (evalOneVar (w3Sub 3) z₃ F))).degreeOf (w3Sub 0) ≤ 1 :=
      (degreeOf_evalOneVar_le (d2 _) _ _).trans (d2 _)
    refine dvd_of_dvd_evalOneVar_01 d1 ?_ ?_
    · have h := hdvd ![0, z₁, z₂, z₃]; rw [heq] at h; exact h
    · have h := hdvd ![1, z₁, z₂, z₃]; rw [heq] at h; exact h
  have h23 : ∀ z₂ z₃ : K, P ∣ evalOneVar (w3Sub 2) z₂ (evalOneVar (w3Sub 3) z₃ F) := fun z₂ z₃ ↦ by
    have d3 : ∀ u, (evalOneVar (w3Sub 3) z₃ F).degreeOf u ≤ 1 := fun u ↦ (degreeOf_evalOneVar_le (hFdeg _) _ _).trans (hFdeg u)
    exact dvd_of_dvd_evalOneVar_01 ((degreeOf_evalOneVar_le (d3 _) _ _).trans (d3 _)) (h123 0 z₂ z₃) (h123 1 z₂ z₃)
  have h3 : ∀ z₃ : K, P ∣ evalOneVar (w3Sub 3) z₃ F :=
    fun z₃ ↦ dvd_of_dvd_evalOneVar_01 ((degreeOf_evalOneVar_le (hFdeg _) _ _).trans (hFdeg _)) (h23 0 z₃) (h23 1 z₃)
  exact dvd_of_dvd_evalOneVar_01 (hFdeg _) (h3 0) (h3 1)

/-- If `q` is prime, `v ∉ q.vars`, and `¬ q ∣ F`, there is a slice guard `G` with `¬ q ∣ G`,
`v ∉ G.vars`, and `eval a G ≠ 0 → polyInVar v a F ≠ 0`. -/
theorem exists_slice_guard_not_dvd {σ : Type*} [DecidableEq σ] (v : σ)
    {q F : MvPolynomial σ K} (_hvq : v ∉ q.vars) (hqF : ¬ q ∣ F) :
    ∃ G : MvPolynomial σ K, ¬ q ∣ G ∧ v ∉ G.vars ∧
      ∀ a : σ → K, eval a G ≠ 0 → polyInVar v a F ≠ 0 := by
  classical
  let coeffPoly (k : ℕ) : MvPolynomial σ K :=
    ∑ d ∈ F.support.filter (fun d ↦ d v = k), monomial (d - Finsupp.single v k) (F.coeff d)
  have hnot_mem (k : ℕ) : v ∉ (coeffPoly k).vars := by
    intro hmem
    obtain ⟨d', hd', hdv⟩ := (mem_vars_iff_mem_support v).mp hmem
    have hcoeff_ne : (coeffPoly k).coeff d' ≠ 0 := MvPolynomial.mem_support_iff.mp hd'
    rw [coeff_sum] at hcoeff_ne
    obtain ⟨d, hd, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
    rw [coeff_monomial] at hterm
    split_ifs at hterm with heq
    · have hdv0 : d v = k := (Finset.mem_filter.mp hd).2
      have h0 : d' v = 0 := by rw [← heq]; simp [hdv0]
      exact (Finsupp.mem_support_iff.mp hdv) h0
    · exact hterm rfl
  have hsingle_add (d : σ →₀ ℕ) (k : ℕ) (hdk : d v = k) :
      Finsupp.single v k + (d - Finsupp.single v k) = d := by
    ext u
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hu : u = v
    · subst hu; rw [if_pos rfl, hdk]; omega
    · rw [if_neg (Ne.symm hu)]; omega
  have hsum_F : F = ∑ k ∈ F.support.image (fun d ↦ d v), X v ^ k * coeffPoly k := by
    ext m
    rw [coeff_sum]
    by_cases hm : m ∈ F.support
    · have hmk : m v ∈ F.support.image (fun d ↦ d v) := Finset.mem_image_of_mem _ hm
      rw [Finset.sum_eq_single (m v)]
      · dsimp only [coeffPoly]
        rw [Finset.mul_sum, coeff_sum, Finset.sum_eq_single m]
        · rw [X_pow_eq_monomial, monomial_mul_monomial, hsingle_add m (m v) rfl, coeff_monomial,
            if_pos rfl, one_mul]
        · intro d hd hdm
          rw [X_pow_eq_monomial, monomial_mul_monomial, hsingle_add d (m v) (Finset.mem_filter.mp hd).2,
            coeff_monomial, if_neg hdm]
        · intro hnm; exfalso; exact hnm (Finset.mem_filter.mpr ⟨hm, rfl⟩)
      · intro k _ hkne
        dsimp only [coeffPoly]
        rw [Finset.mul_sum, coeff_sum]
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        have hdk : d v = k := (Finset.mem_filter.mp hd).2
        rw [X_pow_eq_monomial, monomial_mul_monomial, hsingle_add d k hdk,
          coeff_monomial, if_neg (fun heq ↦ hkne (hdk.symm.trans (congrArg (fun f : σ →₀ ℕ ↦ f v) heq)))]
      · intro hn; exact False.elim (hn hmk)
    · have hm0 : F.coeff m = 0 := Classical.not_not.mp (mt MvPolynomial.mem_support_iff.mpr hm)
      rw [hm0]; symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      dsimp only [coeffPoly]
      rw [Finset.mul_sum, coeff_sum]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hdk : d v = k := (Finset.mem_filter.mp hd).2
      rw [X_pow_eq_monomial, monomial_mul_monomial, hsingle_add d k hdk,
        coeff_monomial, if_neg (fun heq : d = m ↦ hm (heq ▸ (Finset.mem_filter.mp hd).1))]
  have hex : ∃ k ∈ F.support.image (fun d ↦ d v), ¬ q ∣ coeffPoly k := by
    by_contra hall; push Not at hall
    apply hqF; rw [hsum_F]
    exact Finset.dvd_sum fun k hk ↦ dvd_mul_of_dvd_right (hall k hk) _
  obtain ⟨k, _, hqk⟩ := hex
  refine ⟨coeffPoly k, hqk, hnot_mem k, fun a ha h0 ↦ ha ?_⟩
  have hcoeff_poly : (polyInVar v a F).coeff k = eval a (coeffPoly k) := by
    have hpoly : polyInVar v a F =
        ∑ m ∈ F.support, Polynomial.C (F.coeff m *
          (m - Finsupp.single v (m v)).prod fun u e ↦ a u ^ e) * Polynomial.X ^ m v := by
      unfold polyInVar
      conv_lhs => rw [F.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod]
      simp only [map_pow, aeval_X]
      have hpart : (∏ u ∈ m.support,
            (Function.update (fun u ↦ Polynomial.C (a u)) v Polynomial.X u) ^ m u) =
          Polynomial.C ((m - Finsupp.single v (m v)).prod fun u e ↦ a u ^ e) *
            Polynomial.X ^ m v := by
        by_cases hmv : v ∈ m.support
        · rw [← Finset.mul_prod_erase _ _ hmv, Function.update_self, mul_comm]
          congr 1
          rw [Finsupp.prod, map_prod]
          have hsub : (m - Finsupp.single v (m v)).support = m.support.erase v := by
            ext u; simp only [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply,
              Finset.mem_erase]
            by_cases huv : u = v
            · subst huv; simp
            · simp [huv, Ne.symm huv]
          rw [hsub]
          refine Finset.prod_congr rfl fun u hu ↦ ?_
          have huv : u ≠ v := (Finset.mem_erase.mp hu).1
          rw [Function.update_of_ne huv, map_pow]
          simp [huv, Ne.symm huv]
        · have hmv0 : m v = 0 := Finsupp.notMem_support_iff.mp hmv
          have hsub : m - Finsupp.single v (m v) = m := by simp [hmv0]
          rw [hsub, hmv0, pow_zero, mul_one, Finsupp.prod, map_prod]
          refine Finset.prod_congr rfl fun u hu ↦ ?_
          have huv : u ≠ v := fun he ↦ hmv (he ▸ hu)
          rw [Function.update_of_ne huv, map_pow]
      rw [hpart, ← mul_assoc, Polynomial.algebraMap_eq, ← map_mul]
    rw [hpoly, Polynomial.finsetSum_coeff]
    dsimp only [coeffPoly]
    rw [map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hdk : d v = k
    · rw [if_pos hdk.symm, if_pos hdk, eval_monomial, hdk]
    · rw [if_neg (Ne.symm hdk), if_neg hdk]
  rw [← hcoeff_poly, h0, Polynomial.coeff_zero]

/-- **1-Slot Möbius Peeling on an Irreducible Hypersurface `{q = 0}`:**
Given `edgeY5 r k ∉ q.vars` and `¬ q ∣ W_{upSlot k r}(L_k')`, peels `upSlot r k` into a
universal quantifier `∀ z : K`. -/
theorem peel_mobius_on_hypersurface [Infinite K] {α : Type*} {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {q : MvPolynomial (InitialVertex 4) K}
    (hq_irr : Irreducible q) {r k : Fin 5} (hkr : k ≠ r)
    (he_not_q : edgeY5 r k hkr.symm ∉ q.vars)
    (hq_not_W : ¬ q ∣ rename (lowerInitSub k) (wronskianSub Q (upSlot k r)))
    {G : MvPolynomial (InitialVertex 4) K} (hqG : ¬ q ∣ G)
    {Target : MvPolynomial NonTop4 K}
    (Phi : α → InitialData 4 K → NonTop4 → K)
    (hPhi : ∀ (p : α) (a : InitialData 4 K) (t : K),
      eval (update a (edgeY5 r k hkr.symm) t ∘ lowerInitSub k) (topASub Q) ≠ 0 →
      Phi p (update a (edgeY5 r k hkr.symm) t) =
        update (Phi p a) (upSlot r k) (lowerZ Q id (update a (edgeY5 r k hkr.symm) t) k))
    (hvan : ∀ a : InitialData 4 K, eval a q = 0 → eval a G ≠ 0 → ∀ p : α, eval (Phi p a) Target = 0) :
    ∃ G' : MvPolynomial (InitialVertex 4) K, ¬ q ∣ G' ∧
      ∀ a : InitialData 4 K, eval a q = 0 → eval a G' ≠ 0 → ∀ (p : α) (z : K),
        eval (update (Phi p a) (upSlot r k) z) Target = 0 := by
  let e := edgeY5 r k hkr.symm
  obtain ⟨G₁, hqG₁, _, hG₁_slice⟩ := exists_slice_guard_not_dvd e he_not_q hqG
  let Wk := rename (lowerInitSub k) (wronskianSub Q (upSlot k r))
  have hq_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hqG' : ¬ q ∣ G₁ * Wk := fun hdvd ↦
    (hq_prime.dvd_or_dvd hdvd).elim hqG₁ hq_not_W
  have huniq : ∀ u : NonTop4, lowerInitSub k u = e ↔ u = upSlot k r := by
    intro u
    have heq : e = lowerInitSub k (upSlot k r) := by
      have := edgeY5_eq_lowerInit k r hkr
      have hsym : e = edgeY5 k r hkr := by
        apply Subtype.ext; funext i; simp only [e, edgeY5_val, and_comm]
      rw [hsym]; exact this
    rw [heq]; exact (lowerInitSub_injective k).eq_iff
  refine ⟨G₁ * Wk, hqG', fun a haq haG' p ↦ ?_⟩
  rw [map_mul] at haG'
  have hq_ne : polyInVar e a G ≠ 0 := hG₁_slice a (left_ne_zero_of_mul haG')
  have hWa : eval (a ∘ lowerInitSub k) (wronskianSub Q (upSlot k r)) ≠ 0 := by
    have := right_ne_zero_of_mul haG'; rwa [eval_rename] at this
  let g := a ∘ lowerInitSub k
  have hdet : (-eval g (pderiv (upSlot k r) (topBSub Q))) * eval g (evalZeroVar (upSlot k r) (topASub Q)) -
      (-eval g (evalZeroVar (upSlot k r) (topBSub Q))) * eval g (pderiv (upSlot k r) (topASub Q)) ≠ 0 := by
    rw [mobius_det_eq_wronskianSub hMA]; exact hWa
  refine mobius_sweep_one_var (Phi p a) (upSlot r k) Target
    (-eval g (evalZeroVar (upSlot k r) (topBSub Q))) (-eval g (pderiv (upSlot k r) (topBSub Q)))
    (eval g (evalZeroVar (upSlot k r) (topASub Q))) (eval g (pderiv (upSlot k r) (topASub Q)))
    hdet (polyInVar e a G) hq_ne fun t hdt hqt ↦ ?_
  have hGt : eval (update a e t) G ≠ 0 := by rwa [eval_polyInVar] at hqt
  have hqt0 : eval (update a e t) q = 0 := by rw [eval_update_of_notMem he_not_q]; exact haq
  obtain ⟨hmA, hmB⟩ := lowerZ_update_mobius (φ := id) hMA huniq a t
  simp only [Function.id_comp] at hmA hmB
  have hAt : eval (update a e t ∘ lowerInitSub k) (topASub Q) ≠ 0 := by
    rw [hmA]; simpa [g, mul_comm] using hdt
  have hz : lowerZ Q id (update a e t) k =
      (-eval g (evalZeroVar (upSlot k r) (topBSub Q)) + (-eval g (pderiv (upSlot k r) (topBSub Q))) * t) /
        (eval g (evalZeroVar (upSlot k r) (topASub Q)) + eval g (pderiv (upSlot k r) (topASub Q)) * t) := by
    rw [lowerZ_id_eq hMA]
    change -eval (update a e t ∘ lowerInitSub k) (topBSub Q) /
      eval (update a e t ∘ lowerInitSub k) (topASub Q) = _
    dsimp only [g]; rw [hmA, hmB]; ring_nf
  rw [← hz, ← hPhi p a t hAt]
  exact hvan (update a e t) hqt0 hGt p

/-- Coprime factorization of two polynomials `(F, G)` (`G ≠ 0`) by induction on `G.totalDegree`. -/
theorem exists_coprime_factorization {σ : Type*} [DecidableEq σ]
    (F G : MvPolynomial σ K) (hG : G ≠ 0) :
    ∃ (H F' G' : MvPolynomial σ K),
      F = H * F' ∧ G = H * G' ∧ G' ≠ 0 ∧
      ∀ R : MvPolynomial σ K, Irreducible R → ¬ (R ∣ F' ∧ R ∣ G') := by
  suffices ∀ n : ℕ, ∀ A B : MvPolynomial σ K, B ≠ 0 → B.totalDegree ≤ n →
      ∃ (H A' B' : MvPolynomial σ K),
        A = H * A' ∧ B = H * B' ∧ B' ≠ 0 ∧
        ∀ R : MvPolynomial σ K, Irreducible R → ¬ (R ∣ A' ∧ R ∣ B') from
    this G.totalDegree F G hG le_rfl
  intro n
  induction n with
  | zero =>
    intro A B hB hdeg
    refine ⟨1, A, B, by simp, by simp, hB, fun R hR ⟨_, hRB⟩ ↦ ?_⟩
    have hBC := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
    have hBu : IsUnit B := by
      rw [hBC]; exact isUnit_C_of_ne_zero fun h0 ↦ hB (by rw [hBC, h0, map_zero])
    exact hR.not_isUnit (isUnit_of_dvd_unit hRB hBu)
  | succ n ih =>
    intro A B hB hdeg
    by_cases hcommon : ∃ R : MvPolynomial σ K, Irreducible R ∧ R ∣ A ∧ R ∣ B
    · obtain ⟨R, hR, ⟨A₁, hAA₁⟩, ⟨B₁, hBB₁⟩⟩ := hcommon
      have hB₁ : B₁ ≠ 0 := fun h0 ↦ hB (by rw [hBB₁, h0, mul_zero])
      have hRpos : 1 ≤ R.totalDegree := by
        by_contra h0; push Not at h0
        have hRC := totalDegree_eq_zero_iff_eq_C.mp (Nat.lt_one_iff.mp h0)
        exact hR.not_isUnit (by
          rw [hRC]; exact isUnit_C_of_ne_zero fun hc ↦ hR.ne_zero (by rw [hRC, hc, map_zero]))
      have hdeg1 : B₁.totalDegree ≤ n := by
        have hsum : B.totalDegree = R.totalDegree + B₁.totalDegree := by
          rw [hBB₁, totalDegree_mul_of_isDomain hR.ne_zero hB₁]
        omega
      obtain ⟨H₁, A', B', hA₁, hB₁', hB'ne, hcop⟩ := ih A₁ B₁ hB₁ hdeg1
      exact ⟨R * H₁, A', B', by rw [hAA₁, hA₁]; ring, by rw [hBB₁, hB₁']; ring, hB'ne, hcop⟩
    · push Not at hcommon
      exact ⟨1, A, B, by simp, by simp, hB, fun R hR ⟨hRA, hRB⟩ ↦ hcommon R hR hRA hRB⟩

/-- Deleting coordinate `m` from a 5-cube vertex. -/
def delCoord (m : Fin 5) (v : Vertex 5) : Vertex 4 := fun i ↦ v (m.succAbove i)

/-- Pullback map from `U_0'` to `L_m'` (`m ≠ 0`): `u ↦ del(m, ins(0, true, u))`. -/
def pullMap (m : Fin 5) (u : NonTop4) : NonTop4 :=
  if h : delCoord m (Fin.insertNth 0 true u.1) ≠ top4V then
    ⟨delCoord m (Fin.insertNth 0 true u.1), h⟩
  else bSub

/-- Weight shift on `Fin 4`: `0 ↦ 1, 1 ↦ 2, 2 ↦ 3, 3 ↦ 3`. -/
def shiftFin4 (k : Fin 4) : Fin 4 :=
  if k = 0 then 1 else if k = 1 then 2 else 3

theorem pullMap_spec : ∀ (m : Fin 5) (hm : m ≠ 0) (u : NonTop4),
    Cube.weight u.1 ≤ 2 → u.1 (m.pred hm) = false →
    lowerInitSub m (pullMap m u) = upperInitMap 0 u ∧
      wLowCollapse (pullMap m u) = shiftFin4 (wLowCollapse u) ∧
      (pullMap m u).1 0 = true ∧
      Cube.weight (pullMap m u).1 = Cube.weight u.1 + 1 := by
  decide

theorem pullMap_injOn : ∀ (m : Fin 5) (hm : m ≠ 0) (u v : NonTop4),
    Cube.weight u.1 ≤ 2 → u.1 (m.pred hm) = false →
    Cube.weight v.1 ≤ 2 → v.1 (m.pred hm) = false →
    pullMap m u = pullMap m v → u = v := fun m hm u v hu huf hv hvf heq ↦ by
  have h1 := congrArg (lowerInitSub m) heq
  rw [(pullMap_spec m hm u hu huf).1, (pullMap_spec m hm v hv hvf).1] at h1
  exact upperInitMap_inj_on_le2 0 u v hu hv h1

/-- Pullbacks from `L_0'` and `L_1'` into `L_3'` (used in Subcase 3.2A(ii)). -/
def map03 (u : NonTop4) : NonTop4 :=
  if h : delCoord 3 (Fin.insertNth 0 false u.1) ≠ top4V then
    ⟨delCoord 3 (Fin.insertNth 0 false u.1), h⟩
  else bSub

def map13 (u : NonTop4) : NonTop4 :=
  if h : delCoord 3 (Fin.insertNth 1 false u.1) ≠ top4V then
    ⟨delCoord 3 (Fin.insertNth 1 false u.1), h⟩
  else bSub

theorem map03_spec : ∀ u : NonTop4, u.1 2 = false →
    lowerInitSub 3 (map03 u) = lowerInitSub 0 u ∧
      wLowCollapse (map03 u) = wLowCollapse u ∧
      (map03 u).1 0 = false := by
  decide

theorem map13_spec : ∀ u : NonTop4, u.1 2 = false →
    lowerInitSub 3 (map13 u) = lowerInitSub 1 u ∧
      wLowCollapse (map13 u) = wLowCollapse u ∧
      (map13 u).1 1 = false := by
  decide

theorem map03_injOn : ∀ u v : NonTop4, u.1 2 = false → v.1 2 = false →
    map03 u = map03 v → u = v := fun u v hu hv heq ↦ by
  have h1 := congrArg (lowerInitSub 3) heq
  rw [(map03_spec u hu).1, (map03_spec v hv).1] at h1
  exact lowerInitSub_injective 0 h1

theorem map13_injOn : ∀ u v : NonTop4, u.1 2 = false → v.1 2 = false →
    map13 u = map13 v → u = v := fun u v hu hv heq ↦ by
  have h1 := congrArg (lowerInitSub 3) heq
  rw [(map13_spec u hu).1, (map13_spec v hv).1] at h1
  exact lowerInitSub_injective 1 h1

/-- An irreducible polynomial `P` vanishing on `W_low` is non-constant and cannot divide any
single variable `X w` after injective renaming. -/
theorem not_dvd_X_of_wLow_zero [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {f : NonTop4 → σ} {P : MvPolynomial NonTop4 K}
    (hP_irr : Irreducible P) (hP_wLow : rename wLowCollapse P = 0)
    (hinj : ∀ u ∈ P.vars, ∀ v ∈ P.vars, f u = f v → u = v) (w : σ) :
    ¬ (rename f P ∣ (X w : MvPolynomial σ K)) := by
  intro hdvd
  have hPne : P ≠ 0 := hP_irr.ne_zero
  -- `P` must have at least 2 variables (if 0, unit; if 1, `rename wLowCollapse P ≠ 0`).
  have hcard : 2 ≤ P.vars.card := by
    by_contra hlt; push Not at hlt
    have hinjW : ∀ u ∈ P.vars, ∀ v ∈ P.vars, wLowCollapse u = wLowCollapse v → u = v := by
      intro u hu v hv _
      have hle : P.vars.card ≤ 1 := Nat.lt_succ_iff.mp hlt
      exact Finset.card_le_one.mp hle u hu v hv
    let S := {u : NonTop4 // u ∈ P.vars}
    obtain ⟨P', hP'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := P)
      (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
    have hinjS : Injective (fun u : S ↦ wLowCollapse u.1) := fun a b hab ↦
      Subtype.ext (hinjW a.1 a.2 b.1 b.2 hab)
    rw [← hP', rename_rename] at hP_wLow
    have hP'0 := rename_injective _ hinjS (hP_wLow.trans (map_zero _).symm)
    exact hPne (by rw [← hP', hP'0, map_zero])
  have hcard_im : 2 ≤ (rename f P).vars.card := by
    rw [vars_rename_eq_image_of_injOn hinj, Finset.card_image_of_injOn (fun a ha b hb h ↦ hinj a ha b hb h)]
    exact hcard
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hcard_im)
  have hsub : u₁ ∈ (X w : MvPolynomial σ K).vars ∧ u₂ ∈ (X w : MvPolynomial σ K).vars := by
    have h1 : ∀ u ∈ (rename f P).vars, u ∈ (X w : MvPolynomial σ K).vars := fun u hu ↦ by
      by_contra hnot
      exact X_ne_zero w (eq_zero_of_dvd_of_mem_vars_notMem hu hnot hdvd)
    exact ⟨h1 u₁ hu₁, h1 u₂ hu₂⟩
  rw [MvPolynomial.vars_X, Finset.mem_singleton, Finset.mem_singleton] at hsub
  exact hne (hsub.1.trans hsub.2.symm)

/-- A non-constant polynomial `P` vanishing on `W_low` has a variable `u ∈ P.vars` with
`P.degreeOf u = 1` whenever `P` is multiaffine. -/
theorem exists_var_degreeOf_eq_one_of_irred {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} (hP_irr : Irreducible P) (hP_deg : ∀ u : σ, P.degreeOf u ≤ 1) :
    ∃ u ∈ P.vars, P.degreeOf u = 1 := by
  have hne : P.vars.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hC : P = C (P.coeff 0) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [coeff_C, if_neg (Ne.symm hm)]
        by_contra hc
        obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hm
        have hmem : u ∈ P.vars := (mem_vars_iff_mem_support u).mpr ⟨m, MvPolynomial.mem_support_iff.mpr hc, hu⟩
        rw [hemp] at hmem; exact Finset.notMem_empty u hmem
    have hcne : P.coeff 0 ≠ 0 := fun h0 ↦ hP_irr.ne_zero (by rw [hC, h0, map_zero])
    exact hP_irr.not_isUnit (by rw [hC]; exact isUnit_C_of_ne_zero hcne)
  obtain ⟨u, hu⟩ := hne
  exact ⟨u, hu, le_antisymm (hP_deg u) (Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hu))⟩

/-- `wLowInit` maps `InitialVertex 4` to `Fin 4` by weight (used to evaluate polynomials in
`InitialVertex 4` on `W_low`). -/
def wLowInit (w : InitialVertex 4) : Fin 4 :=
  ⟨Cube.weight w.1, w.2⟩

theorem wLowInit_lowerInitSub : ∀ (m : Fin 5) (u : NonTop4),
    wLowInit (lowerInitSub m u) = wLowCollapse u := by
  decide

/-- Updating `a` at `edgeY5 r k` only changes `upperProf Q a r` at `upSlot r k`. -/
theorem upperProf_update_edgeY5 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {r k : Fin 5} (hkr : k ≠ r) (a : InitialData 4 K) (t : K) :
    upperProf Q (update a (edgeY5 r k hkr.symm) t) r =
      update (upperProf Q a r) (upSlot r k) (lowerZ Q id (update a (edgeY5 r k hkr.symm) t) k) := by
  funext u
  by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
  · have hune : u ≠ upSlot r k := fun he ↦ by subst he; exact not_lt_upSlot hkr hw
    have hne : (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) ≠ edgeY5 r k hkr.symm := by
      intro heq
      have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 r) heq
      simp only [Fin.insertNth_apply_same, edgeY5_val, ne_eq, not_true_eq_false, false_and,
        decide_false] at h1
      exact Bool.false_ne_true h1.symm
    rw [upperProf_of_lt _ _ _ _ hw, update_of_ne hne, update_of_ne hune, upperProf_of_lt _ _ _ _ hw]
  · obtain ⟨heq, hmr⟩ := eq_upSlot_of_not_lt r u hw
    set m := missCoord (Fin.insertNth r true u.1)
    rw [heq, upperProf_upSlot _ _ hmr]
    by_cases hmk : m = k
    · subst hmk; rw [update_self]
    · have hune : upSlot r m ≠ upSlot r k := fun h ↦ hmk (upSlot_injective r hmr hkr h)
      rw [update_of_ne hune, upperProf_upSlot _ _ hmr, lowerZ_id_eq hMA, lowerZ_id_eq hMA]
      have harg : update a (edgeY5 r k hkr.symm) t ∘ lowerInitSub m = a ∘ lowerInitSub m := by
        funext v; dsimp only [Function.comp_apply]
        exact update_of_ne (edgeY5_not_in_lower hkr.symm hmr hmk v) _ _
      rw [harg]

/-- `upperProf Q a r` on `F` with `w3Sub 0,1,3` absent (`B'`-form) agrees with `clearedUpperEval`
for `B' = B'₀ + X (w3Sub 2) * B'₁`: explicit factored formula for `clearedUpperEval Q r B'` when
`r ∈ {0, 1, 2}` (so `upSlot r 3 = w3Sub 2`). -/
theorem clearedUpperEval_y2_linear [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hAne : topASub Q ≠ 0) {r : Fin 5} (hr : r = 0 ∨ r = 1 ∨ r = 2)
    {B' : MvPolynomial NonTop4 K}
    (hB'_deg : ∀ u : NonTop4, B'.degreeOf u ≤ 1)
    (hB'_vars : ∀ u ∈ B'.vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2) :
    clearedUpperEval Q r B' =
      (∏ m ∈ (Finset.univ.erase r).erase 3, lowerA4 (polyFn Q) m) *
        (lowerA4 (polyFn Q) 3 * rename (upperInitMap r) (evalZeroVar (w3Sub 2) B') -
          lowerB4 (polyFn Q) 3 * rename (upperInitMap r) (pderiv (w3Sub 2) B')) := by
  have hr3 : (3 : Fin 5) ≠ r := by rcases hr with rfl | rfl | rfl <;> decide
  have hup3 : upSlot r 3 = w3Sub 2 := by rcases hr with rfl | rfl | rfl <;> decide
  have hB'_eq := eq_X_mul_pderiv_add_evalZeroVar (hB'_deg (w3Sub 2))
  have hB'0_le2 : ∀ u ∈ (evalZeroVar (w3Sub 2) B').vars, Cube.weight u.1 ≤ 2 := fun u hu ↦
    (hB'_vars u (vars_evalZeroVar_subset _ _ hu)).resolve_right
      (fun he ↦ notMem_vars_evalZeroVar (w3Sub 2) B' (he ▸ hu))
  have hB'1_le2 : ∀ u ∈ (pderiv (w3Sub 2) B').vars, Cube.weight u.1 ≤ 2 := fun u hu ↦
    (hB'_vars u (vars_pderiv_sub _ _ hu)).resolve_right
      (fun he ↦ notMem_vars_pderiv_of_degreeOf_le_one (hB'_deg (w3Sub 2)) (he ▸ hu))
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn Q) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]
    intro h0
    exact hAne (rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hprod_ne : (∏ m ∈ Finset.univ.erase r, lowerA4 (polyFn Q) m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun a ha ↦ ?_)
  rw [map_prod] at ha
  have haA : ∀ m : Fin 5, m ≠ r → eval a (lowerA4 (polyFn Q) m) ≠ 0 := fun m hm ↦
    Finset.prod_ne_zero_iff.mp ha m (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
  rw [map_sub, eval_clearedUpperEval r hB'_deg a haA]
  have hmem3 : (3 : Fin 5) ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hr3, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hmem3]
  have hevB' : eval (upperProf Q a r) B' =
      lowerZ Q id a 3 * eval a (rename (upperInitMap r) (pderiv (w3Sub 2) B')) +
        eval a (rename (upperInitMap r) (evalZeroVar (w3Sub 2) B')) := by
    conv_lhs => rw [hB'_eq]
    rw [map_add, map_mul, eval_X, eval_rename_upperInitMap Q a r hB'1_le2,
      eval_rename_upperInitMap Q a r hB'0_le2, ← hup3, upperProf_upSlot Q a hr3]
  have hz3 : lowerZ Q id a 3 = -eval a (lowerB4 (polyFn Q) 3) / eval a (lowerA4 (polyFn Q) 3) := by
    rw [lowerZ_id_eq hMA, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
      eval_rename, eval_rename]
  have ha3 : eval a (lowerA4 (polyFn Q) 3) ≠ 0 := haA 3 hr3
  rw [hevB', hz3, map_mul, map_sub, map_mul, map_mul, map_prod]
  field_simp [ha3]
  ring

/-! ## Section 1. Shared Step 3.1(3) / Step 3.2B(3) Full-Rank Sweep Engine -/

/-- The 7 bit-`0 = false` weight-`≤ 2` vertices of `NonTop4` (for Claim A). -/
private def s1Bit0FalseLe2 : Finset NonTop4 :=
  Finset.univ.filter (fun u : NonTop4 ↦ u.1 0 = false ∧ Cube.weight u.1 ≤ 2)

/-- Specialization map on `InitialVertex 4` that collapses the 6 non-base vertices of
`L_m' ∩ {bit 0 = false, weight ≤ 2}` onto `S₁^{(0)}` and fixes all other vertices. -/
private def s1MapAt (m : Fin 5) (w : InitialVertex 4) : InitialVertex 4 :=
  if h : w.1 m = false ∧ w.1 0 = false ∧ Cube.weight w.1 ≤ 2 then
    lowerInitSub m (s1Collapse4 ⟨delCoord m w.1, by
      intro heq
      have hwt : Cube.weight (delCoord m w.1) ≤ Cube.weight w.1 := by
        have := (show ∀ (k : Fin 5) (v : InitialVertex 4),
          Cube.weight (delCoord k v.1) ≤ Cube.weight v.1 by decide) m w
        exact this
      have h4 : Cube.weight top4V = 4 := by decide
      rw [heq, h4] at hwt; omega⟩)
  else w

private theorem s1MapAt_lowerInitSub : ∀ (m : Fin 5) (_hm : m ≠ 0) (u : NonTop4),
    s1MapAt m (lowerInitSub m u) = lowerInitSub m (s1Collapse4 u) := by
  decide

private theorem s1MapAt_eq_self_of_bit0_true : ∀ (m : Fin 5) (w : InitialVertex 4),
    w.1 0 = true → s1MapAt m w = w := by
  decide

/-- Helper: if `F(a') = 0` for all `a'` agreeing with `a` outside a finite set `T` on which a
nonzero guard `G` does not vanish identically, then `F(a') = 0` for ALL `a'` agreeing with `a`
outside `T`. -/
private theorem eval_eq_zero_on_subset_of_outside_guard [Infinite K] {σ : Type*} [Fintype σ]
    [DecidableEq σ] (T : Finset σ) (a : σ → K) (F G : MvPolynomial σ K)
    (hG_exists : ∃ b : σ → K, (∀ w ∉ T, b w = a w) ∧ eval b G ≠ 0)
    (hvan : ∀ b : σ → K, (∀ w ∉ T, b w = a w) → eval b G ≠ 0 → eval b F = 0) :
    ∀ b : σ → K, (∀ w ∉ T, b w = a w) → eval b F = 0 := by
  let sub : MvPolynomial σ K →ₐ[K] MvPolynomial {w : σ // w ∈ T} K :=
    aeval (fun w : σ ↦ if hw : w ∈ T then X ⟨w, hw⟩ else C (a w))
  have hev_sub (P : MvPolynomial σ K) (x : {w : σ // w ∈ T} → K) :
      eval x (sub P) = eval (fun w : σ ↦ if hw : w ∈ T then x ⟨w, hw⟩ else a w) P := by
    dsimp only [sub]
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p w ih =>
      simp only [map_mul, aeval_X, eval_X, ih]
      split_ifs <;> simp
  have hGsub_ne : sub G ≠ 0 := by
    obtain ⟨b, hb_eq, hbG⟩ := hG_exists
    intro h0
    apply hbG
    have h1 := congrArg (MvPolynomial.eval (fun w : {w : σ // w ∈ T} ↦ b w.1)) h0
    rw [map_zero, hev_sub] at h1
    have harg : (fun w : σ ↦ if hw : w ∈ T then b w else a w) = b := by
      funext w; split_ifs with hw
      · rfl
      · exact (hb_eq w hw).symm
    rwa [harg] at h1
  have hFsub_zero : sub F = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGsub_ne fun x hx ↦ ?_
    rw [hev_sub] at hx ⊢
    exact hvan (fun w ↦ if hw : w ∈ T then x ⟨w, hw⟩ else a w)
      (fun w hw ↦ by simp [hw]) hx
  intro b hb_eq
  have h1 := congrArg (MvPolynomial.eval (fun w : {w : σ // w ∈ T} ↦ b w.1)) hFsub_zero
  rw [map_zero, hev_sub] at h1
  have harg : (fun w : σ ↦ if hw : w ∈ T then b w else a w) = b := by
    funext w; split_ifs with hw
    · rfl
    · exact (hb_eq w hw).symm
  rwa [harg] at h1

/-- Slice guard for a set of variables `T` disjoint from `q.vars`: if `¬ q ∣ G` and
`T` is disjoint from `q.vars`, there is `G₁` with `¬ q ∣ G₁` such that whenever `eval a G₁ ≠ 0`,
there exists `b` agreeing with `a` outside `T` with `eval b G ≠ 0`. -/
private theorem exists_subset_guard_not_dvd [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (T : Finset σ) {q G : MvPolynomial σ K}
    (hdisj : ∀ w ∈ T, w ∉ q.vars) (hqG : ¬ q ∣ G) :
    ∃ G₁ : MvPolynomial σ K, ¬ q ∣ G₁ ∧
      ∀ a : σ → K, eval a G₁ ≠ 0 → ∃ b : σ → K, (∀ w ∉ T, b w = a w) ∧ eval b G ≠ 0 := by
  classical
  induction T using Finset.induction_on generalizing G with
  | empty =>
    exact ⟨G, hqG, fun a ha ↦ ⟨a, fun _ _ ↦ rfl, ha⟩⟩
  | @insert v s hv ih =>
    have hvq : v ∉ q.vars := hdisj v (Finset.mem_insert_self v s)
    obtain ⟨G_v, hqGv, _, hGv_slice⟩ := exists_slice_guard_not_dvd v hvq hqG
    obtain ⟨G₁, hqG₁, hG₁_ex⟩ := ih (fun w hw ↦ hdisj w (Finset.mem_insert_of_mem hw)) hqGv
    refine ⟨G₁, hqG₁, fun a ha ↦ ?_⟩
    obtain ⟨b, hb_eq, hbGv⟩ := hG₁_ex a ha
    have hp_ne : polyInVar v b G ≠ 0 := hGv_slice b hbGv
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (polyInVar v b G).roots.toFinset
    have hGt : eval (update b v t) G ≠ 0 := by
      rw [← eval_polyInVar]
      exact fun h0 ↦ ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr h0))
    refine ⟨update b v t, fun w hw ↦ ?_, hGt⟩
    have hwv : w ≠ v := fun he ↦ hw (he ▸ Finset.mem_insert_self v s)
    have hws : w ∉ s := fun hm ↦ hw (Finset.mem_insert_of_mem hm)
    rw [update_of_ne hwv, hb_eq w hws]

/-- Lemma-3.0 `|D| ≥ 2` shortcut (Round 3): if `P` is multiaffine irreducible, `P.vars ⊆ V4_le2`,
`rename wLowCollapse P = 0`, and two distinct `m₁ < m₂` in `{1, 2, 3, 4}` both satisfy
`rename (upperInitMap 0) P ∣ rename (lowerInitSub m_i) A₀` for a nonzero multiaffine `A₀`, then
`P` is associated to one of `w₂ - w₃`, `w₀ - w₃`, or `w₀ - w₁`. -/
private theorem associated_three_diffs_of_two_in_D [Infinite K]
    {P A₀ : MvPolynomial NonTop4 K}
    (hP_irr : Irreducible P) (hP_deg : ∀ u : NonTop4, P.degreeOf u ≤ 1)
    (hP_le2 : ∀ u ∈ P.vars, Cube.weight u.1 ≤ 2)
    (hP_wLow : rename wLowCollapse P = 0)
    (hA₀_ne : A₀ ≠ 0) (hA₀_deg : ∀ u : NonTop4, A₀.degreeOf u ≤ 1)
    {m₁ m₂ : Fin 5} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hmlt : m₁ < m₂)
    (hdvd₁ : rename (upperInitMap 0) P ∣ rename (lowerInitSub m₁) A₀)
    (hdvd₂ : rename (upperInitMap 0) P ∣ rename (lowerInitSub m₂) A₀) :
    Associated P (X (w1Sub 2) - X (w1Sub 3)) ∨
    Associated P (X (w1Sub 0) - X (w1Sub 3)) ∨
    Associated P (X (w1Sub 0) - X (w1Sub 1)) := by
  -- First show `u.1 (m_i.pred hm_i) = false` for every `u ∈ P.vars` and `i = 1, 2`:
  have hbit_zero (m : Fin 5) (hm : m ≠ 0)
      (hdvd : rename (upperInitMap 0) P ∣ rename (lowerInitSub m) A₀) :
      ∀ u ∈ P.vars, u.1 (m.pred hm) = false := by
    intro u hu
    by_contra htrue
    have htu : u.1 (m.pred hm) = true := Bool.eq_true_of_not_eq_false htrue
    have hw_mem : upperInitMap 0 u ∈ (rename (upperInitMap 0) P).vars := by
      rw [vars_rename_eq_image_of_injOn (fun a ha b hb h ↦
        upperInitMap_inj_on_le2 0 a b (hP_le2 a ha) (hP_le2 b hb) h)]
      exact Finset.mem_image_of_mem _ hu
    have hw_not : upperInitMap 0 u ∉ (rename (lowerInitSub m) A₀).vars := by
      intro hm'
      obtain ⟨v, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) A₀ hm')
      have hbm := congrArg (fun w : InitialVertex 4 ↦ w.1 m) heq
      have h1 : (lowerInitSub m v).1 m = false := by
        simp [lowerInitSub, lowerInit_val_self]
      have h2 : (upperInitMap 0 u).1 m = true := by
        have := (show ∀ (k : Fin 5) (hk : k ≠ 0) (x : NonTop4),
          Cube.weight x.1 ≤ 2 → x.1 (k.pred hk) = true → (upperInitMap 0 x).1 k = true by decide)
          m hm u (hP_le2 u hu) htu
        exact this
      rw [h1, h2] at hbm; exact Bool.false_ne_true hbm
    have hA0 := eq_zero_of_dvd_of_mem_vars_notMem hw_mem hw_not hdvd
    exact hA₀_ne (rename_injective _ (lowerInitSub_injective m) (hA0.trans (map_zero _).symm))
  have hz₁ := hbit_zero m₁ hm₁ hdvd₁
  have hz₂ := hbit_zero m₂ hm₂ hdvd₂
  -- Helper: given `r₁ < r₂` in `Fin 4` and complement `s₁ < s₂`, apply Lemma 3.0 to get `Associated P (X (w1Sub s₁) - X (w1Sub s₂))`:
  have hlem30 (r₁ r₂ s₁ s₂ : Fin 4) (hsne : s₁ ≠ s₂)
      (hcov : ∀ u : NonTop4, Cube.weight u.1 ≤ 2 → u.1 r₁ = false → u.1 r₂ = false →
        u = bSub ∨ u = w1Sub s₁ ∨ u = w1Sub s₂ ∨ u = w2Sub s₁ s₂ hsne)
      (hzr₁ : ∀ u ∈ P.vars, u.1 r₁ = false) (hzr₂ : ∀ u ∈ P.vars, u.1 r₂ = false) :
      Associated P (X (w1Sub s₁) - X (w1Sub s₂)) := by
    have hsub : ∀ u ∈ P.vars, u = bSub ∨ u = w1Sub s₁ ∨ u = w1Sub s₂ ∨ u = w2Sub s₁ s₂ hsne :=
      fun u hu ↦ hcov u (hP_le2 u hu) (hzr₁ u hu) (hzr₂ u hu)
    have hws : w1Sub s₁ ≠ w1Sub s₂ := fun h ↦ by
      have := congrArg (fun x : NonTop4 ↦ x.1 s₁) h
      have h1 : ∀ a : Fin 4, (w1Sub a).1 a = true := by decide
      have h2 : ∀ a b : Fin 4, a ≠ b → (w1Sub b).1 a = false := by decide
      rw [h1 s₁, h2 s₁ s₂ hsne] at this; exact Bool.false_ne_true this.symm
    have hwt : wLowCollapse (w1Sub s₁) = wLowCollapse (w1Sub s₂) := by
      have : ∀ a b : Fin 4, wLowCollapse (w1Sub a) = wLowCollapse (w1Sub b) := by decide
      exact this s₁ s₂
    have hwb : wLowCollapse bSub = 0 := by decide
    have hw1 : ∀ a : Fin 4, wLowCollapse (w1Sub a) = 1 := by decide
    have hw2 : ∀ (a b : Fin 4) (hab : a ≠ b), wLowCollapse (w2Sub a b hab) = 2 := by decide
    obtain ⟨c, hPc, _, _⟩ := sub_dvd_of_wLow_eq_zero_unique_pair hws hwt hP_deg
      (fun u hu v hv heq ↦ by
        rcases hsub u hu with rfl | rfl | rfl | rfl <;>
        rcases hsub v hv with rfl | rfl | rfl | rfl <;>
        simp [hwb, hw1, hw2] at heq ⊢)
      (fun u hu hnu hnv ↦ by
        rcases hsub u hu with rfl | rfl | rfl | rfl
        · simp [hwb, hw1]
        · exact absurd rfl hnu
        · exact absurd rfl hnv
        · simp [hw1, hw2])
      hP_wLow
    have hdvd_lin : (X (w1Sub s₁) - X (w1Sub s₂) : MvPolynomial NonTop4 K) ∣ P := ⟨c, hPc⟩
    exact ((irreducible_X_sub_X hws).associated_of_dvd hP_irr hdvd_lin).symm
  -- Helper: kill non-adjacent pair when `pullMap m₁` and `pullMap m₂` give non-associated irreducibles sharing a variable:
  have hkill_pair (s₁ s₂ : Fin 4) (hsne : s₁ ≠ s₂)
      (hass : Associated P (X (w1Sub s₁) - X (w1Sub s₂)))
      (hshare : pullMap m₁ (w1Sub s₁) = pullMap m₂ (w1Sub s₁) ∧ pullMap m₁ (w1Sub s₂) ≠ pullMap m₂ (w1Sub s₂) ∨
        pullMap m₁ (w1Sub s₂) = pullMap m₂ (w1Sub s₂) ∧ pullMap m₁ (w1Sub s₁) ≠ pullMap m₂ (w1Sub s₁) ∨
        pullMap m₁ (w1Sub s₂) = pullMap m₂ (w1Sub s₁) ∧ pullMap m₁ (w1Sub s₁) ≠ pullMap m₂ (w1Sub s₂))
      (hpm1_ne : pullMap m₁ (w1Sub s₁) ≠ pullMap m₁ (w1Sub s₂))
      (hpm2_ne : pullMap m₂ (w1Sub s₁) ≠ pullMap m₂ (w1Sub s₂))
      (heq1 : lowerInitSub m₁ (pullMap m₁ (w1Sub s₁)) = upperInitMap 0 (w1Sub s₁) ∧
              lowerInitSub m₁ (pullMap m₁ (w1Sub s₂)) = upperInitMap 0 (w1Sub s₂))
      (heq2 : lowerInitSub m₂ (pullMap m₂ (w1Sub s₁)) = upperInitMap 0 (w1Sub s₁) ∧
              lowerInitSub m₂ (pullMap m₂ (w1Sub s₂)) = upperInitMap 0 (w1Sub s₂)) : False := by
    have hd1 : (X (pullMap m₁ (w1Sub s₁)) - X (pullMap m₁ (w1Sub s₂)) : MvPolynomial NonTop4 K) ∣ A₀ := by
      refine dvd_of_rename_dvd_rename_of_injOn (f := lowerInitSub m₁)
        (irreducible_X_sub_X hpm1_ne).ne_zero (fun a _ b _ h ↦ lowerInitSub_injective m₁ h) ?_
      have hren : rename (lowerInitSub m₁) (X (pullMap m₁ (w1Sub s₁)) - X (pullMap m₁ (w1Sub s₂)) : MvPolynomial NonTop4 K) =
          rename (upperInitMap 0) (X (w1Sub s₁) - X (w1Sub s₂)) := by
        rw [map_sub, map_sub, rename_X, rename_X, rename_X, rename_X, heq1.1, heq1.2]
      rw [hren]; exact (hass.symm.map (rename (upperInitMap 0))).dvd.trans hdvd₁
    have hd2 : (X (pullMap m₂ (w1Sub s₁)) - X (pullMap m₂ (w1Sub s₂)) : MvPolynomial NonTop4 K) ∣ A₀ := by
      refine dvd_of_rename_dvd_rename_of_injOn (f := lowerInitSub m₂)
        (irreducible_X_sub_X hpm2_ne).ne_zero (fun a _ b _ h ↦ lowerInitSub_injective m₂ h) ?_
      have hren : rename (lowerInitSub m₂) (X (pullMap m₂ (w1Sub s₁)) - X (pullMap m₂ (w1Sub s₂)) : MvPolynomial NonTop4 K) =
          rename (upperInitMap 0) (X (w1Sub s₁) - X (w1Sub s₂)) := by
        rw [map_sub, map_sub, rename_X, rename_X, rename_X, rename_X, heq2.1, heq2.2]
      rw [hren]; exact (hass.symm.map (rename (upperInitMap 0))).dvd.trans hdvd₂
    have hvars_sub {u v : NonTop4} (huv : u ≠ v) :
        (X u - X v : MvPolynomial NonTop4 K).vars = {u, v} := by
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hw
        rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hw) with h1 | h2
        · left; simpa [MvPolynomial.vars_X] using h1
        · right; simpa [MvPolynomial.vars_X] using h2
      · rintro (rfl | rfl)
        · refine mem_vars_iff_degreeOf_ne_zero.mpr fun h0 ↦ ?_
          have hpd := MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_iff_degreeOf_eq_zero.mpr h0)
          rw [map_sub, pderiv_X_self, pderiv_X_of_ne huv, sub_zero] at hpd; exact one_ne_zero hpd
        · refine mem_vars_iff_degreeOf_ne_zero.mpr fun h0 ↦ ?_
          have hpd := MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_iff_degreeOf_eq_zero.mpr h0)
          rw [map_sub, pderiv_X_of_ne huv.symm, pderiv_X_self, zero_sub] at hpd
          exact neg_ne_zero.mpr one_ne_zero hpd
    have hnot_ass : ¬ Associated (X (pullMap m₁ (w1Sub s₁)) - X (pullMap m₁ (w1Sub s₂)) : MvPolynomial NonTop4 K)
        (X (pullMap m₂ (w1Sub s₁)) - X (pullMap m₂ (w1Sub s₂))) := by
      intro hA
      have hv_eq : (X (pullMap m₁ (w1Sub s₁)) - X (pullMap m₁ (w1Sub s₂)) : MvPolynomial NonTop4 K).vars =
          (X (pullMap m₂ (w1Sub s₁)) - X (pullMap m₂ (w1Sub s₂)) : MvPolynomial NonTop4 K).vars := by
        obtain ⟨u, hu⟩ := hA
        have hC := eq_C_of_isUnit u.isUnit
        have hcne : (u : MvPolynomial NonTop4 K).coeff 0 ≠ 0 := fun h0 ↦ u.ne_zero (by rw [hC, h0, map_zero])
        rw [← hu, hC]
        ext w; simp only [mem_vars_iff_degreeOf_ne_zero]
        have h1 : ∀ F : MvPolynomial NonTop4 K, (F * C ((u : MvPolynomial NonTop4 K).coeff 0)).degreeOf w = F.degreeOf w := by
          intro F; rw [mul_comm, degreeOf_C_mul _ _ (mem_nonZeroDivisors_of_ne_zero hcne)]
        rw [h1]
      rw [hvars_sub hpm1_ne, hvars_sub hpm2_ne] at hv_eq
      rcases hshare with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hmem : pullMap m₁ (w1Sub s₂) ∈ ({pullMap m₂ (w1Sub s₁), pullMap m₂ (w1Sub s₂)} : Finset NonTop4) :=
          hv_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.elim (fun he ↦ hpm1_ne (h1.trans he.symm)) h2
      · have hmem : pullMap m₁ (w1Sub s₁) ∈ ({pullMap m₂ (w1Sub s₁), pullMap m₂ (w1Sub s₂)} : Finset NonTop4) :=
          hv_eq ▸ Finset.mem_insert_self _ _
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.elim h2 (fun he ↦ hpm1_ne (he.trans h1.symm))
      · have hmem : pullMap m₁ (w1Sub s₁) ∈ ({pullMap m₂ (w1Sub s₁), pullMap m₂ (w1Sub s₂)} : Finset NonTop4) :=
          hv_eq ▸ Finset.mem_insert_self _ _
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.elim (fun he ↦ hpm1_ne (he.trans h1.symm)) h2
    have hdisj := disjoint_vars_of_not_associated_dvd_multiaffine hA₀_ne hA₀_deg
      (irreducible_X_sub_X hpm1_ne) (irreducible_X_sub_X hpm2_ne) hnot_ass hd1 hd2
    rw [hvars_sub hpm1_ne, hvars_sub hpm2_ne, Finset.disjoint_left] at hdisj
    rcases hshare with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hdisj (Finset.mem_insert_self _ _) (h1 ▸ Finset.mem_insert_self _ _)
    · exact hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (h1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · exact hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (h1 ▸ Finset.mem_insert_self _ _)
  -- Case split on the 6 pairs `(m₁, m₂)` with `1 ≤ m₁ < m₂ ≤ 4`:
  fin_cases m₁ <;> fin_cases m₂ <;> first | contradiction | (try omega)
  · -- `(1, 2)` ⇒ `r₁ = 0, r₂ = 1`, `P ~ w₂ - w₃`
    exact Or.inl (hlem30 0 1 2 3 (by decide) (by decide) hz₁ hz₂)
  · -- `(1, 3)` ⇒ `r₁ = 0, r₂ = 2`, `P ~ w₁ - w₃`, non-adjacent ⇒ DEAD
    exact False.elim (hkill_pair 1 3 (by decide)
      (hlem30 0 2 1 3 (by decide) (by decide) hz₁ hz₂)
      (Or.inr (Or.inl (by decide))) (by decide) (by decide) (by decide) (by decide))
  · -- `(1, 4)` ⇒ `r₁ = 0, r₂ = 3`, `P ~ w₁ - w₂`, non-adjacent ⇒ DEAD
    exact False.elim (hkill_pair 1 2 (by decide)
      (hlem30 0 3 1 2 (by decide) (by decide) hz₁ hz₂)
      (Or.inr (Or.inr (by decide))) (by decide) (by decide) (by decide) (by decide))
  · -- `(2, 3)` ⇒ `r₁ = 1, r₂ = 2`, `P ~ w₀ - w₃`
    exact Or.inr (Or.inl (hlem30 1 2 0 3 (by decide) (by decide) hz₁ hz₂))
  · -- `(2, 4)` ⇒ `r₁ = 1, r₂ = 3`, `P ~ w₀ - w₂`, non-adjacent ⇒ DEAD
    exact False.elim (hkill_pair 0 2 (by decide)
      (hlem30 1 3 0 2 (by decide) (by decide) hz₁ hz₂)
      (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide))
  · -- `(3, 4)` ⇒ `r₁ = 2, r₂ = 3`, `P ~ w₀ - w₁`
    exact Or.inr (Or.inr (hlem30 2 3 0 1 (by decide) (by decide) hz₁ hz₂))

/-- Claim A 1-slot peeler for a degenerate index `m ∈ D` (`q₀ ∣ rename (lowerInitSub m) A₀`). -/
private theorem peel_D_claimA_aux [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : TopB0Hyp Q) {P A₀ A₁ B_rest : MvPolynomial NonTop4 K}
    (hA_eq : topASub Q = X (w3Sub 0) * A₁ + A₀)
    (hB_eq : topBSub Q = X (w3Sub 0) * B_rest)
    (hA₀_ne : A₀ ≠ 0)
    (hBrest_s1 : rename s1Collapse4 B_rest = 0)
    (hP_irr : Irreducible P)
    (hP_le2 : ∀ u ∈ P.vars, Cube.weight u.1 ≤ 2)
    (hP_wLow : rename wLowCollapse P = 0)
    (hq₀_not_Brest : ∀ m : Fin 5, ¬ rename (upperInitMap 0) P ∣ rename (lowerInitSub m) B_rest)
    {α : Type*} (m : Fin 5) (hm : m ≠ 0)
    (hmD : rename (upperInitMap 0) P ∣ rename (lowerInitSub m) A₀)
    (G : MvPolynomial (InitialVertex 4) K) (hqG : ¬ rename (upperInitMap 0) P ∣ G)
    (Phi : α → InitialData 4 K → NonTop4 → K)
    (hPhi_slot : ∀ p a, Phi p a (upSlot 0 m) = lowerZ Q id a m)
    (hPhi_indep : ∀ p a b, (∀ w ∉ s1Bit0FalseLe2.image (lowerInitSub m), b w = a w) →
      ∀ u : NonTop4, u ≠ upSlot 0 m → Phi p b u = Phi p a u)
    (hvan : ∀ a : InitialData 4 K, eval a (rename (upperInitMap 0) P) = 0 → eval a G ≠ 0 → ∀ p : α,
      eval (Phi p a) (topASub Q) = 0) :
    ∃ G' : MvPolynomial (InitialVertex 4) K, ¬ rename (upperInitMap 0) P ∣ G' ∧
      ∀ a : InitialData 4 K, eval a (rename (upperInitMap 0) P) = 0 → eval a G' ≠ 0 → ∀ (p : α) (z : K),
        eval (update (Phi p a) (upSlot 0 m) z) (topASub Q) = 0 := by
  classical
  have hMA := h.cand.multiAffine
  set q₀ := rename (upperInitMap 0) P
  have hq₀_irr : Irreducible q₀ := irreducible_rename_upperInitMap hP_irr hP_le2
  have hq₀_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq₀_irr
  let Tm : Finset (InitialVertex 4) := s1Bit0FalseLe2.image (lowerInitSub m)
  have hTm_disj : ∀ w ∈ Tm, w ∉ q₀.vars := by
    intro w hw hmem
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap 0) P hmem)
    have h0 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) heq
    have h1 : (upperInitMap 0 v).1 0 = true :=
      (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 0 x).1 0 = true by decide) v (hP_le2 v hv)
    have h2 : (lowerInitSub m u).1 0 = false :=
      (show ∀ (k : Fin 5) (hk : k ≠ 0) (x : NonTop4), x ∈ s1Bit0FalseLe2 →
        (lowerInitSub k x).1 0 = false by decide) m hm u hu
    rw [h1, h2] at h0; exact Bool.false_ne_true h0.symm
  have hA1_wLow_ne : rename wLowCollapse A₁ ≠ 0 := by
    intro h0
    have hA0_wLow : rename wLowCollapse A₀ = 0 := by
      have hbit : ∀ u ∈ P.vars, u.1 (m.pred hm) = false := by
        intro u hu; by_contra htr
        have htu : u.1 (m.pred hm) = true := Bool.eq_true_of_not_eq_false htr
        have hw_mem : upperInitMap 0 u ∈ q₀.vars := by
          rw [vars_rename_eq_image_of_injOn (fun a ha b hb h ↦
            upperInitMap_inj_on_le2 0 a b (hP_le2 a ha) (hP_le2 b hb) h)]
          exact Finset.mem_image_of_mem _ hu
        have hw_not : upperInitMap 0 u ∉ (rename (lowerInitSub m) A₀).vars := by
          intro hm'; obtain ⟨v, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) A₀ hm')
          have hbm := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
          have h1 : (lowerInitSub m v).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
          have h2 : (upperInitMap 0 u).1 m = true :=
            (show ∀ (k : Fin 5) (hk : k ≠ 0) (x : NonTop4),
              Cube.weight x.1 ≤ 2 → x.1 (k.pred hk) = true → (upperInitMap 0 x).1 k = true by decide)
              m hm u (hP_le2 u hu) htu
          rw [h1, h2] at hbm; exact Bool.false_ne_true hbm
        exact hA₀_ne (rename_injective _ (lowerInitSub_injective m)
          ((eq_zero_of_dvd_of_mem_vars_notMem hw_mem hw_not hmD).trans (map_zero _).symm))
      have hq_eq : q₀ = rename (lowerInitSub m) (rename (pullMap m) P) := by
        rw [rename_rename]
        exact rename_congr_on_vars fun u hu ↦ ((pullMap_spec m hm u (hP_le2 u hu) (hbit u hu)).1).symm
      rw [hq_eq] at hmD
      have hPm_dvd : rename (pullMap m) P ∣ A₀ :=
        dvd_of_rename_dvd_rename_of_injOn (by
          intro h0'; apply hP_irr.ne_zero
          let S := {u : NonTop4 // u ∈ P.vars}
          obtain ⟨P', hP'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := P)
            (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
          have hinjS : Injective (fun u : S ↦ pullMap m u.1) := fun a b hab ↦
            Subtype.ext (pullMap_injOn m hm a.1 b.1 (hP_le2 a.1 a.2) (hbit a.1 a.2)
              (hP_le2 b.1 b.2) (hbit b.1 b.2) hab)
          rw [← hP', rename_rename] at h0'
          have hP'0 := rename_injective _ hinjS (h0'.trans (map_zero _).symm)
          rw [← hP', hP'0, map_zero])
          (fun a _ b _ h ↦ lowerInitSub_injective m h) hmD
      have hPm_wLow : rename wLowCollapse (rename (pullMap m) P) = 0 := by
        rw [rename_rename]
        have h1 : rename (wLowCollapse ∘ pullMap m) P = rename (shiftFin4 ∘ wLowCollapse) P :=
          rename_congr_on_vars fun u hu ↦ (pullMap_spec m hm u (hP_le2 u hu) (hbit u hu)).2.1
        rw [h1, ← rename_rename, hP_wLow, map_zero]
      obtain ⟨H, hH⟩ := hPm_dvd
      rw [hH, map_mul, hPm_wLow, zero_mul]
    apply h.wLowA_ne
    rw [hA_eq, map_add, map_mul, h0, mul_zero, hA0_wLow, add_zero]
  have hq₀_wLow : rename wLowInit q₀ = 0 := by
    have h1 : rename (wLowInit ∘ upperInitMap 0) P = rename (shiftFin4 ∘ wLowCollapse) P :=
      rename_congr_on_vars fun u hu ↦
        (show ∀ v : NonTop4, Cube.weight v.1 ≤ 2 →
          wLowInit (upperInitMap 0 v) = shiftFin4 (wLowCollapse v) by decide) u (hP_le2 u hu)
    rw [rename_rename, h1, ← rename_rename, hP_wLow, map_zero]
  have hq₀_not_A1s1 : ¬ q₀ ∣ rename (lowerInitSub m ∘ s1Collapse4) A₁ := by
    rintro ⟨H, hH⟩
    apply hA1_wLow_ne
    have h1 := congrArg (rename wLowInit) hH
    rw [map_mul, hq₀_wLow, zero_mul, rename_rename] at h1
    have hc : wLowInit ∘ lowerInitSub m ∘ s1Collapse4 = wLowCollapse :=
      funext fun u ↦ by
        dsimp only [Function.comp_apply]
        rw [wLowInit_lowerInitSub, wLowCollapse_comp_s1Collapse4]
    rw [hc] at h1; exact h1
  have hq₀_not_A1 : ¬ q₀ ∣ rename (lowerInitSub m) A₁ := by
    rintro ⟨H, hH⟩
    apply hA1_wLow_ne
    have h1 := congrArg (rename wLowInit) hH
    rw [map_mul, hq₀_wLow, zero_mul, rename_rename] at h1
    have hc : wLowInit ∘ lowerInitSub m = wLowCollapse := funext (wLowInit_lowerInitSub m)
    rw [hc] at h1; exact h1
  have hq₀_not_em : ¬ q₀ ∣ (X (edgeY5 0 m hm.symm) : MvPolynomial (InitialVertex 4) K) :=
    not_dvd_X_of_wLow_zero hP_irr hP_wLow
      (fun a ha b hb heq ↦ upperInitMap_inj_on_le2 0 a b (hP_le2 a ha) (hP_le2 b hb) heq) _
  have hq_guard_big : ¬ q₀ ∣ G * rename (lowerInitSub m) A₁ * X (edgeY5 0 m hm.symm) := fun hdvd ↦
    (hq₀_prime.dvd_or_dvd hdvd).elim
      (fun h1 ↦ (hq₀_prime.dvd_or_dvd h1).elim hqG hq₀_not_A1) hq₀_not_em
  obtain ⟨G₁, hqG₁, hG₁_ex⟩ := exists_subset_guard_not_dvd Tm hTm_disj hq_guard_big
  let G' := G₁ * rename (lowerInitSub m) B_rest * rename (lowerInitSub m ∘ s1Collapse4) A₁
  have hqG' : ¬ q₀ ∣ G' := fun hdvd ↦
    (hq₀_prime.dvd_or_dvd hdvd).elim
      (fun h1 ↦ (hq₀_prime.dvd_or_dvd h1).elim hqG₁ (hq₀_not_Brest m)) hq₀_not_A1s1
  refine ⟨G', hqG', fun a haq haG' p z ↦ ?_⟩
  rw [map_mul, map_mul] at haG'
  have haG₁ : eval a G₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul haG')
  have haBrest : eval a (rename (lowerInitSub m) B_rest) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul haG')
  have haA1s1 : eval a (rename (lowerInitSub m ∘ s1Collapse4) A₁) ≠ 0 := right_ne_zero_of_mul haG'
  have hlin (t : K) : eval (update (Phi p a) (upSlot 0 m) t) (topASub Q) =
      eval (Phi p a) (evalZeroVar (upSlot 0 m) (topASub Q)) +
        t * eval (Phi p a) (pderiv (upSlot 0 m) (topASub Q)) :=
    eval_update_linear (degreeOf_topASub_le_one hMA (upSlot 0 m)) (Phi p a) t
  set c₀ := eval (Phi p a) (evalZeroVar (upSlot 0 m) (topASub Q))
  set c₁ := eval (Phi p a) (pderiv (upSlot 0 m) (topASub Q))
  rw [hlin z]
  by_cases hc₁ : c₁ = 0
  · obtain ⟨b, hb_eq, hbG⟩ := hG₁_ex a haG₁
    have hbq : eval b q₀ = 0 := by
      have h1 : eval b q₀ = eval a q₀ := eval_eq_of_eq_on_vars fun w hw ↦
        hb_eq w fun hm' ↦ hTm_disj w hm' hw
      rw [h1, haq]
    have hvan_b := hvan b hbq (left_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [map_mul, map_mul] at hbG))) p
    have hPhi_b : Phi p b = update (Phi p a) (upSlot 0 m) (Phi p b (upSlot 0 m)) := by
      funext u; by_cases hu : u = upSlot 0 m
      · subst hu; rw [update_self]
      · rw [update_of_ne hu]; exact hPhi_indep p a b hb_eq u hu
    rw [hPhi_b, hlin, hc₁, mul_zero, add_zero] at hvan_b
    rw [hvan_b, hc₁, mul_zero, add_zero]
  · exfalso
    set r : K := -c₀ / c₁
    have hFvan : ∀ b : InitialData 4 K, (∀ w ∉ Tm, b w = a w) →
        eval b (rename (lowerInitSub m) (B_rest + C r * A₁)) = 0 := by
      refine eval_eq_zero_on_subset_of_outside_guard Tm a
        (rename (lowerInitSub m) (B_rest + C r * A₁))
        (G * rename (lowerInitSub m) A₁ * X (edgeY5 0 m hm.symm))
        (hG₁_ex a haG₁) fun b hb_eq hbBig ↦ ?_
      rw [map_mul, map_mul, eval_X] at hbBig
      have hbG : eval b G ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hbBig)
      have hbA1 : eval b (rename (lowerInitSub m) A₁) ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul hbBig)
      have hbem : b (edgeY5 0 m hm.symm) ≠ 0 := right_ne_zero_of_mul hbBig
      have hbq : eval b q₀ = 0 := by
        have h1 : eval b q₀ = eval a q₀ := eval_eq_of_eq_on_vars fun w hw ↦
          hb_eq w fun hm' ↦ hTm_disj w hm' hw
        rw [h1, haq]
      have hbA₀ : eval b (rename (lowerInitSub m) A₀) = 0 := by
        obtain ⟨H, hH⟩ := hmD; rw [hH, map_mul, hbq, zero_mul]
      have hvan_b := hvan b hbq hbG p
      have hPhi_b : Phi p b = update (Phi p a) (upSlot 0 m) (lowerZ Q id b m) := by
        funext u; by_cases hu : u = upSlot 0 m
        · subst hu; rw [update_self, hPhi_slot]
        · rw [update_of_ne hu]; exact hPhi_indep p a b hb_eq u hu
      rw [hPhi_b, hlin] at hvan_b
      have hz_eq : lowerZ Q id b m = r := by
        dsimp only [r]; rw [eq_div_iff hc₁]; linear_combination hvan_b
      have hem_low : lowerInitSub m (w3Sub 0) = edgeY5 0 m hm.symm :=
        (show ∀ (k : Fin 5) (hk : k ≠ 0), lowerInitSub k (w3Sub 0) = edgeY5 0 k hk.symm by decide) m hm
      have hAm : eval (b ∘ lowerInitSub m) (topASub Q) =
          b (edgeY5 0 m hm.symm) * eval (b ∘ lowerInitSub m) A₁ := by
        rw [hA_eq, map_add, map_mul, eval_X, Function.comp_apply, hem_low]
        rw [eval_rename] at hbA₀; rw [hbA₀, add_zero]
      have hBm : eval (b ∘ lowerInitSub m) (topBSub Q) =
          b (edgeY5 0 m hm.symm) * eval (b ∘ lowerInitSub m) B_rest := by
        rw [hB_eq, map_mul, eval_X, Function.comp_apply, hem_low]
      rw [lowerZ_id_eq hMA, hAm, hBm] at hz_eq
      rw [eval_rename] at hbA1 ⊢
      have hden : b (edgeY5 0 m hm.symm) * eval (b ∘ lowerInitSub m) A₁ ≠ 0 := mul_ne_zero hbem hbA1
      have hcross : -(b (edgeY5 0 m hm.symm) * eval (b ∘ lowerInitSub m) B_rest) =
          r * (b (edgeY5 0 m hm.symm) * eval (b ∘ lowerInitSub m) A₁) :=
        (div_eq_iff hden).mp hz_eq
      rw [map_add, map_mul, eval_C]
      exact mul_left_cancel₀ hbem (by linear_combination -hcross)
    have hs1_agree : ∀ w ∉ Tm, (a ∘ s1MapAt m) w = a w := by
      intro w hw; dsimp only [Function.comp_apply]
      have hfix : s1MapAt m w = w := by
        unfold s1MapAt; split_ifs with hc
        · exfalso; apply hw
          have hwt : Cube.weight (delCoord m w.1) ≤ 2 := by
            have := (show ∀ (k : Fin 5) (v : InitialVertex 4),
              v.1 k = false → Cube.weight (delCoord k v.1) = Cube.weight v.1 by decide) m w hc.1
            omega
          have hnt : delCoord m w.1 ≠ top4V := by
            intro heq
            have h4 : Cube.weight top4V = 4 := by decide
            rw [heq, h4] at hwt; omega
          refine Finset.mem_image.mpr ⟨⟨delCoord m w.1, hnt⟩, ?_, ?_⟩
          · rw [s1Bit0FalseLe2, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, hwt⟩
            exact (show ∀ (k : Fin 5) (hk : k ≠ 0) (v : InitialVertex 4),
              v.1 0 = false → (delCoord k v.1) 0 = false by decide) m hm w hc.2.1
          · exact (show ∀ (k : Fin 5) (v : InitialVertex 4) (hv : v.1 k = false)
              (hnt' : delCoord k v.1 ≠ top4V), lowerInitSub k ⟨delCoord k v.1, hnt'⟩ = v by decide)
              m w hc.1 hnt
        · rfl
      rw [hfix]
    have hs1_van := hFvan (a ∘ s1MapAt m) hs1_agree
    rw [eval_rename, Function.comp_assoc] at hs1_van
    have hcomp : s1MapAt m ∘ lowerInitSub m = lowerInitSub m ∘ s1Collapse4 :=
      funext (s1MapAt_lowerInitSub m hm)
    rw [hcomp, ← eval_rename, map_add, map_mul, rename_C, map_add, map_mul, eval_C] at hs1_van
    have hBrest_s1' : rename (lowerInitSub m ∘ s1Collapse4) B_rest = 0 := by
      rw [← rename_rename, hBrest_s1, map_zero]
    rw [hBrest_s1', map_zero, zero_add] at hs1_van
    have hr0 : r = 0 := (mul_eq_zero.mp hs1_van).resolve_right haA1s1
    have ha_van := hFvan a (fun _ _ ↦ rfl)
    rw [hr0, map_zero, zero_mul, add_zero] at ha_van
    exact haBrest ha_van

/-- Private-variable 1-slot peeler for `m ∈ {1, 2}` when `(w₀ - w₁) ∣ B_rest`. -/
private theorem peel_private_aux [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : TopB0Hyp Q) {P A₀ A₁ B_rest : MvPolynomial NonTop4 K}
    (hA_eq : topASub Q = X (w3Sub 0) * A₁ + A₀)
    (hB_eq : topBSub Q = X (w3Sub 0) * B_rest)
    (hw01_dvd : (X (w1Sub 0) - X (w1Sub 1) : MvPolynomial NonTop4 K) ∣ B_rest)
    (hP_irr : Irreducible P)
    (hP_le2 : ∀ u ∈ P.vars, Cube.weight u.1 ≤ 2)
    (hP_wLow : rename wLowCollapse P = 0)
    (hq₀_not_Brest : ∀ m : Fin 5, ¬ rename (upperInitMap 0) P ∣ rename (lowerInitSub m) B_rest)
    {α : Type*} (m : Fin 5) (hm : m ≠ 0)
    (hmD : rename (upperInitMap 0) P ∣ rename (lowerInitSub m) A₀)
    (G : MvPolynomial (InitialVertex 4) K) (hqG : ¬ rename (upperInitMap 0) P ∣ G)
    (Phi : α → InitialData 4 K → NonTop4 → K)
    (hPhi_slot : ∀ p a, Phi p a (upSlot 0 m) = lowerZ Q id a m)
    (hPhi_indep : ∀ p a t, ∀ u : NonTop4, u ≠ upSlot 0 m →
      Phi p (update a (lowerInitSub m (w1Sub 1)) t) u = Phi p a u)
    (hvan : ∀ a : InitialData 4 K, eval a (rename (upperInitMap 0) P) = 0 → eval a G ≠ 0 → ∀ p : α,
      eval (Phi p a) (topASub Q) = 0) :
    ∃ G' : MvPolynomial (InitialVertex 4) K, ¬ rename (upperInitMap 0) P ∣ G' ∧
      ∀ a : InitialData 4 K, eval a (rename (upperInitMap 0) P) = 0 → eval a G' ≠ 0 → ∀ (p : α) (z : K),
        eval (update (Phi p a) (upSlot 0 m) z) (topASub Q) = 0 := by
  classical
  have hMA := h.cand.multiAffine
  set q₀ := rename (upperInitMap 0) P
  have hq₀_irr : Irreducible q₀ := irreducible_rename_upperInitMap hP_irr hP_le2
  have hq₀_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq₀_irr
  let em1 := lowerInitSub m (w1Sub 1)
  let em0 := lowerInitSub m (w1Sub 0)
  have hem1_not_q₀ : em1 ∉ q₀.vars := by
    intro hmem
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap 0) P hmem)
    have h0 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) heq
    have h1 := (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 0 x).1 0 = true by decide) v (hP_le2 v hv)
    have h2 := (show ∀ (k : Fin 5) (hk : k ≠ 0), (lowerInitSub k (w1Sub 1)).1 0 = false by decide) m hm
    rw [h1, h2] at h0; exact Bool.false_ne_true h0.symm
  have hq₀_wLow : rename wLowInit q₀ = 0 := by
    have h1 : rename (wLowInit ∘ upperInitMap 0) P = rename (shiftFin4 ∘ wLowCollapse) P :=
      rename_congr_on_vars fun u hu ↦
        (show ∀ v : NonTop4, Cube.weight v.1 ≤ 2 →
          wLowInit (upperInitMap 0 v) = shiftFin4 (wLowCollapse v) by decide) u (hP_le2 u hu)
    rw [rename_rename, h1, ← rename_rename, hP_wLow, map_zero]
  have hA1_wLow_ne : rename wLowCollapse A₁ ≠ 0 := by
    intro h0
    have hA0_wLow : rename wLowCollapse A₀ = 0 := by
      obtain ⟨H, hH⟩ := hmD
      have h1 := congrArg (rename wLowInit) hH
      rw [map_mul, hq₀_wLow, zero_mul, rename_rename] at h1
      have hc : wLowInit ∘ lowerInitSub m = wLowCollapse := funext (wLowInit_lowerInitSub m)
      rw [hc] at h1; exact h1
    apply h.wLowA_ne
    rw [hA_eq, map_add, map_mul, h0, mul_zero, hA0_wLow, add_zero]
  have hq₀_not_A1 : ¬ q₀ ∣ rename (lowerInitSub m) A₁ := by
    rintro ⟨H, hH⟩; apply hA1_wLow_ne
    have h1 := congrArg (rename wLowInit) hH
    rw [map_mul, hq₀_wLow, zero_mul, rename_rename] at h1
    have hc : wLowInit ∘ lowerInitSub m = wLowCollapse := funext (wLowInit_lowerInitSub m)
    rw [hc] at h1; exact h1
  have hq₀_not_A1c : ¬ q₀ ∣ rename (pairCollapse em0 em1 ∘ lowerInitSub m) A₁ := by
    rintro ⟨H, hH⟩; apply hA1_wLow_ne
    have h1 := congrArg (rename wLowInit) hH
    rw [map_mul, hq₀_wLow, zero_mul, rename_rename] at h1
    have hc : wLowInit ∘ pairCollapse em0 em1 ∘ lowerInitSub m = wLowCollapse := by
      funext u; dsimp only [Function.comp_apply, pairCollapse]
      split_ifs with he
      · rw [wLowInit_lowerInitSub]; rw [(lowerInitSub_injective m) he]; decide
      · exact wLowInit_lowerInitSub m u
    rw [hc] at h1; exact h1
  have hq₀_not_em : ¬ q₀ ∣ (X (edgeY5 0 m hm.symm) : MvPolynomial (InitialVertex 4) K) :=
    not_dvd_X_of_wLow_zero hP_irr hP_wLow
      (fun x hx y hy heq ↦ upperInitMap_inj_on_le2 0 x y (hP_le2 x hx) (hP_le2 y hy) heq) _
  have hq_big : ¬ q₀ ∣ G * rename (lowerInitSub m) A₁ * X (edgeY5 0 m hm.symm) := fun hdvd ↦
    (hq₀_prime.dvd_or_dvd hdvd).elim
      (fun h1 ↦ (hq₀_prime.dvd_or_dvd h1).elim hqG hq₀_not_A1) hq₀_not_em
  obtain ⟨G₁, hqG₁, _, hG₁_slice⟩ := exists_slice_guard_not_dvd em1 hem1_not_q₀ hq_big
  let G' := G₁ * rename (lowerInitSub m) B_rest * rename (pairCollapse em0 em1 ∘ lowerInitSub m) A₁
  have hqG' : ¬ q₀ ∣ G' := fun hdvd ↦
    (hq₀_prime.dvd_or_dvd hdvd).elim
      (fun h1 ↦ (hq₀_prime.dvd_or_dvd h1).elim hqG₁ (hq₀_not_Brest m)) hq₀_not_A1c
  refine ⟨G', hqG', fun a haq haG' p z ↦ ?_⟩
  rw [map_mul, map_mul] at haG'
  have haG₁ := left_ne_zero_of_mul (left_ne_zero_of_mul haG')
  have haBrest := right_ne_zero_of_mul (left_ne_zero_of_mul haG')
  have haA1c := right_ne_zero_of_mul haG'
  have hlin (t : K) : eval (update (Phi p a) (upSlot 0 m) t) (topASub Q) =
      eval (Phi p a) (evalZeroVar (upSlot 0 m) (topASub Q)) +
        t * eval (Phi p a) (pderiv (upSlot 0 m) (topASub Q)) :=
    eval_update_linear (degreeOf_topASub_le_one hMA (upSlot 0 m)) (Phi p a) t
  set c₀ := eval (Phi p a) (evalZeroVar (upSlot 0 m) (topASub Q))
  set c₁ := eval (Phi p a) (pderiv (upSlot 0 m) (topASub Q))
  rw [hlin z]
  have hp_ne := hG₁_slice a haG₁
  by_cases hc₁ : c₁ = 0
  · obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset (polyInVar em1 a _).roots.toFinset
    have hbBig : eval (update a em1 t₀) (G * rename (lowerInitSub m) A₁ * X (edgeY5 0 m hm.symm)) ≠ 0 := by
      rw [← eval_polyInVar]
      exact fun h0 ↦ ht₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr h0))
    have hbq : eval (update a em1 t₀) q₀ = 0 := by rw [eval_update_of_notMem hem1_not_q₀]; exact haq
    have hvan_b := hvan (update a em1 t₀) hbq
      (left_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [map_mul, map_mul] at hbBig))) p
    have hPhi_b : Phi p (update a em1 t₀) = update (Phi p a) (upSlot 0 m) (Phi p (update a em1 t₀) (upSlot 0 m)) := by
      funext u; by_cases hu : u = upSlot 0 m
      · subst hu; rw [update_self]
      · rw [update_of_ne hu]; exact hPhi_indep p a t₀ u hu
    rw [hPhi_b, hlin, hc₁, mul_zero, add_zero] at hvan_b
    rw [hvan_b, hc₁, mul_zero, add_zero]
  · exfalso
    set r : K := -c₀ / c₁
    have hpoly0 : polyInVar em1 a (rename (lowerInitSub m) (B_rest + C r * A₁)) = 0 := by
      refine poly_eq_zero_of_eval_zero_outside _ _ hp_ne fun t ht ↦ ?_
      rw [eval_polyInVar] at ht ⊢
      rw [map_mul, map_mul, eval_X] at ht
      have hbG := left_ne_zero_of_mul (left_ne_zero_of_mul ht)
      have hbA1 := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
      have hbem := right_ne_zero_of_mul ht
      have hbq : eval (update a em1 t) q₀ = 0 := by rw [eval_update_of_notMem hem1_not_q₀]; exact haq
      have hbA₀ : eval (update a em1 t) (rename (lowerInitSub m) A₀) = 0 := by
        obtain ⟨H, hH⟩ := hmD; rw [hH, map_mul, hbq, zero_mul]
      have hvan_b := hvan (update a em1 t) hbq hbG p
      have hPhi_b : Phi p (update a em1 t) = update (Phi p a) (upSlot 0 m) (lowerZ Q id (update a em1 t) m) := by
        funext u; by_cases hu : u = upSlot 0 m
        · subst hu; rw [update_self, hPhi_slot]
        · rw [update_of_ne hu]; exact hPhi_indep p a t u hu
      rw [hPhi_b, hlin] at hvan_b
      have hz_eq : lowerZ Q id (update a em1 t) m = r := by
        dsimp only [r]; rw [eq_div_iff hc₁]; linear_combination hvan_b
      have hem_low : lowerInitSub m (w3Sub 0) = edgeY5 0 m hm.symm :=
        (show ∀ (k : Fin 5) (hk : k ≠ 0), lowerInitSub k (w3Sub 0) = edgeY5 0 k hk.symm by decide) m hm
      have hAm : eval (update a em1 t ∘ lowerInitSub m) (topASub Q) =
          update a em1 t (edgeY5 0 m hm.symm) * eval (update a em1 t ∘ lowerInitSub m) A₁ := by
        rw [hA_eq, map_add, map_mul, eval_X, Function.comp_apply, hem_low]
        rw [eval_rename] at hbA₀; rw [hbA₀, add_zero]
      have hBm : eval (update a em1 t ∘ lowerInitSub m) (topBSub Q) =
          update a em1 t (edgeY5 0 m hm.symm) * eval (update a em1 t ∘ lowerInitSub m) B_rest := by
        rw [hB_eq, map_mul, eval_X, Function.comp_apply, hem_low]
      rw [lowerZ_id_eq hMA, hAm, hBm] at hz_eq
      rw [eval_rename] at hbA1 ⊢
      have hcross := (div_eq_iff (mul_ne_zero hbem hbA1)).mp hz_eq
      rw [map_add, map_mul, eval_C]
      exact mul_left_cancel₀ hbem (by linear_combination -hcross)
    have hev_c := congrArg (fun f : Polynomial K ↦ f.eval (a em0)) hpoly0
    rw [Polynomial.eval_zero, eval_polyInVar] at hev_c
    have harg_c : update a em1 (a em0) = a ∘ pairCollapse em0 em1 := by
      funext w; dsimp only [Function.comp_apply, pairCollapse]
      split_ifs with hw
      · subst hw; rw [update_self]
      · rw [update_of_ne hw]
    rw [harg_c, eval_rename, Function.comp_assoc, ← eval_rename, map_add, map_mul, rename_C,
      map_add, map_mul, eval_C] at hev_c
    have hBrest_c : eval a (rename (pairCollapse em0 em1 ∘ lowerInitSub m) B_rest) = 0 := by
      obtain ⟨H, hH⟩ := hw01_dvd
      rw [hH, map_mul, map_sub, rename_X, rename_X]
      have h01 : (pairCollapse em0 em1 ∘ lowerInitSub m) (w1Sub 0) =
          (pairCollapse em0 em1 ∘ lowerInitSub m) (w1Sub 1) := by
        dsimp only [Function.comp_apply, pairCollapse, em0, em1]
        rw [if_pos rfl, if_neg (fun he ↦ (by decide : w1Sub 0 ≠ w1Sub 1) (lowerInitSub_injective m he))]
      rw [h01, sub_self, zero_mul, map_zero]
    rw [hBrest_c, zero_add] at hev_c
    have hr0 : r = 0 := (mul_eq_zero.mp hev_c).resolve_right haA1c
    have hev_self := congrArg (fun f : Polynomial K ↦ f.eval (a em1)) hpoly0
    rw [Polynomial.eval_zero, eval_polyInVar, update_eq_self, hr0, map_zero, zero_mul, add_zero] at hev_self
    exact haBrest hev_self

set_option maxHeartbeats 800000 in
/-- **Shared Step 3.1(3) / Step 3.2B(3) Full-Rank Sweep Engine:**
Given `TopB0Hyp Q`, `topBSub Q = X y₀ * X y₃ * Bhat` (with `Bhat|_{S₁^{(0)}} = 0`), an irreducible
`W_low`-vanishing factor `P ∣ Bhat` supported on `V4_le2` such that `P(U_0') ∤ Bhat(L_m')` for all
`m : Fin 5`, `A(U_0')|_{H₀} = 0` outside a guard `G_ex` (`¬ P(U_0') ∣ G_ex`), AND either:
- `P` is NOT associated to any of `{w₂ - w₃, w₀ - w₃, w₀ - w₁}` (so `|D| ≤ 1`), OR
- `P = X (w1Sub 2) - X (w1Sub 3)` and `(X (w1Sub 0) - X (w1Sub 1)) ∣ Bhat`,
derive `False`. -/
theorem false_of_sweep_upper0_on_le2_factor [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : TopB0Hyp Q) {Bhat P : MvPolynomial NonTop4 K}
    (hBeq : topBSub Q = X (w3Sub 0) * X (w3Sub 3) * Bhat)
    (hBhat_ne : Bhat ≠ 0) (hnot0 : w3Sub 0 ∉ Bhat.vars) (hnot3 : w3Sub 3 ∉ Bhat.vars)
    (hBhat_s1 : rename s1Collapse4 Bhat = 0)
    (hP_irr : Irreducible P) (hP_dvd : P ∣ Bhat)
    (hP_le2 : ∀ u ∈ P.vars, Cube.weight u.1 ≤ 2)
    (hP_wLow : rename wLowCollapse P = 0)
    (hP_not_BL : ∀ m : Fin 5, ¬ rename (upperInitMap 0) P ∣ rename (lowerInitSub m) Bhat)
    {G_ex : MvPolynomial (InitialVertex 4) K}
    (hq_not_Gex : ¬ rename (upperInitMap 0) P ∣ G_ex)
    (hAU0_van : ∀ a : InitialData 4 K, eval a (rename (upperInitMap 0) P) = 0 →
      eval a G_ex ≠ 0 → eval (upperProf Q a 0) (topASub Q) = 0)
    (hP_choice : (¬ Associated P (X (w1Sub 2) - X (w1Sub 3)) ∧
                  ¬ Associated P (X (w1Sub 0) - X (w1Sub 3)) ∧
                  ¬ Associated P (X (w1Sub 0) - X (w1Sub 1))) ∨
                 (P = X (w1Sub 2) - X (w1Sub 3) ∧ (X (w1Sub 0) - X (w1Sub 1)) ∣ Bhat)) :
    False := by
  classical
  have hMA := h.cand.multiAffine
  set q₀ := rename (upperInitMap 0) P
  have hP_deg : ∀ u : NonTop4, P.degreeOf u ≤ 1 := fun u ↦
    (degreeOf_dvd_le (coprime_topABSub_of_topB0 h).2.1
      (hP_dvd.trans ⟨X (w3Sub 0) * X (w3Sub 3), by rw [hBeq, mul_comm]⟩) u).trans
      (degreeOf_topBSub_le_one hMA u)
  have hq₀_irr : Irreducible q₀ := irreducible_rename_upperInitMap hP_irr hP_le2
  have hq₀_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq₀_irr
  have hq₀_deg : ∀ w : InitialVertex 4, q₀.degreeOf w ≤ 1 :=
    fun w ↦ degreeOf_rename_upperInitMap_le hP_le2 hP_deg w
  obtain ⟨w_p, hw_p_mem, hw_p_deg⟩ := exists_var_degreeOf_eq_one_of_irred hq₀_irr hq₀_deg
  set A₀ := evalZeroVar (w3Sub 0) (topASub Q)
  set A₁ := pderiv (w3Sub 0) (topASub Q)
  set B_rest := X (w3Sub 3) * Bhat
  have hA_eq : topASub Q = X (w3Sub 0) * A₁ + A₀ :=
    eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hB_eq : topBSub Q = X (w3Sub 0) * B_rest := by rw [hBeq]; ring
  have hB_rest_not0 : w3Sub 0 ∉ B_rest.vars := fun hm ↦
    (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim
      (fun h1 ↦ (by decide : w3Sub 0 ≠ w3Sub 3) (by simpa [MvPolynomial.vars_X] using h1)) hnot0
  have hBrest_s1 : rename s1Collapse4 B_rest = 0 := by
    dsimp only [B_rest]; rw [map_mul, hBhat_s1, mul_zero]
  have hA₀_ne : A₀ ≠ 0 := (exists_topBSub_y0_y3_factor h).2.2.1
  have hA₀_deg : ∀ u : NonTop4, A₀.degreeOf u ≤ 1 := fun u ↦
    (degreeOf_evalZeroVar_le (w3Sub 0) u (topASub Q)).trans (degreeOf_topASub_le_one hMA u)
  have hW_y0 : wronskianSub Q (w3Sub 0) = -A₀ * B_rest := by
    rw [wronskianSub]
    have hpdA : pderiv (w3Sub 0) (topASub Q) = A₁ := rfl
    have hpdB : pderiv (w3Sub 0) (topBSub Q) = B_rest := by
      rw [hB_eq, pderiv_mul', pderiv_X_self, mul_one,
        MvPolynomial.pderiv_eq_zero_of_notMem_vars hB_rest_not0, mul_zero, zero_add]
    rw [hpdA, hpdB, hA_eq, hB_eq]; ring
  have hq₀_not_Brest (m : Fin 5) : ¬ q₀ ∣ rename (lowerInitSub m) B_rest := by
    rw [map_mul, rename_X]
    intro hdvd
    rcases hq₀_prime.dvd_or_dvd hdvd with h1 | h2
    · exact not_dvd_X_of_wLow_zero hP_irr hP_wLow
        (fun a ha b hb heq ↦ upperInitMap_inj_on_le2 0 a b (hP_le2 a ha) (hP_le2 b hb) heq) _ h1
    · exact hP_not_BL m h2
  have he_not_q₀ (m : Fin 5) (hm : m ≠ 0) : edgeY5 0 m hm.symm ∉ q₀.vars := by
    intro hm'
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap 0) P hm')
    have h0 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
    have h1 : (upperInitMap 0 u).1 0 = true :=
      (show ∀ v : NonTop4, Cube.weight v.1 ≤ 2 → (upperInitMap 0 v).1 0 = true by decide) u (hP_le2 u hu)
    have h2 : (edgeY5 0 m hm.symm).1 0 = false := by simp [edgeY5_val]
    rw [h1, h2] at h0; exact Bool.false_ne_true h0.symm
  have hq₀_not_W_of_G (m : Fin 5) (hm : m ≠ 0) (hG : ¬ q₀ ∣ rename (lowerInitSub m) A₀) :
      ¬ q₀ ∣ rename (lowerInitSub m) (wronskianSub Q (upSlot m 0)) := by
    have hup : upSlot m 0 = w3Sub 0 := (show ∀ k : Fin 5, k ≠ 0 → upSlot k 0 = w3Sub 0 by decide) m hm
    rw [hup, hW_y0, neg_mul, map_neg, dvd_neg, map_mul]
    intro hdvd
    exact (hq₀_prime.dvd_or_dvd hdvd).elim hG (hq₀_not_Brest m)
  have hfinish (Gfin : MvPolynomial (InitialVertex 4) K) (hqGfin : ¬ q₀ ∣ Gfin)
      (hall : ∀ a : InitialData 4 K, eval a q₀ = 0 → eval a Gfin ≠ 0 → ∀ z : Fin 4 → K,
        eval (updW3 (a ∘ upperInitMap 0) z) (topASub Q) = 0) : False := by
    have hP_dvd_A : P ∣ topASub Q := by
      refine dvd_of_dvd_evalW3_forall (degreeOf_topASub_le_one hMA) fun z ↦ ?_
      have hdvd_ren : q₀ ∣ rename (upperInitMap 0) (evalW3 z (topASub Q)) := by
        refine dvd_of_irred_degreeOf_eq_one_of_eval_zero_outside hq₀_irr hw_p_deg hqGfin fun a haq haG ↦ ?_
        rw [eval_rename, eval_evalW3]
        exact hall a haq haG z
      refine dvd_of_rename_dvd_rename_of_injOn hP_irr.ne_zero (fun u hu v hv heq ↦ ?_) hdvd_ren
      have hule : Cube.weight u.1 ≤ 2 :=
        (Finset.mem_union.mp hu).elim (hP_le2 u) (vars_evalW3_le2 z (topASub Q) u)
      have hvle : Cube.weight v.1 ≤ 2 :=
        (Finset.mem_union.mp hv).elim (hP_le2 v) (vars_evalW3_le2 z (topASub Q) v)
      exact upperInitMap_inj_on_le2 0 u v hule hvle heq
    have hP_dvd_B : P ∣ topBSub Q :=
      hP_dvd.trans ⟨X (w3Sub 0) * X (w3Sub 3), by rw [hBeq, mul_comm]⟩
    exact hP_irr.not_isUnit ((coprime_topABSub_of_topB0 h).2.2 P hP_dvd_A hP_dvd_B)
  let D : Finset (Fin 5) := (Finset.univ.erase 0).filter (fun m ↦ q₀ ∣ rename (lowerInitSub m) A₀)
  have hup0 : upSlot 0 1 = w3Sub 0 ∧ upSlot 0 2 = w3Sub 1 ∧
      upSlot 0 3 = w3Sub 2 ∧ upSlot 0 4 = w3Sub 3 := by decide
  have hU0_eq (a : InitialData 4 K) :
      upperProf Q a 0 = updW3 (a ∘ upperInitMap 0)
        ![lowerZ Q id a 1, lowerZ Q id a 2, lowerZ Q id a 3, lowerZ Q id a 4] := by
    funext u
    by_cases hw : Cube.weight u.1 ≤ 2
    · rw [updW3_of_le2 _ _ u hw]
      have hlt := upperInitMap_weight_lt4 0 u hw
      rw [upperProf_of_lt _ _ _ _ hlt, Function.comp_apply, upperInitMap_val_of_le2 0 u hw]
    · have hw3 : Cube.weight u.1 = 3 := by
        have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
      have hmem : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 :=
        (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
          v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · rw [← hup0.1, upperProf_upSlot Q a (by decide)]; simp [updW3, hup0.1]
      · rw [← hup0.2.1, upperProf_upSlot Q a (by decide)]
        have h10 : w3Sub 1 ≠ w3Sub 0 := by decide
        simp [updW3, hup0.2.1, h10]
      · rw [← hup0.2.2.1, upperProf_upSlot Q a (by decide)]
        have h20 : w3Sub 2 ≠ w3Sub 0 := by decide
        have h21 : w3Sub 2 ≠ w3Sub 1 := by decide
        simp [updW3, hup0.2.2.1, h20, h21]
      · rw [← hup0.2.2.2, upperProf_upSlot Q a (by decide)]
        have h30 : w3Sub 3 ≠ w3Sub 0 := by decide
        have h31 : w3Sub 3 ≠ w3Sub 1 := by decide
        have h32 : w3Sub 3 ≠ w3Sub 2 := by decide
        simp [updW3, hup0.2.2.2, h30, h31, h32]
  -- Now split on `D.card`:
  by_cases hDle1 : D.card ≤ 1
  · let Gset : Finset (Fin 5) := (Finset.univ.erase 0) \ D
    have hpeel_Gset : ∀ S : Finset (Fin 5), S ⊆ Gset →
        ∃ Gs : MvPolynomial (InitialVertex 4) K, ¬ q₀ ∣ Gs ∧
          ∀ a : InitialData 4 K, eval a q₀ = 0 → eval a Gs ≠ 0 →
            ∀ z : Fin 4 → K,
              eval (updW3 (a ∘ upperInitMap 0) (fun i : Fin 4 ↦
                if i.succ ∈ S then z i else lowerZ Q id a i.succ)) (topASub Q) = 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        refine ⟨G_ex, hq_not_Gex, fun a haq haG _ ↦ ?_⟩
        have h1 := hAU0_van a haq haG
        rwa [hU0_eq] at h1
      | @insert m s hms ih =>
        intro hsub
        have hmG : m ∈ Gset := hsub (Finset.mem_insert_self m s)
        have hm0 : m ≠ 0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hmG).1).1
        have hm_notD : ¬ q₀ ∣ rename (lowerInitSub m) A₀ := fun hdvd ↦
          (Finset.mem_sdiff.mp hmG).2 (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hm0, Finset.mem_univ m⟩, hdvd⟩)
        obtain ⟨Gs, hqGs, hGs_van⟩ := ih ((Finset.subset_insert m s).trans hsub)
        let Phi : (Fin 4 → K) → InitialData 4 K → NonTop4 → K := fun z a ↦
          updW3 (a ∘ upperInitMap 0) (fun i : Fin 4 ↦ if i.succ ∈ s then z i else lowerZ Q id a i.succ)
        have hPhi_upd : ∀ (z : Fin 4 → K) (a : InitialData 4 K) (t : K),
            eval (update a (edgeY5 0 m hm0.symm) t ∘ lowerInitSub m) (topASub Q) ≠ 0 →
            Phi z (update a (edgeY5 0 m hm0.symm) t) =
              update (Phi z a) (upSlot 0 m) (lowerZ Q id (update a (edgeY5 0 m hm0.symm) t) m) := by
          intro z a t _
          funext u; dsimp only [Phi]
          by_cases hw : Cube.weight u.1 ≤ 2
          · have hune : u ≠ upSlot 0 m := fun he ↦ by
              subst he; exact not_lt_upSlot hm0 (upperInitMap_weight_lt4 0 _ hw)
            have he_ne : upperInitMap 0 u ≠ edgeY5 0 m hm0.symm := by
              intro heq; have h0 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) heq
              have h1 := (show ∀ v : NonTop4, Cube.weight v.1 ≤ 2 → (upperInitMap 0 v).1 0 = true by decide) u hw
              have h2 : (edgeY5 0 m hm0.symm).1 0 = false := by simp [edgeY5_val]
              rw [h1, h2] at h0; exact Bool.false_ne_true h0.symm
            rw [updW3_of_le2 _ _ u hw, update_of_ne hune, updW3_of_le2 _ _ u hw,
              Function.comp_apply, Function.comp_apply, update_of_ne he_ne]
          · have hw3 : Cube.weight u.1 = 3 := by
              have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
            obtain ⟨i, rfl⟩ : ∃ i : Fin 4, u = w3Sub i := by
              have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
                v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
              rcases hmem with rfl | rfl | rfl | rfl
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
              · exact ⟨2, rfl⟩
              · exact ⟨3, rfl⟩
            have hup_i : upSlot 0 i.succ = w3Sub i :=
              (show ∀ q : Fin 4, upSlot 0 q.succ = w3Sub q by decide) i
            have heval_upd (f : NonTop4 → K) (w : Fin 4 → K) : updW3 f w (w3Sub i) = w i := by
              fin_cases i <;> simp [updW3, (by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
            by_cases him : i.succ = m
            · subst him
              rw [hup_i, update_self, heval_upd, if_neg hms]
            · have hune : w3Sub i ≠ upSlot 0 m := fun he ↦ him (by
                rw [← hup_i] at he; exact upSlot_injective 0 (Fin.succ_ne_zero i) hm0 he)
              rw [update_of_ne hune, heval_upd, heval_upd]
              split_ifs with his
              · rfl
              · rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA]
                have harg : update a (edgeY5 0 m hm0.symm) t ∘ lowerInitSub i.succ = a ∘ lowerInitSub i.succ := by
                  funext v; exact update_of_ne (edgeY5_not_in_lower hm0.symm (Fin.succ_ne_zero i) him v) _ _
                rw [harg]
        obtain ⟨Gs', hqGs', hGs'_van⟩ := peel_mobius_on_hypersurface hMA hq₀_irr hm0
          (he_not_q₀ m hm0) (hq₀_not_W_of_G m hm0 hm_notD) hqGs Phi hPhi_upd
          (fun a haq haG z ↦ hGs_van a haq haG z)
        refine ⟨Gs', hqGs', fun a haq haG z ↦ ?_⟩
        have h1 := hGs'_van a haq haG z (z (m.pred hm0))
        have heq : update (Phi z a) (upSlot 0 m) (z (m.pred hm0)) =
            updW3 (a ∘ upperInitMap 0) (fun i : Fin 4 ↦ if i.succ ∈ insert m s then z i else lowerZ Q id a i.succ) := by
          funext u; dsimp only [Phi]
          by_cases hw : Cube.weight u.1 ≤ 2
          · have hune : u ≠ upSlot 0 m := fun he ↦ by
              subst he; exact not_lt_upSlot hm0 (upperInitMap_weight_lt4 0 _ hw)
            rw [update_of_ne hune, updW3_of_le2 _ _ u hw, updW3_of_le2 _ _ u hw]
          · have hw3 : Cube.weight u.1 = 3 := by
              have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
            obtain ⟨i, rfl⟩ : ∃ i : Fin 4, u = w3Sub i := by
              have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
                v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
              rcases hmem with rfl | rfl | rfl | rfl
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
              · exact ⟨2, rfl⟩
              · exact ⟨3, rfl⟩
            have hup_i : upSlot 0 i.succ = w3Sub i :=
              (show ∀ q : Fin 4, upSlot 0 q.succ = w3Sub q by decide) i
            have heval_upd (f : NonTop4 → K) (w : Fin 4 → K) : updW3 f w (w3Sub i) = w i := by
              fin_cases i <;> simp [updW3, (by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
            by_cases him : i.succ = m
            · have hi_eq : i = m.pred hm0 := Fin.ext (by
                have hval := congrArg Fin.val him; simp at hval ⊢; omega)
              have hup_m : upSlot 0 m = w3Sub i := by rw [← him, hup_i]
              rw [hup_m, update_self, heval_upd,
                if_pos (by rw [him]; exact Finset.mem_insert_self m s), hi_eq]
            · have hune : w3Sub i ≠ upSlot 0 m := fun he ↦ him (by
                rw [← hup_i] at he; exact upSlot_injective 0 (Fin.succ_ne_zero i) hm0 he)
              rw [update_of_ne hune, heval_upd, heval_upd]
              by_cases his : i.succ ∈ s
              · rw [if_pos his, if_pos (Finset.mem_insert_of_mem his)]
              · rw [if_neg his, if_neg (by rw [Finset.mem_insert]; exact not_or.mpr ⟨him, his⟩)]
        rwa [← heq]
    obtain ⟨G_G, hqG_G, hG_G_van⟩ := hpeel_Gset Gset (Finset.Subset.refl _)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hDle1 with hD0 | hD1
    · have hD_emp : D = ∅ := Finset.card_eq_zero.mp hD0
      refine hfinish G_G hqG_G fun a haq haG z ↦ ?_
      have h1 := hG_G_van a haq haG z
      have harg : (fun i : Fin 4 ↦ if i.succ ∈ Gset then z i else lowerZ Q id a i.succ) = z := by
        funext i
        have hmem : i.succ ∈ Gset := by simp [Gset, hD_emp, Fin.succ_ne_zero i]
        rw [if_pos hmem]
      rwa [harg] at h1
    · obtain ⟨m₁, hDeq⟩ := Finset.card_eq_one.mp hD1
      have hm₁_mem : m₁ ∈ D := hDeq ▸ Finset.mem_singleton_self m₁
      have hm₁0 : m₁ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hm₁_mem).1).1
      have hm₁D : q₀ ∣ rename (lowerInitSub m₁) A₀ := (Finset.mem_filter.mp hm₁_mem).2
      let Phi : (Fin 4 → K) → InitialData 4 K → NonTop4 → K := fun z a ↦
        updW3 (a ∘ upperInitMap 0) (fun i : Fin 4 ↦ if i.succ ∈ Gset then z i else lowerZ Q id a i.succ)
      have heval_upd (f : NonTop4 → K) (w : Fin 4 → K) (i : Fin 4) : updW3 f w (w3Sub i) = w i := by
        fin_cases i <;> simp [updW3, (by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
      have hup_eq : upSlot 0 m₁ = w3Sub (m₁.pred hm₁0) :=
        (show ∀ (k : Fin 5) (hk : k ≠ 0), upSlot 0 k = w3Sub (k.pred hk) by decide) m₁ hm₁0
      obtain ⟨Gfin, hqGfin, hGfin_van⟩ := peel_D_claimA_aux h hA_eq hB_eq hA₀_ne
        hBrest_s1 hP_irr hP_le2 hP_wLow hq₀_not_Brest m₁ hm₁0 hm₁D G_G hqG_G Phi
        (fun z a ↦ by
          dsimp only [Phi]; rw [hup_eq, heval_upd]
          have hnot : (m₁.pred hm₁0).succ ∉ Gset := by simp [Gset, hm₁_mem]
          rw [if_neg hnot]; simp)
        (fun z a b hb_eq u hu ↦ by
          dsimp only [Phi]
          by_cases hw : Cube.weight u.1 ≤ 2
          · rw [updW3_of_le2 _ _ u hw, updW3_of_le2 _ _ u hw, Function.comp_apply, Function.comp_apply]
            refine hb_eq (upperInitMap 0 u) fun hm' ↦ ?_
            obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hm'
            have h0 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) heq
            have h1 := (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 0 x).1 0 = true by decide) u hw
            have h2 := (show ∀ (k : Fin 5) (hk : k ≠ 0) (x : NonTop4), x ∈ s1Bit0FalseLe2 →
              (lowerInitSub k x).1 0 = false by decide) m₁ hm₁0 v hv
            rw [h2, h1] at h0; exact Bool.false_ne_true h0
          · have hw3 : Cube.weight u.1 = 3 := by
              have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
            obtain ⟨i, rfl⟩ : ∃ i : Fin 4, u = w3Sub i := by
              have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
                v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
              rcases hmem with rfl | rfl | rfl | rfl
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
              · exact ⟨2, rfl⟩
              · exact ⟨3, rfl⟩
            have hi_ne : i.succ ≠ m₁ := fun he ↦ hu (by
              have hi_eq : i = m₁.pred hm₁0 := Fin.ext (by
                have hval := congrArg Fin.val he; simp at hval ⊢; omega)
              rw [hup_eq, hi_eq])
            have hiG : i.succ ∈ Gset := by
              rw [Finset.mem_sdiff]; exact ⟨Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩,
                by rw [hDeq, Finset.mem_singleton]; exact hi_ne⟩
            rw [heval_upd, heval_upd, if_pos hiG, if_pos hiG])
        (fun a haq haG z ↦ hG_G_van a haq haG z)
      refine hfinish Gfin hqGfin fun a haq haG z ↦ ?_
      have h1 := hGfin_van a haq haG z (z (m₁.pred hm₁0))
      have harg : update (Phi z a) (upSlot 0 m₁) (z (m₁.pred hm₁0)) = updW3 (a ∘ upperInitMap 0) z := by
        funext u; dsimp only [Phi]
        by_cases hw : Cube.weight u.1 ≤ 2
        · have hune : u ≠ upSlot 0 m₁ := fun he ↦ by
            subst he; exact not_lt_upSlot hm₁0 (upperInitMap_weight_lt4 0 _ hw)
          rw [update_of_ne hune, updW3_of_le2 _ _ u hw, updW3_of_le2 _ _ u hw]
        · have hw3 : Cube.weight u.1 = 3 := by
            have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
          obtain ⟨i, rfl⟩ : ∃ i : Fin 4, u = w3Sub i := by
            have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
              v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
            rcases hmem with rfl | rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
          by_cases him : i.succ = m₁
          · have hi_eq : i = m₁.pred hm₁0 := Fin.ext (by
              have hval := congrArg Fin.val him; simp at hval ⊢; omega)
            rw [hup_eq, ← hi_eq, update_self, heval_upd]
          · have hune : w3Sub i ≠ upSlot 0 m₁ := fun he ↦ him (by
              rw [hup_eq] at he
              have : i = m₁.pred hm₁0 :=
                (show ∀ a b : Fin 4, w3Sub a = w3Sub b → a = b by decide) i (m₁.pred hm₁0) he
              rw [this]; simp)
            have hiG : i.succ ∈ Gset := by
              rw [Finset.mem_sdiff]; exact ⟨Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩,
                by rw [hDeq, Finset.mem_singleton]; exact him⟩
            rw [update_of_ne hune, heval_upd, heval_upd, if_pos hiG]
      rwa [← harg]
  · push_neg at hDle1
    obtain ⟨m₁, hm₁D, m₂, hm₂D, hm_ne⟩ := Finset.one_lt_card.mp hDle1
    have hpair : ∃ a b : Fin 5, a ≠ 0 ∧ b ≠ 0 ∧ a < b ∧
        q₀ ∣ rename (lowerInitSub a) A₀ ∧ q₀ ∣ rename (lowerInitSub b) A₀ := by
      have hm₁' := Finset.mem_filter.mp hm₁D
      have hm₂' := Finset.mem_filter.mp hm₂D
      rcases lt_or_gt_of_ne hm_ne with hlt | hgt
      · exact ⟨m₁, m₂, (Finset.mem_erase.mp hm₁'.1).1, (Finset.mem_erase.mp hm₂'.1).1, hlt, hm₁'.2, hm₂'.2⟩
      · exact ⟨m₂, m₁, (Finset.mem_erase.mp hm₂'.1).1, (Finset.mem_erase.mp hm₁'.1).1, hgt, hm₂'.2, hm₁'.2⟩
    obtain ⟨a, b, ha0, hb0, hab, had, hbd⟩ := hpair
    have hass := associated_three_diffs_of_two_in_D hP_irr hP_deg hP_le2 hP_wLow hA₀_ne hA₀_deg
      ha0 hb0 hab had hbd
    rcases hP_choice with ⟨h1, h2, h3⟩ | ⟨hP_eq, hw01_dvd⟩
    · rcases hass with ha1 | ha2 | ha3
      · exact h1 ha1
      · exact h2 ha2
      · exact h3 ha3
    · have h3_notD : ¬ q₀ ∣ rename (lowerInitSub 3) A₀ := by
        intro hdvd
        have hmem : upperInitMap 0 (w1Sub 2) ∈ q₀.vars := by
          dsimp only [q₀]; rw [hP_eq, map_sub, rename_X, rename_X]
          refine mem_vars_iff_degreeOf_ne_zero.mpr fun h0 ↦ ?_
          have hpd := MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_iff_degreeOf_eq_zero.mpr h0)
          rw [map_sub, pderiv_X_self, pderiv_X_of_ne (by decide), sub_zero] at hpd; exact one_ne_zero hpd
        have hnot : upperInitMap 0 (w1Sub 2) ∉ (rename (lowerInitSub 3) A₀).vars := by
          intro hm'; obtain ⟨v, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) A₀ hm')
          have h3 := congrArg (fun x : InitialVertex 4 ↦ x.1 3) heq
          have h1 : (lowerInitSub 3 v).1 3 = false := by simp [lowerInitSub, lowerInit_val_self]
          have h2 : (upperInitMap 0 (w1Sub 2)).1 3 = true := by decide
          rw [h1, h2] at h3; exact Bool.false_ne_true h3
        exact hA₀_ne (rename_injective _ (lowerInitSub_injective 3)
          ((eq_zero_of_dvd_of_mem_vars_notMem hmem hnot hdvd).trans (map_zero _).symm))
      have h4_notD : ¬ q₀ ∣ rename (lowerInitSub 4) A₀ := by
        intro hdvd
        have hmem : upperInitMap 0 (w1Sub 3) ∈ q₀.vars := by
          dsimp only [q₀]; rw [hP_eq, map_sub, rename_X, rename_X]
          refine mem_vars_iff_degreeOf_ne_zero.mpr fun h0 ↦ ?_
          have hpd := MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_iff_degreeOf_eq_zero.mpr h0)
          rw [map_sub, pderiv_X_of_ne (by decide), pderiv_X_self, zero_sub] at hpd
          exact neg_ne_zero.mpr one_ne_zero hpd
        have hnot : upperInitMap 0 (w1Sub 3) ∉ (rename (lowerInitSub 4) A₀).vars := by
          intro hm'; obtain ⟨v, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 4) A₀ hm')
          have h4 := congrArg (fun x : InitialVertex 4 ↦ x.1 4) heq
          have h1 : (lowerInitSub 4 v).1 4 = false := by simp [lowerInitSub, lowerInit_val_self]
          have h2 : (upperInitMap 0 (w1Sub 3)).1 4 = true := by decide
          rw [h1, h2] at h4; exact Bool.false_ne_true h4
        exact hA₀_ne (rename_injective _ (lowerInitSub_injective 4)
          ((eq_zero_of_dvd_of_mem_vars_notMem hmem hnot hdvd).trans (map_zero _).symm))
      have hD_sub12 : ∀ m ∈ D, m = 1 ∨ m = 2 := fun m hm ↦ by
        have h1 := Finset.mem_filter.mp hm
        have hm0 := (Finset.mem_erase.mp h1.1).1
        fin_cases m
        · exact absurd rfl hm0
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd h1.2 h3_notD
        · exact absurd h1.2 h4_notD
      have h1D : q₀ ∣ rename (lowerInitSub 1) A₀ := by
        have h1m : (1 : Fin 5) ∈ D := by
          rcases hD_sub12 a (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩, had⟩) with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, had⟩
          · rcases hD_sub12 b (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ _⟩, hbd⟩) with rfl | rfl <;> omega
        exact (Finset.mem_filter.mp h1m).2
      have h2D : q₀ ∣ rename (lowerInitSub 2) A₀ := by
        have h2m : (2 : Fin 5) ∈ D := by
          rcases hD_sub12 b (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ _⟩, hbd⟩) with rfl | rfl
          · rcases hD_sub12 a (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩, had⟩) with rfl | rfl <;> omega
          · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, hbd⟩
        exact (Finset.mem_filter.mp h2m).2
      obtain ⟨G3, hqG3, hG3_van⟩ := peel_mobius_on_hypersurface hMA hq₀_irr (r := 0) (k := 3) (by decide)
        (he_not_q₀ 3 (by decide)) (hq₀_not_W_of_G 3 (by decide) h3_notD) hq_not_Gex
        (fun (_ : Unit) a ↦ upperProf Q a 0)
        (fun _ a t _ ↦ upperProf_update_edgeY5 hMA (by decide) a t)
        (fun a haq haG _ ↦ hAU0_van a haq haG)
      obtain ⟨G34, hqG34, hG34_van⟩ := peel_mobius_on_hypersurface hMA hq₀_irr (r := 0) (k := 4) (by decide)
        (he_not_q₀ 4 (by decide)) (hq₀_not_W_of_G 4 (by decide) h4_notD) hqG3
        (fun (z₂ : K) a ↦ update (upperProf Q a 0) (w3Sub 2) z₂)
        (fun z₂ a t _ ↦ by
          rw [upperProf_update_edgeY5 hMA (r := 0) (k := 4) (by decide) a t, hup0.2.2.2]
          exact Function.update_comm (by decide : w3Sub 3 ≠ w3Sub 2) _ _ _)
        (fun a haq haG z₂ ↦ by simpa [hup0.2.2.1] using hG3_van a haq haG () z₂)
      have hw01_dvd_Brest : (X (w1Sub 0) - X (w1Sub 1) : MvPolynomial NonTop4 K) ∣ B_rest :=
        hw01_dvd.trans ⟨X (w3Sub 3), by dsimp only [B_rest]; ring⟩
      obtain ⟨G134, hqG134, hG134_van⟩ := peel_private_aux h hA_eq hB_eq hw01_dvd_Brest
        hP_irr hP_le2 hP_wLow hq₀_not_Brest 1 (by decide) h1D G34 hqG34
        (fun (z23 : K × K) a ↦ update (update (upperProf Q a 0) (w3Sub 2) z23.1) (w3Sub 3) z23.2)
        (fun z23 a ↦ by
          rw [hup0.1, update_of_ne (by decide), update_of_ne (by decide), ← hup0.1,
            upperProf_upSlot Q a (by decide)])
        (fun z23 a t u hu ↦ by
          by_cases hu3 : u = w3Sub 3
          · subst hu3; simp
          · by_cases hu2 : u = w3Sub 2
            · subst hu2; simp [hu3]
            · rw [update_of_ne hu3, update_of_ne hu2, update_of_ne hu3, update_of_ne hu2]
              by_cases hw : Cube.weight u.1 ≤ 2
              · have hlt := upperInitMap_weight_lt4 0 u hw
                rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
                have hne : (⟨Fin.insertNth 0 true u.1, hlt⟩ : InitialVertex 4) ≠ lowerInitSub 1 (w1Sub 1) := by
                  intro heq; have h0 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) heq
                  have h1 : (⟨Fin.insertNth 0 true u.1, hlt⟩ : InitialVertex 4).1 0 = true := by
                    simp [Fin.insertNth_apply_same]
                  have h2 : (lowerInitSub 1 (w1Sub 1)).1 0 = false := by decide
                  rw [h1, h2] at h0; exact Bool.false_ne_true h0.symm
                exact update_of_ne hne _ _
              · have hw3 : Cube.weight u.1 = 3 := by
                  have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
                have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
                  v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
                rcases hmem with rfl | rfl | rfl | rfl
                · exact absurd hup0.1.symm hu
                · rw [← hup0.2.1, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
                    lowerZ_id_eq hMA, lowerZ_id_eq hMA]
                  have harg : update a (lowerInitSub 1 (w1Sub 1)) t ∘ lowerInitSub 2 = a ∘ lowerInitSub 2 := by
                    funext v; exact update_of_ne (by
                      intro heq; have h2 := congrArg (fun x : InitialVertex 4 ↦ x.1 2) heq
                      have h2a : (lowerInitSub 2 v).1 2 = false := by simp [lowerInitSub, lowerInit_val_self]
                      have h2b : (lowerInitSub 1 (w1Sub 1)).1 2 = true := by decide
                      rw [h2a, h2b] at h2; exact Bool.false_ne_true h2) _ _
                  rw [harg]
                · exact absurd rfl hu2
                · exact absurd rfl hu3)
        (fun a haq haG z23 ↦ by simpa [hup0.2.2.2] using hG34_van a haq haG z23.1 z23.2)
      obtain ⟨Gfin, hqGfin, hGfin_van⟩ := peel_private_aux h hA_eq hB_eq hw01_dvd_Brest
        hP_irr hP_le2 hP_wLow hq₀_not_Brest 2 (by decide) h2D G134 hqG134
        (fun (z023 : K × K × K) a ↦
          update (update (update (upperProf Q a 0) (w3Sub 2) z023.2.1) (w3Sub 3) z023.2.2) (w3Sub 0) z023.1)
        (fun z023 a ↦ by
          rw [hup0.2.1, update_of_ne (by decide), update_of_ne (by decide), update_of_ne (by decide),
            ← hup0.2.1, upperProf_upSlot Q a (by decide)])
        (fun z023 a t u hu ↦ by
          by_cases hu0 : u = w3Sub 0
          · subst hu0; simp
          · by_cases hu3 : u = w3Sub 3
            · subst hu3; simp [hu0]
            · by_cases hu2 : u = w3Sub 2
              · subst hu2; simp [hu0, hu3]
              · rw [update_of_ne hu0, update_of_ne hu3, update_of_ne hu2,
                  update_of_ne hu0, update_of_ne hu3, update_of_ne hu2]
                have hw : Cube.weight u.1 ≤ 2 := by
                  by_contra hgt
                  have hw3 : Cube.weight u.1 = 3 := by
                    have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
                  have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
                    v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
                  rcases hmem with rfl | rfl | rfl | rfl
                  · exact hu0 rfl
                  · exact hu hup0.2.1.symm
                  · exact hu2 rfl
                  · exact hu3 rfl
                have hlt := upperInitMap_weight_lt4 0 u hw
                rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
                have hne : (⟨Fin.insertNth 0 true u.1, hlt⟩ : InitialVertex 4) ≠ lowerInitSub 2 (w1Sub 1) := by
                  intro heq; have h0 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) heq
                  have h1 : (⟨Fin.insertNth 0 true u.1, hlt⟩ : InitialVertex 4).1 0 = true := by
                    simp [Fin.insertNth_apply_same]
                  have h2 : (lowerInitSub 2 (w1Sub 1)).1 0 = false := by decide
                  rw [h1, h2] at h0; exact Bool.false_ne_true h0.symm
                exact update_of_ne hne _ _)
        (fun a haq haG z023 ↦ by simpa [hup0.1] using hG134_van a haq haG (z023.2.1, z023.2.2) z023.1)
      refine hfinish Gfin hqGfin fun a haq haG z ↦ ?_
      have h1 := hGfin_van a haq haG (z 0, z 2, z 3) (z 1)
      have harg : update (update (update (update (upperProf Q a 0) (w3Sub 2) (z 2)) (w3Sub 3) (z 3))
          (w3Sub 0) (z 0)) (upSlot 0 2) (z 1) = updW3 (a ∘ upperInitMap 0) z := by
        funext u
        by_cases hw : Cube.weight u.1 ≤ 2
        · have hne0 : u ≠ w3Sub 0 := fun h ↦ by subst h; revert hw; decide
          have hne1 : u ≠ upSlot 0 2 := fun h ↦ by subst h; rw [hup0.2.1] at hw; revert hw; decide
          have hne2 : u ≠ w3Sub 2 := fun h ↦ by subst h; revert hw; decide
          have hne3 : u ≠ w3Sub 3 := fun h ↦ by subst h; revert hw; decide
          rw [update_of_ne hne1, update_of_ne hne0, update_of_ne hne3, update_of_ne hne2,
            updW3_of_le2 _ _ u hw]
          have hlt := upperInitMap_weight_lt4 0 u hw
          rw [upperProf_of_lt _ _ _ _ hlt, Function.comp_apply, upperInitMap_val_of_le2 0 u hw]
        · have hw3 : Cube.weight u.1 = 3 := by
            have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
          have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
            v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
          rcases hmem with rfl | rfl | rfl | rfl <;>
            simp [hup0.2.1, updW3, (by decide : ∀ x y : Fin 4, x ≠ y → w3Sub x ≠ w3Sub y)]
      rwa [← harg]

/-- Selecting a maximal-weight `W_low`-vanishing irreducible factor `P ∣ F` (for `F` supported on
`V4_le2` with `F|_{S₁^{(0)}} = F|_{S₁^{(3)}} = 0`, or more generally any `F` whose `W_low`-vanishing
irreducible factors all lie in `V4_le2`), satisfying the `hP_choice` disjunction of
`false_of_sweep_upper0_on_le2_factor`. -/
theorem exists_max_weight_le2_wLow_factor [Infinite K]
    {F : MvPolynomial NonTop4 K} (hF_ne : F ≠ 0)
    (hF_s1 : rename s1Collapse4 F = 0) (hF_s1c3 : rename s1c3 F = 0)
    (hF_le2_factors : ∀ P : MvPolynomial NonTop4 K, Irreducible P → P ∣ F →
      rename wLowCollapse P = 0 → ∀ u ∈ P.vars, Cube.weight u.1 ≤ 2) :
    ∃ P : MvPolynomial NonTop4 K,
      Irreducible P ∧ P ∣ F ∧
      (∀ u ∈ P.vars, Cube.weight u.1 ≤ 2) ∧
      rename wLowCollapse P = 0 ∧
      (∀ R : MvPolynomial NonTop4 K, Irreducible R → R ∣ F → rename wLowCollapse R = 0 →
        R.vars.sup (fun u ↦ Cube.weight u.1) ≤ P.vars.sup (fun u ↦ Cube.weight u.1)) ∧
      ((¬ Associated P (X (w1Sub 2) - X (w1Sub 3)) ∧
        ¬ Associated P (X (w1Sub 0) - X (w1Sub 3)) ∧
        ¬ Associated P (X (w1Sub 0) - X (w1Sub 1))) ∨
       (P = X (w1Sub 2) - X (w1Sub 3) ∧ (X (w1Sub 0) - X (w1Sub 1)) ∣ F)) := by
  classical
  have hF_wLow : rename wLowCollapse F = 0 := by
    have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 :=
      funext fun u ↦ (wLowCollapse_comp_s1Collapse4 u).symm
    rw [hc, ← rename_rename, hF_s1, map_zero]
  obtain ⟨P₀, hP₀_irr, hP₀_dvd, hP₀_wLow⟩ := exists_irred_factor_rename_eq_zero hF_ne wLowCollapse hF_wLow
  let d (P : MvPolynomial NonTop4 K) : ℕ := P.vars.sup (fun u ↦ Cube.weight u.1)
  have hle2 (P : MvPolynomial NonTop4 K) (h1 : Irreducible P) (h2 : P ∣ F) (h3 : rename wLowCollapse P = 0) :
      d P ≤ 2 := Finset.sup_le fun u hu ↦ hF_le2_factors P h1 h2 h3 u hu
  -- Does there exist a `W_low`-vanishing irred factor of `F` with `d P = 2`?
  by_cases hex2 : ∃ P : MvPolynomial NonTop4 K, Irreducible P ∧ P ∣ F ∧ rename wLowCollapse P = 0 ∧ d P = 2
  · obtain ⟨P, hP_irr, hP_dvd, hP_wLow, hdP⟩ := hex2
    have hnot_ass (a b : Fin 4) (hab : a ≠ b) : ¬ Associated P (X (w1Sub a) - X (w1Sub b)) := by
      intro hA
      obtain ⟨u, hu⟩ := hA
      have hC := eq_C_of_isUnit u.isUnit
      have hcne : (u : MvPolynomial NonTop4 K).coeff 0 ≠ 0 := fun h0 ↦ u.ne_zero (by rw [hC, h0, map_zero])
      have hv_eq : P.vars = (X (w1Sub a) - X (w1Sub b) : MvPolynomial NonTop4 K).vars := by
        rw [← hu, hC]; ext w; simp only [mem_vars_iff_degreeOf_ne_zero]
        rw [mul_comm, degreeOf_C_mul _ _ (mem_nonZeroDivisors_of_ne_zero hcne)]
      have hle1 : d P ≤ 1 := by
        dsimp only [d]; rw [hv_eq]
        refine Finset.sup_le fun w hw ↦ ?_
        rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hw) with h1 | h2
        · have : w = w1Sub a := by simpa [MvPolynomial.vars_X] using h1
          subst this; exact (show ∀ x : Fin 4, Cube.weight (w1Sub x).1 ≤ 1 by decide) a
        · have : w = w1Sub b := by simpa [MvPolynomial.vars_X] using h2
          subst this; exact (show ∀ x : Fin 4, Cube.weight (w1Sub x).1 ≤ 1 by decide) b
      omega
    exact ⟨P, hP_irr, hP_dvd, hF_le2_factors P hP_irr hP_dvd hP_wLow, hP_wLow,
      fun R h1 h2 h3 ↦ (hle2 R h1 h2 h3).trans (le_of_eq hdP.symm),
      Or.inl ⟨hnot_ass 2 3 (by decide), hnot_ass 0 3 (by decide), hnot_ass 0 1 (by decide)⟩⟩
  · -- Every `W_low`-vanishing irred factor of `F` has `d P ≤ 1` (in fact `= 1`, since `bSub` alone can't vanish on `W_low`!):
    push_neg at hex2
    have hd_eq1 (P : MvPolynomial NonTop4 K) (h1 : Irreducible P) (h2 : P ∣ F) (h3 : rename wLowCollapse P = 0) :
        d P = 1 := by
      have hle : d P ≤ 1 := by have := hle2 P h1 h2 h3; have := hex2 P h1 h2 h3; omega
      have hge : 1 ≤ d P := by
        by_contra h0; push_neg at h0
        have hsub : ∀ u ∈ P.vars, u = bSub := fun u hu ↦ by
          have hw0 : Cube.weight u.1 = 0 := Nat.lt_one_iff.mp ((Finset.le_sup (f := fun v : NonTop4 ↦ Cube.weight v.1) hu).trans_lt h0)
          exact (show ∀ v : NonTop4, Cube.weight v.1 = 0 → v = bSub by decide) u hw0
        let S := {u : NonTop4 // u ∈ P.vars}
        obtain ⟨P', hP'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := P)
          (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
        have hinjS : Injective (fun u : S ↦ wLowCollapse u.1) := fun x y _ ↦
          Subtype.ext ((hsub x.1 x.2).trans (hsub y.1 y.2).symm)
        rw [← hP', rename_rename] at h3
        exact h1.ne_zero (by rw [← hP', rename_injective _ hinjS (h3.trans (map_zero _).symm), map_zero])
      omega
    by_cases hex_other : ∃ P : MvPolynomial NonTop4 K, Irreducible P ∧ P ∣ F ∧ rename wLowCollapse P = 0 ∧
        ¬ Associated P (X (w1Sub 2) - X (w1Sub 3)) ∧
        ¬ Associated P (X (w1Sub 0) - X (w1Sub 3)) ∧
        ¬ Associated P (X (w1Sub 0) - X (w1Sub 1))
    · obtain ⟨P, h1, h2, h3, h4, h5, h6⟩ := hex_other
      exact ⟨P, h1, h2, hF_le2_factors P h1 h2 h3, h3,
        fun R hr1 hr2 hr3 ↦ by change d R ≤ d P; rw [hd_eq1 R hr1 hr2 hr3, hd_eq1 P h1 h2 h3],
        Or.inl ⟨h4, h5, h6⟩⟩
    · -- Every `W_low`-vanishing irred factor of `F` is associated to `{w₂ - w₃, w₀ - w₃, w₀ - w₁}`!
      push_neg at hex_other
      have hall_three (P : MvPolynomial NonTop4 K) (h1 : Irreducible P) (h2 : P ∣ F)
          (h3 : rename wLowCollapse P = 0) :
          Associated P (X (w1Sub 2) - X (w1Sub 3)) ∨
          Associated P (X (w1Sub 0) - X (w1Sub 3)) ∨
          Associated P (X (w1Sub 0) - X (w1Sub 1)) := by
        by_contra hnone; push_neg at hnone
        exact hnone.2.2 (hex_other P h1 h2 h3 hnone.1 hnone.2.1)
      have hXne {u v : NonTop4} (huv : u ≠ v) : (X u - X v : MvPolynomial NonTop4 K) ≠ 0 :=
        (irreducible_X_sub_X huv).ne_zero
      -- From `rename s1Collapse4 F = 0`, get `(w₂ - w₃) ∣ F`:
      obtain ⟨Q₀, hQ₀_irr, hQ₀_dvd, hQ₀_s1⟩ := exists_irred_factor_rename_eq_zero hF_ne s1Collapse4 hF_s1
      have hQ₀_wLow : rename wLowCollapse Q₀ = 0 := by
        have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 := funext fun u ↦ (wLowCollapse_comp_s1Collapse4 u).symm
        rw [hc, ← rename_rename, hQ₀_s1, map_zero]
      have hw23_dvd : (X (w1Sub 2) - X (w1Sub 3) : MvPolynomial NonTop4 K) ∣ F := by
        rcases hall_three Q₀ hQ₀_irr hQ₀_dvd hQ₀_wLow with hA | hA | hA
        · exact hA.symm.dvd.trans hQ₀_dvd
        · exfalso
          have h0 : rename s1Collapse4 (X (w1Sub 0) - X (w1Sub 3) : MvPolynomial NonTop4 K) = 0 := by
            obtain ⟨u, hu⟩ := hA.symm
            have hC := eq_C_of_isUnit u.isUnit
            have hcne : (u : MvPolynomial NonTop4 K).coeff 0 ≠ 0 := fun hc ↦ u.ne_zero (by rw [hC, hc, map_zero])
            exact (mul_eq_zero.mp (by rw [← map_mul, hu]; exact hQ₀_s1)).resolve_right (by
              rw [hC, rename_C]; exact C_ne_zero.mpr hcne)
          rw [map_sub, rename_X, rename_X] at h0
          exact hXne (by decide : s1Collapse4 (w1Sub 0) ≠ s1Collapse4 (w1Sub 3)) h0
        · exfalso
          have h0 : rename s1Collapse4 (X (w1Sub 0) - X (w1Sub 1) : MvPolynomial NonTop4 K) = 0 := by
            obtain ⟨u, hu⟩ := hA.symm
            have hC := eq_C_of_isUnit u.isUnit
            have hcne : (u : MvPolynomial NonTop4 K).coeff 0 ≠ 0 := fun hc ↦ u.ne_zero (by rw [hC, hc, map_zero])
            exact (mul_eq_zero.mp (by rw [← map_mul, hu]; exact hQ₀_s1)).resolve_right (by
              rw [hC, rename_C]; exact C_ne_zero.mpr hcne)
          rw [map_sub, rename_X, rename_X] at h0
          exact hXne (by decide : s1Collapse4 (w1Sub 0) ≠ s1Collapse4 (w1Sub 1)) h0
      -- From `rename s1c3 F = 0`, get `(w₀ - w₁) ∣ F`:
      obtain ⟨Q₃, hQ₃_irr, hQ₃_dvd, hQ₃_s1c3⟩ := exists_irred_factor_rename_eq_zero hF_ne s1c3 hF_s1c3
      have hQ₃_wLow : rename wLowCollapse Q₃ = 0 := by
        have hc : wLowCollapse = wLowCollapse ∘ s1c3 := funext fun u ↦ (wLowCollapse_comp_s1c3 u).symm
        rw [hc, ← rename_rename, hQ₃_s1c3, map_zero]
      have hw01_dvd : (X (w1Sub 0) - X (w1Sub 1) : MvPolynomial NonTop4 K) ∣ F := by
        rcases hall_three Q₃ hQ₃_irr hQ₃_dvd hQ₃_wLow with hA | hA | hA
        · exfalso
          have h0 : rename s1c3 (X (w1Sub 2) - X (w1Sub 3) : MvPolynomial NonTop4 K) = 0 := by
            obtain ⟨u, hu⟩ := hA.symm
            have hC := eq_C_of_isUnit u.isUnit
            have hcne : (u : MvPolynomial NonTop4 K).coeff 0 ≠ 0 := fun hc ↦ u.ne_zero (by rw [hC, hc, map_zero])
            exact (mul_eq_zero.mp (by rw [← map_mul, hu]; exact hQ₃_s1c3)).resolve_right (by
              rw [hC, rename_C]; exact C_ne_zero.mpr hcne)
          rw [map_sub, rename_X, rename_X] at h0
          exact hXne (by decide : s1c3 (w1Sub 2) ≠ s1c3 (w1Sub 3)) h0
        · exfalso
          have h0 : rename s1c3 (X (w1Sub 0) - X (w1Sub 3) : MvPolynomial NonTop4 K) = 0 := by
            obtain ⟨u, hu⟩ := hA.symm
            have hC := eq_C_of_isUnit u.isUnit
            have hcne : (u : MvPolynomial NonTop4 K).coeff 0 ≠ 0 := fun hc ↦ u.ne_zero (by rw [hC, hc, map_zero])
            exact (mul_eq_zero.mp (by rw [← map_mul, hu]; exact hQ₃_s1c3)).resolve_right (by
              rw [hC, rename_C]; exact C_ne_zero.mpr hcne)
          rw [map_sub, rename_X, rename_X] at h0
          exact hXne (by decide : s1c3 (w1Sub 0) ≠ s1c3 (w1Sub 3)) h0
        · exact hA.symm.dvd.trans hQ₃_dvd
      have hP23_irr : Irreducible (X (w1Sub 2) - X (w1Sub 3) : MvPolynomial NonTop4 K) :=
        irreducible_X_sub_X (by decide)
      have hP23_wLow : rename wLowCollapse (X (w1Sub 2) - X (w1Sub 3) : MvPolynomial NonTop4 K) = 0 := by
        rw [map_sub, rename_X, rename_X, (by decide : wLowCollapse (w1Sub 2) = wLowCollapse (w1Sub 3)), sub_self]
      exact ⟨X (w1Sub 2) - X (w1Sub 3), hP23_irr, hw23_dvd,
        hF_le2_factors _ hP23_irr hw23_dvd hP23_wLow, hP23_wLow,
        fun R hr1 hr2 hr3 ↦ by
          change d R ≤ d (X (w1Sub 2) - X (w1Sub 3))
          rw [hd_eq1 R hr1 hr2 hr3, hd_eq1 _ hP23_irr hw23_dvd hP23_wLow],
        Or.inr ⟨rfl, hw01_dvd⟩⟩

/-- Non-divisibility of `rename (lowerInitSub m) F` by `rename (upperInitMap 0) P` from maximal
vertex-weight `d(P)` (used by both Step 3.1 and Step 3.2B). -/
theorem not_dvd_lower_of_max_weight [Infinite K]
    {P F : MvPolynomial NonTop4 K} (hF_ne : F ≠ 0)
    (hP_irr : Irreducible P) (hP_le2 : ∀ u ∈ P.vars, Cube.weight u.1 ≤ 2)
    (hP_wLow : rename wLowCollapse P = 0)
    (hF_max : ∀ R : MvPolynomial NonTop4 K, Irreducible R → R ∣ F → rename wLowCollapse R = 0 →
      (∀ u ∈ R.vars, Cube.weight u.1 ≤ 2) ∧
      R.vars.sup (fun u ↦ Cube.weight u.1) ≤ P.vars.sup (fun u ↦ Cube.weight u.1))
    (m : Fin 5) :
    ¬ rename (upperInitMap 0) P ∣ rename (lowerInitSub m) F := by
  intro hdvd
  by_cases hm0 : m = 0
  · subst hm0
    have hP_ne_vars : P.vars.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hC : P = C (P.coeff 0) := by
        ext d; by_cases hd : d = 0
        · subst hd; simp
        · rw [coeff_C, if_neg (Ne.symm hd)]; by_contra hc
          obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hd
          have hm : v ∈ P.vars := (mem_vars_iff_mem_support v).mpr ⟨d, MvPolynomial.mem_support_iff.mpr hc, hv⟩
          rw [hemp] at hm; exact Finset.notMem_empty v hm
      exact hP_irr.not_isUnit (by rw [hC]; exact isUnit_C_of_ne_zero fun h0 ↦ hP_irr.ne_zero (by rw [hC, h0, map_zero]))
    obtain ⟨v, hv⟩ := hP_ne_vars
    have hw_mem : upperInitMap 0 v ∈ (rename (upperInitMap 0) P).vars := by
      rw [vars_rename_eq_image_of_injOn (fun a ha b hb h ↦ upperInitMap_inj_on_le2 0 a b (hP_le2 a ha) (hP_le2 b hb) h)]
      exact Finset.mem_image_of_mem _ hv
    have hw_not : upperInitMap 0 v ∉ (rename (lowerInitSub 0) F).vars := by
      intro hm'; obtain ⟨x, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) F hm')
      have h0 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
      have h1 : (lowerInitSub 0 x).1 0 = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2 := (show ∀ y : NonTop4, Cube.weight y.1 ≤ 2 → (upperInitMap 0 y).1 0 = true by decide) v (hP_le2 v hv)
      rw [h1, h2] at h0; exact Bool.false_ne_true h0
    exact hF_ne (rename_injective _ (lowerInitSub_injective 0)
      ((eq_zero_of_dvd_of_mem_vars_notMem hw_mem hw_not hdvd).trans (map_zero _).symm))
  · -- `m ≠ 0`: every `u ∈ P.vars` must have `u.1 (m.pred hm0) = false`:
    have hbit : ∀ u ∈ P.vars, u.1 (m.pred hm0) = false := by
      intro u hu; by_contra htr
      have htu : u.1 (m.pred hm0) = true := Bool.eq_true_of_not_eq_false htr
      have hw_mem : upperInitMap 0 u ∈ (rename (upperInitMap 0) P).vars := by
        rw [vars_rename_eq_image_of_injOn (fun a ha b hb h ↦ upperInitMap_inj_on_le2 0 a b (hP_le2 a ha) (hP_le2 b hb) h)]
        exact Finset.mem_image_of_mem _ hu
      have hw_not : upperInitMap 0 u ∉ (rename (lowerInitSub m) F).vars := by
        intro hm'; obtain ⟨x, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) F hm')
        have hbm := congrArg (fun w : InitialVertex 4 ↦ w.1 m) heq
        have h1 : (lowerInitSub m x).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
        have h2 := (show ∀ (k : Fin 5) (hk : k ≠ 0) (y : NonTop4),
          Cube.weight y.1 ≤ 2 → y.1 (k.pred hk) = true → (upperInitMap 0 y).1 k = true by decide)
          m hm0 u (hP_le2 u hu) htu
        rw [h1, h2] at hbm; exact Bool.false_ne_true hbm
      exact hF_ne (rename_injective _ (lowerInitSub_injective m)
        ((eq_zero_of_dvd_of_mem_vars_notMem hw_mem hw_not hdvd).trans (map_zero _).symm))
    let Pm := rename (pullMap m) P
    have hPm_eq : rename (lowerInitSub m) Pm = rename (upperInitMap 0) P := by
      rw [rename_rename]
      exact rename_congr_on_vars fun u hu ↦ (pullMap_spec m hm0 u (hP_le2 u hu) (hbit u hu)).1
    have hPm_irr : Irreducible Pm := by
      have hinj : ∀ u ∈ P.vars, ∀ v ∈ P.vars, pullMap m u = pullMap m v → u = v :=
        fun u hu v hv h ↦ pullMap_injOn m hm0 u v (hP_le2 u hu) (hbit u hu) (hP_le2 v hv) (hbit v hv) h
      have hq_irr : Irreducible (rename (upperInitMap 0) P) := irreducible_rename_upperInitMap hP_irr hP_le2
      rw [← hPm_eq] at hq_irr
      refine ⟨fun hu ↦ hq_irr.not_isUnit (hu.map (rename (lowerInitSub m))), fun a b hab ↦ ?_⟩
      rcases hq_irr.isUnit_or_isUnit (by rw [hab, map_mul]) with ha | hb
      · left
        have hC := eq_C_of_isUnit ha
        have hne : (rename (lowerInitSub m) a).coeff 0 ≠ 0 := fun hc ↦ by
          have : rename (lowerInitSub m) a = 0 := by rw [hC, hc, map_zero]
          exact ha.ne_zero this
        have ha_eq : a = C ((rename (lowerInitSub m) a).coeff 0) :=
          rename_injective _ (lowerInitSub_injective m) (by rw [rename_C]; exact hC)
        rw [ha_eq]; exact isUnit_C_of_ne_zero hne
      · right
        have hC := eq_C_of_isUnit hb
        have hne : (rename (lowerInitSub m) b).coeff 0 ≠ 0 := fun hc ↦ by
          have : rename (lowerInitSub m) b = 0 := by rw [hC, hc, map_zero]
          exact hb.ne_zero this
        have hb_eq : b = C ((rename (lowerInitSub m) b).coeff 0) :=
          rename_injective _ (lowerInitSub_injective m) (by rw [rename_C]; exact hC)
        rw [hb_eq]; exact isUnit_C_of_ne_zero hne
    have hPm_dvd : Pm ∣ F :=
      dvd_of_rename_dvd_rename_of_injOn hPm_irr.ne_zero (fun a _ b _ h ↦ lowerInitSub_injective m h)
        (hPm_eq ▸ hdvd)
    have hPm_wLow : rename wLowCollapse Pm = 0 := by
      rw [rename_rename]
      have h1 : rename (wLowCollapse ∘ pullMap m) P = rename (shiftFin4 ∘ wLowCollapse) P :=
        rename_congr_on_vars fun u hu ↦ (pullMap_spec m hm0 u (hP_le2 u hu) (hbit u hu)).2.1
      rw [h1, ← rename_rename, hP_wLow, map_zero]
    have hmax := (hF_max Pm hPm_irr hPm_dvd hPm_wLow).2
    have hP_ne_vars : P.vars.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hC : P = C (P.coeff 0) := by
        ext d; by_cases hd : d = 0
        · subst hd; simp
        · rw [coeff_C, if_neg (Ne.symm hd)]; by_contra hc
          obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hd
          have hm : v ∈ P.vars := (mem_vars_iff_mem_support v).mpr ⟨d, MvPolynomial.mem_support_iff.mpr hc, hv⟩
          rw [hemp] at hm; exact Finset.notMem_empty v hm
      exact hP_irr.not_isUnit (by rw [hC]; exact isUnit_C_of_ne_zero fun h0 ↦ hP_irr.ne_zero (by rw [hC, h0, map_zero]))
    obtain ⟨u₀, hu₀, hmax_u₀⟩ := Finset.exists_max_image P.vars (fun u ↦ Cube.weight u.1) hP_ne_vars
    have hPm_vars : Pm.vars = P.vars.image (pullMap m) :=
      vars_rename_eq_image_of_injOn fun a ha b hb h ↦
        pullMap_injOn m hm0 a b (hP_le2 a ha) (hbit a ha) (hP_le2 b hb) (hbit b hb) h
    have hsup_P : P.vars.sup (fun u ↦ Cube.weight u.1) = Cube.weight u₀.1 :=
      le_antisymm (Finset.sup_le fun u hu ↦ hmax_u₀ u hu) (Finset.le_sup (f := fun u : NonTop4 ↦ Cube.weight u.1) hu₀)
    have hmem_Pm : pullMap m u₀ ∈ Pm.vars := hPm_vars ▸ Finset.mem_image_of_mem _ hu₀
    have hge_Pm : Cube.weight (pullMap m u₀).1 ≤ Pm.vars.sup (fun u ↦ Cube.weight u.1) :=
      Finset.le_sup (f := fun u : NonTop4 ↦ Cube.weight u.1) hmem_Pm
    have hinc := (pullMap_spec m hm0 u₀ (hP_le2 u₀ hu₀) (hbit u₀ hu₀)).2.2.2
    omega

/-! ## Section 2. Step 3.1 (Elimination of `B = y₀ y₁ y₂ y₃ · B''`) -/

theorem not_dvd_y1_y2_Bhat [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : TopB0Hyp Q) {Bhat : MvPolynomial NonTop4 K}
    (hBeq : topBSub Q = X (w3Sub 0) * X (w3Sub 3) * Bhat)
    (hBhat_ne : Bhat ≠ 0) (hnot0 : w3Sub 0 ∉ Bhat.vars) (hnot3 : w3Sub 3 ∉ Bhat.vars)
    (hBhat_s1 : rename s1Collapse4 Bhat = 0) (hBhat_s1c3 : rename s1c3 Bhat = 0)
    (h1 : evalZeroVar (w3Sub 1) Bhat = 0) (h2 : evalZeroVar (w3Sub 2) Bhat = 0) :
    False := by
  have hMA := h.cand.multiAffine
  have hdeg_Bhat : ∀ v : NonTop4, Bhat.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_dvd_le (coprime_topABSub_of_topB0 h).2.1 ⟨X (w3Sub 0) * X (w3Sub 3), by rw [hBeq, mul_comm]⟩ v).trans
      (degreeOf_topBSub_le_one hMA v)
  have hB1 := eq_X_mul_pderiv_add_evalZeroVar (hdeg_Bhat (w3Sub 1))
  rw [h1, add_zero] at hB1
  set B1 := pderiv (w3Sub 1) Bhat
  have hB1_2 : evalZeroVar (w3Sub 2) B1 = 0 := by
    dsimp only [B1]; rw [evalZeroVar_pderiv (by decide) (hdeg_Bhat (w3Sub 1)), h2, map_zero]
  have hB2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 1) (w3Sub 2) Bhat).trans (hdeg_Bhat (w3Sub 2)))
  rw [hB1_2, add_zero] at hB2
  set B'' := pderiv (w3Sub 2) B1
  have hBhat_eq : Bhat = X (w3Sub 1) * X (w3Sub 2) * B'' := by
    calc Bhat = X (w3Sub 1) * B1 := hB1
      _ = X (w3Sub 1) * (X (w3Sub 2) * B'') := by dsimp only [B1]; rw [hB2]
      _ = X (w3Sub 1) * X (w3Sub 2) * B'' := by ring
  have hB''_ne : B'' ≠ 0 := fun h0 ↦ hBhat_ne (by rw [hBhat_eq, h0, mul_zero])
  have hB''_le2 : ∀ u ∈ B''.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
    by_contra hgt
    have hw3 : Cube.weight u.1 = 3 := by
      have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
    have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
      v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
    rcases hmem with rfl | rfl | rfl | rfl
    · exact hnot0 (vars_pderiv_sub (w3Sub 1) Bhat (vars_pderiv_sub (w3Sub 2) B1 hu))
    · exact notMem_vars_pderiv_of_degreeOf_le_one (hdeg_Bhat (w3Sub 1)) (vars_pderiv_sub (w3Sub 2) B1 hu)
    · exact notMem_vars_pderiv_of_degreeOf_le_one
        ((degreeOf_pderiv_le (w3Sub 1) (w3Sub 2) Bhat).trans (hdeg_Bhat (w3Sub 2))) hu
    · exact hnot3 (vars_pderiv_sub (w3Sub 1) Bhat (vars_pderiv_sub (w3Sub 2) B1 hu))
  have hXne {c : NonTop4 → NonTop4} (u : NonTop4) : rename c (X u : MvPolynomial NonTop4 K) ≠ 0 := by
    rw [rename_X]; exact X_ne_zero _
  have hB''_s1 : rename s1Collapse4 B'' = 0 := by
    rw [hBhat_eq, map_mul, map_mul] at hBhat_s1
    exact (mul_eq_zero.mp hBhat_s1).resolve_left (mul_ne_zero (hXne _) (hXne _))
  have hB''_s1c3 : rename s1c3 B'' = 0 := by
    rw [hBhat_eq, map_mul, map_mul] at hBhat_s1c3
    exact (mul_eq_zero.mp hBhat_s1c3).resolve_left (mul_ne_zero (hXne _) (hXne _))
  have hle2_fac (R : MvPolynomial NonTop4 K) (_ : Irreducible R) (hdvd : R ∣ B'')
      (_ : rename wLowCollapse R = 0) : ∀ u ∈ R.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
    by_contra hgt
    have hnot : u ∉ B''.vars := fun hm ↦ hgt (hB''_le2 u hm)
    exact hB''_ne (eq_zero_of_dvd_of_mem_vars_notMem hu hnot hdvd)
  obtain ⟨P, hP_irr, hP_dvd_B'', hP_le2, hP_wLow, hP_max, hP_choice⟩ :=
    exists_max_weight_le2_wLow_factor hB''_ne hB''_s1 hB''_s1c3 hle2_fac
  set q₀ := rename (upperInitMap 0) P
  have hq₀_irr : Irreducible q₀ := irreducible_rename_upperInitMap hP_irr hP_le2
  have hq₀_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq₀_irr
  have hP_not_B''L (m : Fin 5) : ¬ q₀ ∣ rename (lowerInitSub m) B'' :=
    not_dvd_lower_of_max_weight hB''_ne hP_irr hP_le2 hP_wLow
      (fun R h1 h2 h3 ↦ ⟨hle2_fac R h1 h2 h3, hP_max R h1 h2 h3⟩) m
  have hP_not_BL (m : Fin 5) : ¬ q₀ ∣ rename (lowerInitSub m) Bhat := by
    rw [hBhat_eq, map_mul, map_mul, rename_X, rename_X]
    intro hdvd
    have hnotX (w : InitialVertex 4) : ¬ q₀ ∣ (X w : MvPolynomial (InitialVertex 4) K) :=
      not_dvd_X_of_wLow_zero hP_irr hP_wLow
        (fun a ha b hb heq ↦ upperInitMap_inj_on_le2 0 a b (hP_le2 a ha) (hP_le2 b hb) heq) w
    rcases hq₀_prime.dvd_or_dvd hdvd with h12 | h3
    · exact (hq₀_prime.dvd_or_dvd h12).elim (hnotX _) (hnotX _)
    · exact hP_not_B''L m h3
  have hP_ne_vars : P.vars.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hC : P = C (P.coeff 0) := by
      ext d; by_cases hd : d = 0
      · subst hd; simp
      · rw [coeff_C, if_neg (Ne.symm hd)]; by_contra hc
        obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hd
        have hm : v ∈ P.vars := (mem_vars_iff_mem_support v).mpr ⟨d, MvPolynomial.mem_support_iff.mpr hc, hv⟩
        rw [hemp] at hm; exact Finset.notMem_empty v hm
    exact hP_irr.not_isUnit (by rw [hC]; exact isUnit_C_of_ne_zero fun h0 ↦ hP_irr.ne_zero (by rw [hC, h0, map_zero]))
  obtain ⟨v₀, hv₀⟩ := hP_ne_vars
  obtain ⟨r, hr0⟩ : ∃ r : Fin 4, v₀.1 r = false :=
    (show ∀ v : NonTop4, Cube.weight v.1 ≤ 2 → ∃ r : Fin 4, v.1 r = false by decide) v₀ (hP_le2 v₀ hv₀)
  let j : Fin 5 := r.succ
  have hq₀_not_B''Uj : ¬ q₀ ∣ rename (upperInitMap j) B'' := by
    intro hdvd
    have hw_mem : upperInitMap 0 v₀ ∈ q₀.vars := by
      rw [vars_rename_eq_image_of_injOn (fun a ha b hb h ↦ upperInitMap_inj_on_le2 0 a b (hP_le2 a ha) (hP_le2 b hb) h)]
      exact Finset.mem_image_of_mem _ hv₀
    have hw_not : upperInitMap 0 v₀ ∉ (rename (upperInitMap j) B'').vars := by
      intro hm'; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap j) B'' hm')
      have hbj := congrArg (fun w : InitialVertex 4 ↦ w.1 j) heq
      have h1 := (show ∀ (k : Fin 5) (x : NonTop4), Cube.weight x.1 ≤ 2 → (upperInitMap k x).1 k = true by decide)
        j u (hB''_le2 u hu)
      have h2 := (show ∀ (i : Fin 4) (x : NonTop4), Cube.weight x.1 ≤ 2 → x.1 i = false →
        (upperInitMap 0 x).1 i.succ = false by decide) r v₀ (hP_le2 v₀ hv₀) hr0
      rw [h1, h2] at hbj; exact Bool.false_ne_true hbj.symm
    have h0 := eq_zero_of_dvd_of_mem_vars_notMem hw_mem hw_not hdvd
    apply hB''_ne
    let S := {u : NonTop4 // u ∈ B''.vars}
    obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := B'')
      (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
    have hinjS : Injective (fun u : S ↦ upperInitMap j u.1) := fun a b hab ↦
      Subtype.ext (upperInitMap_inj_on_le2 j a.1 b.1 (hB''_le2 a.1 a.2) (hB''_le2 b.1 b.2) hab)
    rw [← hF', rename_rename] at h0
    rw [← hF', rename_injective _ hinjS (h0.trans (map_zero _).symm), map_zero]
  -- Non-divisibility of `lowerA4 m` and `lowerB4 m` by `q₀`:
  have hq₀_wLow : rename wLowInit q₀ = 0 := by
    have h1 : rename (wLowInit ∘ upperInitMap 0) P = rename (shiftFin4 ∘ wLowCollapse) P :=
      rename_congr_on_vars fun u hu ↦
        (show ∀ v : NonTop4, Cube.weight v.1 ≤ 2 →
          wLowInit (upperInitMap 0 v) = shiftFin4 (wLowCollapse v) by decide) u (hP_le2 u hu)
    rw [rename_rename, h1, ← rename_rename, hP_wLow, map_zero]
  have hq₀_not_Am (m : Fin 5) : ¬ q₀ ∣ lowerA4 (polyFn Q) m := by
    rw [lowerA4_eq_rename_topASub hMA]
    rintro ⟨H, hH⟩; apply h.wLowA_ne
    have h1 := congrArg (rename wLowInit) hH
    rw [map_mul, hq₀_wLow, zero_mul, rename_rename] at h1
    have hc : wLowInit ∘ lowerInitSub m = wLowCollapse := funext (wLowInit_lowerInitSub m)
    rw [hc] at h1; exact h1
  have hq₀_not_Bm (m : Fin 5) : ¬ q₀ ∣ lowerB4 (polyFn Q) m := by
    rw [lowerB4_eq_rename_topBSub hMA, hBeq, map_mul, map_mul, rename_X, rename_X]
    intro hdvd
    have hnotX (w : InitialVertex 4) : ¬ q₀ ∣ (X w : MvPolynomial (InitialVertex 4) K) :=
      not_dvd_X_of_wLow_zero hP_irr hP_wLow
        (fun a ha b hb heq ↦ upperInitMap_inj_on_le2 0 a b (hP_le2 a ha) (hP_le2 b hb) heq) w
    rcases hq₀_prime.dvd_or_dvd hdvd with h12 | h3
    · exact (hq₀_prime.dvd_or_dvd h12).elim (hnotX _) (hnotX _)
    · exact hP_not_BL m h3
  let G_ex : MvPolynomial (InitialVertex 4) K :=
    (∏ m : Fin 5, lowerA4 (polyFn Q) m) * (∏ m : Fin 5, lowerB4 (polyFn Q) m) * rename (upperInitMap j) B''
  have hq_not_Gex : ¬ q₀ ∣ G_ex := by
    intro hdvd
    rcases hq₀_prime.dvd_or_dvd hdvd with h12 | h3
    · rcases hq₀_prime.dvd_or_dvd h12 with hA | hB
      · obtain ⟨m, _, hm⟩ := (hq₀_prime.dvd_finsetProd_iff _).mp hA
        exact hq₀_not_Am m hm
      · obtain ⟨m, _, hm⟩ := (hq₀_prime.dvd_finsetProd_iff _).mp hB
        exact hq₀_not_Bm m hm
    · exact hq₀_not_B''Uj h3
  have hAU0_van : ∀ a : InitialData 4 K, eval a q₀ = 0 → eval a G_ex ≠ 0 →
      eval (upperProf Q a 0) (topASub Q) = 0 := by
    intro a haq haG
    rw [map_mul, map_mul, map_prod, map_prod] at haG
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn Q) m) ≠ 0 := fun m ↦
      Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul haG)) m (Finset.mem_univ m)
    have haB : ∀ m : Fin 5, eval a (lowerB4 (polyFn Q) m) ≠ 0 := fun m ↦
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul haG)) m (Finset.mem_univ m)
    have haB''j : eval a (rename (upperInitMap j) B'') ≠ 0 := right_ne_zero_of_mul haG
    have hzm_ne (m : Fin 5) : lowerZ Q id a m ≠ 0 := by
      rw [lowerZ_id_eq hMA]
      have h1 := haA m; have h2 := haB m
      rw [lowerA4_eq_rename_topASub hMA, eval_rename] at h1
      rw [lowerB4_eq_rename_topBSub hMA, eval_rename] at h2
      exact div_ne_zero (neg_ne_zero.mpr h2) h1
    have hBU0 : eval (upperProf Q a 0) (topBSub Q) = 0 := by
      rw [hBeq, hBhat_eq, map_mul, map_mul, map_mul, map_mul]
      have hB''0 : eval (upperProf Q a 0) B'' = 0 := by
        rw [← eval_rename_upperInitMap Q a 0 hB''_le2]
        obtain ⟨H, hH⟩ := hP_dvd_B''
        rw [hH, map_mul, map_mul, haq, zero_mul]
      rw [hB''0, mul_zero, mul_zero]
    have hBUj_ne : eval (upperProf Q a j) (topBSub Q) ≠ 0 := by
      rw [hBeq, hBhat_eq, map_mul, map_mul, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X,
        ← eval_rename_upperInitMap Q a j hB''_le2]
      have hw3_ne (q : Fin 4) : upperProf Q a j (w3Sub q) ≠ 0 := by
        obtain ⟨m, hmj, hmup⟩ : ∃ m : Fin 5, m ≠ j ∧ upSlot j m = w3Sub q :=
          (show ∀ (k : Fin 5) (i : Fin 4), ∃ m : Fin 5, m ≠ k ∧ upSlot k m = w3Sub i by decide) j q
        rw [← hmup, upperProf_upSlot Q a hmj]; exact hzm_ne m
      exact mul_ne_zero (mul_ne_zero (hw3_ne 0) (hw3_ne 3)) (mul_ne_zero (mul_ne_zero (hw3_ne 1) (hw3_ne 2)) haB''j)
    have hcross := cross_upperProf h.cand a 0 j haA
    rw [hBU0, zero_mul] at hcross
    exact (mul_eq_zero.mp hcross.symm).resolve_left hBUj_ne
  exact false_of_sweep_upper0_on_le2_factor h hBeq hBhat_ne hnot0 hnot3 hBhat_s1
    hP_irr (hP_dvd_B''.trans ⟨X (w3Sub 1) * X (w3Sub 2), by rw [hBhat_eq, mul_comm]⟩)
    hP_le2 hP_wLow hP_not_BL hq_not_Gex hAU0_van
    (hP_choice.imp id fun ⟨heq, hdvd⟩ ↦
      ⟨heq, hdvd.trans ⟨X (w3Sub 1) * X (w3Sub 2), by rw [hBhat_eq, mul_comm]⟩⟩)

end TopB0Part1b

end
end IntegrableSystems.BHCC.GlobalO1Branch2W2


