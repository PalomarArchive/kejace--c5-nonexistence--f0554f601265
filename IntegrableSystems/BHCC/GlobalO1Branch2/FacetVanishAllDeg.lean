module

public import IntegrableSystems.BHCC.GlobalO1Branch2.FacetExcludeAllDeg

/-!
# All-degree Off-Facet Vanishing, `x₀`-Proportionality & Minimal-Order `crossPoly4` Engine (`d ≤ 16`)

This module establishes:
1. **All-degree `x₀`-Differentiation Proportionality (`allDeg_x0_deriv_proportional`):**
   Generalizes `Quadric/SplitLayer.lean`'s `linear_X0_cancel` to arbitrary total degree `d ≤ 16`.
2. **All-degree Shift Dominance for `m₀ = 0, N = {1, 2, 3}` (`clearedGradX_off_eq_zero_of_m0_zero_N123`,
   `clearedGradY_sing0_ne_zero_of_m0_zero_N123`, `wronskian0_ne_zero_of_m0_zero_N123`).**
3. **All-degree Minimal-Order Multilinear `crossPoly4` Engine (`SubZero`, `homog4_subZero_linearize`,
   `crossPoly4_subZero_eq`):**
   A purely polynomial (zero `PowerSeries`!) minimal-order coefficient extractor on `crossPoly4 = 0`.
4. **All-degree Global Off-Facet Vanishing (`eval_off_arbitrary_eq_zero_of_m0_zero_N123` and
   `eval_off_arbitrary_eq_zero_of_m0_three_N012`):**
   Proves by a clean 1-line adjacent-face induction (`upper_n - upper_{n+1}` on `n ∈ {1, 2, 3}`) that
   for EVERY `x` with `α(midTriple x) ≠ 0` and EVERY arbitrary assignment `u : Vertex 4 → K` agreeing
   with `splitProfX P x` on `{v : v 0 = true}`, **`eval u P = 0` IDENTICALLY** (and symmetrically for
   `m₀ = 3, N = {0, 1, 2}` via `revDirPoly`)!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1

/-! ## 1. All-degree `x₀`-differentiation proportionality (`d ≤ 16`) -/

section X0Proportionality

variable {K : Type*} [Field K]

private theorem degreeOf_pderiv_le_one {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (S v : Vertex 4) :
    (pderiv S P).degreeOf v ≤ 1 := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hmP : m + Finsupp.single S 1 ∈ P.support := by
    rw [mem_support_iff] at hm ⊢
    rw [coeff_pderiv] at hm
    exact left_ne_zero_of_mul hm
  have hleP := (monomial_le_degreeOf v hmP).trans (hMA v)
  have hle_m : m v ≤ (m + Finsupp.single S 1 : Vertex 4 →₀ ℕ) v := by simp
  exact hle_m.trans hleP

private theorem eval_pderiv_splitProfX_linear_x0 {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (S : Vertex 4) (x : Fin 4 → K) (t : K) :
    eval (splitProfX P (update x 0 t)) (pderiv S P) =
      eval (splitProfX P (update x 0 0)) (pderiv S P) +
        t * eval (splitProfX P (update x 0 0)) (pderiv bot4V (pderiv S P)) := by
  have hdeg := degreeOf_pderiv_le_one hMA S bot4V
  have hmid (a : K) : midTriple (update x 0 a) = midTriple x := by funext i; fin_cases i <;> rfl
  have hx4 (a : K) : x4Val P (update x 0 a) = x4Val P x := by simp [x4Val, hmid]
  have hwbot : weightFin5 bot4V = 0 := by decide
  have hprof : splitProfX P (update x 0 t) = update (splitProfX P (update x 0 0)) bot4V t := by
    funext v
    rw [splitProfX_eq_weightFin5]
    by_cases hv : v = bot4V
    · subst hv; simp [hwbot]
    · rw [update_of_ne hv, splitProfX_eq_weightFin5]
      have hne0 : weightFin5 v ≠ 0 := by
        intro h0
        have hw0 : weight v = 0 := congrArg Fin.val h0
        exact hv (by revert v hw0; decide)
      generalize hk : weightFin5 v = k at hne0
      fin_cases k
      · exact absurd rfl hne0
      · dsimp only at hk ⊢; rw [hk]; rfl
      · dsimp only at hk ⊢; rw [hk]; rfl
      · dsimp only at hk ⊢; rw [hk]; rfl
      · dsimp only at hk ⊢; rw [hk]; simp [hx4]
  rw [hprof]
  have h1 := eval_update_of_degreeOf_le_one hdeg (splitProfX P (update x 0 0)) t
  have hupd0 : update (splitProfX P (update x 0 0)) bot4V 0 = splitProfX P (update x 0 0) := by
    funext v
    by_cases hv : v = bot4V
    · subst hv; simp [splitProfX_eq_weightFin5, hwbot]
    · simp [hv]
  rw [hupd0] at h1
  linear_combination h1

/-- **All-degree `x₀`-Differentiation Proportionality Theorem (`d ≤ 16`)**:
for ANY multiaffine `Consistent5 (polyFn P)` polynomial of arbitrary degree `d ≤ 16` over an
infinite field `K` with `allDegDisc P = 0` and split-regular `x`, for every `n : Fin 4` with
`G_{lagW3 n}(Y) ≠ 0` and every `v` with `v n = false` (putting `S = update v n true`):
`α(x₁,x₂,x₃) * G_v(Y) = G_{lagW3 n}(Y) * H_{0000, S}(X|_{x₀=0})` AND
`α(x₁,x₂,x₃) * G_S(X) = H_{0000, S}(X|_{x₀=0}) * A₀(x)`! -/
theorem allDeg_x0_deriv_proportional [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K} (hreg : IsSplitRegular P x)
    (v : Vertex 4) (n : Fin 4) (hvn : v n = false)
    (hlag : eval (splitProfY P x) (pderiv (lagW3 n) P) ≠ 0) :
    let S := update v n true
    eval (midTriple x) (allDegAlpha P) * eval (splitProfY P x) (pderiv v P) =
      eval (splitProfY P x) (pderiv (lagW3 n) P) *
        eval (splitProfX P (update x 0 0)) (pderiv bot4V (pderiv S P)) ∧
    eval (midTriple x) (allDegAlpha P) * eval (splitProfX P x) (pderiv S P) =
      eval (splitProfX P (update x 0 0)) (pderiv bot4V (pderiv S P)) * eval x (allDegA P) := by
  classical
  intro S
  have hmid (a : K) : midTriple (update x 0 a) = midTriple x := by funext i; fin_cases i <;> rfl
  have hsh (a : K) : shift4Val P (update x 0 a) = shift4Val P x := by
    funext i; fin_cases i <;> simp [shift4Val, x4Val, hmid]
  have hprofY (a : K) : splitProfY P (update x 0 a) = splitProfY P x := by
    rw [splitProfY_eq_splitProfX_shift, splitProfY_eq_splitProfX_shift, hsh]
  have hA0_eval (a : K) : eval (update x 0 a) (allDegA P) =
      eval (midTriple x) (allDegAlpha P) * a + eval (midTriple x) (allDegGamma P) := by
    have hm : (update x 0 a ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by
      funext i; fin_cases i <;> rfl
    simp [allDegA, eval_rename, hm]
  let α0 := eval (midTriple x) (allDegAlpha P)
  let γ0 := eval (midTriple x) (allDegGamma P)
  have hα0 : α0 ≠ 0 := hreg.1
  let bad : Finset K := {-γ0 / α0}
  obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset bad
  obtain ⟨t₂, ht₂⟩ := Infinite.exists_notMem_finset (insert t₁ bad)
  have htne : t₁ ≠ t₂ := fun h ↦ ht₂ (by simp [h])
  have hA0_ne (t : K) (ht : t ∉ bad) : eval (update x 0 t) (allDegA P) ≠ 0 := by
    rw [hA0_eval]
    intro h0
    apply ht
    simp only [bad, Finset.mem_singleton]
    field_simp [hα0]
    linear_combination h0
  have hsr (t : K) (ht : t ∉ bad) : IsSplitRegular P (update x 0 t) :=
    ⟨by rw [hmid]; exact hreg.1, by rw [hsh]; exact hreg.2.1, hA0_ne t ht, by rw [hsh]; exact hreg.2.2.2⟩
  have hm1 := allDeg_mixed_first_jet_split hMA hc hΔ (hsr t₁ ht₁) v n hvn
  have hm2 := allDeg_mixed_first_jet_split hMA hc hΔ
    (hsr t₂ (fun h ↦ ht₂ (Finset.mem_insert_of_mem h))) v n hvn
  rw [hA0_eval, hprofY, eval_pderiv_splitProfX_linear_x0 hMA S x t₁] at hm1
  rw [hA0_eval, hprofY, eval_pderiv_splitProfX_linear_x0 hMA S x t₂] at hm2
  have hdiff : (t₁ - t₂) *
      (α0 * eval (splitProfY P x) (pderiv v P) -
        eval (splitProfY P x) (pderiv (lagW3 n) P) *
          eval (splitProfX P (update x 0 0)) (pderiv bot4V (pderiv S P))) = 0 := by
    linear_combination hm1 - hm2
  have h1 : α0 * eval (splitProfY P x) (pderiv v P) =
      eval (splitProfY P x) (pderiv (lagW3 n) P) *
        eval (splitProfX P (update x 0 0)) (pderiv bot4V (pderiv S P)) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr htne))
  refine ⟨h1, ?_⟩
  have hmx := allDeg_mixed_first_jet_split hMA hc hΔ hreg v n hvn
  have hmul : eval (splitProfY P x) (pderiv (lagW3 n) P) *
      (α0 * eval (splitProfX P x) (pderiv S P) -
        eval (splitProfX P (update x 0 0)) (pderiv bot4V (pderiv S P)) * eval x (allDegA P)) = 0 := by
    linear_combination -α0 * hmx + eval x (allDegA P) * h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hlag)

end X0Proportionality

/-! ## 2. `m₀ = 0, N = {1, 2, 3}`: Off-facet `G_X = 0` & Shift Dominance (`W₀ ≠ 0`) -/

section M0ZeroDominance

variable {K : Type*} [Field K]

theorem clearedGradX_off_eq_zero_of_m0_zero_N123 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hreg : splitRegPoly P ≠ 0)
    (hfac : ∀ v : Vertex 4, v 0 = false → clearedGradY P v = 0)
    (hN123 : ∀ n : Fin 4, n ≠ 0 → clearedGradY P (lagW3 n) ≠ 0) :
    ∀ v : Vertex 4, v 0 = false → clearedGradX P v = 0 := by
  intro v hv0
  by_cases hvbot : v = bot4V
  · subst hvbot
    exact (clearedGradX_eq_zero_iff_eval_split hreg bot4V).mpr
      fun x hx ↦ eval_pderiv_bot4V_splitProfX_eq_zero hMA hx.1
  · have hex : ∃ n : Fin 4, n ≠ 0 ∧ v n = true := by
      by_contra hall; push Not at hall
      apply hvbot
      funext i
      by_cases hi : i = 0
      · subst hi; exact hv0
      · cases hvi : v i
        · rfl
        · exact absurd hvi (hall i hi)
    obtain ⟨n, hn0, hvn⟩ := hex
    let u := update v n false
    have hun : u n = false := by simp [u]
    have hu0 : u 0 = false := by simp [u, Ne.symm hn0, hv0]
    have hupd : update u n true = v := by
      funext i; by_cases hi : i = n
      · subst hi; simp [u, hvn]
      · simp [u, hi]
    have huY : clearedGradY P u = 0 := hfac u hu0
    have hprod0 : clearedGradY P (lagW3 n) * clearedGradX P v = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hreg fun x hx ↦ ?_
      have hsr := (eval_splitRegPoly_ne_zero_iff P x).mp hx
      have hmix := allDeg_mixed_first_jet_split hMA hc hΔ hsr u n hun
      rw [hupd] at hmix
      have hGuY : eval (splitProfY P x) (pderiv u P) = 0 :=
        (clearedGradY_eq_zero_iff_eval_split hreg u).mp huY x hsr
      rw [hGuY, mul_zero] at hmix
      rw [map_mul, eval_clearedGradY P (lagW3 n) x hsr.1 hsr.2.1,
        eval_clearedGradX P v x hsr.1]
      linear_combination
        -(eval (midTriple x) (allDegAlpha P) ^ (rename Fin.succ (clearedGradX P (lagW3 n))).totalDegree *
          eval (midTriple (shift4Val P x)) (allDegAlpha P) ^ (allDegLayerGrad P (lagW3 n)).totalDegree *
          eval (midTriple x) (allDegAlpha P) ^ (allDegLayerGrad P v).totalDegree) * hmix
    exact (mul_eq_zero.mp hprod0).resolve_left (hN123 n hn0)

theorem clearedGradY_sing0_ne_zero_of_m0_zero_N123 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hreg : splitRegPoly P ≠ 0)
    (hN123 : ∀ n : Fin 4, n ≠ 0 → clearedGradY P (lagW3 n) ≠ 0) :
    clearedGradY P (singV 0) ≠ 0 := by
  intro hsing0
  have hstep (u : Vertex 4) (n : Fin 4) (hun : u n = false) (hn0 : n ≠ 0)
      (huY : clearedGradY P u = 0) :
      clearedGradY P (update u n true) = 0 := by
    have hprod0 : clearedGradY P (lagW3 n) * clearedGradX P (update u n true) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hreg fun x hx ↦ ?_
      have hsr := (eval_splitRegPoly_ne_zero_iff P x).mp hx
      have hmix := allDeg_mixed_first_jet_split hMA hc hΔ hsr u n hun
      have hGuY : eval (splitProfY P x) (pderiv u P) = 0 :=
        (clearedGradY_eq_zero_iff_eval_split hreg u).mp huY x hsr
      rw [hGuY, mul_zero] at hmix
      rw [map_mul, eval_clearedGradY P (lagW3 n) x hsr.1 hsr.2.1,
        eval_clearedGradX P (update u n true) x hsr.1]
      linear_combination
        -(eval (midTriple x) (allDegAlpha P) ^ (rename Fin.succ (clearedGradX P (lagW3 n))).totalDegree *
          eval (midTriple (shift4Val P x)) (allDegAlpha P) ^ (allDegLayerGrad P (lagW3 n)).totalDegree *
          eval (midTriple x) (allDegAlpha P) ^ (allDegLayerGrad P (update u n true)).totalDegree) * hmix
    exact clearedGradY_eq_zero_of_clearedGradX_eq_zero
      ((mul_eq_zero.mp hprod0).resolve_left (hN123 n hn0))
  have h1100 : clearedGradY P (update (singV 0) 1 true) = 0 :=
    hstep (singV 0) 1 (by decide) (by decide) hsing0
  have h1110 : clearedGradY P (update (update (singV 0) 1 true) 2 true) = 0 :=
    hstep (update (singV 0) 1 true) 2 (by decide) (by decide) h1100
  have heq : update (update (singV 0) 1 true) 2 true = lagW3 3 := by decide
  rw [heq] at h1110
  exact hN123 3 (by decide) h1110

theorem wronskian0_ne_zero_of_m0_zero_N123 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hreg : splitRegPoly P ≠ 0)
    (hfac : ∀ v : Vertex 4, v 0 = false → clearedGradY P v = 0)
    (hN123 : ∀ n : Fin 4, n ≠ 0 → clearedGradY P (lagW3 n) ≠ 0) :
    allDegAlpha P * pderiv 0 (allDegBeta P) - allDegBeta P * pderiv 0 (allDegAlpha P) ≠ 0 := by
  have hsing_ne := clearedGradY_sing0_ne_zero_of_m0_zero_N123 hMA hc hΔ hreg hN123
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hreg hsing_ne)
  rw [map_mul, mul_ne_zero_iff] at hx
  have hsr := (eval_splitRegPoly_ne_zero_iff P x).mp hx.1
  have hGsing_ne : eval (splitProfY P x) (pderiv (singV 0) P) ≠ 0 := by
    have h1 := hx.2
    rw [eval_clearedGradY P (singV 0) x hsr.1 hsr.2.1] at h1
    exact right_ne_zero_of_mul h1
  let y : Fin 5 → K := ![x 1, x 2, x 3, x4Val P x, x5Val P x]
  have hy_mid : (y ∘ midToFin5) = midTriple (shift4Val P x) := by funext i; fin_cases i <;> rfl
  have hpdF_eq : eval y (pderiv (midToFin5 0) (layerPoly P)) =
      eval (splitProfY P x) (pderiv (singV 0) P) := by
    rw [pderiv_midToFin5_layerPoly, map_sum, Finset.sum_eq_single (singV 0)]
    · rw [eval_allDegLayerGrad, ← splitProfY_eq_weightFin5]
    · intro v hv hne
      have hv0 : v 0 = false := by
        have hwt : weightFin5 v = midToFin5 0 := (Finset.mem_filter.mp hv).2
        revert v hwt hne; decide
      rw [eval_allDegLayerGrad, ← splitProfY_eq_weightFin5]
      exact (clearedGradY_eq_zero_iff_eval_split hreg v).mp (hfac v hv0) x hsr
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩) hnot
  have hpd_ren (G : MvPolynomial (Fin 3) K) :
      pderiv (midToFin5 0) (rename midToFin5 G) = rename midToFin5 (pderiv 0 G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j ih =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
      have hinj : Function.Injective midToFin5 := fun a b h ↦ by
        fin_cases a <;> fin_cases b <;> simp [midToFin5] at h ⊢
      by_cases hj : j = 0
      · subst hj; simp
      · have hne : midToFin5 j ≠ midToFin5 0 := fun h ↦ hj (hinj h)
        simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hne]
  have hne0 : (0 : Fin 5) ≠ midToFin5 0 := by decide
  have hne4 : (4 : Fin 5) ≠ midToFin5 0 := by decide
  have hpd_exp :
      eval y (pderiv (midToFin5 0) (layerPoly P)) =
        eval (midTriple (shift4Val P x)) (pderiv 0 (allDegAlpha P)) * x 1 * x5Val P x +
        eval (midTriple (shift4Val P x)) (pderiv 0 (allDegBeta P)) * x 1 +
        eval (midTriple (shift4Val P x)) (pderiv 0 (allDegGamma P)) * x5Val P x +
        eval (midTriple (shift4Val P x)) (pderiv 0 (allDegDelta P)) := by
    rw [layerPoly_eq_allDegDecomp hMA]
    simp only [map_add, Derivation.leibniz, hpd_ren, pderiv_X, Pi.single_eq_of_ne hne0,
      Pi.single_eq_of_ne hne4, smul_eq_mul, mul_zero, zero_add, map_mul, eval_rename,
      eval_X, hy_mid]
    have hy0 : y 0 = x 1 := rfl
    have hy4 : y 4 = x5Val P x := rfl
    rw [hy0, hy4]; ring
  have hdisc_d :
      eval (midTriple (shift4Val P x)) (pderiv 0 (allDegAlpha P)) *
          eval (midTriple (shift4Val P x)) (allDegDelta P) +
        eval (midTriple (shift4Val P x)) (allDegAlpha P) *
          eval (midTriple (shift4Val P x)) (pderiv 0 (allDegDelta P)) -
        (eval (midTriple (shift4Val P x)) (pderiv 0 (allDegBeta P)) *
          eval (midTriple (shift4Val P x)) (allDegGamma P) +
        eval (midTriple (shift4Val P x)) (allDegBeta P) *
          eval (midTriple (shift4Val P x)) (pderiv 0 (allDegGamma P))) = 0 := by
    have h0 := congrArg (MvPolynomial.eval (midTriple (shift4Val P x)) ∘ pderiv 0) hΔ
    simp only [Function.comp_apply, allDegDisc, map_sub, Derivation.leibniz, smul_eq_mul,
      map_add, map_mul, map_zero] at h0
    linear_combination h0
  have hdisc1 :
      eval (midTriple (shift4Val P x)) (allDegAlpha P) *
          eval (midTriple (shift4Val P x)) (allDegDelta P) -
        eval (midTriple (shift4Val P x)) (allDegBeta P) *
          eval (midTriple (shift4Val P x)) (allDegGamma P) = 0 := by
    have h0 := congrArg (MvPolynomial.eval (midTriple (shift4Val P x))) hΔ
    simpa [allDegDisc] using h0
  have hα1 : eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0 := hsr.2.1
  have hx5 : eval (midTriple (shift4Val P x)) (allDegAlpha P) * x5Val P x +
      eval (midTriple (shift4Val P x)) (allDegBeta P) = 0 := by
    unfold x5Val x4Val; field_simp [hα1]; ring
  intro hW0
  have hW0x := congrArg (MvPolynomial.eval (midTriple (shift4Val P x))) hW0
  simp only [map_sub, map_mul, map_zero] at hW0x
  have hzero : eval (midTriple (shift4Val P x)) (allDegAlpha P) ^ 2 *
      eval y (pderiv (midToFin5 0) (layerPoly P)) = 0 := by
    rw [hpd_exp]
    linear_combination
      (eval (midTriple (shift4Val P x)) (allDegAlpha P) * x 1 +
        eval (midTriple (shift4Val P x)) (allDegGamma P)) * hW0x +
      eval (midTriple (shift4Val P x)) (allDegAlpha P) * hdisc_d +
      eval (midTriple (shift4Val P x)) (allDegAlpha P) *
        (eval (midTriple (shift4Val P x)) (pderiv 0 (allDegAlpha P)) * x 1 +
          eval (midTriple (shift4Val P x)) (pderiv 0 (allDegGamma P))) * hx5 -
      eval (midTriple (shift4Val P x)) (pderiv 0 (allDegAlpha P)) * hdisc1
  rw [hpdF_eq] at hzero
  exact hGsing_ne ((mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hα1))

end M0ZeroDominance

/-! ## 3. Minimal-Order `SubZero` Polynomial Engine on `homog4` & `crossPoly4` -/

section SubZeroEngine

variable {K : Type*} [Field K]

/-- A polynomial `p : MvPolynomial σ K` is `SubZero m₀` if every monomial strictly below `m₀`
(in the pointwise `Finsupp` order `m ≤ m₀ ∧ m ≠ m₀`) has coefficient zero! -/
def SubZero {σ : Type*} (m₀ : σ →₀ ℕ) (p : MvPolynomial σ K) : Prop :=
  ∀ m : σ →₀ ℕ, m ≤ m₀ → m ≠ m₀ → p.coeff m = 0

theorem subZero_zero {σ : Type*} (m₀ : σ →₀ ℕ) : SubZero m₀ (0 : MvPolynomial σ K) :=
  fun _ _ _ ↦ rfl

private theorem coeff_add_eq {σ : Type*} (p q : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m :=
  (MvPolynomial.lcoeff K m).map_add p q

theorem subZero_add {σ : Type*} {m₀ : σ →₀ ℕ} {p q : MvPolynomial σ K}
    (hp : SubZero m₀ p) (hq : SubZero m₀ q) : SubZero m₀ (p + q) :=
  fun m hm hne ↦ by rw [coeff_add_eq, hp m hm hne, hq m hm hne, add_zero]

theorem subZero_neg {σ : Type*} {m₀ : σ →₀ ℕ} {p : MvPolynomial σ K}
    (hp : SubZero m₀ p) : SubZero m₀ (-p) :=
  fun m hm hne ↦ by rw [coeff_neg, hp m hm hne, neg_zero]

theorem subZero_sub {σ : Type*} {m₀ : σ →₀ ℕ} {p q : MvPolynomial σ K}
    (hp : SubZero m₀ p) (hq : SubZero m₀ q) : SubZero m₀ (p - q) :=
  fun m hm hne ↦ by rw [coeff_sub, hp m hm hne, hq m hm hne, sub_zero]

theorem subZero_mul {σ : Type*} {m₀ : σ →₀ ℕ} {p : MvPolynomial σ K}
    (hp : SubZero m₀ p) (q : MvPolynomial σ K) : SubZero m₀ (p * q) := by
  classical
  intro m hm hne
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
  have hx1_le : x.1 ≤ m := by rw [← hsum]; exact le_self_add
  have hx1_ne : x.1 ≠ m₀ := fun h ↦ hne (le_antisymm hm (h ▸ hx1_le))
  rw [hp x.1 (hx1_le.trans hm) hx1_ne, zero_mul]

theorem coeff_mul_of_subZero {σ : Type*} {m₀ : σ →₀ ℕ} {p : MvPolynomial σ K}
    (hp : SubZero m₀ p) (q : MvPolynomial σ K) :
    (p * q).coeff m₀ = p.coeff m₀ * q.coeff 0 := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (m₀, 0)]
  · intro x hx hne
    have hsum : x.1 + x.2 = m₀ := Finset.mem_antidiagonal.mp hx
    have hx1_le : x.1 ≤ m₀ := by rw [← hsum]; exact le_self_add
    have hx1_ne : x.1 ≠ m₀ := by
      intro h1
      apply hne
      have h2 : x.2 = 0 := by
        ext v
        have hv := congrArg (fun f : σ →₀ ℕ ↦ f v) hsum
        simp [h1] at hv
        exact hv
      exact Prod.ext h1 h2
    rw [hp x.1 hx1_le hx1_ne, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (add_zero m₀)) hnot

/-- Constant coefficient equals evaluation at `0`. -/
private theorem coeff_zero_eq_eval_zero {σ : Type*} (p : MvPolynomial σ K) :
    p.coeff 0 = MvPolynomial.eval 0 p := by
  rw [eval_zero, constantCoeff_eq]

private theorem map_sum_eq_sum_of_pointwise {ι A B : Type*} [Fintype ι] [AddCommMonoid A]
    [AddCommMonoid B] {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (φ : F) (f : ι → A) (g : ι → B) (h : ∀ i : ι, φ (f i) = g i) :
    φ (∑ i : ι, f i) = ∑ i : ι, g i := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ h i

private theorem sum_sub_eq_mul_sum_sub {ι R : Type*} [Fintype ι] [CommRing R]
    (f₁ f₂ g₁ g₂ : ι → R) (r : R)
    (h : ∀ i : ι, f₁ i - f₂ i = r * (g₁ i - g₂ i)) :
    (∑ i : ι, f₁ i) - (∑ i : ι, f₂ i) = r * ((∑ i : ι, g₁ i) - (∑ i : ι, g₂ i)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ h i

/-- Applying a `K`-algebra hom commutes with `homog4`. -/
theorem map_homog4 {A B : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (Q : (Vertex 4 → K) → K) (n d : Vertex 4 → A) :
    φ (homog4 Q n d) = homog4 Q (fun v ↦ φ (n v)) (fun v ↦ φ (d v)) := by
  unfold homog4
  refine map_sum_eq_sum_of_pointwise φ _ _ fun S ↦ ?_
  simp only [map_mul, map_prod, map_sub, AlgHom.commutes]

/-- `homog4 (polyFn P) X 1 = P` for multiaffine `P` over an infinite field `K`. -/
theorem homog4_polyFn_X [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    homog4 (polyFn P) (X : Vertex 4 → MvPolynomial (Vertex 4) K) 1 = P := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_homog4]
  have h1 : (fun v : Vertex 4 ↦ MvPolynomial.eval x ((1 : Vertex 4 → MvPolynomial (Vertex 4) K) v)) = 1 := by
    ext v; simp
  have hX : (fun v : Vertex 4 ↦ MvPolynomial.eval x (X v : MvPolynomial (Vertex 4) K)) = x := by
    ext v; simp
  rw [h1, hX]
  exact homog4_one (multiAffine4_polyFn hMA) x

/-- `homog4 (polyFn P) f 1 = aeval f P` in any commutative `K`-algebra `A` when `P` is multiaffine! -/
theorem homog4_polyFn_one [Infinite K] {A : Type*} [CommRing A] [Algebra K A]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (f : Vertex 4 → A) :
    homog4 (polyFn P) f 1 = aeval f P := by
  have h := congrArg (aeval f) (homog4_polyFn_X hMA)
  rw [map_homog4] at h
  have hf : (fun v : Vertex 4 ↦ aeval f (X v : MvPolynomial (Vertex 4) K)) = f := by ext v; simp
  have h1 : (fun v : Vertex 4 ↦ aeval f ((1 : Vertex 4 → MvPolynomial (Vertex 4) K) v)) = 1 := by ext v; simp
  rw [hf, h1] at h
  exact h

/-- Finite difference of `homog4` in coordinate `a`, packaged as an opaque definition so
unification never unfolds `homog4`'s `2^16`-term sum. -/
def homog4Diff {σ : Type} (Q : (Vertex 4 → K) → K)
    (n d : Vertex 4 → MvPolynomial σ K) (a : Vertex 4) : MvPolynomial σ K :=
  homog4 Q (update n a 1) (update d a 1) - homog4 Q (update n a 0) (update d a 1)

private theorem homog_update_add_gen {β R : Type*} [Fintype β] [DecidableEq β] [CommRing R]
    (c : Finset β → R) (n d : β → R) (a : β) (r : R) :
    (∑ S : Finset β, c S * ((∏ v ∈ S, update n a (n a + r) v) * ∏ v ∈ Sᶜ, (d v - update n a (n a + r) v))) -
    (∑ S : Finset β, c S * ((∏ v ∈ S, n v) * ∏ v ∈ Sᶜ, (d v - n v))) =
    r * ((∑ S : Finset β, c S * ((∏ v ∈ S, update n a 1 v) * ∏ v ∈ Sᶜ, (update d a 1 v - update n a 1 v))) -
         (∑ S : Finset β, c S * ((∏ v ∈ S, update n a 0 v) * ∏ v ∈ Sᶜ, (update d a 1 v - update n a 0 v)))) := by
  refine sum_sub_eq_mul_sum_sub _ _ _ _ r fun S ↦ ?_
  have key (p q : R) :
      (∏ v ∈ S, update n a q v) * ∏ v ∈ Sᶜ, (update d a p v - update n a q v) =
        (if a ∈ S then q else p - q) *
          ((∏ v ∈ S.erase a, n v) * ∏ v ∈ Sᶜ.erase a, (d v - n v)) := by
    have hsub : (fun v ↦ update d a p v - update n a q v) = update (fun v ↦ d v - n v) a (p - q) := by
      ext v; by_cases hv : v = a
      · subst hv; simp
      · simp [update_of_ne hv]
    rw [show (∏ v ∈ Sᶜ, (update d a p v - update n a q v)) =
        ∏ v ∈ Sᶜ, update (fun v ↦ d v - n v) a (p - q) v from by rw [hsub]]
    by_cases ha : a ∈ S
    · have ha' : a ∉ Sᶜ := by simpa using ha
      rw [Finset.prod_update_of_mem ha, Finset.prod_update_of_notMem ha',
        Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem ha']
      simp only [ha, ↓reduceIte]; ring
    · have ha' : a ∈ Sᶜ := by simpa using ha
      rw [Finset.prod_update_of_notMem ha, Finset.prod_update_of_mem ha',
        Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem ha]
      simp only [ha, ↓reduceIte]; ring
  have h1 : update d a (d a) = d := update_eq_self a d
  have h2 : update n a (n a) = n := update_eq_self a n
  have hL1 := key (d a) (n a + r)
  have hL2 := key (d a) (n a)
  rw [h1] at hL1 hL2
  rw [h2] at hL2
  rw [hL1, hL2, key 1 1, key 1 0]
  split_ifs <;> ring

private theorem alg_eq_mvPoly {σ : Type}
    (H : (Vertex 4 → MvPolynomial σ K) → (Vertex 4 → MvPolynomial σ K) → MvPolynomial σ K)
    (n d : Vertex 4 → MvPolynomial σ K) (a : Vertex 4) (r : MvPolynomial σ K)
    (h : (fun (A : Type _) [CommRing A]
            (H' : (Vertex 4 → A) → (Vertex 4 → A) → A)
            (n' d' : Vertex 4 → A) (a' : Vertex 4) (r' : A) ↦
            H' (update n' a' (n' a' + r')) d' - H' n' d' =
              r' * (H' (update n' a' 1) (update d' a' 1) - H' (update n' a' 0) (update d' a' 1)))
          (MvPolynomial σ K) H n d a r) :
    H (update n a (n a + r)) d - H n d =
      r * (H (update n a 1) (update d a 1) - H (update n a 0) (update d a 1)) := h

private theorem homog4_update_add_alg {A : Type*} [CommRing A] [Algebra K A]
    (Q : (Vertex 4 → K) → K) (n d : Vertex 4 → A) (a : Vertex 4) (r : A) :
    homog4 Q (update n a (n a + r)) d - homog4 Q n d =
      r * (homog4 Q (update n a 1) (update d a 1) - homog4 Q (update n a 0) (update d a 1)) :=
  homog_update_add_gen (fun S ↦ algebraMap K A (Q (boolVec4 S))) n d a r

/-- Adding `r` to coordinate `a` of `n` in `homog4` shifts by `r` times the finite difference in `a`. -/
theorem homog4_update_add {σ : Type} (Q : (Vertex 4 → K) → K)
    (n d : Vertex 4 → MvPolynomial σ K) (a : Vertex 4) (r : MvPolynomial σ K) :
    homog4 Q (update n a (n a + r)) d - homog4 Q n d = r * homog4Diff Q n d a :=
  alg_eq_mvPoly (homog4 Q) n d a r (homog4_update_add_alg Q n d a r)

private theorem eval_pderiv_eq_update_sub {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (a : Vertex 4) (f₀ : Vertex 4 → K) :
    eval (update f₀ a 1) P - eval (update f₀ a 0) P = eval f₀ (pderiv a P) := by
  have h1 := eval_update_of_degreeOf_le_one (hMA a) f₀ 1
  have h0 := eval_update_of_degreeOf_le_one (hMA a) f₀ 0
  linear_combination h1 - h0

private theorem homog4_subZero_step_coeff0 [Infinite K] {σ : Type}
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (nT d f : Vertex 4 → MvPolynomial σ K) (a : Vertex 4)
    (hnT0 : ∀ w : Vertex 4, MvPolynomial.eval 0 (nT w) = MvPolynomial.eval 0 (d w) * MvPolynomial.eval 0 (f w)) :
    (homog4Diff (polyFn P) nT d a).coeff 0 =
      (∏ w ∈ Finset.univ.erase a, (d w).coeff 0) *
        eval (fun w ↦ (f w).coeff 0) (pderiv a P) := by
  unfold homog4Diff
  rw [coeff_zero_eq_eval_zero, map_sub, eval_homog4, eval_homog4]
  let f₀ : Vertex 4 → K := fun w ↦ (f w).coeff 0
  have hprod : ∏ v : Vertex 4, MvPolynomial.eval 0 (update d a 1 v) =
      ∏ w ∈ Finset.univ.erase a, MvPolynomial.eval 0 (d w) := by
    have h1 : ∏ v : Vertex 4, MvPolynomial.eval 0 (update d a 1 v) =
        ∏ v : Vertex 4, update (fun w ↦ MvPolynomial.eval 0 (d w)) a 1 v := by
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hv : v = a
      · subst hv; simp
      · simp [hv]
    rw [h1, Finset.prod_update_of_mem (Finset.mem_univ a), one_mul, Finset.sdiff_singleton_eq_erase]
  have heq (c : K) (hc : MvPolynomial.eval 0 (C c : MvPolynomial σ K) = c) :
      homog4 (polyFn P) (fun v ↦ MvPolynomial.eval 0 (update nT a (C c) v))
        (fun v ↦ MvPolynomial.eval 0 (update d a 1 v)) =
        (∏ w ∈ Finset.univ.erase a, MvPolynomial.eval 0 (d w)) * MvPolynomial.eval (update f₀ a c) P := by
    have hsc := homog4_scaled (multiAffine4_polyFn hMA)
      (n := fun v ↦ MvPolynomial.eval 0 (update nT a (C c) v))
      (d := fun v ↦ MvPolynomial.eval 0 (update d a 1 v))
      (f := update f₀ a c) (fun v ↦ by
        by_cases hv : v = a
        · subst hv; simp
        · rw [update_of_ne hv, update_of_ne hv, update_of_ne hv, hnT0 v]
          simp only [f₀, coeff_zero_eq_eval_zero])
    rw [hsc, hprod, polyFn]
  have heq1 := heq 1 (by simp)
  have heq0 := heq 0 (by simp)
  simp only [map_one, map_zero] at heq1 heq0
  rw [heq1, heq0, ← mul_sub, eval_pderiv_eq_update_sub hMA a f₀]
  simp only [f₀, coeff_zero_eq_eval_zero]

private def subZeroMaskVec {σ : Type} (d f r : Vertex 4 → MvPolynomial σ K)
    (T : Finset (Vertex 4)) : Vertex 4 → MvPolynomial σ K :=
  fun v ↦ if v ∈ T then d v * f v + r v else d v * f v

private theorem subZero_linearize_finset_abstract {σ : Type} {m₀ : σ →₀ ℕ}
    (H : (Vertex 4 → MvPolynomial σ K) → (Vertex 4 → MvPolynomial σ K) → MvPolynomial σ K)
    (base : MvPolynomial σ K) (g : Vertex 4 → K)
    (d f r : Vertex 4 → MvPolynomial σ K)
    (h0 : H (subZeroMaskVec d f r ∅) d = base)
    (hstep : ∀ (T : Finset (Vertex 4)) (a : Vertex 4), a ∉ T →
      ∃ q : MvPolynomial σ K,
        H (subZeroMaskVec d f r (insert a T)) d - H (subZeroMaskVec d f r T) d = r a * q ∧
        q.coeff 0 = g a)
    (hr : ∀ v, SubZero m₀ (r v))
    (T : Finset (Vertex 4)) :
    SubZero m₀ (H (subZeroMaskVec d f r T) d - base) ∧
    (H (subZeroMaskVec d f r T) d - base).coeff m₀ = ∑ v ∈ T, g v * (r v).coeff m₀ := by
  induction T using Finset.induction_on with
  | empty =>
    rw [h0, sub_self]
    exact ⟨subZero_zero m₀, by simp⟩
  | @insert a T ha ih =>
    obtain ⟨q, hdiff, hq0⟩ := hstep T a ha
    have hR : H (subZeroMaskVec d f r (insert a T)) d - base =
        (H (subZeroMaskVec d f r T) d - base) + r a * q := by
      have hsub_add : ∀ x y z w : MvPolynomial σ K, x - y = w → x - z = (y - z) + w := by
        intro x y z w h; rw [← h]; abel
      exact hsub_add _ _ _ _ hdiff
    rw [hR]
    refine ⟨subZero_add ih.1 (subZero_mul (hr a) q), ?_⟩
    rw [coeff_add_eq, ih.2, coeff_mul_of_subZero (hr a) q, hq0, Finset.sum_insert ha,
      add_comm, mul_comm ((r a).coeff m₀)]

private theorem homog4_subZero_linearize_finset [Infinite K] {σ : Type} {m₀ : σ →₀ ℕ} (hm₀ : m₀ ≠ 0)
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (d f r : Vertex 4 → MvPolynomial σ K) (hr : ∀ v, SubZero m₀ (r v))
    (T : Finset (Vertex 4)) :
    SubZero m₀ (homog4 (polyFn P) (subZeroMaskVec d f r T) d - (∏ v, d v) * aeval f P) ∧
    (homog4 (polyFn P) (subZeroMaskVec d f r T) d - (∏ v, d v) * aeval f P).coeff m₀ =
      ∑ v ∈ T,
        (∏ w ∈ Finset.univ.erase v, (d w).coeff 0) *
          eval (fun w ↦ (f w).coeff 0) (pderiv v P) * (r v).coeff m₀ := by
  have hr0 (w : Vertex 4) : (r w).coeff 0 = 0 := hr w 0 (fun _ ↦ Nat.zero_le _) hm₀.symm
  have h0 : homog4 (polyFn P) (subZeroMaskVec d f r ∅) d = (∏ v, d v) * aeval f P := by
    have hvec : subZeroMaskVec d f r ∅ = fun v ↦ d v * f v := by
      ext v; simp [subZeroMaskVec]
    rw [hvec]
    have hm := homog4_mul (polyFn P) d f 1
    have hdm : (fun v ↦ d v * (1 : Vertex 4 → MvPolynomial σ K) v) = d := by ext v; simp
    rw [hdm] at hm
    rw [hm, homog4_polyFn_one hMA]
  refine subZero_linearize_finset_abstract (homog4 (polyFn P)) ((∏ v, d v) * aeval f P)
    (fun v ↦ (∏ w ∈ Finset.univ.erase v, (d w).coeff 0) *
      eval (fun w ↦ (f w).coeff 0) (pderiv v P))
    d f r h0 (fun S a ha ↦ ?_) hr T
  refine ⟨homog4Diff (polyFn P) (subZeroMaskVec d f r S) d a, ?_, ?_⟩
  · have hupd : subZeroMaskVec d f r (insert a S) =
        update (subZeroMaskVec d f r S) a (subZeroMaskVec d f r S a + r a) := by
      ext v; by_cases hv : v = a
      · subst hv; simp [subZeroMaskVec, ha]
      · simp [subZeroMaskVec, hv]
    rw [hupd]; exact homog4_update_add (polyFn P) (subZeroMaskVec d f r S) d a (r a)
  · exact homog4_subZero_step_coeff0 hMA (subZeroMaskVec d f r S) d f a fun w ↦ by
      unfold subZeroMaskVec
      split_ifs
      · rw [map_add, map_mul, ← coeff_zero_eq_eval_zero (r w), hr0 w, add_zero]
      · rw [map_mul]

/-- **Minimal-Order `SubZero` Linearization of `homog4`:**
if `n v = d v * f v + r v` with `SubZero m₀ (r v)` for all `v` and `m₀ ≠ 0`, then
`R := homog4 (polyFn P) n d - (∏ v, d v) * aeval f P` satisfies `SubZero m₀ R` AND
`R.coeff m₀ = ∑ v, (∏ w ∈ univ.erase v, (d w).coeff 0) * eval f₀ (pderiv v P) * (r v).coeff m₀`! -/
theorem homog4_subZero_linearize [Infinite K] {σ : Type} {m₀ : σ →₀ ℕ} (hm₀ : m₀ ≠ 0)
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (n d f r : Vertex 4 → MvPolynomial σ K)
    (hn : ∀ v, n v = d v * f v + r v) (hr : ∀ v, SubZero m₀ (r v)) :
    SubZero m₀ (homog4 (polyFn P) n d - (∏ v, d v) * aeval f P) ∧
    (homog4 (polyFn P) n d - (∏ v, d v) * aeval f P).coeff m₀ =
      ∑ v : Vertex 4,
        (∏ w ∈ Finset.univ.erase v, (d w).coeff 0) *
          eval (fun w ↦ (f w).coeff 0) (pderiv v P) * (r v).coeff m₀ := by
  have hneq : subZeroMaskVec d f r Finset.univ = n := by
    ext v; simp [subZeroMaskVec, hn v]
  have hhom : homog4 (polyFn P) (subZeroMaskVec d f r Finset.univ) d = homog4 (polyFn P) n d :=
    congrArg (fun x ↦ homog4 (polyFn P) x d) hneq
  have huniv := homog4_subZero_linearize_finset hm₀ hMA d f r hr Finset.univ
  rw [hhom] at huniv
  exact huniv

/-! ### `crossPoly4` Specialization on the Split-Layer Background -/

/-- The 26-coordinate split-layer background on `InitialVertex 4`: `w ↦ ![x 0, x 1, x 2, x 3] (weight w)`. -/
def splitBg5 (x : Fin 4 → K) : InitialData 4 K :=
  fun w ↦ x ⟨weight w.1, w.2⟩

theorem lower4_splitBg5 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (r : Fin 5) :
    lower4 (splitBg5 x) r = update (splitProfX P x) top4V 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv; simp [lower4, ext0, weight_insertNth_false_top]
  · have hw : weight (Fin.insertNth r false v : Vertex 5) < 4 := lower4_of_ne_top r hv
    have hwv : weight (Fin.insertNth r false v : Vertex 5) = weight v := by
      revert r v; decide
    have hlt4 : weight v < 4 := hwv ▸ hw
    rw [update_of_ne hv]
    simp only [lower4, ext0, hw, ↓reduceDIte, splitBg5, splitProfX_eq_weightFin5]
    have hval : (weightFin5 v : Fin 5).val = weight v := rfl
    generalize hk : (⟨weight (Fin.insertNth r false v : Vertex 5), hw⟩ : Fin 4) = k
    have hkv : k.val = weight v := by rw [← hk]; exact hwv
    have hwf : weightFin5 v = k.castSucc := Fin.ext (by simpa [hval] using hkv.symm)
    rw [hwf]
    fin_cases k <;> rfl

theorem eval_lowerA4_splitBg5 {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x : Fin 4 → K) (r : Fin 5) :
    eval (splitBg5 x) (lowerA4 (polyFn P) r) = eval x (allDegA P) := by
  rw [eval_lowerA4 (multiAffine4_polyFn hMA), lower4_splitBg5 P x r, slope4]
  simp only [update_idem, polyFn]
  rw [eval_pderiv_eq_update_sub hMA top4V (splitProfX P x)]
  exact eval_pderiv_top4V_splitProfX hMA x

theorem eval_lowerB4_splitBg5 {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) (r : Fin 5) :
    eval (splitBg5 x) (lowerB4 (polyFn P) r) =
      -(x4Val P x * eval (splitBg5 x) (lowerA4 (polyFn P) r)) := by
  rw [eval_lowerB4 (multiAffine4_polyFn hMA), lower4_splitBg5 P x r,
    eval_lowerA4_splitBg5 hMA x r, polyFn]
  have hlin := eval_update_of_degreeOf_le_one (hMA top4V) (splitProfX P x) (x4Val P x)
  have hself : update (splitProfX P x) top4V (x4Val P x) = splitProfX P x := by
    rw [update_eq_self_iff]
    simp [splitProfX_eq_weightFin5, weightFin5, weight]
  rw [hself, eval_splitProfX_eq_zero hMA hΔ hα, eval_pderiv_top4V_splitProfX hMA x] at hlin
  linear_combination -hlin

private theorem weight_insertNth_true_cases (i : Fin 5) (v : Vertex 4) :
    (v = top4V ∧ weight (Fin.insertNth i true v : Vertex 5) = 5) ∨
    (∃ k : Fin 4, v = lagW3 k ∧ weight (Fin.insertNth i true v : Vertex 5) = 4 ∧
      missCoord (Fin.insertNth i true v) = i.succAbove k) ∨
    (weight v ≤ 2 ∧ weight (Fin.insertNth i true v : Vertex 5) < 4) := by
  revert i v; decide

private theorem lagW3_ne_top4V' (k : Fin 4) : lagW3 k ≠ top4V := by revert k; decide
private theorem weight_lagW3' (k : Fin 4) : weight (lagW3 k) = 3 := by revert k; decide
private theorem weightFin5_lagW3' (k : Fin 4) : weightFin5 (lagW3 k) = 3 := by revert k; decide
private theorem ne_top4V_of_weight_le_two' (v : Vertex 4) (hv : weight v ≤ 2) : v ≠ top4V := by
  revert v hv; decide
private theorem weight_insertNth_true_eq' (i : Fin 5) (v : Vertex 4) :
    weight (Fin.insertNth i true v : Vertex 5) = weight v + 1 := by revert i v; decide
private theorem card_image_lagW3' : (Finset.univ.image lagW3).card = 4 := by decide
private theorem card_erase_lagW3' (k : Fin 4) :
    ((Finset.univ.image lagW3).erase (lagW3 k)).card = 3 := by revert k; decide
private theorem mem_image_lagW3_of_weight_three' (w : Vertex 4) (h3 : weight w = 3) :
    w ∈ Finset.univ.image lagW3 := by revert w h3; decide
private theorem lagW3_inj' (a b : Fin 4) (h : lagW3 a = lagW3 b) : a = b := by
  revert a b h; decide

private theorem weightFin5_top4V' : weightFin5 top4V = 4 := by decide
private theorem weight_top4V_eq' : weight top4V = 4 := by decide
omit [Field K] in
private theorem splitBg5_insertNth_true_eq (x : Fin 4 → K) (z4 z5 : K) (w : ℕ)
    (hw : w ≤ 2) (h1 : w + 1 < 4) (h2 : w < 5) :
    x ⟨w + 1, h1⟩ = ![x 1, x 2, x 3, z4, z5] ⟨w, h2⟩ := by
  interval_cases w <;> rfl

theorem eval_upperA4_splitBg5 {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K} (hreg : IsSplitRegular P x) (i : Fin 5) :
    eval (splitBg5 x) (upperA4 (polyFn P) i) =
      eval x (allDegA P) ^ 4 * eval (shift4Val P x) (allDegA P) := by
  have hlow : ∀ r : Fin 5, slope4 (polyFn P) (lower4 (splitBg5 x) r) ≠ 0 := fun r ↦ by
    rw [← eval_lowerA4 (multiAffine4_polyFn hMA), eval_lowerA4_splitBg5 hMA x r]
    exact hreg.2.2.1
  rw [eval_upperA4 (multiAffine4_polyFn hMA) (splitBg5 x) hlow i]
  have hsc : upperScale4 (polyFn P) (splitBg5 x) i = eval x (allDegA P) ^ 4 := by
    unfold upperScale4
    let S4 : Finset (Vertex 4) := Finset.univ.image lagW3
    have hprod : ∏ v : Vertex 4, eval (splitBg5 x) (upperD4 (polyFn P) 1 i v) =
        ∏ v ∈ S4, eval x (allDegA P) := by
      rw [← Finset.prod_subset (Finset.subset_univ S4)]
      · refine Finset.prod_congr rfl fun v hv ↦ ?_
        rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
        rcases weight_insertNth_true_cases i (lagW3 k) with ⟨htop, _⟩ | ⟨k', hk', hw4, hmiss⟩ | ⟨hle, _⟩
        · exact absurd htop (lagW3_ne_top4V' k)
        · simp only [upperD4, hw4, show ¬ (4 < 4) by decide, ↓reduceIte, hmiss]
          exact eval_lowerA4_splitBg5 hMA x (i.succAbove k')
        · have := weight_lagW3' k; omega
      · intro v _ hv
        rcases weight_insertNth_true_cases i v with ⟨rfl, hw5⟩ | ⟨k, rfl, _, _⟩ | ⟨_, hlt4⟩
        · simp [upperD4, hw5]
        · exact absurd (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩) hv
        · simp [upperD4, hlt4]
    rw [hprod, Finset.prod_const, card_image_lagW3']
  have hup : upper4 (polyFn P) (splitBg5 x) i = update (splitProfY P x) top4V 0 := by
    funext v
    rcases weight_insertNth_true_cases i v with ⟨rfl, hw5⟩ | ⟨k, rfl, hw4, hmiss⟩ | ⟨hle, hlt4⟩
    · simp [upper4, insertNth_true_top4, ext1_top5]
    · rw [update_of_ne (lagW3_ne_top4V' k)]
      simp only [upper4, ext1, hw4, show ¬ (4 < 4) by decide, ↓reduceDIte, ↓reduceIte, hmiss,
        lowerVal4]
      have hsolve : solve4 (polyFn P) (lower4 (splitBg5 x) (i.succAbove k)) = x4Val P x := by
        unfold solve4
        rw [lower4_update_top, ← eval_lowerB4 (multiAffine4_polyFn hMA),
          ← eval_lowerA4 (multiAffine4_polyFn hMA),
          eval_lowerB4_splitBg5 hMA hΔ hreg.1, eval_lowerA4_splitBg5 hMA x]
        have hA0 := hreg.2.2.1
        field_simp [hA0]
      rw [hsolve, splitProfY_eq_weightFin5]
      dsimp only
      rw [weightFin5_lagW3']; rfl
    · rw [update_of_ne (ne_top4V_of_weight_le_two' v hle)]
      simp only [upper4, ext1, hlt4, ↓reduceDIte, splitBg5, splitProfY_eq_weightFin5]
      have hwv := weight_insertNth_true_eq' i v
      have hval : (⟨weight (Fin.insertNth i true v : Vertex 5), hlt4⟩ : Fin 4) =
          ⟨weight v + 1, by omega⟩ := Fin.ext hwv
      rw [hval]
      exact splitBg5_insertNth_true_eq x (x4Val P x) (x5Val P x) (weight v) hle (by omega) (by omega)
  rw [hsc, hup, slope4]
  simp only [update_idem, polyFn]
  rw [eval_pderiv_eq_update_sub hMA top4V (splitProfY P x), splitProfY_eq_splitProfX_shift,
    eval_pderiv_top4V_splitProfX hMA (shift4Val P x)]

/-- Cleared upper face polynomial `U_i(z₅) = B'_i + z₅ * A'_i`. -/
def upperU4 (P : MvPolynomial (Vertex 4) K) (z₅ : K) (i : Fin 5) :
    MvPolynomial (InitialVertex 4) K :=
  upperB4 (polyFn P) i + C z₅ * upperA4 (polyFn P) i

private theorem homog4_upper_linear_alg {A : Type*} [CommRing A] [Algebra K A]
    (Q : (Vertex 4 → K) → K) (n0 d1 : Vertex 4 → A) (z : A) :
    homog4 Q (update n0 top4V 0) (update d1 top4V 1) +
      z * homog4 Q (update n0 top4V 1) (update d1 top4V 0) =
    homog4 Q (update n0 top4V z) (update d1 top4V 1) := by
  have hA := homog4_update_top Q n0 d1 1 0
  have hU := homog4_update_top Q n0 d1 z 1
  have h_ring : ∀ a0 a1 a u : A,
      a = 1 * a1 + (0 - 1) * a0 → u = z * a1 + (1 - z) * a0 → a0 + z * a = u := by
    intro a0 a1 a u ha hu; rw [ha, hu]; ring
  exact h_ring _ _ _ _ hA hU

private theorem alg_upper_linear_mvPoly {σ : Type}
    (H : (Vertex 4 → MvPolynomial σ K) → (Vertex 4 → MvPolynomial σ K) → MvPolynomial σ K)
    (n0 d1 : Vertex 4 → MvPolynomial σ K) (z : MvPolynomial σ K)
    (h : (fun (A : Type _) [CommRing A]
            (H' : (Vertex 4 → A) → (Vertex 4 → A) → A)
            (n' d' : Vertex 4 → A) (z' : A) ↦
            H' (update n' top4V 0) (update d' top4V 1) +
              z' * H' (update n' top4V 1) (update d' top4V 0) =
            H' (update n' top4V z') (update d' top4V 1))
          (MvPolynomial σ K) H n0 d1 z) :
    H (update n0 top4V 0) (update d1 top4V 1) +
      z * H (update n0 top4V 1) (update d1 top4V 0) =
    H (update n0 top4V z) (update d1 top4V 1) := h

theorem homog4_upper_linear {σ : Type} (Q : (Vertex 4 → K) → K)
    (n0 d1 : Vertex 4 → MvPolynomial σ K) (z : MvPolynomial σ K) :
    homog4 Q (update n0 top4V 0) (update d1 top4V 1) +
      z * homog4 Q (update n0 top4V 1) (update d1 top4V 0) =
    homog4 Q (update n0 top4V z) (update d1 top4V 1) :=
  alg_upper_linear_mvPoly (homog4 Q) n0 d1 z (homog4_upper_linear_alg Q n0 d1 z)

theorem upperU4_eq_homog4 (P : MvPolynomial (Vertex 4) K) (z₅ : K) (i : Fin 5) :
    upperU4 P z₅ i =
      homog4 (polyFn P) (upperN4 (polyFn P) (C z₅) i) (upperD4 (polyFn P) 1 i) := by
  have hn (c : MvPolynomial (InitialVertex 4) K) :
      upperN4 (polyFn P) c i = update (upperN4 (polyFn P) 0 i) top4V c := by
    ext v; by_cases hv : v = top4V
    · subst hv; simp [upperN4, insertNth_true_top4, weight_top5]
    · rw [update_of_ne hv]
      rcases weight_insertNth_true_cases i v with ⟨ht, _⟩ | ⟨_, _, hw4, _⟩ | ⟨_, hlt4⟩
      · exact absurd ht hv
      · simp [upperN4, hw4]
      · simp [upperN4, hlt4]
  have hd (c : MvPolynomial (InitialVertex 4) K) :
      upperD4 (polyFn P) c i = update (upperD4 (polyFn P) 1 i) top4V c := by
    ext v; by_cases hv : v = top4V
    · subst hv; simp [upperD4, insertNth_true_top4, weight_top5]
    · rw [update_of_ne hv]
      rcases weight_insertNth_true_cases i v with ⟨ht, _⟩ | ⟨_, _, hw4, _⟩ | ⟨_, hlt4⟩
      · exact absurd ht hv
      · simp [upperD4, hw4]
      · simp [upperD4, hlt4]
  let n0 := upperN4 (polyFn P) 0 i
  let d1 := upperD4 (polyFn P) 1 i
  have hB : upperB4 (polyFn P) i = homog4 (polyFn P) (update n0 top4V 0) (update d1 top4V 1) := by
    rw [upperB4]; exact congrArg₂ (homog4 (polyFn P)) (hn 0) (hd 1)
  have hA : upperA4 (polyFn P) i = homog4 (polyFn P) (update n0 top4V 1) (update d1 top4V 0) := by
    rw [upperA4]; exact congrArg₂ (homog4 (polyFn P)) (hn 1) (hd 0)
  have hU : homog4 (polyFn P) (upperN4 (polyFn P) (C z₅) i) (upperD4 (polyFn P) 1 i) =
      homog4 (polyFn P) (update n0 top4V (C z₅)) (update d1 top4V 1) :=
    congrArg₂ (homog4 (polyFn P)) (hn (C z₅)) (hd 1)
  rw [upperU4, hB, hA, hU]
  exact homog4_upper_linear (polyFn P) n0 d1 (C z₅)

/-- **Minimal-Order `SubZero` `crossPoly4` Extraction Theorem:**
for any `K`-algebra hom `Φ` specializing to `splitBg5 x` at `0` and any `m₀` where both
`Φ (upperU4 P (x5Val P x) i)` and `Φ (upperU4 P (x5Val P x) l)` are `SubZero m₀`,
their `m₀`-coefficients are EQUAL! -/
theorem crossPoly4_subZero_eq [Infinite K] {σ : Type} {m₀ : σ →₀ ℕ}
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K} (hreg : IsSplitRegular P x)
    (Φ : MvPolynomial (InitialVertex 4) K →ₐ[K] MvPolynomial σ K)
    (hΦ0 : ∀ w : InitialVertex 4, eval 0 (Φ (X w)) = splitBg5 x w)
    (i l : Fin 5)
    (hi : SubZero m₀ (Φ (upperU4 P (x5Val P x) i)))
    (hl : SubZero m₀ (Φ (upperU4 P (x5Val P x) l))) :
    (Φ (upperU4 P (x5Val P x) i)).coeff m₀ = (Φ (upperU4 P (x5Val P x) l)).coeff m₀ := by
  have hcr : crossPoly4 (polyFn P) i l = 0 :=
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hc i l
  have hid : upperU4 P (x5Val P x) i * upperA4 (polyFn P) l -
      upperU4 P (x5Val P x) l * upperA4 (polyFn P) i = 0 := by
    have : upperU4 P (x5Val P x) i * upperA4 (polyFn P) l -
        upperU4 P (x5Val P x) l * upperA4 (polyFn P) i = crossPoly4 (polyFn P) i l := by
      unfold upperU4 crossPoly4; ring
    rw [this, hcr]
  have hΦeq : Φ (upperU4 P (x5Val P x) i) * Φ (upperA4 (polyFn P) l) =
      Φ (upperU4 P (x5Val P x) l) * Φ (upperA4 (polyFn P) i) := by
    have h0 := congrArg Φ hid
    simp only [map_sub, map_mul, map_zero, sub_eq_zero] at h0
    exact h0
  have hcoeff := congrArg (fun p : MvPolynomial σ K ↦ p.coeff m₀) hΦeq
  rw [coeff_mul_of_subZero hi, coeff_mul_of_subZero hl] at hcoeff
  have heval0 (p : MvPolynomial (InitialVertex 4) K) :
      (Φ p).coeff 0 = eval (splitBg5 x) p := by
    rw [coeff_zero_eq_eval_zero]
    have hcomp : (MvPolynomial.eval (0 : σ → K)).comp Φ.toRingHom =
        MvPolynomial.eval (splitBg5 x) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro w
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_X]
        exact hΦ0 w
    exact RingHom.congr_fun hcomp p
  rw [heval0, heval0, eval_upperA4_splitBg5 hMA hΔ hreg l,
    eval_upperA4_splitBg5 hMA hΔ hreg i] at hcoeff
  have hne : eval x (allDegA P) ^ 4 * eval (shift4Val P x) (allDegA P) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 4 hreg.2.2.1) hreg.2.2.2
  exact mul_right_cancel₀ hne hcoeff

end SubZeroEngine

/-! ## 4. Global All-Degree Off-Facet Vanishing (`m₀ = 0, N = {1,2,3}` & `m₀ = 3, N = {0,1,2}`) -/

section OffFacetVanishing

variable {K : Type*} [Field K]

/-- Taylor expansion of `P` centered at `bg : Vertex 4 → K`: `X v ↦ C (bg v) + X v`. -/
def shiftEval (bg : Vertex 4 → K) (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  aeval (fun v ↦ C (bg v) + X v) P

/-- Multilinear indicator monomial `∏_{v ∈ S} X_v` as a `Finsupp`. -/
def indM {ι : Type*} [DecidableEq ι] (S : Finset ι) : ι →₀ ℕ :=
  ∑ v ∈ S, Finsupp.single v 1

theorem indM_apply {ι : Type*} [DecidableEq ι] (S : Finset ι) (v : ι) :
    indM S v = if v ∈ S then 1 else 0 := by
  classical
  simp only [indM, Finsupp.finsetSum_apply, Finsupp.single_apply]
  split_ifs with hv
  · rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hne; simp [hne]
    · intro h; exact absurd hv h
  · exact Finset.sum_eq_zero fun w hw ↦ by simp [show w ≠ v from fun h ↦ hv (h ▸ hw)]

theorem indM_le_iff {ι : Type*} [DecidableEq ι] {S T : Finset ι} :
    indM S ≤ indM T ↔ S ⊆ T := by
  constructor
  · intro h v hv
    have := h v
    rw [indM_apply, indM_apply, ite_eq_left_iff.mpr (fun hc ↦ absurd hv hc)] at this
    by_contra hnot
    rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot)] at this
    omega
  · intro h v
    rw [indM_apply, indM_apply]
    split_ifs with hvS hvT
    · exact le_rfl
    · exact absurd (h hvS) hvT
    · exact Nat.zero_le _
    · exact le_rfl

theorem indM_injective {ι : Type*} [DecidableEq ι] : Function.Injective (@indM ι _) := by
  intro S T h
  ext v
  have hv := congrArg (fun f : ι →₀ ℕ ↦ f v) h
  rw [indM_apply, indM_apply] at hv
  by_cases hS : v ∈ S <;> by_cases hT : v ∈ T <;> simp [hS, hT] at hv ⊢

theorem indM_ne_zero {ι : Type*} [DecidableEq ι] {S : Finset ι} (hS : S.Nonempty) :
    indM S ≠ 0 := by
  obtain ⟨v, hv⟩ := hS
  intro h0
  have := congrArg (fun f : ι →₀ ℕ ↦ f v) h0
  rw [indM_apply, ite_eq_left_iff.mpr (fun hc ↦ absurd hv hc)] at this
  simp at this

theorem degreeOf_shiftEval_le_one {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (bg : Vertex 4 → K) (v : Vertex 4) :
    (shiftEval bg P).degreeOf v ≤ 1 := by
  classical
  have hdecomp : ∃ A B : MvPolynomial (Vertex 4) K,
      A.degreeOf v = 0 ∧ B.degreeOf v = 0 ∧ P = A * X v + B := by
    refine ⟨pderiv v P, aeval (update X v 0) P, ?_, ?_, ?_⟩
    · apply Nat.eq_zero_of_le_zero
      rw [degreeOf_eq_sup]
      refine Finset.sup_le fun d hd ↦ ?_
      rw [mem_support_iff, coeff_pderiv] at hd
      have hP : d + Finsupp.single v 1 ∈ P.support :=
        mem_support_iff.mpr (left_ne_zero_of_mul hd)
      have hle := (monomial_le_degreeOf v hP).trans (hMA v)
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hle
      omega
    · apply Nat.eq_zero_of_le_zero
      rw [degreeOf_eq_sup]
      refine Finset.sup_le fun d hd ↦ ?_
      have hsub : ∀ p : MvPolynomial (Vertex 4) K,
          ∀ e ∈ (aeval (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) v 0) p).support, e v = 0 := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C a =>
          intro e he
          have hne := mem_support_iff.mp he
          rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq, coeff_C] at hne
          by_cases he0 : e = 0
          · subst he0; simp
          · exact absurd (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm he0)) hne
        | add p q hp hq =>
          intro e he
          rw [map_add] at he
          rcases Finset.mem_union.mp (support_add he) with h | h
          · exact hp e h
          · exact hq e h
        | mul_X p j ih =>
          intro e he
          rw [map_mul, aeval_X] at he
          by_cases hj : j = v
          · subst hj; simp at he
          · rw [update_of_ne hj] at he
            rcases Finset.mem_add.mp (support_mul _ _ he) with ⟨e1, he1, e2, he2, rfl⟩
            have h1 := ih e1 he1
            have h2 : e2 = Finsupp.single j 1 := by
              rw [support_X] at he2; exact Finset.mem_singleton.mp he2
            simp [h1, h2, Ne.symm hj]
      exact le_of_eq (hsub P d hd)
    · ext d
      rw [coeff_add_eq, coeff_mul_X']
      have h0 : ∀ p : MvPolynomial (Vertex 4) K,
          (aeval (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) v 0) p).coeff d =
            if d v = 0 then p.coeff d else 0 := by
        intro p
        induction p using MvPolynomial.induction_on generalizing d with
        | C a =>
          rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq, coeff_C]
          by_cases hd0 : d = 0
          · subst hd0; simp
          · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm hd0)]
            split_ifs <;> rfl
        | add p q hp hq =>
          rw [map_add, coeff_add_eq, coeff_add_eq, hp d, hq d]
          split_ifs <;> ring
        | mul_X p j ih =>
          rw [map_mul, aeval_X]
          by_cases hj : j = v
          · subst hj
            rw [update_self, mul_zero, show (0 : MvPolynomial (Vertex 4) K).coeff d = 0 from rfl]
            split_ifs with hdv
            · rw [coeff_mul_X']
              have hnot : j ∉ d.support := Finsupp.notMem_support_iff.mpr hdv
              rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot)]
            · rfl
          · rw [update_of_ne hj, coeff_mul_X', coeff_mul_X']
            by_cases hmem : j ∈ d.support
            · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hmem hc),
                ite_eq_left_iff.mpr (fun hc ↦ absurd hmem hc), ih (d - Finsupp.single j 1)]
              have hdv : (d - Finsupp.single j 1 : Vertex 4 →₀ ℕ) v = d v := by
                simp [Finsupp.single_eq_of_ne (Ne.symm hj)]
              rw [hdv]
            · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hmem),
                ite_eq_right_iff.mpr (fun hc ↦ absurd hc hmem)]; split_ifs <;> rfl
      rw [h0 P]
      by_cases hdv : d v = 0
      · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hdv hc)]
        have hnot : v ∉ d.support := Finsupp.notMem_support_iff.mpr hdv
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot), zero_add]
      · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hdv), add_zero]
        have hmem : v ∈ d.support := Finsupp.mem_support_iff.mpr hdv
        have hle : Finsupp.single v 1 ≤ d := by
          intro w; by_cases hw : w = v
          · subst hw; simp; omega
          · simp [hw]
        rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hmem hc), coeff_pderiv]
        have hadd : d - Finsupp.single v 1 + Finsupp.single v 1 = d := tsub_add_cancel_of_le hle
        rw [hadd]
        by_cases hdv1 : d v = 1
        · have hsub0 : (d - Finsupp.single v 1 : Vertex 4 →₀ ℕ) v = 0 := by simp [hdv1]
          rw [hsub0]; simp
        · have hgt1 : 1 < d v := by omega
          have hP0 : P.coeff d = 0 := by
            by_contra hne
            have hmem : d ∈ P.support := mem_support_iff.mpr hne
            have h1 := (monomial_le_degreeOf v hmem).trans (hMA v)
            omega
          rw [hP0, zero_mul]
  obtain ⟨A, B, hA, hB, rfl⟩ := hdecomp
  have hsh0 (Q : MvPolynomial (Vertex 4) K) (hQ : Q.degreeOf v = 0) :
      (shiftEval bg Q).degreeOf v = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun e he ↦ ?_
    have hno : ∀ p : MvPolynomial (Vertex 4) K, p.degreeOf v = 0 →
        ∀ e ∈ (shiftEval bg p).support, e v = 0 := by
      intro p hp
      rw [shiftEval]
      intro e he
      rw [p.as_sum, map_sum] at he
      obtain ⟨d, hd, hed⟩ := Finset.mem_biUnion.mp (support_sum he)
      have hdv0 : d v = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v hd).trans (le_of_eq hp))
      rw [aeval_monomial] at hed
      have hC := support_mul _ _ hed
      rcases Finset.mem_add.mp hC with ⟨e1, he1, e2, he2, rfl⟩
      have he1z : e1 = 0 := by
        have hne := mem_support_iff.mp he1
        rw [algebraMap_eq, coeff_C] at hne
        by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
      have he2z : e2 v = 0 := by
        have hprod : ∀ s : Finset (Vertex 4), (∀ u ∈ s, u ≠ v) →
            ∀ f ∈ (∏ u ∈ s, (C (bg u) + X u) ^ (d u)).support, f v = 0 := by
          intro s hs
          induction s using Finset.induction_on with
          | empty =>
            intro f hf; simp only [Finset.prod_empty] at hf
            have hne := mem_support_iff.mp hf
            rw [show (1 : MvPolynomial (Vertex 4) K) = C 1 from rfl, coeff_C] at hne
            have hf0 : f = 0 := by
              by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
            simp [hf0]
          | @insert u s hu ihs =>
            intro f hf
            rw [Finset.prod_insert hu] at hf
            rcases Finset.mem_add.mp (support_mul _ _ hf) with ⟨f1, hf1, f2, hf2, rfl⟩
            have h2 := ihs (fun w hw ↦ hs w (Finset.mem_insert_of_mem hw)) f2 hf2
            have huv : u ≠ v := hs u (Finset.mem_insert_self u s)
            have hpow : ∀ n : ℕ, ∀ g ∈ ((C (bg u) + X u : MvPolynomial (Vertex 4) K) ^ n).support, g v = 0 := by
              intro n
              induction n with
              | zero =>
                intro g hg; simp only [pow_zero] at hg
                have hne := mem_support_iff.mp hg
                rw [show (1 : MvPolynomial (Vertex 4) K) = C 1 from rfl, coeff_C] at hne
                have hg0 : g = 0 := by
                  by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
                simp [hg0]
              | succ n ihn =>
                intro g hg; rw [pow_succ] at hg
                rcases Finset.mem_add.mp (support_mul _ _ hg) with ⟨g1, hg1, g2, hg2, rfl⟩
                have hg1z := ihn g1 hg1
                rcases Finset.mem_union.mp (support_add hg2) with hC' | hX'
                · have hne := mem_support_iff.mp hC'
                  rw [coeff_C] at hne
                  have hg2z : g2 = 0 := by
                    by_contra h; exact hne (ite_eq_right_iff.mpr (fun hc ↦ absurd hc.symm h))
                  simp [hg1z, hg2z]
                · have : g2 = Finsupp.single u 1 := Finset.mem_singleton.mp (by rwa [support_X] at hX')
                  simp [hg1z, this, huv]
            simp [hpow (d u) f1 hf1, h2]
        have hsupp : ∀ u ∈ d.support, u ≠ v := fun u hu h ↦ by
          subst h; exact (Finsupp.mem_support_iff.mp hu) hdv0
        exact hprod d.support hsupp e2 (by simpa [Finsupp.prod] using he2)
      simp [he1z, he2z]
    exact le_of_eq (hno Q hQ e he)
  have hshA := hsh0 A hA
  have hshB := hsh0 B hB
  have hsh : shiftEval bg (A * X v + B) = shiftEval bg A * (C (bg v) + X v) + shiftEval bg B := by
    simp [shiftEval]
  rw [hsh]
  refine (degreeOf_add_le v _ _).trans (max_le ?_ (by omega))
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [hshA, zero_add]
  refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
  · simp
  · simp

/-- If every multilinear coefficient `(shiftEval bg P).coeff (indM S)` vanishes for all `S ⊆ T`,
then `eval u P = 0` for every `u : Vertex 4 → K` agreeing with `bg` outside `T`! -/
theorem eval_eq_zero_of_shiftEval_coeff_eq_zero {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (bg : Vertex 4 → K) (T : Finset (Vertex 4))
    (hcoeff : ∀ S : Finset (Vertex 4), S ⊆ T → (shiftEval bg P).coeff (indM S) = 0)
    (u : Vertex 4 → K) (hu : ∀ v : Vertex 4, v ∉ T → u v = bg v) :
    eval u P = 0 := by
  classical
  let δ : Vertex 4 → K := fun v ↦ u v - bg v
  have hδ0 : ∀ v, v ∉ T → δ v = 0 := fun v hv ↦ sub_eq_zero.mpr (hu v hv)
  have hev : MvPolynomial.eval u P = MvPolynomial.eval δ (shiftEval bg P) := by
    rw [shiftEval]
    have hcomp : (MvPolynomial.eval δ).comp
        (aeval (fun v ↦ C (bg v) + X v : Vertex 4 → MvPolynomial (Vertex 4) K)).toRingHom =
        MvPolynomial.eval u := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro v; simp [δ]
    exact (RingHom.congr_fun hcomp P).symm
  rw [hev, eval_eq']
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  by_cases hsupp : m.support ⊆ T
  · have hdeg : ∀ v : Vertex 4, m v ≤ 1 := fun v ↦
      (monomial_le_degreeOf v hm).trans (degreeOf_shiftEval_le_one hMA bg v)
    have hmeq : m = indM m.support := by
      ext v; rw [indM_apply]
      by_cases hv : v ∈ m.support
      · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hv hc)]
        have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        have hle := hdeg v
        omega
      · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hv)]
        exact Finsupp.notMem_support_iff.mp hv
    rw [hmeq, hcoeff m.support hsupp, zero_mul]
  · rw [Finset.not_subset] at hsupp
    obtain ⟨v, hvS, hvT⟩ := hsupp
    have hzero : ∏ i : Vertex 4, δ i ^ m i = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      rw [hδ0 v hvT, zero_pow (Finsupp.mem_support_iff.mp hvS)]
    rw [hzero, mul_zero]

/-- `shiftEval` coefficient at singleton `{v}` equals `eval bg (pderiv v P)`. -/
theorem coeff_shiftEval_singleton {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (bg : Vertex 4 → K) (v : Vertex 4) :
    (shiftEval bg P).coeff (indM {v}) = eval bg (pderiv v P) := by
  have h1 : indM ({v} : Finset (Vertex 4)) = Finsupp.single v 1 := by simp [indM]
  rw [h1]
  have hlin (t : K) : MvPolynomial.eval (update bg v (bg v + t)) P =
      MvPolynomial.eval bg P + t * MvPolynomial.eval bg (pderiv v P) := by
    have h := eval_update_of_degreeOf_le_one (hMA v) bg (bg v + t)
    have h0 := eval_update_of_degreeOf_le_one (hMA v) bg (bg v)
    rw [update_eq_self] at h0
    linear_combination h - h0
  have hev (t : K) : MvPolynomial.eval (Pi.single (M := fun _ : Vertex 4 ↦ K) v t) (shiftEval bg P) =
      MvPolynomial.eval (update bg v (bg v + t)) P := by
    rw [shiftEval]
    have hcomp : (MvPolynomial.eval (Pi.single (M := fun _ : Vertex 4 ↦ K) v t)).comp
        (aeval (fun w ↦ C (bg w) + X w : Vertex 4 → MvPolynomial (Vertex 4) K)).toRingHom =
        MvPolynomial.eval (update bg v (bg v + t)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro w; by_cases hw : w = v
        · subst hw; simp
        · simp [update_of_ne hw, Pi.single_eq_of_ne hw]
    exact RingHom.congr_fun hcomp P
  have hev_single (t : K) :
      MvPolynomial.eval (Pi.single (M := fun _ : Vertex 4 ↦ K) v t) (shiftEval bg P) =
        (shiftEval bg P).coeff 0 + t * (shiftEval bg P).coeff (Finsupp.single v 1) := by
    rw [eval_eq']
    have hsub : ∀ m ∈ (shiftEval bg P).support,
        (shiftEval bg P).coeff m * ∏ i : Vertex 4, (Pi.single (M := fun _ : Vertex 4 ↦ K) v t i) ^ m i =
        if m = 0 then (shiftEval bg P).coeff 0
        else if m = Finsupp.single v 1 then t * (shiftEval bg P).coeff (Finsupp.single v 1)
        else 0 := by
      intro m hm
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hm0)]
        by_cases hmv : m.support ⊆ {v}
        · have hmdeg : m v ≤ 1 := (monomial_le_degreeOf v hm).trans (degreeOf_shiftEval_le_one hMA bg v)
          have hmv_ne : m v ≠ 0 := by
            intro h0
            apply hm0
            ext w; by_cases hw : w = v
            · subst hw; exact h0
            · exact Finsupp.notMem_support_iff.mp fun h ↦ hw (Finset.mem_singleton.mp (hmv h))
          have hmv1 : m v = 1 := by omega
          have hmeq : m = Finsupp.single v 1 := by
            ext w; by_cases hw : w = v
            · subst hw; simp [hmv1]
            · simp [hw, Finsupp.notMem_support_iff.mp fun h ↦ hw (Finset.mem_singleton.mp (hmv h))]
          rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hmeq hc), hmeq]
          rw [Finset.prod_eq_single v]
          · simp [mul_comm]
          · intro w _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ v) hnot
        · rw [Finset.not_subset] at hmv
          obtain ⟨w, hwS, hwne⟩ := hmv
          have hwv : w ≠ v := Finset.notMem_singleton.mp hwne
          have hne1 : m ≠ Finsupp.single v 1 := fun h ↦ by
            rw [h] at hwS
            have hne := Finsupp.mem_support_iff.mp hwS
            simp [hwv] at hne
          rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hne1)]
          have hp0 : ∏ i : Vertex 4, (Pi.single (M := fun _ : Vertex 4 ↦ K) v t i) ^ m i = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ w) ?_
            rw [Pi.single_eq_of_ne hwv, zero_pow (Finsupp.mem_support_iff.mp hwS)]
          rw [hp0, mul_zero]
    rw [Finset.sum_congr rfl hsub]
    have hsum : ∀ s : Finset (Vertex 4 →₀ ℕ),
        (∑ m ∈ s, if m = 0 then (shiftEval bg P).coeff 0
          else if m = Finsupp.single v 1 then t * (shiftEval bg P).coeff (Finsupp.single v 1)
          else 0) =
        (if 0 ∈ s then (shiftEval bg P).coeff 0 else 0) +
          (if Finsupp.single v 1 ∈ s then t * (shiftEval bg P).coeff (Finsupp.single v 1) else 0) := by
      intro s
      have hne01 : (0 : Vertex 4 →₀ ℕ) ≠ Finsupp.single v 1 := by
        intro h; have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f v) h; simp at this
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, ih]
        by_cases ha0 : a = 0
        · subst ha0
          rw [ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc),
            ite_eq_left_iff.mpr (fun hc ↦ absurd (Finset.mem_insert_self _ s) hc),
            ite_eq_right_iff.mpr (fun hc ↦ absurd hc ha)]
          have hmem : (Finsupp.single v 1 ∈ insert (0 : Vertex 4 →₀ ℕ) s) ↔ (Finsupp.single v 1 ∈ s) := by
            simp [hne01.symm]
          simp only [hmem]; ring
        · by_cases ha1 : a = Finsupp.single v 1
          · subst ha1
            rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc ha0),
              ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc),
              ite_eq_left_iff.mpr (fun hc ↦ absurd (Finset.mem_insert_self _ s) hc),
              ite_eq_right_iff.mpr (fun hc ↦ absurd hc ha)]
            have hmem : ((0 : Vertex 4 →₀ ℕ) ∈ insert (Finsupp.single v 1) s) ↔ ((0 : Vertex 4 →₀ ℕ) ∈ s) := by
              simp [hne01]
            simp only [hmem]; ring
          · simp [Finset.mem_insert, ha0, ha1, Ne.symm ha0, Ne.symm ha1]
    rw [hsum]
    have h0eq : (if 0 ∈ (shiftEval bg P).support then (shiftEval bg P).coeff 0 else 0) =
        (shiftEval bg P).coeff 0 := by
      split_ifs with h
      · rfl
      · exact (notMem_support_iff.mp h).symm
    have h1eq : (if Finsupp.single v 1 ∈ (shiftEval bg P).support then
          t * (shiftEval bg P).coeff (Finsupp.single v 1) else 0) =
        t * (shiftEval bg P).coeff (Finsupp.single v 1) := by
      split_ifs with h
      · rfl
      · rw [notMem_support_iff.mp h, mul_zero]
    rw [h0eq, h1eq]
  have h1' := hev 1
  have h0' := hev 0
  rw [hev_single 1, hlin 1] at h1'
  rw [hev_single 0, hlin 0] at h0'
  linear_combination h1' - h0'

/-- Perturbation algebra homomorphism `X w ↦ C (bg w) + if w ∈ W then X w else 0` on `InitialVertex 4`. -/
def perturbHom (bg : InitialData 4 K) (W : Finset (InitialVertex 4)) :
    MvPolynomial (InitialVertex 4) K →ₐ[K] MvPolynomial (InitialVertex 4) K :=
  aeval fun w ↦ C (bg w) + if w ∈ W then X w else 0

/-- Restrict a subset `W : Finset (InitialVertex 4)` to the `r`-th lower face (when every `w ∈ W`
has `w.1 r = false`). -/
def dropLower (r : Fin 5) (W : Finset (InitialVertex 4)) : Finset (Vertex 4) :=
  W.image fun w ↦ Fin.removeNth r w.1

private theorem removeNth_inj_of_coord_eq (r : Fin 5) (b : Bool) {w₁ w₂ : Vertex 5}
    (h1 : w₁ r = b) (h2 : w₂ r = b) (heq : Fin.removeNth r w₁ = Fin.removeNth r w₂) :
    w₁ = w₂ := by
  have hi1 : Fin.insertNth r b (Fin.removeNth r w₁) = w₁ := by
    rw [← h1]; exact Fin.insertNth_self_removeNth r w₁
  have hi2 : Fin.insertNth r b (Fin.removeNth r w₂) = w₂ := by
    rw [← h2]; exact Fin.insertNth_self_removeNth r w₂
  rw [← hi1, ← hi2, heq]

/-- General coefficient extractor for a partial-variable injection
`v ↦ Option.elim (emb v) 0 X` at any squarefree monomial `m` (`∀ w, m w ≤ 1`). -/
theorem coeff_aeval_partial_X {ι : Type*} [DecidableEq ι]
    (emb : Vertex 4 → Option ι)
    (hinj : ∀ v₁ v₂ w, emb v₁ = some w → emb v₂ = some w → v₁ = v₂)
    (Q : MvPolynomial (Vertex 4) K) (m : ι →₀ ℕ) (hm : ∀ w, m w ≤ 1) :
    (aeval (fun v ↦ Option.elim (emb v) (0 : MvPolynomial ι K) X) Q).coeff m =
      if ∀ w ∈ m.support, ∃ v, emb v = some w then
        Q.coeff (indM (Finset.univ.filter fun v ↦ ∃ w ∈ m.support, emb v = some w))
      else 0 := by
  classical
  let φ : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial ι K :=
    aeval fun v ↦ Option.elim (emb v) (0 : MvPolynomial ι K) X
  let S_m : Finset (Vertex 4) := Finset.univ.filter fun v ↦ ∃ w ∈ m.support, emb v = some w
  have hmon (d : Vertex 4 →₀ ℕ) :
      (φ (monomial d 1)).coeff m =
        if (∀ w ∈ m.support, ∃ v, emb v = some w) ∧ d = indM S_m then 1 else 0 := by
    rw [aeval_monomial, map_one, one_mul]
    by_cases hall : ∀ v ∈ d.support, (emb v).isSome
    · let e : ι →₀ ℕ := ∑ v ∈ d.support, Option.elim (emb v) 0 (fun w ↦ Finsupp.single w (d v))
      have hprod : d.prod (fun v k ↦ (Option.elim (emb v) (0 : MvPolynomial ι K) X) ^ k) =
          monomial e 1 := by
        rw [Finsupp.prod]
        have hstep : ∀ s : Finset (Vertex 4), (∀ v ∈ s, (emb v).isSome) →
            (∏ v ∈ s, (Option.elim (emb v) (0 : MvPolynomial ι K) X) ^ (d v)) =
              monomial (∑ v ∈ s, Option.elim (emb v) 0 (fun w ↦ Finsupp.single w (d v))) 1 := by
          intro s hs
          induction s using Finset.induction_on with
          | empty => simp [monomial_zero']
          | @insert v s hv ih =>
            rw [Finset.prod_insert hv, Finset.sum_insert hv,
              ih (fun u hu ↦ hs u (Finset.mem_insert_of_mem hu))]
            cases hev : emb v with
            | none =>
              have := hs v (Finset.mem_insert_self v s)
              simp [hev] at this
            | some w =>
              simp only [Option.elim_some, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
        exact hstep d.support hall
      rw [hprod, coeff_monomial]
      have he_apply (w : ι) : e w = ∑ v ∈ d.support, if emb v = some w then d v else 0 := by
        simp only [e, Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        cases emb v with
        | none => simp
        | some w' =>
          by_cases hw : w' = w
          · subst hw; simp
          · simp [hw]
      have he_eq_m : e = m ↔ (∀ w ∈ m.support, ∃ v, emb v = some w) ∧ d = indM S_m := by
        constructor
        · intro hem
          have hcov : ∀ w ∈ m.support, ∃ v, emb v = some w := by
            intro w hw
            have hne : e w ≠ 0 := by rw [hem]; exact Finsupp.mem_support_iff.mp hw
            rw [he_apply] at hne
            by_contra hnone; push Not at hnone
            exact hne (Finset.sum_eq_zero fun v _ ↦ by simp [hnone v])
          refine ⟨hcov, ?_⟩
          ext v
          rw [indM_apply]
          by_cases hv : v ∈ d.support
          · cases hev : emb v with
            | none =>
              have := hall v hv; simp [hev] at this
            | some w =>
              have hew : e w = d v := by
                rw [he_apply, Finset.sum_eq_single v]
                · simp [hev]
                · intro u _ hne
                  split_ifs with hu
                  · exact absurd (hinj u v w hu hev) hne
                  · rfl
                · intro hnot; exact absurd hv hnot
              have hmw : m w = d v := by rw [← hem, hew]
              have hdv_pos : 0 < d v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
              have hmw_le : m w ≤ 1 := hm w
              have hdv1 : d v = 1 := by omega
              have hwm : w ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
              have hvS : v ∈ S_m := Finset.mem_filter.mpr ⟨Finset.mem_univ v, w, hwm, hev⟩
              rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hvS hc), hdv1]
          · have hdv0 : d v = 0 := Finsupp.notMem_support_iff.mp hv
            have hvnot : v ∉ S_m := by
              intro hvS
              obtain ⟨_, w, hwm, hev⟩ := Finset.mem_filter.mp hvS
              have hmw_ne : e w ≠ 0 := by rw [hem]; exact Finsupp.mem_support_iff.mp hwm
              rw [he_apply] at hmw_ne
              have hzero : ∑ u ∈ d.support, (if emb u = some w then d u else 0) = 0 := by
                refine Finset.sum_eq_zero fun u hu ↦ ?_
                split_ifs with huw
                · exact absurd (hinj u v w huw hev ▸ hu) hv
                · rfl
              exact hmw_ne hzero
            rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hvnot), hdv0]
        · rintro ⟨hcov, rfl⟩
          ext w
          rw [he_apply]
          by_cases hwm : w ∈ m.support
          · obtain ⟨v, hev⟩ := hcov w hwm
            have hvS : v ∈ S_m := Finset.mem_filter.mpr ⟨Finset.mem_univ v, w, hwm, hev⟩
            have hvd : v ∈ (indM S_m).support :=
              Finsupp.mem_support_iff.mpr (by rw [indM_apply, ite_eq_left_iff.mpr (fun hc ↦ absurd hvS hc)]; exact one_ne_zero)
            rw [Finset.sum_eq_single v]
            · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hev hc), indM_apply, ite_eq_left_iff.mpr (fun hc ↦ absurd hvS hc)]
              have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hwm)
              have hle := hm w
              omega
            · intro u _ hne
              split_ifs with huw
              · exact absurd (hinj u v w huw hev) hne
              · rfl
            · intro hnot; exact absurd hvd hnot
          · have hmw0 : m w = 0 := Finsupp.notMem_support_iff.mp hwm
            rw [hmw0]
            refine Finset.sum_eq_zero fun u hu ↦ ?_
            split_ifs with huw
            · have huS : u ∈ S_m := by
                have hne := Finsupp.mem_support_iff.mp hu
                rw [indM_apply] at hne
                by_contra hnot; rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot)] at hne; exact hne rfl
              obtain ⟨_, w', hw'm, huw'⟩ := Finset.mem_filter.mp huS
              have : w = w' := Option.some.inj (huw.symm.trans huw')
              exact absurd (this ▸ hw'm) hwm
            · rfl
      by_cases h : e = m
      · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd h hc), ite_eq_left_iff.mpr (fun hc ↦ absurd (he_eq_m.mp h) hc)]
      · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h), ite_eq_right_iff.mpr (fun hc ↦ absurd (he_eq_m.mpr hc) h)]
    · push Not at hall
      obtain ⟨v, hv, hnone⟩ := hall
      have hemb0 : emb v = none := Option.not_isSome_iff_eq_none.mp hnone
      have hprod0 : d.prod (fun u k ↦ (Option.elim (emb u) (0 : MvPolynomial ι K) X) ^ k) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero hv ?_
        rw [hemb0, Option.elim_none, zero_pow (Finsupp.mem_support_iff.mp hv)]
      rw [hprod0, show (0 : MvPolynomial ι K).coeff m = 0 from rfl]
      have hne : ¬ ((∀ w ∈ m.support, ∃ u, emb u = some w) ∧ d = indM S_m) := by
        rintro ⟨_, rfl⟩
        have hvS : v ∈ S_m := by
          have hne := Finsupp.mem_support_iff.mp hv
          rw [indM_apply] at hne
          by_contra hnot; rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot)] at hne; exact hne rfl
        obtain ⟨_, w, _, hev⟩ := Finset.mem_filter.mp hvS
        rw [hemb0] at hev; simp at hev
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hne)]
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, coeff_sum]
  have hterm : ∀ d ∈ Q.support,
      (φ (monomial d (Q.coeff d))).coeff m =
        if (∀ w ∈ m.support, ∃ v, emb v = some w) ∧ d = indM S_m then Q.coeff d else 0 := by
    intro d _
    have h1 : monomial d (Q.coeff d) = C (Q.coeff d) * monomial d 1 := by
      rw [C_mul_monomial, mul_one]
    rw [h1, map_mul, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq, coeff_C_mul, hmon d]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hcov
  · by_cases hmem : indM S_m ∈ Q.support
    · rw [Finset.sum_eq_single (indM S_m)]
      · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd ⟨hcov, rfl⟩ hc)]
      · intro d _ hne
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc.2 hne)]
      · intro hnot; exact absurd hmem hnot
    · rw [notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hne : d ≠ indM S_m := fun h ↦ hmem (h ▸ hd)
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc.2 hne)]
  · refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc.1 hcov)]

/-- Coefficient of `perturbHom (splitBg5 x) W (lowerB4 r + C x₄ * lowerA4 r)` at ANY `m ≤ indM W`. -/
theorem coeff_perturbHom_lowerL [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x : Fin 4 → K)
    (W : Finset (InitialVertex 4)) (r : Fin 5) (m : InitialVertex 4 →₀ ℕ) (hm : m ≤ indM W) :
    let Φ := perturbHom (splitBg5 x) W
    let Lr := Φ (lowerB4 (polyFn P) r) + C (x4Val P x) * Φ (lowerA4 (polyFn P) r)
    Lr.coeff m =
      if ∀ w ∈ m.support, w.1 r = false then
        (shiftEval (splitProfX P x) P).coeff (indM (dropLower r m.support))
      else 0 := by
  intro Φ Lr
  have hLr_eq : Lr = aeval (fun v ↦ if v = top4V then C (x4Val P x) else Φ (lowerVec4 0 r v)) P := by
    apply MvPolynomial.funext
    intro a
    let b : InitialData 4 K := fun w ↦ eval a (Φ (X w))
    have hΦa (q : MvPolynomial (InitialVertex 4) K) : eval a (Φ q) = eval b q := by
      have hcomp : (MvPolynomial.eval a).comp Φ.toRingHom = MvPolynomial.eval b := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro w; simp [b]
      exact RingHom.congr_fun hcomp q
    have hQ := multiAffine4_polyFn hMA
    have hlow0 : update (lower4 b r) top4V 0 = lower4 b r := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [lower4, ext0, weight_insertNth_false_top]
      · simp [hv]
    have hlin := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 b r) (x4Val P x)
    rw [hlow0] at hlin
    have hslope : slope4 (polyFn P) (lower4 b r) = eval (lower4 b r) (pderiv top4V P) := by
      have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 b r) 1
      rw [hlow0] at h1
      unfold slope4 polyFn
      rw [hlow0]
      linear_combination h1
    have hlhs : eval a Lr = eval (update (lower4 b r) top4V (x4Val P x)) P := by
      simp only [Lr, map_add, map_mul, eval_C, hΦa, eval_lowerB4 hQ, eval_lowerA4 hQ, hslope, polyFn]
      linear_combination -hlin
    have hrhs : eval a (aeval (fun v ↦ if v = top4V then C (x4Val P x) else Φ (lowerVec4 0 r v)) P) =
        eval (update (lower4 b r) top4V (x4Val P x)) P := by
      have hcomp : (MvPolynomial.eval a).comp
            (aeval (R := K) (fun v ↦ if v = top4V then C (x4Val P x) else Φ (lowerVec4 0 r v))).toRingHom =
          MvPolynomial.eval (update (lower4 b r) top4V (x4Val P x)) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro v
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, eval_X]
          by_cases hv : v = top4V
          · subst hv; simp
          · rw [update_of_ne hv, ite_eq_right hv, hΦa]
            have hw := lower4_of_ne_top r hv
            simp [lowerVec4, lower4, ext0, hw]
      exact RingHom.congr_fun hcomp P
    rw [hlhs, hrhs]
  let emb : Vertex 4 → Option (InitialVertex 4) := fun v ↦
    if h : weight (Fin.insertNth r false v : Vertex 5) < 4 then
      if (⟨Fin.insertNth r false v, h⟩ : InitialVertex 4) ∈ W then
        some ⟨Fin.insertNth r false v, h⟩
      else none
    else none
  have hinj : ∀ v₁ v₂ w, emb v₁ = some w → emb v₂ = some w → v₁ = v₂ := by
    intro v₁ v₂ w h1 h2
    simp only [emb] at h1 h2
    split_ifs at h1 with hw1 hW1
    split_ifs at h2 with hw2 hW2
    have hval1 : Fin.insertNth r false v₁ = w.1 := congrArg Subtype.val (Option.some.inj h1)
    have hval2 : Fin.insertNth r false v₂ = w.1 := congrArg Subtype.val (Option.some.inj h2)
    have hrem := congrArg (Fin.removeNth r) (hval1.trans hval2.symm)
    simpa [Fin.removeNth_insertNth] using hrem
  have hfactor : Lr = aeval (fun v ↦ Option.elim (emb v) (0 : MvPolynomial (InitialVertex 4) K) X)
      (shiftEval (splitProfX P x) P) := by
    rw [hLr_eq, shiftEval]
    have hcomp :
        (aeval (R := K) (fun v ↦ Option.elim (emb v) (0 : MvPolynomial (InitialVertex 4) K) X)).toRingHom.comp
          (aeval (R := K) (fun v ↦ C (splitProfX P x v) + X v : Vertex 4 → MvPolynomial (Vertex 4) K)).toRingHom =
        (aeval (R := K) (fun v ↦ if v = top4V then C (x4Val P x) else Φ (lowerVec4 0 r v))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro v
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, map_add,
          aeval_C, algebraMap_eq]
        by_cases hv : v = top4V
        · subst hv
          simp only [↓reduceIte, emb, weight_insertNth_false_top, show ¬ (4 < 4) by decide,
            ↓reduceDIte, Option.elim_none, add_zero]
          congr 1
        · have hw : weight (Fin.insertNth r false v : Vertex 5) < 4 := lower4_of_ne_top r hv
          have hbg : splitBg5 x ⟨Fin.insertNth r false v, hw⟩ = splitProfX P x v := by
            have hlow := congrFun (lower4_splitBg5 P x r) v
            rw [update_of_ne hv] at hlow
            simpa [lower4, ext0, hw] using hlow
          simp only [hv, ↓reduceIte, lowerVec4, hw, ↓reduceDIte, Φ, perturbHom, aeval_X, emb, hbg]
          split_ifs <;> simp
    exact (RingHom.congr_fun hcomp P).symm
  have hm1 : ∀ w, m w ≤ 1 := fun w ↦ (hm w).trans (by rw [indM_apply]; split_ifs <;> omega)
  have hmW : ∀ w ∈ m.support, w ∈ W := fun w hw ↦ by
    have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hw)
    have hle := hm w
    rw [indM_apply] at hle
    by_contra hnot; rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot)] at hle; omega
  rw [hfactor, coeff_aeval_partial_X emb hinj (shiftEval (splitProfX P x) P) m hm1]
  have hiff : (∀ w ∈ m.support, ∃ v, emb v = some w) ↔ (∀ w ∈ m.support, w.1 r = false) := by
    constructor
    · intro h w hw
      obtain ⟨v, hv⟩ := h w hw
      simp only [emb] at hv
      split_ifs at hv with hw' _
      have hval := congrArg Subtype.val (Option.some.inj hv)
      rw [← hval]; simp
    · intro h w hw
      refine ⟨Fin.removeNth r w.1, ?_⟩
      have hins : Fin.insertNth r false (Fin.removeNth r w.1) = w.1 := by
        rw [← h w hw]; exact Fin.insertNth_self_removeNth r w.1
      have hwlt : weight (Fin.insertNth r false (Fin.removeNth r w.1) : Vertex 5) < 4 := by
        rw [hins]; exact w.2
      have hsub : (⟨Fin.insertNth r false (Fin.removeNth r w.1), hwlt⟩ : InitialVertex 4) = w :=
        Subtype.ext hins
      simp only [emb, hwlt, ↓reduceDIte, hsub, hmW w hw, ↓reduceIte]
  split_ifs
  · congr 2
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dropLower, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, hev⟩
      simp only [emb] at hev
      split_ifs at hev with hw' _
      have hval := congrArg Subtype.val (Option.some.inj hev)
      refine ⟨w, hw, ?_⟩
      rw [← hval, Fin.removeNth_insertNth]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, hw, ?_⟩
      have hrw : w.1 r = false := (‹∀ w ∈ m.support, w.1 r = false›) w hw
      have hins : Fin.insertNth r false (Fin.removeNth r w.1) = w.1 := by
        rw [← hrw]; exact Fin.insertNth_self_removeNth r w.1
      have hwlt : weight (Fin.insertNth r false (Fin.removeNth r w.1) : Vertex 5) < 4 := by
        rw [hins]; exact w.2
      have hsub : (⟨Fin.insertNth r false (Fin.removeNth r w.1), hwlt⟩ : InitialVertex 4) = w :=
        Subtype.ext hins
      simp only [emb, hwlt, ↓reduceDIte, hsub, hmW w hw, ↓reduceIte]
  · exact absurd (hiff.mp ‹_›) ‹_›
  · exact absurd (hiff.mpr ‹_›) ‹_›
  · rfl

/-- Coefficient of the direct upper face evaluation `aeval f_i P` (where `f_i v = Φ (X w)` for
`wt < 4`, `C x₄` for `wt = 4`, `C x₅` for `top4V`) at ANY `m ≤ indM W`. -/
theorem coeff_perturbHom_upperDirect {P : MvPolynomial (Vertex 4) K}
    (_hMA : IsMultiAffine P) (_hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (_hreg : IsSplitRegular P x) (W : Finset (InitialVertex 4)) (i : Fin 5)
    (m : InitialVertex 4 →₀ ℕ) (hm : m ≤ indM W) :
    let Φ := perturbHom (splitBg5 x) W
    let fi : Vertex 4 → MvPolynomial (InitialVertex 4) K := fun v ↦
      if h : weight (Fin.insertNth i true v : Vertex 5) < 4 then Φ (X ⟨_, h⟩)
      else if weight (Fin.insertNth i true v : Vertex 5) = 4 then C (x4Val P x)
      else C (x5Val P x)
    (aeval fi P).coeff m =
      if ∀ w ∈ m.support, w.1 i = true then
        (shiftEval (splitProfY P x) P).coeff (indM (dropLower i m.support))
      else 0 := by
  intro Φ fi
  let emb : Vertex 4 → Option (InitialVertex 4) := fun v ↦
    if h : weight (Fin.insertNth i true v : Vertex 5) < 4 then
      if (⟨Fin.insertNth i true v, h⟩ : InitialVertex 4) ∈ W then
        some ⟨Fin.insertNth i true v, h⟩
      else none
    else none
  have hinj : ∀ v₁ v₂ w, emb v₁ = some w → emb v₂ = some w → v₁ = v₂ := by
    intro v₁ v₂ w h1 h2
    simp only [emb] at h1 h2
    split_ifs at h1 with hw1 hW1
    split_ifs at h2 with hw2 hW2
    have hval1 : Fin.insertNth i true v₁ = w.1 := congrArg Subtype.val (Option.some.inj h1)
    have hval2 : Fin.insertNth i true v₂ = w.1 := congrArg Subtype.val (Option.some.inj h2)
    have hrem := congrArg (Fin.removeNth i) (hval1.trans hval2.symm)
    simpa [Fin.removeNth_insertNth] using hrem
  have hfactor : aeval fi P =
      aeval (fun v ↦ Option.elim (emb v) (0 : MvPolynomial (InitialVertex 4) K) X)
        (shiftEval (splitProfY P x) P) := by
    rw [shiftEval]
    have hcomp :
        (aeval (R := K) (fun v ↦ Option.elim (emb v) (0 : MvPolynomial (InitialVertex 4) K) X)).toRingHom.comp
          (aeval (R := K) (fun v ↦ C (splitProfY P x v) + X v : Vertex 4 → MvPolynomial (Vertex 4) K)).toRingHom =
        (aeval (R := K) fi).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro v
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, map_add,
          aeval_C, algebraMap_eq]
        rcases weight_insertNth_true_cases i v with ⟨rfl, hw5⟩ | ⟨k, rfl, hw4, _⟩ | ⟨hle, hlt4⟩
        · simp only [fi, hw5, show ¬ (5 < 4) by decide, show ¬ (5 = 4) by decide, ↓reduceDIte,
            ↓reduceIte, emb, Option.elim_none, add_zero]
          congr 1
        · simp only [fi, hw4, show ¬ (4 < 4) by decide, ↓reduceDIte, ↓reduceIte, emb,
            Option.elim_none, add_zero]
          congr 1
          rw [splitProfY_eq_weightFin5]
          dsimp only
          rw [weightFin5_lagW3']; rfl
        · have hbg : splitBg5 x ⟨Fin.insertNth i true v, hlt4⟩ = splitProfY P x v := by
            simp only [splitBg5, splitProfY_eq_weightFin5]
            have hwv := weight_insertNth_true_eq' i v
            have hval : (⟨weight (Fin.insertNth i true v : Vertex 5), hlt4⟩ : Fin 4) =
                ⟨weight v + 1, by omega⟩ := Fin.ext hwv
            rw [hval]
            exact splitBg5_insertNth_true_eq x (x4Val P x) (x5Val P x) (weight v) hle (by omega) (by omega)
          simp only [fi, hlt4, ↓reduceDIte, Φ, perturbHom, aeval_X, emb, hbg]
          split_ifs <;> simp
    exact (RingHom.congr_fun hcomp P).symm
  have hm1 : ∀ w, m w ≤ 1 := fun w ↦ (hm w).trans (by rw [indM_apply]; split_ifs <;> omega)
  have hmW : ∀ w ∈ m.support, w ∈ W := fun w hw ↦ by
    have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hw)
    have hle := hm w
    rw [indM_apply] at hle
    by_contra hnot; rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot)] at hle; omega
  rw [hfactor, coeff_aeval_partial_X emb hinj (shiftEval (splitProfY P x) P) m hm1]
  have hiff : (∀ w ∈ m.support, ∃ v, emb v = some w) ↔ (∀ w ∈ m.support, w.1 i = true) := by
    constructor
    · intro h w hw
      obtain ⟨v, hv⟩ := h w hw
      simp only [emb] at hv
      split_ifs at hv with hw' _
      have hval := congrArg Subtype.val (Option.some.inj hv)
      rw [← hval]; simp
    · intro h w hw
      refine ⟨Fin.removeNth i w.1, ?_⟩
      have hins : Fin.insertNth i true (Fin.removeNth i w.1) = w.1 := by
        rw [← h w hw]; exact Fin.insertNth_self_removeNth i w.1
      have hwlt : weight (Fin.insertNth i true (Fin.removeNth i w.1) : Vertex 5) < 4 := by
        rw [hins]; exact w.2
      have hsub : (⟨Fin.insertNth i true (Fin.removeNth i w.1), hwlt⟩ : InitialVertex 4) = w :=
        Subtype.ext hins
      simp only [emb, hwlt, ↓reduceDIte, hsub, hmW w hw, ↓reduceIte]
  split_ifs
  · congr 2
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dropLower, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, hev⟩
      simp only [emb] at hev
      split_ifs at hev with hw' _
      have hval := congrArg Subtype.val (Option.some.inj hev)
      refine ⟨w, hw, ?_⟩
      rw [← hval, Fin.removeNth_insertNth]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, hw, ?_⟩
      have hiw : w.1 i = true := (‹∀ w ∈ m.support, w.1 i = true›) w hw
      have hins : Fin.insertNth i true (Fin.removeNth i w.1) = w.1 := by
        rw [← hiw]; exact Fin.insertNth_self_removeNth i w.1
      have hwlt : weight (Fin.insertNth i true (Fin.removeNth i w.1) : Vertex 5) < 4 := by
        rw [hins]; exact w.2
      have hsub : (⟨Fin.insertNth i true (Fin.removeNth i w.1), hwlt⟩ : InitialVertex 4) = w :=
        Subtype.ext hins
      simp only [emb, hwlt, ↓reduceDIte, hsub, hmW w hw, ↓reduceIte]
  · exact absurd (hiff.mp ‹_›) ‹_›
  · exact absurd (hiff.mpr ‹_›) ‹_›
  · rfl

private theorem split_face_eval_sum {P : MvPolynomial (Vertex 4) K}
    (d0 f0 rM : Vertex 4 → K) (a : K)
    (hd0 : ∀ w, d0 w = if weight w = 3 then a else 1)
    (hr0 : ∀ v, weight v ≠ 3 → rM v = 0) :
    (∑ v : Vertex 4, (∏ w ∈ Finset.univ.erase v, d0 w) * eval f0 (pderiv v P) * rM v) =
      a ^ 3 * ∑ k : Fin 4, eval f0 (pderiv (lagW3 k) P) * rM (lagW3 k) := by
  have hprod_d (k : Fin 4) : ∏ w ∈ Finset.univ.erase (lagW3 k), d0 w = a ^ 3 := by
    let S3 : Finset (Vertex 4) := (Finset.univ.image lagW3).erase (lagW3 k)
    have hsub : S3 ⊆ Finset.univ.erase (lagW3 k) := fun w hw ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, Finset.mem_univ w⟩
    rw [← Finset.prod_subset hsub]
    · have heq : ∏ w ∈ S3, d0 w = ∏ _w ∈ S3, a := by
        refine Finset.prod_congr rfl fun w hw ↦ ?_
        obtain ⟨k', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hw).2
        rw [hd0, ite_eq_left_iff.mpr (fun hc ↦ absurd (weight_lagW3' k') hc)]
      have hcard : S3.card = 3 := by
        have hmem : lagW3 k ∈ (Finset.univ : Finset (Fin 4)).image lagW3 :=
          Finset.mem_image_of_mem lagW3 (Finset.mem_univ k)
        rw [Finset.card_erase_of_mem hmem, Finset.card_image_of_injective _ (fun x y h ↦ lagW3_inj' x y h),
          Finset.card_fin]
      rw [heq, Finset.prod_const, hcard]
    · intro w hw hnot
      rw [hd0]
      have hne3 : weight w ≠ 3 := fun h3 ↦
        hnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, mem_image_lagW3_of_weight_three' w h3⟩)
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hne3)]
  let S4 : Finset (Vertex 4) := Finset.univ.image lagW3
  rw [← Finset.sum_subset (Finset.subset_univ S4)]
  · rw [Finset.sum_image (fun x _ y _ h ↦ lagW3_inj' x y h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hprod_d k, mul_assoc]
  · intro v _ hnot
    have hne3 : weight v ≠ 3 := fun h3 ↦ hnot (mem_image_lagW3_of_weight_three' v h3)
    rw [hr0 v hne3, mul_zero]

private theorem subZero_and_coeff_of_sub {σ : Type} {m₀ : σ →₀ ℕ}
    {u a b : MvPolynomial σ K} {c : K}
    (hu : u = a) (hsub_ab : SubZero m₀ (a - b)) (hsub_b : SubZero m₀ b)
    (hcb : b.coeff m₀ = 0) (hcab : (a - b).coeff m₀ = c) :
    SubZero m₀ u ∧ u.coeff m₀ = c := by
  have hd : u = (a - b) + b := by rw [hu, sub_add_cancel]
  refine ⟨by rw [hd]; exact subZero_add hsub_ab hsub_b, ?_⟩
  rw [hd, coeff_add_eq, hcb, add_zero, hcab]

private theorem crossPoly4_subZero_split_face [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) {x : Fin 4 → K} (hreg : IsSplitRegular P x)
    (W : Finset (InitialVertex 4)) (hW : W.Nonempty) (j : Fin 5)
    (hLsub : ∀ r : Fin 5, ∀ T ⊂ W, (∀ w ∈ T, w.1 r = false) →
      (shiftEval (splitProfX P x) P).coeff (indM (dropLower r T)) = 0)
    (hUj : ∀ T ⊆ W, (∀ w ∈ T, w.1 j = true) →
      (shiftEval (splitProfY P x) P).coeff (indM (dropLower j T)) = 0) :
    SubZero (indM W) (perturbHom (splitBg5 x) W (upperU4 P (x5Val P x) j)) ∧
    (perturbHom (splitBg5 x) W (upperU4 P (x5Val P x) j)).coeff (indM W) =
      -(eval x (allDegA P) ^ 3 *
        ∑ k : Fin 4, eval (splitProfY P x) (pderiv (lagW3 k) P) *
          (if ∀ w ∈ W, w.1 (j.succAbove k) = false then
            (shiftEval (splitProfX P x) P).coeff (indM (dropLower (j.succAbove k) W)) else 0)) := by
  let Φ := perturbHom (splitBg5 x) W
  let mW : InitialVertex 4 →₀ ℕ := indM W
  have hmW_ne : mW ≠ 0 := indM_ne_zero hW
  have hΦ0 (w : InitialVertex 4) : eval 0 (Φ (X w)) = splitBg5 x w := by
    simp only [Φ, perturbHom, aeval_X, map_add, eval_C]
    split_ifs <;> simp
  have heval0 (p : MvPolynomial (InitialVertex 4) K) :
      (Φ p).coeff 0 = eval (splitBg5 x) p := by
    rw [coeff_zero_eq_eval_zero]
    have hcomp : (MvPolynomial.eval (0 : InitialVertex 4 → K)).comp Φ.toRingHom =
        MvPolynomial.eval (splitBg5 x) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro w
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_X]
        exact hΦ0 w
    exact RingHom.congr_fun hcomp p
  have hsupp_eq (m : InitialVertex 4 →₀ ℕ) (hm : m ≤ mW) : m = indM m.support ∧ m.support ⊆ W := by
    have hsub : m.support ⊆ W := fun w hw ↦ by
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hw)
      have hle := hm w
      rw [indM_apply] at hle
      by_contra hnot; rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot)] at hle; omega
    refine ⟨?_, hsub⟩
    ext w; rw [indM_apply]
    by_cases hw : w ∈ m.support
    · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hw hc)]
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hw)
      have hle : m w ≤ 1 := (hm w).trans (by rw [indM_apply]; split_ifs <;> omega)
      omega
    · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hw)]; exact Finsupp.notMem_support_iff.mp hw
  let n : Vertex 4 → MvPolynomial (InitialVertex 4) K := fun v ↦ Φ (upperN4 (polyFn P) (C (x5Val P x)) j v)
  let d : Vertex 4 → MvPolynomial (InitialVertex 4) K := fun v ↦ Φ (upperD4 (polyFn P) 1 j v)
  let f : Vertex 4 → MvPolynomial (InitialVertex 4) K := fun v ↦
    if h : weight (Fin.insertNth j true v : Vertex 5) < 4 then Φ (X ⟨_, h⟩)
    else if weight (Fin.insertNth j true v : Vertex 5) = 4 then C (x4Val P x)
    else C (x5Val P x)
  let r_vec : Vertex 4 → MvPolynomial (InitialVertex 4) K := fun v ↦
    if weight (Fin.insertNth j true v : Vertex 5) < 4 then 0
    else if weight (Fin.insertNth j true v : Vertex 5) = 4 then
      -(Φ (lowerB4 (polyFn P) (missCoord (Fin.insertNth j true v))) +
        C (x4Val P x) * Φ (lowerA4 (polyFn P) (missCoord (Fin.insertNth j true v))))
    else 0
  have hn : ∀ v, n v = d v * f v + r_vec v := fun v ↦ by
    rcases weight_insertNth_true_cases j v with ⟨rfl, hw5⟩ | ⟨k, rfl, hw4, hmiss⟩ | ⟨_, hlt4⟩
    · simp [n, d, f, r_vec, upperN4, upperD4, hw5]
    · simp only [n, d, f, r_vec, upperN4, upperD4, hw4, show ¬ (4 < 4) by decide, ↓reduceDIte,
        ↓reduceIte, map_neg, hmiss]
      ring
    · simp [n, d, f, r_vec, upperN4, upperD4, hlt4]
  have hr : ∀ v, SubZero mW (r_vec v) := fun v ↦ by
    rcases weight_insertNth_true_cases j v with ⟨rfl, hw5⟩ | ⟨k, rfl, hw4, hmiss⟩ | ⟨_, hlt4⟩
    · simp only [r_vec, hw5, show ¬ (5 < 4) by decide, show ¬ (5 = 4) by decide, ↓reduceIte]
      exact subZero_zero mW
    · simp only [r_vec, hw4, show ¬ (4 < 4) by decide, ↓reduceIte, hmiss]
      refine subZero_neg fun m hm hne ↦ ?_
      rw [coeff_perturbHom_lowerL hMA x W (j.succAbove k) m hm]
      split_ifs with hall
      · obtain ⟨hmeq, hsub⟩ := hsupp_eq m hm
        have hssub : m.support ⊂ W := Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq ↦ hne (hmeq.trans (congrArg indM heq))⟩
        exact hLsub (j.succAbove k) m.support hssub hall
      · rfl
    · simp only [r_vec, hlt4, ↓reduceIte]
      exact subZero_zero mW
  have hlin := homog4_subZero_linearize hmW_ne hMA n d f r_vec hn hr
  have hUeq : Φ (upperU4 P (x5Val P x) j) = homog4 (polyFn P) n d := by
    rw [upperU4_eq_homog4, map_homog4]
  have hdir0 : ∀ m, m ≤ mW → (aeval f P).coeff m = 0 := fun m hm ↦ by
    rw [coeff_perturbHom_upperDirect hMA hΔ hreg W j m hm]
    split_ifs with hall
    · exact hUj m.support (hsupp_eq m hm).2 hall
    · rfl
  have hprod_dir_sub : SubZero mW ((∏ v, d v) * aeval f P) := by
    rw [mul_comm]
    exact subZero_mul (fun m hm _ ↦ hdir0 m hm) _
  have hprod_dir_mW : ((∏ v, d v) * aeval f P).coeff mW = 0 := by
    rw [mul_comm, coeff_mul_of_subZero (fun m hm _ ↦ hdir0 m hm), hdir0 mW le_rfl, zero_mul]
  obtain ⟨hsub, hcoeff⟩ := subZero_and_coeff_of_sub hUeq hlin.1 hprod_dir_sub hprod_dir_mW hlin.2
  refine ⟨hsub, hcoeff.trans ?_⟩
  have hf0 : (fun w ↦ (f w).coeff 0) = splitProfY P x := by
    funext w
    rcases weight_insertNth_true_cases j w with ⟨rfl, hw5⟩ | ⟨k, rfl, hw4, _⟩ | ⟨hle, hlt4⟩
    · simp only [f, hw5, show ¬ (5 < 4) by decide, show ¬ (5 = 4) by decide, ↓reduceDIte,
        ↓reduceIte, coeff_C, splitProfY_eq_weightFin5, weightFin5_top4V']
      rfl
    · simp only [f, hw4, show ¬ (4 < 4) by decide, ↓reduceDIte, ↓reduceIte, coeff_C,
        splitProfY_eq_weightFin5, weightFin5_lagW3']
      rfl
    · simp only [f, hlt4, ↓reduceDIte, heval0, eval_X, splitBg5, splitProfY_eq_weightFin5]
      have hwv := weight_insertNth_true_eq' j w
      have hval : (⟨weight (Fin.insertNth j true w : Vertex 5), hlt4⟩ : Fin 4) =
          ⟨weight w + 1, by omega⟩ := Fin.ext hwv
      rw [hval]
      exact splitBg5_insertNth_true_eq x (x4Val P x) (x5Val P x) (weight w) hle (by omega) (by omega)
  have hd0 (w : Vertex 4) : (d w).coeff 0 =
      if weight w = 3 then eval x (allDegA P) else 1 := by
    simp only [d, heval0]
    rcases weight_insertNth_true_cases j w with ⟨rfl, hw5⟩ | ⟨k, rfl, hw4, hmiss⟩ | ⟨hle, hlt4⟩
    · simp [upperD4, hw5, weight_top4V_eq']
    · simp only [upperD4, hw4, show ¬ (4 < 4) by decide, ↓reduceIte, hmiss, weight_lagW3']
      exact eval_lowerA4_splitBg5 hMA x (j.succAbove k)
    · have hne3 : weight w ≠ 3 := by omega
      simp [upperD4, hlt4, hne3]
  have hr0 (v : Vertex 4) (hv : weight v ≠ 3) : (r_vec v).coeff mW = 0 := by
    rcases weight_insertNth_true_cases j v with ⟨rfl, hw5⟩ | ⟨k, rfl, _, _⟩ | ⟨_, hlt4⟩
    · simp [r_vec, hw5]
    · exact absurd (weight_lagW3' k) hv
    · simp [r_vec, hlt4]
  rw [hf0, split_face_eval_sum (fun w ↦ (d w).coeff 0) (splitProfY P x) (fun v ↦ (r_vec v).coeff mW)
    (eval x (allDegA P)) hd0 hr0, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_neg]
  congr 1
  rcases weight_insertNth_true_cases j (lagW3 k) with ⟨ht, _⟩ | ⟨k', hk', hw4, hmiss⟩ | ⟨hle, _⟩
  · exact absurd ht (lagW3_ne_top4V' k)
  · have hk_eq : k' = k := lagW3_inj' k' k hk'.symm
    rw [hk_eq] at hmiss
    simp only [r_vec, hw4, show ¬ (4 < 4) by decide, ↓reduceIte, hmiss, coeff_neg]
    rw [coeff_perturbHom_lowerL hMA x W (j.succAbove k) mW le_rfl]
    have hsuppW : mW.support = W := by
      ext w; simp only [mW, Finsupp.mem_support_iff, indM_apply]
      by_cases hw : w ∈ W <;> simp [hw]
    rw [hsuppW]
  · have := weight_lagW3' k; omega

/-- **Split-Layer Minimal-Order `crossPoly4` Formula (`W` nonempty, no active `direct_i/l`):**
if for all `r : Fin 5` every proper nonempty `T ⊂ W` with `∀ w ∈ T, w.1 r = false` has
`(shiftEval X P).coeff (indM (dropLower r T)) = 0`, and for `i, l` every `T ⊆ W` with
`∀ w ∈ T, w.1 i = true` (resp. `l`) has `(shiftEval Y P).coeff (indM (dropLower i T)) = 0`,
then `∑ k : Fin 4, G_{lagW3 k}(Y) * L_{i.succAbove k}(W) = ∑ k : Fin 4, G_{lagW3 k}(Y) * L_{l.succAbove k}(W)`! -/
theorem crossPoly4_subZero_split_sum_eq [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K} (hreg : IsSplitRegular P x)
    (W : Finset (InitialVertex 4)) (hW : W.Nonempty) (i l : Fin 5)
    (hLsub : ∀ r : Fin 5, ∀ T ⊂ W, (∀ w ∈ T, w.1 r = false) →
      (shiftEval (splitProfX P x) P).coeff (indM (dropLower r T)) = 0)
    (hUi : ∀ T ⊆ W, (∀ w ∈ T, w.1 i = true) →
      (shiftEval (splitProfY P x) P).coeff (indM (dropLower i T)) = 0)
    (hUl : ∀ T ⊆ W, (∀ w ∈ T, w.1 l = true) →
      (shiftEval (splitProfY P x) P).coeff (indM (dropLower l T)) = 0) :
    (∑ k : Fin 4, eval (splitProfY P x) (pderiv (lagW3 k) P) *
      (if ∀ w ∈ W, w.1 (i.succAbove k) = false then
        (shiftEval (splitProfX P x) P).coeff (indM (dropLower (i.succAbove k) W)) else 0)) =
    (∑ k : Fin 4, eval (splitProfY P x) (pderiv (lagW3 k) P) *
      (if ∀ w ∈ W, w.1 (l.succAbove k) = false then
        (shiftEval (splitProfX P x) P).coeff (indM (dropLower (l.succAbove k) W)) else 0)) := by
  have hΦ0 (w : InitialVertex 4) : eval 0 (perturbHom (splitBg5 x) W (X w)) = splitBg5 x w := by
    simp only [perturbHom, aeval_X, map_add, eval_C]
    split_ifs <;> simp
  obtain ⟨hi_sub, hi_coeff⟩ := crossPoly4_subZero_split_face hMA hΔ hreg W hW i hLsub hUi
  obtain ⟨hl_sub, hl_coeff⟩ := crossPoly4_subZero_split_face hMA hΔ hreg W hW l hLsub hUl
  have heq := crossPoly4_subZero_eq hMA hc hΔ hreg (perturbHom (splitBg5 x) W) hΦ0 i l hi_sub hl_sub
  rw [hi_coeff, hl_coeff] at heq
  have hneg := neg_inj.mp heq
  exact mul_left_cancel₀ (pow_ne_zero 3 hreg.2.2.1) hneg

/-! ### Binary-Weight Strong Induction for `m₀ = 0, N = {1, 2, 3}` (and `m₀ = 3, N = {0, 1, 2}`) -/

private def vertBinWeight (v : Vertex 4) : ℕ :=
  (if v 0 then 8 else 0) + (if v 1 then 4 else 0) + (if v 2 then 2 else 0) + (if v 3 then 1 else 0)

private def setBinWeight (S : Finset (Vertex 4)) : ℕ :=
  ∑ v ∈ S, vertBinWeight v

private theorem insertNth_zero_false_weight (v : Vertex 4) (hv0 : v 0 = false) :
    weight (Fin.insertNth (0 : Fin 5) false v : Vertex 5) < 4 := by
  revert v hv0; decide

private theorem dropLower_insert0_off0 (v : Vertex 4) (hv0 : v 0 = false) (r : Fin 5) :
    Fin.removeNth r (Fin.insertNth (0 : Fin 5) false v : Vertex 5) 0 = false := by
  revert v hv0 r; decide

private theorem dropLower_insert0_binWeight_le (v : Vertex 4) (hv0 : v 0 = false) (r : Fin 5) :
    vertBinWeight (Fin.removeNth r (Fin.insertNth (0 : Fin 5) false v : Vertex 5)) ≤ vertBinWeight v := by
  revert v hv0 r; decide

private theorem dropLower_insert0_binWeight_lt (v : Vertex 4) (hv0 : v 0 = false) (r : Fin 5)
    (hvr : (Fin.insertNth (0 : Fin 5) false v : Vertex 5) r = false)
    (hprev : ∃ c : Fin 4, c.val < r.val ∧ v c = true) :
    vertBinWeight (Fin.removeNth r (Fin.insertNth (0 : Fin 5) false v : Vertex 5)) < vertBinWeight v := by
  revert v hv0 r hvr hprev; decide

private theorem dropLower_insert0_eq_self (v : Vertex 4) (hv0 : v 0 = false) (r : Fin 5)
    (hvr : (Fin.insertNth (0 : Fin 5) false v : Vertex 5) r = false)
    (hprev : ∀ c : Fin 4, c.val < r.val → v c = false) :
    Fin.removeNth r (Fin.insertNth (0 : Fin 5) false v : Vertex 5) = v := by
  revert v hv0 r hvr hprev; decide

private theorem removeNth_one_insertNth_zero (a : Vertex 4) (h0 : a 0 = false) :
    Fin.removeNth (1 : Fin 5) (Fin.insertNth (0 : Fin 5) false a : Vertex 5) = a := by
  revert a h0; decide

/-- **All-Degree Off-Facet Multilinear Vanishing (`m₀ = 0, N = {1, 2, 3}`, ALL degrees `d ≤ 16`)**:
for EVERY `S ⊆ {v : v 0 = false}` and EVERY split-regular `x : Fin 4 → K`,
`(shiftEval (splitProfX P x) P).coeff (indM S) = 0`! -/
theorem shiftEval_coeff_off0_eq_zero_of_m0_zero_N123 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hregPoly : splitRegPoly P ≠ 0)
    (hfac : ∀ v : Vertex 4, v 0 = false → clearedGradY P v = 0)
    (hN123 : ∀ n : Fin 4, n ≠ 0 → clearedGradY P (lagW3 n) ≠ 0) :
    ∀ (k : ℕ) (S : Finset (Vertex 4)), S.card = k → (∀ v ∈ S, v 0 = false) →
      ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha P) ≠ 0 →
        (shiftEval (splitProfX P x) P).coeff (indM S) = 0 := by
  classical
  have hclear (S : Finset (Vertex 4)) :
      ∃ Q : MvPolynomial (Fin 4) K, ∃ d : ℕ,
        ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha P) ≠ 0 →
          eval x Q = eval (midTriple x) (allDegAlpha P) ^ d *
            (shiftEval (splitProfX P x) P).coeff (indM S) := by
    let cPoly : MvPolynomial (Vertex 4) K :=
      ∑ d ∈ P.support,
        if indM S ≤ d then
          C (P.coeff d) * ∏ v ∈ d.support \ S, X v
        else 0
    have hcPoly_eval (bg : Vertex 4 → K) :
        (shiftEval bg P).coeff (indM S) = eval bg cPoly := by
      have hdeg (d : Vertex 4 →₀ ℕ) (hd : d ∈ P.support) (v : Vertex 4) : d v ≤ 1 :=
        (monomial_le_degreeOf v hd).trans (hMA v)
      conv_lhs => rw [shiftEval, P.as_sum, map_sum, coeff_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdm : d = indM d.support := by
        ext v; rw [indM_apply]
        by_cases hv : v ∈ d.support
        · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hv hc)]
          have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv); have := hdeg d hd v; omega
        · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hv)]
          exact Finsupp.notMem_support_iff.mp hv
      have haev : aeval (fun v ↦ (C (bg v) + X v : MvPolynomial (Vertex 4) K)) (monomial d (P.coeff d)) =
          C (P.coeff d) * ∏ v ∈ d.support, (C (bg v) + X v) := by
        rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
        congr 1
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        have hle := hdeg d hd v
        have h1 : d v = 1 := by omega
        rw [h1, pow_one]
      rw [haev, coeff_C_mul]
      have hprod_exp (T : Finset (Vertex 4)) :
          ∏ v ∈ T, (C (bg v) + X v : MvPolynomial (Vertex 4) K) =
            ∑ U ∈ T.powerset, C (∏ v ∈ T \ U, bg v) * monomial (indM U) 1 := by
        induction T using Finset.induction_on with
        | empty => simp [indM, monomial_zero']
        | @insert a T ha ih =>
          rw [Finset.prod_insert ha, ih, Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun U hU ↦ ?_
          have haU : a ∉ U := fun h ↦ ha (Finset.mem_powerset.mp hU h)
          have h1 : insert a T \ U = insert a (T \ U) := Finset.insert_sdiff_of_notMem _ haU
          have h2 : insert a T \ insert a U = T \ U := by
            rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem ha]
          have h3 : indM (insert a U) = Finsupp.single a 1 + indM U := by
            simp [indM, Finset.sum_insert haU]
          have hXmul : X a * monomial (indM U) (1 : K) = monomial (Finsupp.single a 1 + indM U) 1 := by
            rw [show (X a : MvPolynomial (Vertex 4) K) = monomial (Finsupp.single a 1) 1 from rfl,
              monomial_mul_monomial, one_mul]
          rw [h1, h2, h3, Finset.prod_insert (fun h ↦ ha (Finset.mem_sdiff.mp h).1), map_mul,
            add_mul]
          have hterm2 : X a * (C (∏ v ∈ T \ U, bg v) * monomial (indM U) 1) =
              C (∏ v ∈ T \ U, bg v) * monomial (Finsupp.single a 1 + indM U) 1 := by
            rw [← mul_assoc, mul_comm (X a), mul_assoc, hXmul]
          rw [hterm2]; ring
      rw [hprod_exp d.support, coeff_sum]
      have hle_iff : indM S ≤ d ↔ S ⊆ d.support := by
        conv_lhs => rw [hdm]
        exact indM_le_iff
      by_cases hsub : S ⊆ d.support
      · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd (hle_iff.mpr hsub) hc)]
        rw [Finset.sum_eq_single S]
        · rw [coeff_C_mul, coeff_monomial, ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc), mul_one,
            map_mul, eval_C, map_prod]
          simp
        · intro U _ hne
          rw [coeff_C_mul, coeff_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd (indM_injective h) hne), mul_zero]
        · intro hnot; exact absurd (Finset.mem_powerset.mpr hsub) hnot
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hle_iff.mp h) hsub), map_zero]
        have hzero : ∑ U ∈ d.support.powerset,
            (C (∏ v ∈ d.support \ U, bg v) * monomial (indM U) 1).coeff (indM S) = 0 := by
          refine Finset.sum_eq_zero fun U hU ↦ ?_
          have hne : U ≠ S := fun h ↦ hsub (h ▸ Finset.mem_powerset.mp hU)
          rw [coeff_C_mul, coeff_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd (indM_injective h) hne), mul_zero]
        rw [hzero, mul_zero]
    let α4 : MvPolynomial (Fin 4) K := rename Fin.succ (allDegAlpha P)
    let β4 : MvPolynomial (Fin 4) K := rename Fin.succ (allDegBeta P)
    let D := cPoly.totalDegree
    let wtFin4 (v : Vertex 4) (hne : v ≠ top4V) : Fin 4 :=
      ⟨weight v, by revert v hne; decide⟩
    let cleared : MvPolynomial (Fin 4) K :=
      ∑ m ∈ cPoly.support,
        C (cPoly.coeff m) * α4 ^ (D - m top4V) * (-β4) ^ (m top4V) *
          ∏ u ∈ (m.support.erase top4V).attach,
            (X (wtFin4 u.1 (Finset.mem_erase.mp u.2).1) : MvPolynomial (Fin 4) K) ^ (m u.1)
    refine ⟨cleared, D, fun x hα ↦ ?_⟩
    conv_rhs => rw [hcPoly_eval]; arg 2; rw [eval_eq']
    simp only [cleared, map_sum, map_mul, eval_C, map_pow, map_neg, map_prod, eval_X,
      α4, β4, eval_rename]
    have hcomp : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := by funext i; fin_cases i <;> rfl
    rw [hcomp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hleD : m top4V ≤ D := by
      have h1 : m top4V ≤ m.sum (fun _ e ↦ e) := by
        by_cases ht : top4V ∈ m.support
        · exact Finset.single_le_sum (f := fun v ↦ m v) (fun _ _ ↦ Nat.zero_le _) ht
        · rw [Finsupp.notMem_support_iff.mp ht]; exact Nat.zero_le _
      exact h1.trans (Finset.le_sup (f := fun s : Vertex 4 →₀ ℕ ↦ s.sum fun _ e ↦ e) hm)
    have hprod_split :
        ∏ i : Vertex 4, splitProfX P x i ^ m i =
          (x4Val P x) ^ m top4V *
            ∏ u ∈ (m.support.erase top4V).attach, x (wtFin4 u.1 (Finset.mem_erase.mp u.2).1) ^ m u.1 := by
      have hsupp_prod : ∏ i : Vertex 4, splitProfX P x i ^ m i =
          ∏ i ∈ m.support, splitProfX P x i ^ m i := by
        rw [← Finset.prod_subset (Finset.subset_univ m.support)]
        intro v _ hv; rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
      rw [hsupp_prod]
      have hrest : ∏ v ∈ m.support.erase top4V, splitProfX P x v ^ m v =
          ∏ u ∈ (m.support.erase top4V).attach, x (wtFin4 u.1 (Finset.mem_erase.mp u.2).1) ^ m u.1 := by
        rw [← Finset.prod_attach (m.support.erase top4V) (fun v ↦ splitProfX P x v ^ m v)]
        refine Finset.prod_congr rfl fun ⟨v, hv⟩ _ ↦ ?_
        have hne : v ≠ top4V := (Finset.mem_erase.mp hv).1
        congr 1
        rw [splitProfX_eq_weightFin5]
        dsimp only
        have hwf : weightFin5 v = (wtFin4 v hne).castSucc := Fin.ext rfl
        rw [hwf]; generalize wtFin4 v hne = k; fin_cases k <;> rfl
      by_cases ht : top4V ∈ m.support
      · rw [← Finset.mul_prod_erase _ _ ht, hrest]
        congr 1
      · have hm0 : m top4V = 0 := Finsupp.notMem_support_iff.mp ht
        rw [hm0, pow_zero, one_mul, ← hrest, Finset.erase_eq_of_notMem ht]
    rw [hprod_split, x4Val]
    have hpow : eval (midTriple x) (allDegAlpha P) ^ D =
        eval (midTriple x) (allDegAlpha P) ^ (D - m top4V) *
          eval (midTriple x) (allDegAlpha P) ^ m top4V := by
      rw [← pow_add, Nat.sub_add_cancel hleD]
    rw [hpow, div_pow]
    have hαp : eval (midTriple x) (allDegAlpha P) ^ m top4V ≠ 0 := pow_ne_zero _ hα
    field_simp [hαp]
  let Z : MvPolynomial (Fin 4) K :=
    splitRegPoly P * clearedGradY P (lagW3 1) * clearedGradY P (lagW3 2) * clearedGradY P (lagW3 3)
  have hZ_ne : Z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hregPoly (hN123 1 (by decide))) (hN123 2 (by decide)))
      (hN123 3 (by decide))
  have hdens (S : Finset (Vertex 4))
      (hloc : ∀ x : Fin 4 → K, eval x Z ≠ 0 → (shiftEval (splitProfX P x) P).coeff (indM S) = 0) :
      ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha P) ≠ 0 →
        (shiftEval (splitProfX P x) P).coeff (indM S) = 0 := by
    obtain ⟨Q, d, hQ⟩ := hclear S
    have hQ0 : Q = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hZ_ne fun x hx ↦ ?_
      have hx' := hx
      simp only [Z, map_mul, mul_ne_zero_iff] at hx'
      have hsr := (eval_splitRegPoly_ne_zero_iff P x).mp hx'.1.1.1
      rw [hQ x hsr.1, hloc x hx, mul_zero]
    intro x hα
    have h0 := hQ x hα
    rw [hQ0, map_zero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero d hα)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
    by_cases hk0 : k = 0
    · subst hk0
      intro S hSc _ x hα
      have hSe : S = ∅ := Finset.card_eq_zero.mp hSc
      subst hSe
      simp only [indM, Finset.sum_empty, coeff_zero_eq_eval_zero, shiftEval]
      have hcomp : (MvPolynomial.eval (0 : Vertex 4 → K)).comp
          (aeval (fun v ↦ C (splitProfX P x v) + X v : Vertex 4 → MvPolynomial (Vertex 4) K)).toRingHom =
          MvPolynomial.eval (splitProfX P x) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro v; simp
      exact (RingHom.congr_fun hcomp P).trans (eval_splitProfX_eq_zero hMA hΔ hα)
    by_cases hk1 : k = 1
    · subst hk1
      intro S hSc hoff
      refine hdens S fun x hx ↦ ?_
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hSc
      have hv0 : v 0 = false := hoff v (Finset.mem_singleton_self v)
      simp only [Z, map_mul, mul_ne_zero_iff] at hx
      have hsr := (eval_splitRegPoly_ne_zero_iff P x).mp hx.1.1.1
      rw [coeff_shiftEval_singleton hMA]
      have hGX0 := clearedGradX_off_eq_zero_of_m0_zero_N123 hMA hc hΔ hregPoly hfac hN123 v hv0
      have h0 := congrArg (MvPolynomial.eval x) hGX0
      rw [map_zero, eval_clearedGradX P v x hsr.1] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hsr.1)
    have hk2 : 2 ≤ k := by omega
    suffices hweight : ∀ w : ℕ, ∀ S : Finset (Vertex 4),
        setBinWeight S = w → S.card = k → (∀ v ∈ S, v 0 = false) →
        ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha P) ≠ 0 →
          (shiftEval (splitProfX P x) P).coeff (indM S) = 0 by
      exact fun S hSc hoff ↦ hweight (setBinWeight S) S rfl hSc hoff
    intro w
    induction w using Nat.strong_induction_on with
    | _ w ihw =>
      intro S hSw hSc hoff
      refine hdens S fun x hx ↦ ?_
      simp only [Z, map_mul, mul_ne_zero_iff] at hx
      have hsr : IsSplitRegular P x := (eval_splitRegPoly_ne_zero_iff P x).mp hx.1.1.1
      have hG_ne (n : Fin 4) (hn0 : n ≠ 0) :
          eval (splitProfY P x) (pderiv (lagW3 n) P) ≠ 0 := by
        have hY : eval x (clearedGradY P (lagW3 n)) ≠ 0 := by
          fin_cases n
          · exact absurd rfl hn0
          · exact hx.1.1.2
          · exact hx.1.2
          · exact hx.2
        rw [eval_clearedGradY P (lagW3 n) x hsr.1 hsr.2.1] at hY
        exact right_ne_zero_of_mul hY
      have hG0 : eval (splitProfY P x) (pderiv (lagW3 0) P) = 0 :=
        (clearedGradY_eq_zero_iff_eval_split hregPoly (lagW3 0)).mp (hfac (lagW3 0) (by decide)) x hsr
      obtain ⟨v₁, hv₁, v₂, hv₂, hvne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hex_n : ∃ n : Fin 4, n ≠ 0 ∧ v₁ n ≠ v₂ n := by
        by_contra hall; push Not at hall
        apply hvne; funext c
        by_cases hc0 : c = 0
        · subst hc0; rw [hoff v₁ hv₁, hoff v₂ hv₂]
        · exact hall c hc0
      obtain ⟨n, hn0, hdiff_n⟩ := hex_n
      have hft : (∃ vf ∈ S, vf n = false) ∧ (∃ vt ∈ S, vt n = true) := by
        cases h1 : v₁ n <;> cases h2 : v₂ n
        · exact absurd (h1.trans h2.symm) hdiff_n
        · exact ⟨⟨v₁, hv₁, h1⟩, ⟨v₂, hv₂, h2⟩⟩
        · exact ⟨⟨v₂, hv₂, h2⟩, ⟨v₁, hv₁, h1⟩⟩
        · exact absurd (h1.trans h2.symm) hdiff_n
      obtain ⟨⟨vf, hvfS, hvfn⟩, ⟨vt, hvtS, hvtn⟩⟩ := hft
      let lift0 (v : Vertex 4) (hv0 : v 0 = false) : InitialVertex 4 :=
        ⟨Fin.insertNth (0 : Fin 5) false v, insertNth_zero_false_weight v hv0⟩
      let W : Finset (InitialVertex 4) := S.attach.image fun ⟨v, hv⟩ ↦ lift0 v (hoff v hv)
      have hW_ne : W.Nonempty := by
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        exact ⟨lift0 v (hoff v hv), Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩⟩
      have hW_card : W.card = k := by
        rw [Finset.card_image_of_injective]
        · simpa using hSc
        · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
          have hval : (Fin.insertNth (0 : Fin 5) false a : Vertex 5) =
              (Fin.insertNth (0 : Fin 5) false b : Vertex 5) := by
            simpa [lift0] using congrArg Subtype.val h
          exact Subtype.ext (by simpa using congrArg (Fin.removeNth (0 : Fin 5)) hval)
      have hdrop_off (T : Finset (InitialVertex 4)) (hTW : T ⊆ W) (r : Fin 5) :
          ∀ v ∈ dropLower r T, v 0 = false := by
        intro v hv
        obtain ⟨u, huT, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp (hTW huT)
        exact dropLower_insert0_off0 a (hoff a ha) r
      have hLsub : ∀ r : Fin 5, ∀ T ⊂ W, (∀ u ∈ T, u.1 r = false) →
          (shiftEval (splitProfX P x) P).coeff (indM (dropLower r T)) = 0 := by
        intro r T hTW _
        have hcard_lt : (dropLower r T).card < k :=
          (Finset.card_image_le).trans_lt (by rw [← hW_card]; exact Finset.card_lt_card hTW)
        exact ihk (dropLower r T).card hcard_lt (dropLower r T) rfl
          (hdrop_off T hTW.1 r) x hsr.1
      have hU0 : ∀ T ⊆ W, (∀ u ∈ T, u.1 0 = true) →
          (shiftEval (splitProfY P x) P).coeff (indM (dropLower 0 T)) = 0 := by
        intro T hTW hall
        have hTe : T = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun u hu ↦ ?_
          obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp (hTW hu)
          have h0 := hall _ hu
          simp [lift0] at h0
        subst hTe
        have hde : dropLower 0 (∅ : Finset (InitialVertex 4)) = ∅ := by simp [dropLower]
        rw [hde, splitProfY_eq_splitProfX_shift]
        exact ihk 0 (by omega) ∅ Finset.card_empty (fun _ h ↦ absurd h (Finset.notMem_empty _))
          (shift4Val P x) hsr.2.1
      have hUl : ∀ T ⊆ W, (∀ u ∈ T, u.1 n.succ = true) →
          (shiftEval (splitProfY P x) P).coeff (indM (dropLower n.succ T)) = 0 := by
        intro T hTW hall
        have hssub : T ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨hTW, fun heq ↦ by
          subst heq
          have hmem : lift0 vf (hoff vf hvfS) ∈ W :=
            Finset.mem_image.mpr ⟨⟨vf, hvfS⟩, Finset.mem_attach _ _, rfl⟩
          have h1 := hall _ hmem
          simp [lift0, hvfn] at h1⟩
        have hcard_lt : (dropLower n.succ T).card < k :=
          (Finset.card_image_le).trans_lt (by rw [← hW_card]; exact Finset.card_lt_card hssub)
        rw [splitProfY_eq_splitProfX_shift]
        exact ihk (dropLower n.succ T).card hcard_lt (dropLower n.succ T) rfl
          (hdrop_off T hTW n.succ) (shift4Val P x) hsr.2.1
      have hsum := crossPoly4_subZero_split_sum_eq hMA hc hΔ hsr W hW_ne 0 n.succ hLsub hU0 hUl
      let Lval (r : Fin 5) : K :=
        if ∀ u ∈ W, u.1 r = false then
          (shiftEval (splitProfX P x) P).coeff (indM (dropLower r W))
        else 0
      have hL1 : Lval 1 = (shiftEval (splitProfX P x) P).coeff (indM S) := by
        have hall1 : ∀ u ∈ W, u.1 1 = false := by
          intro u hu
          obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hu
          simp [lift0, hoff a ha]
        have hdrop1 : dropLower 1 W = S := by
          ext v; simp only [dropLower, Finset.mem_image, W]
          constructor
          · rintro ⟨_, ⟨⟨a, ha⟩, _, rfl⟩, rfl⟩
            rw [removeNth_one_insertNth_zero a (hoff a ha)]; exact ha
          · intro hv
            refine ⟨lift0 v (hoff v hv), ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
            exact removeNth_one_insertNth_zero v (hoff v hv)
        dsimp only [Lval]
        rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hall1 hc), hdrop1]
      have hLn_zero : Lval n.succ = 0 := by
        have hnot : ¬ ∀ u ∈ W, u.1 n.succ = false := by
          intro hall
          have hmem : lift0 vt (hoff vt hvtS) ∈ W :=
            Finset.mem_image.mpr ⟨⟨vt, hvtS⟩, Finset.mem_attach _ _, rfl⟩
          have h := hall _ hmem
          simp [lift0, hvtn] at h
        dsimp only [Lval]
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot)]
      have hLval_eq_of_zero (r : Fin 5)
          (hvr : ∀ v ∈ S, (Fin.insertNth (0 : Fin 5) false v : Vertex 5) r = false)
          (hprev : ∀ v ∈ S, ∀ c : Fin 4, c.val < r.val → v c = false) :
          Lval r = (shiftEval (splitProfX P x) P).coeff (indM S) := by
        have hallr : ∀ u ∈ W, u.1 r = false := by
          intro u hu
          obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hu
          exact hvr a ha
        have hdropr : dropLower r W = S := by
          ext v; simp only [dropLower, Finset.mem_image, W]
          constructor
          · rintro ⟨_, ⟨⟨a, ha⟩, _, rfl⟩, rfl⟩
            rw [dropLower_insert0_eq_self a (hoff a ha) r (hvr a ha) (hprev a ha)]
            exact ha
          · intro hv
            refine ⟨lift0 v (hoff v hv), ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
            exact dropLower_insert0_eq_self v (hoff v hv) r (hvr v hv) (hprev v hv)
        dsimp only [Lval]
        rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hallr hc), hdropr]
      have hLval_zero_of_lt (r : Fin 5)
          (hvr : ∀ v ∈ S, (Fin.insertNth (0 : Fin 5) false v : Vertex 5) r = false)
          (hprev : ∃ v ∈ S, ∃ c : Fin 4, c.val < r.val ∧ v c = true) :
          Lval r = 0 := by
        have hallr : ∀ u ∈ W, u.1 r = false := by
          intro u hu
          obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hu
          exact hvr a ha
        dsimp only [Lval]
        rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hallr hc)]
        have hcard_le : (dropLower r W).card ≤ k :=
          (Finset.card_image_le).trans (le_of_eq hW_card)
        by_cases hcard_eq : (dropLower r W).card = k
        · have hinj_r : Set.InjOn (fun a : Vertex 4 ↦ Fin.removeNth r (Fin.insertNth (0 : Fin 5) false a : Vertex 5)) S := by
            intro a ha b hb heq
            have h1 := hvr a ha
            have h2 := hvr b hb
            have hval := removeNth_inj_of_coord_eq r false h1 h2 heq
            simpa [Fin.removeNth_insertNth] using congrArg (Fin.removeNth (0 : Fin 5)) hval
          have hdrop_eq : dropLower r W =
              S.image (fun a ↦ Fin.removeNth r (Fin.insertNth (0 : Fin 5) false a : Vertex 5)) := by
            ext v; simp only [dropLower, W, Finset.mem_image]
            constructor
            · rintro ⟨_, ⟨⟨a, ha⟩, _, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
            · rintro ⟨a, ha, rfl⟩; exact ⟨lift0 a (hoff a ha), ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
          have hwt_lt : setBinWeight (dropLower r W) < w := by
            rw [← hSw, hdrop_eq, setBinWeight, setBinWeight, Finset.sum_image hinj_r]
            obtain ⟨v₀, hv₀S, hprev0⟩ := hprev
            exact Finset.sum_lt_sum (fun a ha ↦ dropLower_insert0_binWeight_le a (hoff a ha) r)
              ⟨v₀, hv₀S, dropLower_insert0_binWeight_lt v₀ (hoff v₀ hv₀S) r (hvr v₀ hv₀S) hprev0⟩
          exact ihw (setBinWeight (dropLower r W)) hwt_lt (dropLower r W) rfl hcard_eq
            (hdrop_off W (Finset.Subset.refl W) r) x hsr.1
        · exact ihk (dropLower r W).card (by omega) (dropLower r W) rfl
            (hdrop_off W (Finset.Subset.refl W) r) x hsr.1
      have hLval_zero_of_ex (r : Fin 5)
          (hex : ∃ v ∈ S, (Fin.insertNth (0 : Fin 5) false v : Vertex 5) r = true) :
          Lval r = 0 := by
        have hnot : ¬ ∀ u ∈ W, u.1 r = false := by
          intro hall
          obtain ⟨v, hvS, hvt⟩ := hex
          have hmem : lift0 v (hoff v hvS) ∈ W :=
            Finset.mem_image.mpr ⟨⟨v, hvS⟩, Finset.mem_attach _ _, rfl⟩
          have h := hall _ hmem
          simp [lift0, hvt] at h
        dsimp only [Lval]
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot)]
      change (∑ k : Fin 4, eval (splitProfY P x) (pderiv (lagW3 k) P) * Lval ((0 : Fin 5).succAbove k)) =
        (∑ k : Fin 4, eval (splitProfY P x) (pderiv (lagW3 k) P) * Lval (n.succ.succAbove k)) at hsum
      simp only [Fin.sum_univ_four] at hsum
      fin_cases n
      · exact absurd rfl hn0
      · change Lval 2 = 0 at hLn_zero
        change eval (splitProfY P x) (pderiv (lagW3 0) P) * Lval 1 +
            eval (splitProfY P x) (pderiv (lagW3 1) P) * Lval 2 +
            eval (splitProfY P x) (pderiv (lagW3 2) P) * Lval 3 +
            eval (splitProfY P x) (pderiv (lagW3 3) P) * Lval 4 =
          eval (splitProfY P x) (pderiv (lagW3 0) P) * Lval 0 +
            eval (splitProfY P x) (pderiv (lagW3 1) P) * Lval 1 +
            eval (splitProfY P x) (pderiv (lagW3 2) P) * Lval 3 +
            eval (splitProfY P x) (pderiv (lagW3 3) P) * Lval 4 at hsum
        rw [hG0, hLn_zero, hL1] at hsum
        have hmul : eval (splitProfY P x) (pderiv (lagW3 1) P) *
            (shiftEval (splitProfX P x) P).coeff (indM S) = 0 := by linear_combination -hsum
        exact (mul_eq_zero.mp hmul).resolve_left (hG_ne 1 (by decide))
      · change Lval 3 = 0 at hLn_zero
        change eval (splitProfY P x) (pderiv (lagW3 0) P) * Lval 1 +
            eval (splitProfY P x) (pderiv (lagW3 1) P) * Lval 2 +
            eval (splitProfY P x) (pderiv (lagW3 2) P) * Lval 3 +
            eval (splitProfY P x) (pderiv (lagW3 3) P) * Lval 4 =
          eval (splitProfY P x) (pderiv (lagW3 0) P) * Lval 0 +
            eval (splitProfY P x) (pderiv (lagW3 1) P) * Lval 1 +
            eval (splitProfY P x) (pderiv (lagW3 2) P) * Lval 2 +
            eval (splitProfY P x) (pderiv (lagW3 3) P) * Lval 4 at hsum
        rw [hG0, hLn_zero, hL1] at hsum
        by_cases h1 : ∀ v ∈ S, v 1 = false
        · have hL2 : Lval 2 = (shiftEval (splitProfX P x) P).coeff (indM S) :=
            hLval_eq_of_zero 2 (fun v hv ↦ h1 v hv) (fun v hv c hc ↦ by
              fin_cases c
              · exact hoff v hv
              · exact h1 v hv
              · simp at hc
              · simp at hc)
          rw [hL2] at hsum
          have hmul : eval (splitProfY P x) (pderiv (lagW3 2) P) *
              (shiftEval (splitProfX P x) P).coeff (indM S) = 0 := by linear_combination -hsum
          exact (mul_eq_zero.mp hmul).resolve_left (hG_ne 2 (by decide))
        · push Not at h1
          obtain ⟨v, hvS, hv1⟩ := h1
          have hv1t : v 1 = true := by cases h : v 1 <;> [exact absurd h hv1; rfl]
          have hL2 : Lval 2 = 0 := hLval_zero_of_ex 2 ⟨v, hvS, hv1t⟩
          rw [hL2] at hsum
          have hmul : eval (splitProfY P x) (pderiv (lagW3 1) P) *
              (shiftEval (splitProfX P x) P).coeff (indM S) = 0 := by linear_combination -hsum
          exact (mul_eq_zero.mp hmul).resolve_left (hG_ne 1 (by decide))
      · change Lval 4 = 0 at hLn_zero
        change eval (splitProfY P x) (pderiv (lagW3 0) P) * Lval 1 +
            eval (splitProfY P x) (pderiv (lagW3 1) P) * Lval 2 +
            eval (splitProfY P x) (pderiv (lagW3 2) P) * Lval 3 +
            eval (splitProfY P x) (pderiv (lagW3 3) P) * Lval 4 =
          eval (splitProfY P x) (pderiv (lagW3 0) P) * Lval 0 +
            eval (splitProfY P x) (pderiv (lagW3 1) P) * Lval 1 +
            eval (splitProfY P x) (pderiv (lagW3 2) P) * Lval 2 +
            eval (splitProfY P x) (pderiv (lagW3 3) P) * Lval 3 at hsum
        rw [hG0, hLn_zero, hL1] at hsum
        by_cases h1 : ∀ v ∈ S, v 1 = false
        · have hL2 : Lval 2 = (shiftEval (splitProfX P x) P).coeff (indM S) :=
            hLval_eq_of_zero 2 (fun v hv ↦ h1 v hv) (fun v hv c hc ↦ by
              fin_cases c
              · exact hoff v hv
              · exact h1 v hv
              · simp at hc
              · simp at hc)
          by_cases h2 : ∀ v ∈ S, v 2 = false
          · have hL3 : Lval 3 = (shiftEval (splitProfX P x) P).coeff (indM S) :=
              hLval_eq_of_zero 3 (fun v hv ↦ h2 v hv) (fun v hv c hc ↦ by
                fin_cases c
                · exact hoff v hv
                · exact h1 v hv
                · exact h2 v hv
                · simp at hc)
            rw [hL2, hL3] at hsum
            have hmul : eval (splitProfY P x) (pderiv (lagW3 3) P) *
                (shiftEval (splitProfX P x) P).coeff (indM S) = 0 := by linear_combination -hsum
            exact (mul_eq_zero.mp hmul).resolve_left (hG_ne 3 (by decide))
          · push Not at h2
            obtain ⟨v, hvS, hv2⟩ := h2
            have hv2t : v 2 = true := by cases h : v 2 <;> [exact absurd h hv2; rfl]
            have hL3 : Lval 3 = 0 := hLval_zero_of_ex 3 ⟨v, hvS, hv2t⟩
            rw [hL2, hL3] at hsum
            have hmul : eval (splitProfY P x) (pderiv (lagW3 2) P) *
                (shiftEval (splitProfX P x) P).coeff (indM S) = 0 := by linear_combination -hsum
            exact (mul_eq_zero.mp hmul).resolve_left (hG_ne 2 (by decide))
        · push Not at h1
          obtain ⟨v1, hv1S, hv1⟩ := h1
          have hv1t : v1 1 = true := by cases h : v1 1 <;> [exact absurd h hv1; rfl]
          have hL2 : Lval 2 = 0 := hLval_zero_of_ex 2 ⟨v1, hv1S, hv1t⟩
          have hL3 : Lval 3 = 0 := by
            by_cases h2 : ∀ v ∈ S, v 2 = false
            · exact hLval_zero_of_lt 3 (fun v hv ↦ h2 v hv) ⟨v1, hv1S, 1, by decide, hv1t⟩
            · push Not at h2
              obtain ⟨v2, hv2S, hv2⟩ := h2
              have hv2t : v2 2 = true := by cases h : v2 2 <;> [exact absurd h hv2; rfl]
              exact hLval_zero_of_ex 3 ⟨v2, hv2S, hv2t⟩
          rw [hL2, hL3] at hsum
          have hmul : eval (splitProfY P x) (pderiv (lagW3 1) P) *
              (shiftEval (splitProfX P x) P).coeff (indM S) = 0 := by linear_combination -hsum
          exact (mul_eq_zero.mp hmul).resolve_left (hG_ne 1 (by decide))

/-- **Global All-Degree Off-Facet Vanishing (`m₀ = 0, N = {1, 2, 3}`, ALL degrees `d ≤ 16`)**:
for EVERY `x : Fin 4 → K` with `α(midTriple x) ≠ 0` and EVERY arbitrary assignment
`u : Vertex 4 → K` agreeing with `splitProfX P x` on `{v : v 0 = true}`,
**`eval u P = 0` IDENTICALLY**! -/
theorem eval_off_arbitrary_eq_zero_of_m0_zero_N123 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hregPoly : splitRegPoly P ≠ 0)
    (hfac : ∀ v : Vertex 4, v 0 = false → clearedGradY P v = 0)
    (hN123 : ∀ n : Fin 4, n ≠ 0 → clearedGradY P (lagW3 n) ≠ 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha P) ≠ 0)
    (u : Vertex 4 → K) (hu : ∀ v : Vertex 4, v 0 = true → u v = splitProfX P x v) :
    eval u P = 0 := by
  classical
  let off0 : Finset (Vertex 4) := Finset.univ.filter fun v : Vertex 4 ↦ v 0 = false
  refine eval_eq_zero_of_shiftEval_coeff_eq_zero hMA (splitProfX P x) off0 (fun S hS ↦ ?_) u (fun v hv ↦ ?_)
  · exact shiftEval_coeff_off0_eq_zero_of_m0_zero_N123 hMA hc hΔ hregPoly hfac hN123
      S.card S rfl (fun v hvS ↦ (Finset.mem_filter.mp (hS hvS)).2) x hα
  · have hv1 : v 0 = true := by
      cases h : v 0
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩) hv
      · rfl
    exact hu v hv1

/-- **Global All-Degree Off-Facet Vanishing (`m₀ = 3, N = {0, 1, 2}`, ALL degrees `d ≤ 16`)**:
obtained immediately from `m₀ = 0, N = {1, 2, 3}` via coordinate reversal `revDirPoly`! -/
theorem eval_off_arbitrary_eq_zero_of_m0_three_N012 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hregPoly : splitRegPoly P ≠ 0)
    (hfac : ∀ v : Vertex 4, v 3 = false → clearedGradY P v = 0)
    (hN012 : ∀ n : Fin 4, n ≠ 3 → clearedGradY P (lagW3 n) ≠ 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha P) ≠ 0)
    (u : Vertex 4 → K) (hu : ∀ v : Vertex 4, v 3 = true → u v = splitProfX P x v) :
    eval u P = 0 := by
  have hMA' : IsMultiAffine (revDirPoly P) := isMultiAffine_revDirPoly hMA
  have hc' : Consistent5 (polyFn (revDirPoly P)) := consistent5_revDirPoly hc
  have hΔ' : allDegDisc (revDirPoly P) = 0 := by rw [allDegDisc_revDirPoly, hΔ]
  have hreg' : splitRegPoly (revDirPoly P) ≠ 0 := by rw [splitRegPoly_revDirPoly]; exact hregPoly
  have hfac' : ∀ v : Vertex 4, v 0 = false → clearedGradY (revDirPoly P) v = 0 := by
    intro v hv0
    rw [clearedGradY_revDirPoly]
    exact hfac (revVertex v) (by simp [revVertex, hv0])
  have hN123' : ∀ n : Fin 4, n ≠ 0 → clearedGradY (revDirPoly P) (lagW3 n) ≠ 0 := by
    intro n hn0
    rw [clearedGradY_revDirPoly]
    have hlag : revVertex (lagW3 n) = lagW3 (Fin.rev n) := by revert n; decide
    rw [hlag]
    exact hN012 (Fin.rev n) (by intro h; apply hn0; revert n h; decide)
  have hα' : eval (midTriple x) (allDegAlpha (revDirPoly P)) ≠ 0 := by
    rw [allDegAlpha_revDirPoly]; exact hα
  have h0 := eval_off_arbitrary_eq_zero_of_m0_zero_N123 hMA' hc' hΔ' hreg' hfac' hN123' hα'
    (fun v ↦ u (revVertex v)) (fun v hv0 ↦ by
      have hv3 : revVertex v 3 = true := by simp [revVertex, hv0]
      rw [hu (revVertex v) hv3, splitProfX_eq_weightFin5, splitProfX_eq_weightFin5]
      have hwt : weightFin5 (revVertex v) = weightFin5 v := by revert v; decide
      simp only [hwt, x4Val, allDegAlpha_revDirPoly, allDegBeta_revDirPoly])
  rw [revDirPoly, eval_rename] at h0
  have hcomp : (fun v ↦ u (revVertex v)) ∘ revVertex = u := by
    funext v; simp
  simpa only [hcomp] using h0

end OffFacetVanishing

end IntegrableSystems.BHCC.GlobalO1Branch2
