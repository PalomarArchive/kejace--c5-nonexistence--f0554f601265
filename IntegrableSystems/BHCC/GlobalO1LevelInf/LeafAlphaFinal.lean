module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafAlphaOmega6Triple
public import IntegrableSystems.BHCC.GlobalO1LevelInf.RegimeI1Order2
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LevelInfMain
public import IntegrableSystems.BHCC.GlobalO1Branch2.InvertPolyPreserve

/-!
# Final Closure of Leaf `(α)` (`VanishFourS1Blocks P ∧ w1DiagAlpha P ≠ 0 → InRegimeI1 (complementPoly P)`)

This module combines `LeafAlphaClose`, `LeafAlphaPoleStep`, `LeafAlphaOmega6Triple`, and
`RegimeI1Order2` to close Leaf `(α)` unconditionally over ANY infinite field `K` (and hence every
`AllDegCandidate P` / `IsBHCCPoly P` of arbitrary degree `d ≤ 16`):

1. **`exists_const_ratio_alpha_beta`:**
   From `wronskianAlphaBeta_eq_zero_of_leafAlpha`, at every `(x₀, x₁ : K)` where `α(x₀, x₁, ·) ≠ 0`,
   there exists a scalar `c : K` such that `∀ y : Fin 4 → K, β(x₀, x₁, y) = -c * α(x₀, x₁, y)`.
2. **`exists_y_witness_not_omega6_dvd`:**
   For any multiaffine `B : MvPolynomial (Fin 6 ⊕ Fin 4) K` NOT divisible by `rename Sum.inl omega6Poly`,
   there exists a nonzero `C_y : MvPolynomial (Fin 4) K` such that for every `y : Fin 4 → K` with
   `eval y C_y ≠ 0`, the specialized polynomial `B_y : MvPolynomial (Fin 6) K` satisfies
   `¬ omega6Poly ∣ B_y`!
3. **`leafAlpha_wronskian_zero_at_x1_of_not_omega6_dvd`:**
   At any `(x₀', x₁' : K)` where `α_Q(x₀', x₁', ·) ≠ 0`, `β_Q(x₀', x₁', ·) ≡ 0`,
   `¬ omega6W2 ∣ aeval (w1ConstSub x₀' x₁') (pderiv lagW1_0 (topBSub Q))`, and
   `∃ u w, eval (w3ConstProf x₁' u w 0) (topASub Q) ≠ 0 ∨ eval (w3ConstProf x₁' u w 0) (topBSub Q) ≠ 0`,
   applying `leafAlpha_freeW1_wronskian_on_V_omega6` + `omega6_triple_homog_kill` forces
   `wronskianSub Q w3_0Sub` to vanish identically at `W₀ = x₁'` for ALL `(u, w, y)`!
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

section LeafAlphaFinalEngine

variable {K : Type*} [Field K]

/-! ## 1. Constant-in-`y` Ratio `β(x₀, x₁, y) = -c * α(x₀, x₁, y)` -/

/-- From `wronskianAlphaBeta_eq_zero_of_leafAlpha`, at every `(x₀, x₁ : K)` where
`∃ y₀, eval (Sum.elim ![x₀, x₁] y₀) (w1DiagAlpha P) ≠ 0`, there exists `c : K` such that
`∀ y : Fin 4 → K, eval (Sum.elim ![x₀, x₁] y) (w1DiagBeta P) = -c * eval (Sum.elim ![x₀, x₁] y) (w1DiagAlpha P)`! -/
theorem exists_const_ratio_alpha_beta [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (h4S1 : VanishFourS1Blocks P)
    (hα_ne : w1DiagAlpha P ≠ 0)
    (x₀ x₁ : K)
    (hα_pt : ∃ y₀ : Fin 4 → K, eval (Sum.elim ![x₀, x₁] y₀) (w1DiagAlpha P) ≠ 0) :
    ∃ c : K, ∀ y : Fin 4 → K,
      eval (Sum.elim ![x₀, x₁] y) (w1DiagBeta P) = -c * eval (Sum.elim ![x₀, x₁] y) (w1DiagAlpha P) := by
  classical
  have hW := wronskianAlphaBeta_eq_zero_of_leafAlpha h h4S1.1 h4S1.2.1 h4S1.2.2.1 h4S1.2.2.2 hα_ne
  let A4 : MvPolynomial (Fin 4) K := aeval (Sum.elim (fun r : Fin 2 ↦ C (![x₀, x₁] r)) X) (w1DiagAlpha P)
  let B4 : MvPolynomial (Fin 4) K := aeval (Sum.elim (fun r : Fin 2 ↦ C (![x₀, x₁] r)) X) (w1DiagBeta P)
  have hA4_ev (y : Fin 4 → K) : eval y A4 = eval (Sum.elim ![x₀, x₁] y) (w1DiagAlpha P) := by
    dsimp only [A4]; rw [eval_aeval_eq]
    exact congrArg (fun g ↦ eval g (w1DiagAlpha P)) (funext fun s ↦ by cases s <;> simp)
  have hB4_ev (y : Fin 4 → K) : eval y B4 = eval (Sum.elim ![x₀, x₁] y) (w1DiagBeta P) := by
    dsimp only [B4]; rw [eval_aeval_eq]
    exact congrArg (fun g ↦ eval g (w1DiagBeta P)) (funext fun s ↦ by cases s <;> simp)
  have hA1 : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) v
  have hB1 : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le h.multiAffine v
  -- Multiaffinity of `A4, B4` in `Fin 4`:
  have hdeg_spec (Q : MvPolynomial NonTop4 K) (hQ1 : ∀ v, Q.degreeOf v ≤ 1)
      (Qα : MvPolynomial (Fin 2 ⊕ Fin 4) K)
      (hQev : ∀ a b y, eval (Sum.elim ![a, b] y) Qα = eval (w1DiagProfile a b ![1, 1, 0, 0, 1, 0] y) Q) :
      ∀ m : Fin 4, (aeval (Sum.elim (fun r : Fin 2 ↦ C (![x₀, x₁] r)) X) Qα).degreeOf m ≤ 1 := by
    let Qspec : MvPolynomial (Fin 4) K := aeval (Sum.elim (fun r : Fin 2 ↦ C (![x₀, x₁] r)) X) Qα
    let sub4 : NonTop4 → MvPolynomial (Fin 4) K := fun v ↦
      if Cube.weight v.1 = 0 then C x₀
      else if Cube.weight v.1 = 1 then C x₁
      else if Cube.weight v.1 = 2 then C ((![1, 1, 0, 0, 1, 0] : Fin 6 → K) (lagW2Idx v.1))
      else X (lagW3Idx v.1)
    have hQeq : Qspec = aeval sub4 Q := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (one_ne_zero : (1 : MvPolynomial (Fin 4) K) ≠ 0) fun y _ ↦ ?_)
      rw [map_sub, eval_aeval_eq, eval_aeval_eq]
      have h1 : (fun s : Fin 2 ⊕ Fin 4 ↦ eval y (Sum.elim (fun r : Fin 2 ↦ C (![x₀, x₁] r)) X s)) =
          Sum.elim ![x₀, x₁] y := funext fun s ↦ by cases s <;> simp
      have h2 : (fun v : NonTop4 ↦ eval y (sub4 v)) = w1DiagProfile x₀ x₁ ![1, 1, 0, 0, 1, 0] y := by
        funext v; dsimp only [sub4, w1DiagProfile]; split_ifs <;> simp
      rw [h1, h2, hQev, sub_self]
    intro m; change Qspec.degreeOf m ≤ 1; rw [hQeq]
    have hnot (R0 : MvPolynomial NonTop4 K) (hr : w3Sub m ∉ R0.vars) : (aeval sub4 R0).degreeOf m = 0 := by
      conv_lhs => rw [R0.as_sum, map_sum]
      have hsum0 (S : Finset (NonTop4 →₀ ℕ)) (hS : ∀ d ∈ S, (aeval sub4 (monomial d (R0.coeff d))).degreeOf m = 0) :
          (∑ d ∈ S, aeval sub4 (monomial d (R0.coeff d))).degreeOf m = 0 := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.sum_insert ha]
          refine Nat.eq_zero_of_le_zero ((degreeOf_add_le m _ _).trans ?_)
          rw [hS a (Finset.mem_insert_self a S), ih fun d hd ↦ hS d (Finset.mem_insert_of_mem hd)]; simp
      refine hsum0 R0.support fun d hd ↦ ?_
      rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
      simp_rw [map_pow, aeval_X]
      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le m (C (R0.coeff d)) _).trans ?_)
      rw [degreeOf_C, zero_add]
      have hprod0 (S : Finset NonTop4) (hS : ∀ v ∈ S, v ≠ w3Sub m) :
          (∏ v ∈ S, (sub4 v) ^ d v).degreeOf m = 0 := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.prod_insert ha]
          refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le m _ _).trans ?_)
          have ha0 : (sub4 a).degreeOf m = 0 := by
            have hne := hS a (Finset.mem_insert_self a S)
            dsimp only [sub4]; split_ifs with h0 h1 h2
            · simp
            · simp
            · simp
            · refine MvPolynomial.degreeOf_X_of_ne fun heq ↦ hne ?_
              have hw3 : Cube.weight a.1 = 3 := by
                have := Cube.CountingCompletion.weight_le a.1
                have h4 : Cube.weight a.1 ≠ 4 := fun h4 ↦ a.2 ((weight_eq_four_iff a.1).mp h4)
                omega
              apply Subtype.ext; change a.1 = lagW3 m; rw [heq]
              have : ∀ u : Vertex 4, Cube.weight u = 3 → u = lagW3 (lagW3Idx u) := by decide
              exact this a.1 hw3
          have hpow0 (n : ℕ) : ((sub4 a) ^ n).degreeOf m = 0 := by
            induction n with
            | zero => simp
            | succ n ihn =>
              rw [pow_succ]; refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le m _ _).trans ?_); rw [ihn, ha0]
          rw [hpow0 (d a), ih fun v hv ↦ hS v (Finset.mem_insert_of_mem hv)]
      exact (hprod0 d.support fun v hv heq ↦ hr ((mem_vars_iff_mem_support _).mpr ⟨d, hd, heq ▸ hv⟩)).le
    conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQ1 (w3Sub m))]
    rw [map_add, map_mul, aeval_X]
    have hX : sub4 (w3Sub m) = X m := by
      have hw3 : Cube.weight (w3Sub m).1 = 3 := by
        have : ∀ m' : Fin 4, Cube.weight (w3Sub m').1 = 3 := by decide
        exact this m
      have hi : lagW3Idx (w3Sub m).1 = m := by
        have : ∀ m' : Fin 4, lagW3Idx (w3Sub m').1 = m' := by decide
        exact this m
      dsimp only [sub4]; simp [hw3, hi]
    rw [hX]
    refine (degreeOf_add_le m _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le m (X m : MvPolynomial (Fin 4) K) _).trans ?_
      rw [degreeOf_X_self, hnot _ (notMem_vars_pderiv_of_degreeOf_le_one (hQ1 (w3Sub m)))]
    · rw [hnot _ (notMem_vars_evalZeroVar (w3Sub m) Q)]; exact Nat.zero_le 1
  have hA4_MA : ∀ m : Fin 4, A4.degreeOf m ≤ 1 := hdeg_spec (topASub P) hA1 (w1DiagAlpha P) (eval_w1DiagAlpha P)
  have hB4_MA : ∀ m : Fin 4, B4.degreeOf m ≤ 1 := hdeg_spec (topBSub P) hB1 (w1DiagBeta P) (eval_w1DiagBeta P)
  -- Wronskian of `(A4, B4)` wrt `m : Fin 4` is 0 (specializing `wronskianAlphaBeta P m = 0`):
  have hW4 (m : Fin 4) : pderiv m A4 * B4 - A4 * pderiv m B4 = 0 := by
    have hpd_spec (Qα : MvPolynomial (Fin 2 ⊕ Fin 4) K) :
        pderiv m (aeval (Sum.elim (fun r : Fin 2 ↦ C (![x₀, x₁] r)) X) Qα) =
        aeval (Sum.elim (fun r : Fin 2 ↦ C (![x₀, x₁] r)) X) (pderiv (Sum.inr m) Qα) := by
      induction Qα using MvPolynomial.induction_on with
      | C a => simp
      | add f g ihf ihg => rw [map_add, map_add, map_add, map_add, ihf, ihg]
      | mul_X f s ih =>
        simp only [map_mul, aeval_X, Derivation.leibniz, ih, smul_eq_mul, pderiv_X]
        cases s with
        | inl r => simp
        | inr k =>
          simp only [Sum.elim_inr, pderiv_X, Sum.inr.injEq]
          by_cases hk : k = m <;> simp [hk]
    have h1 := congrArg (aeval (Sum.elim (fun r : Fin 2 ↦ C (![x₀, x₁] r)) X)) (hW m)
    rw [map_zero, wronskianAlphaBeta, map_sub, map_mul, map_mul, ← hpd_spec, ← hpd_spec] at h1
    exact h1
  have hstep (m : Fin 4) (y : Fin 4 → K) (t : K) :
      eval (update y m t) A4 * eval y B4 = eval (update y m t) B4 * eval y A4 := by
    have h1 := eval_update_of_degreeOf_le_one (hA4_MA m) y t
    have h2 := eval_update_of_degreeOf_le_one (hB4_MA m) y t
    have h1f := eval_update_of_degreeOf_le_one (hA4_MA m) y (y m)
    have h2f := eval_update_of_degreeOf_le_one (hB4_MA m) y (y m)
    rw [update_eq_self] at h1f h2f
    have hWm := congrArg (MvPolynomial.eval y) (hW4 m)
    rw [map_zero, map_sub, map_mul, map_mul] at hWm
    linear_combination (eval y B4) * h1 - (eval y A4) * h2 - (eval y B4) * h1f + (eval y A4) * h2f +
      (t - y m) * hWm
  obtain ⟨y₀, hy₀⟩ := hα_pt
  have hA4_ne : A4 ≠ 0 := fun h0 ↦ hy₀ (by rw [← hA4_ev, h0, map_zero])
  -- Prove `eval y A4 * eval y' B4 = eval y B4 * eval y' A4` for all `y, y' : Fin 4 → K`!
  let φk (n : ℕ) : Fin 4 → Fin 4 ⊕ Fin 4 := fun m ↦ if m.1 < n then Sum.inr m else Sum.inl m
  have hφk_inj (n : ℕ) : Function.Injective (φk n) := by
    intro a b hab; dsimp only [φk] at hab
    by_cases ha : a.1 < n <;> by_cases hb : b.1 < n
    · simp only [ha, hb, ↓reduceIte] at hab; exact Sum.inr.inj hab
    · simp only [ha, hb, ↓reduceIte] at hab; exact absurd hab Sum.inr_ne_inl
    · simp only [ha, hb, ↓reduceIte] at hab; exact absurd hab Sum.inl_ne_inr
    · simp only [ha, hb, ↓reduceIte] at hab; exact Sum.inl.inj hab
  let G4 : MvPolynomial (Fin 4 ⊕ Fin 4) K := ∏ k ∈ Finset.range 4, rename (φk k) A4
  have hG4_ne : G4 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ h0 ↦
    hA4_ne (rename_injective _ (hφk_inj k) (by rw [h0, map_zero]))
  have hcross4 : rename Sum.inl A4 * rename Sum.inr B4 - rename Sum.inl B4 * rename Sum.inr A4 = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG4_ne fun z hz ↦ ?_
    have hzk (k : ℕ) (hk : k < 4) : eval (z ∘ φk k) A4 ≠ 0 := by
      dsimp only [G4] at hz
      have h1 := (Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using hz)) k (Finset.mem_range.mpr hk)
      rwa [eval_rename] at h1
    have hind : ∀ n ≤ 4, eval (z ∘ φk n) A4 * eval (z ∘ φk 0) B4 = eval (z ∘ φk n) B4 * eval (z ∘ φk 0) A4 := by
      intro n hn
      induction n with
      | zero => ring
      | succ n ih =>
        have hprev := ih (by omega)
        have hupd : z ∘ φk (n + 1) = update (z ∘ φk n) ⟨n, by omega⟩ (z (Sum.inr ⟨n, by omega⟩)) := by
          funext m
          by_cases hm : m = ⟨n, by omega⟩
          · subst hm; rw [update_self]; dsimp only [Function.comp_apply, φk]
            rw [ite_eq_left (by omega : n < n + 1)]
          · rw [update_of_ne hm]; dsimp only [Function.comp_apply, φk]
            have hne : m.1 ≠ n := fun h ↦ hm (Fin.ext h)
            have hiff : m.1 < n + 1 ↔ m.1 < n := by omega
            by_cases hlt : m.1 < n
            · rw [ite_eq_left (hiff.mpr hlt), ite_eq_left hlt]
            · rw [ite_eq_right (fun h ↦ hlt (hiff.mp h)), ite_eq_right hlt]
        have hst := hstep ⟨n, by omega⟩ (z ∘ φk n) (z (Sum.inr ⟨n, by omega⟩))
        rw [← hupd] at hst
        have hfac : eval (z ∘ φk n) A4 *
            (eval (z ∘ φk (n + 1)) A4 * eval (z ∘ φk 0) B4 -
             eval (z ∘ φk (n + 1)) B4 * eval (z ∘ φk 0) A4) = 0 := by
          linear_combination eval (z ∘ φk (n + 1)) A4 * hprev + eval (z ∘ φk 0) A4 * hst
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (hzk n (by omega)))
    have h4 := hind 4 le_rfl
    have hφ0 : z ∘ φk 0 = z ∘ Sum.inl := funext fun m ↦ by simp [φk]
    have hφ4 : z ∘ φk 4 = z ∘ Sum.inr := funext fun m ↦ by simp [φk, m.2]
    rw [hφ0, hφ4] at h4
    rw [map_sub, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename]
    linear_combination -h4
  refine ⟨-eval (Sum.elim ![x₀, x₁] y₀) (w1DiagBeta P) / eval (Sum.elim ![x₀, x₁] y₀) (w1DiagAlpha P), fun y ↦ ?_⟩
  have hev := congrArg (MvPolynomial.eval (Sum.elim y₀ y)) hcross4
  rw [map_zero, map_sub, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at hev
  have hl : Sum.elim y₀ y ∘ Sum.inl = y₀ := funext fun _ ↦ rfl
  have hr : Sum.elim y₀ y ∘ Sum.inr = y := funext fun _ ↦ rfl
  rw [hl, hr, hA4_ev, hA4_ev, hB4_ev, hB4_ev] at hev
  have hmul : eval (Sum.elim ![x₀, x₁] y₀) (w1DiagAlpha P) *
      (eval (Sum.elim ![x₀, x₁] y) (w1DiagBeta P) -
       -(-eval (Sum.elim ![x₀, x₁] y₀) (w1DiagBeta P) / eval (Sum.elim ![x₀, x₁] y₀) (w1DiagAlpha P)) *
         eval (Sum.elim ![x₀, x₁] y) (w1DiagAlpha P)) = 0 := by
    have hc := mul_div_cancel₀ (-eval (Sum.elim ![x₀, x₁] y₀) (w1DiagBeta P)) hy₀
    linear_combination hev + eval (Sum.elim ![x₀, x₁] y) (w1DiagAlpha P) * hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hy₀)

/-! ## 2. Zariski-Open `y`-Witness for Non-Divisibility by `omega6Poly` -/

/-- If `B : MvPolynomial (Fin 6 ⊕ Fin 4) K` is multiaffine in `Fin 6` and NOT divisible by
`rename Sum.inl omega6Poly`, then there exists a nonzero `C_y : MvPolynomial (Fin 4) K` such that
for EVERY `y : Fin 4 → K` with `eval y C_y ≠ 0`, the specialized polynomial
`aeval (Sum.elim X (fun m ↦ C (y m))) B : MvPolynomial (Fin 6) K` is NOT divisible by `omega6Poly`! -/
theorem exists_y_witness_not_omega6_dvd [Infinite K]
    {B : MvPolynomial (Fin 6 ⊕ Fin 4) K}
    (hMA : ∀ i : Fin 6, B.degreeOf (Sum.inl i) ≤ 1)
    (hndvd : ¬ rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Poly (K := K)) ∣ B) :
    ∃ C_y : MvPolynomial (Fin 4) K, C_y ≠ 0 ∧
      ∀ y : Fin 4 → K, eval y C_y ≠ 0 →
        ¬ omega6Poly ∣ aeval (Sum.elim (X : Fin 6 → MvPolynomial (Fin 6) K) (fun m ↦ C (y m))) B := by
  classical
  -- Decompose `omega6Poly = d0 * X 0 + n0` where `d0, n0` do not contain `X 0`:
  let d0 : MvPolynomial (Fin 6) K := pderiv 0 (omega6Poly (K := K))
  let n0 : MvPolynomial (Fin 6) K := evalZeroVar 0 (omega6Poly (K := K))
  have hom_eq : omega6Poly (K := K) = X 0 * d0 + n0 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_omega6Poly_le_one 0)
  have hd0_deg0 : d0.degreeOf 0 = 0 := Classical.byContradiction fun hne ↦
    notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_omega6Poly_le_one 0) (mem_vars_iff_degreeOf_ne_zero.mpr hne)
  -- Define the `X 0`-eliminated remainder `Rem = d0 * evalZeroVar 0 B - n0 * pderiv 0 B`:
  let Rem : MvPolynomial (Fin 6 ⊕ Fin 4) K :=
    rename Sum.inl d0 * evalZeroVar (Sum.inl 0) B - rename Sum.inl n0 * pderiv (Sum.inl 0) B
  have hRem_id : rename Sum.inl d0 * B =
      rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Poly (K := K)) * pderiv (Sum.inl 0) B + Rem := by
    have hB := eq_X_mul_pderiv_add_evalZeroVar (hMA 0)
    conv_lhs => rw [hB]
    rw [hom_eq, map_add, map_mul, rename_X]
    dsimp only [Rem]; ring
  have hRem_ne : Rem ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hRem_id
    have hp : Prime (rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Poly (K := K))) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (irreducible_rename_of_injective Sum.inl_injective irreducible_omega6Poly)
    have hdvd_mul : rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) omega6Poly ∣ rename Sum.inl d0 * B :=
      ⟨pderiv (Sum.inl 0) B, hRem_id⟩
    rcases hp.dvd_or_dvd hdvd_mul with hd0_dvd | hB_dvd
    · -- Impossible: `omega6Poly` has `degreeOf 0 = 1`, while `d0` has `degreeOf 0 = 0`!
      obtain ⟨q, hq⟩ := hd0_dvd
      have hd0_ne : rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) d0 ≠ 0 := by
        intro hz
        have h1 := congrArg (MvPolynomial.eval (Sum.elim ![0, 1, 0, 0, 1, 0] (fun _ ↦ 0))) hz
        rw [map_zero, eval_rename] at h1
        have h2 : eval ![0, 1, 0, 0, 1, 0] d0 = 1 := by
          have := eval_update_of_degreeOf_le_one (degreeOf_omega6Poly_le_one 0) (![0, 1, 0, 0, 1, 0] : Fin 6 → K) 1
          rw [show update (![0, 1, 0, 0, 1, 0] : Fin 6 → K) 0 1 = ![1, 1, 0, 0, 1, 0] by ext i; fin_cases i <;> rfl,
              show update (![0, 1, 0, 0, 1, 0] : Fin 6 → K) 0 0 = ![0, 1, 0, 0, 1, 0] by ext i; fin_cases i <;> rfl] at this
          simp only [eval_omega6Poly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
            Matrix.head_cons, Matrix.tail_cons] at this
          norm_num at this
          exact this.symm
        have hcomp : (Sum.elim (![0, 1, 0, 0, 1, 0] : Fin 6 → K) (fun _ : Fin 4 ↦ (0 : K)) ∘ Sum.inl) =
            ![0, 1, 0, 0, 1, 0] := funext fun _ ↦ rfl
        rw [hcomp, h2] at h1; norm_num at h1
      have hq_ne : q ≠ 0 := fun hq0 ↦ hd0_ne (by rw [hq, hq0, mul_zero])
      have hdeg := degreeOf_mul_eq hp.ne_zero hq_ne (n := Sum.inl (0 : Fin 6))
      rw [← hq] at hdeg
      have hdeg_d0 : (rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) d0).degreeOf (Sum.inl 0) = 0 := by
        by_contra hne
        have hm := mem_vars_iff_degreeOf_ne_zero.mpr hne
        obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp (vars_rename Sum.inl d0 hm)
        have hk0 : k = 0 := Sum.inl.inj heq
        subst hk0
        exact mem_vars_iff_degreeOf_ne_zero.mp hk hd0_deg0
      have hdeg_om : (rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Poly (K := K))).degreeOf (Sum.inl 0) ≠ 0 := by
        intro h0d
        have hnot : (Sum.inl (0 : Fin 6) : Fin 6 ⊕ Fin 4) ∉
            (rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Poly (K := K))).vars :=
          fun hm ↦ mem_vars_iff_degreeOf_ne_zero.mp hm h0d
        have h1 := eval_update_of_notMem_vars hnot (Sum.elim ![0, 1, 0, 0, 1, 0] (fun _ ↦ 0)) 1
        rw [eval_rename, eval_rename] at h1
        have hc1 : (update (Sum.elim (![0, 1, 0, 0, 1, 0] : Fin 6 → K) (fun _ : Fin 4 ↦ (0 : K))) (Sum.inl 0) 1 ∘ Sum.inl) =
            ![1, 1, 0, 0, 1, 0] := by
          ext i; fin_cases i
          · exact update_self _ _ _
          · exact update_of_ne (by decide) _ _
          · exact update_of_ne (by decide) _ _
          · exact update_of_ne (by decide) _ _
          · exact update_of_ne (by decide) _ _
          · exact update_of_ne (by decide) _ _
        have hc0 : (Sum.elim (![0, 1, 0, 0, 1, 0] : Fin 6 → K) (fun _ : Fin 4 ↦ (0 : K)) ∘ Sum.inl) =
            ![0, 1, 0, 0, 1, 0] := funext fun _ ↦ rfl
        rw [hc1, hc0, eval_omega6Poly, eval_omega6Poly] at h1
        norm_num at h1
      omega
    · exact hndvd hB_dvd
  -- View `Rem` in `MvPolynomial (Fin 6) (MvPolynomial (Fin 4) K)` to extract a nonzero `Fin 4` coeff `C_y`!
  let Φ : MvPolynomial (Fin 6 ⊕ Fin 4) K →ₐ[K] MvPolynomial (Fin 6) (MvPolynomial (Fin 4) K) :=
    aeval (fun s ↦ match s with | Sum.inl i => X i | Sum.inr m => C (X m))
  have hΦ_ne : Φ Rem ≠ 0 := by
    intro h0
    let Ψ : MvPolynomial (Fin 6) (MvPolynomial (Fin 4) K) →ₐ[K] MvPolynomial (Fin 6 ⊕ Fin 4) K :=
      { toRingHom := MvPolynomial.eval₂Hom (rename (Sum.inr : Fin 4 → Fin 6 ⊕ Fin 4)).toRingHom
          (fun i ↦ X (Sum.inl i))
        commutes' := fun c ↦ by
          change MvPolynomial.eval₂Hom (rename (Sum.inr : Fin 4 → Fin 6 ⊕ Fin 4)).toRingHom
            (fun i ↦ X (Sum.inl i)) (C (C c)) = C c; simp }
    have hΨΦ : Ψ (Φ Rem) = Rem := by
      change (Ψ.comp Φ) Rem = AlgHom.id K _ Rem
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun s ↦ ?_) Rem
      cases s <;> simp [Φ, Ψ]
    rw [h0, map_zero] at hΨΦ; exact hRem_ne hΨΦ.symm
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hΦ_ne
  refine ⟨(Φ Rem).coeff m, Finsupp.mem_support_iff.mp hm, fun y hy hdvd ↦ ?_⟩
  let specY : MvPolynomial (Fin 6 ⊕ Fin 4) K →ₐ[K] MvPolynomial (Fin 6) K :=
    aeval (Sum.elim X (fun j ↦ C (y j)))
  have hspec_rem_ne : specY Rem ≠ 0 := by
    intro h0
    have hmap : MvPolynomial.map (eval y) (Φ Rem) = specY Rem := by
      let evH : MvPolynomial (Fin 6) (MvPolynomial (Fin 4) K) →ₐ[K] MvPolynomial (Fin 6) K :=
        { toRingHom := MvPolynomial.map (eval y)
          commutes' := fun c ↦ by change MvPolynomial.map (eval y) (C (C c)) = C c; simp }
      change (evH.comp Φ) Rem = specY Rem
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun s ↦ ?_) Rem
      cases s <;> simp [evH, Φ, specY]
    have hc : ((Φ Rem).coeff m).eval y = (specY Rem).coeff m := by
      rw [← hmap, coeff_map]
    rw [h0, MvPolynomial.coeff_zero] at hc
    exact hy hc
  -- Apply `specY` to `hRem_id`: `d0 * specY B = omega6Poly * specY (pderiv 0 B) + specY Rem`!
  have hid := congrArg specY hRem_id
  have hspec_inl (Q : MvPolynomial (Fin 6) K) : specY (rename Sum.inl Q) = Q := by
    change (specY.comp (rename Sum.inl)) Q = AlgHom.id K _ Q
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) Q
    simp [specY]
  rw [map_mul, map_add, map_mul, hspec_inl, hspec_inl] at hid
  -- Since `omega6Poly ∣ specY B`, we get `omega6Poly ∣ specY Rem`!
  obtain ⟨qB, hqB⟩ := hdvd
  have hom_dvd_rem : omega6Poly ∣ specY Rem :=
    ⟨d0 * qB - specY (pderiv (Sum.inl 0) B), by rw [hqB] at hid; linear_combination -hid⟩
  -- Contradiction: `specY Rem` has `degreeOf 0 = 0`, while `omega6Poly` has `degreeOf 0 = 1`!
  have hrem_deg0 : (specY Rem).degreeOf 0 = 0 := by
    have hspec_not0 (Q : MvPolynomial (Fin 6 ⊕ Fin 4) K) (hnot : (Sum.inl (0 : Fin 6) : Fin 6 ⊕ Fin 4) ∉ Q.vars) :
        (0 : Fin 6) ∉ (specY Q).vars := by
      intro hm0
      have hdeg0 : (specY Q).degreeOf 0 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hm0
      have hQ0 : Q.degreeOf (Sum.inl 0) = 0 :=
        Classical.byContradiction fun hne ↦ hnot (mem_vars_iff_degreeOf_ne_zero.mpr hne)
      -- `specY Q` is obtained from `Q` by substituting `Sum.inl i ↦ X i`, `Sum.inr m ↦ C (y m)`, so `0 ∉ vars`!
      have hle : (specY Q).degreeOf 0 ≤ Q.degreeOf (Sum.inl 0) := by
        conv_lhs => rw [Q.as_sum, map_sum]
        have hsum (S : Finset (Fin 6 ⊕ Fin 4 →₀ ℕ))
            (hS : ∀ d ∈ S, (specY (monomial d (Q.coeff d))).degreeOf 0 ≤ Q.degreeOf (Sum.inl 0)) :
            (∑ d ∈ S, specY (monomial d (Q.coeff d))).degreeOf 0 ≤ Q.degreeOf (Sum.inl 0) := by
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.sum_insert ha]
            exact (degreeOf_add_le 0 _ _).trans (max_le (hS a (Finset.mem_insert_self a S))
              (ih fun d hd ↦ hS d (Finset.mem_insert_of_mem hd)))
        refine hsum Q.support fun d hd ↦ ?_
        dsimp only [specY]
        rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
        simp_rw [map_pow, aeval_X]
        refine (degreeOf_mul_le 0 (C (Q.coeff d)) _).trans ?_; rw [degreeOf_C, zero_add]
        have hprod (S : Finset (Fin 6 ⊕ Fin 4)) :
            (∏ s ∈ S, (Sum.elim (X : Fin 6 → MvPolynomial (Fin 6) K) (fun j ↦ C (y j)) s) ^ d s).degreeOf 0 ≤
              if Sum.inl (0 : Fin 6) ∈ S then d (Sum.inl 0) else 0 := by
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.prod_insert ha]
            refine (degreeOf_mul_le 0 _ _).trans ?_
            have ha_deg : ((Sum.elim (X : Fin 6 → MvPolynomial (Fin 6) K) (fun j ↦ C (y j)) a) ^ d a).degreeOf 0 ≤
                if a = Sum.inl 0 then d (Sum.inl 0) else 0 := by
              cases a with
              | inl i =>
                by_cases hi : i = 0
                · subst hi; simp only [Sum.elim_inl, ↓reduceIte]
                  have hpow (n : ℕ) : ((X (0 : Fin 6) : MvPolynomial (Fin 6) K) ^ n).degreeOf 0 ≤ n := by
                    induction n with
                    | zero => simp
                    | succ n ihn =>
                      rw [pow_succ]; exact (degreeOf_mul_le 0 _ _).trans (by rw [degreeOf_X_self]; omega)
                  exact hpow (d (Sum.inl 0))
                · simp only [Sum.elim_inl, Sum.inl.injEq, hi, ↓reduceIte]
                  have hpow (n : ℕ) : ((X i : MvPolynomial (Fin 6) K) ^ n).degreeOf 0 = 0 := by
                    induction n with
                    | zero => simp
                    | succ n ihn =>
                      rw [pow_succ]
                      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le 0 _ _).trans ?_)
                      rw [ihn, MvPolynomial.degreeOf_X_of_ne (Ne.symm hi)]
                  exact (hpow (d (Sum.inl i))).le
              | inr j =>
                simp only [Sum.elim_inr, reduceCtorEq, ↓reduceIte, ← map_pow, degreeOf_C, le_refl]
            refine (Nat.add_le_add ha_deg ih).trans ?_
            by_cases ha0 : a = Sum.inl 0
            · subst ha0; simp [ha]
            · by_cases hmem : Sum.inl (0 : Fin 6) ∈ S <;> simp [ha0, hmem]
        refine (hprod d.support).trans ?_
        split_ifs
        · exact monomial_le_degreeOf (Sum.inl 0) hd
        · exact Nat.zero_le _
      omega
    have hnot_rem : (Sum.inl (0 : Fin 6) : Fin 6 ⊕ Fin 4) ∉ Rem.vars := by
      dsimp only [Rem]
      intro hm0
      rcases Finset.mem_union.mp (vars_sub_subset _ hm0) with h1 | h2
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hb
        · obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp (vars_rename Sum.inl d0 ha)
          exact mem_vars_iff_degreeOf_ne_zero.mp (Sum.inl.inj heq ▸ hk) hd0_deg0
        · exact notMem_vars_evalZeroVar (Sum.inl 0) B hb
      · rcases Finset.mem_union.mp (vars_mul _ _ h2) with ha | hb
        · obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp (vars_rename Sum.inl n0 ha)
          exact notMem_vars_evalZeroVar 0 _ (Sum.inl.inj heq ▸ hk)
        · exact notMem_vars_pderiv_of_degreeOf_le_one (hMA 0) hb
    exact Classical.byContradiction fun hne ↦ hspec_not0 Rem hnot_rem (mem_vars_iff_degreeOf_ne_zero.mpr hne)
  obtain ⟨q, hq⟩ := hom_dvd_rem
  have hq_ne : q ≠ 0 := fun h0 ↦ hspec_rem_ne (by rw [hq, h0, mul_zero])
  have hdeg := degreeOf_mul_eq (irreducible_omega6Poly (K := K)).ne_zero hq_ne (n := (0 : Fin 6))
  rw [← hq, hrem_deg0] at hdeg
  have hom_deg : (omega6Poly (K := K)).degreeOf 0 ≠ 0 := by
    intro h0
    have hnot : (0 : Fin 6) ∉ (omega6Poly (K := K)).vars := fun hm ↦ mem_vars_iff_degreeOf_ne_zero.mp hm h0
    have h1 := eval_update_of_notMem_vars hnot (![0, 1, 0, 0, 1, 0] : Fin 6 → K) 1
    rw [show update (![0, 1, 0, 0, 1, 0] : Fin 6 → K) 0 1 = ![1, 1, 0, 0, 1, 0] by ext i; fin_cases i <;> rfl,
        eval_omega6Poly, eval_omega6Poly] at h1
    norm_num at h1
  omega

/-! ## 3. Core `Ω₆` Triple-Pole Kill at a Fixed `(x₀', x₁')` with `β_Q(x₀', x₁', ·) = 0` -/

/-- Profile `(x₀, u, w, y)` on `NonTop4 → K` (all 15 coordinates explicit). -/
def fullProf4 (x₀ : K) (u : Fin 4 → K) (w : Fin 6 → K) (y : Fin 4 → K) (v : NonTop4) : K :=
  if Cube.weight v.1 = 0 then x₀
  else if Cube.weight v.1 = 1 then u (lagW1Idx v.1)
  else if Cube.weight v.1 = 2 then w (lagW2Idx v.1)
  else y (lagW3Idx v.1)

/-- Map `Fin 10 → K` (`w01, w02, w03, w04, w12, w13, w14, w23, w24, w34`) together with
`(x₀, x₁, e)` and `y5 : InitialData 4 K` into `InitialData 4 K` matching `w1DiagFreeOf 0 x₀ x₁ e`. -/
def w10InitData (x₀ x₁ e : K) (w10 : Fin 10 → K) (y5 : InitialData 4 K) : InitialData 4 K :=
  fun v ↦
    if Cube.weight v.1 = 0 then x₀
    else if Cube.weight v.1 = 1 then if v.1 0 then e else x₁
    else if Cube.weight v.1 = 2 then
      if v.1 0 ∧ v.1 1 then w10 0
      else if v.1 0 ∧ v.1 2 then w10 1
      else if v.1 0 ∧ v.1 3 then w10 2
      else if v.1 0 ∧ v.1 4 then w10 3
      else if v.1 1 ∧ v.1 2 then w10 4
      else if v.1 1 ∧ v.1 3 then w10 5
      else if v.1 1 ∧ v.1 4 then w10 6
      else if v.1 2 ∧ v.1 3 then w10 7
      else if v.1 2 ∧ v.1 4 then w10 8
      else w10 9
    else y5 v

private theorem w10InitData_eq_w1DiagFreeOf (x₀ x₁ e : K) (w10 : Fin 10 → K) (y5 : InitialData 4 K) :
    w10InitData x₀ x₁ e w10 y5 = w1DiagFreeOf 0 x₀ x₁ e (w10InitData x₀ x₁ e w10 y5) := by
  funext v; dsimp only [w10InitData, w1DiagFreeOf]
  by_cases h0 : Cube.weight v.1 = 0
  · simp [h0]
  · by_cases h1 : Cube.weight v.1 = 1
    · simp [h0, h1]
    · simp [h0, h1]

private theorem lowerW2_w10InitData_0 (x₀ x₁ e : K) (w10 : Fin 10 → K) (y5 : InitialData 4 K) :
    lowerW2 (w10InitData x₀ x₁ e w10 y5) 0 = wLow0 w10 := by
  funext s; fin_cases s <;> rfl

private theorem lowerW2_w10InitData_1 (x₀ x₁ e : K) (w10 : Fin 10 → K) (y5 : InitialData 4 K) :
    lowerW2 (w10InitData x₀ x₁ e w10 y5) 1 = ![w10 9, w10 8, w10 7, w10 3, w10 2, w10 1] := by
  funext s; fin_cases s <;> rfl

private theorem lowerW2_w10InitData_2 (x₀ x₁ e : K) (w10 : Fin 10 → K) (y5 : InitialData 4 K) :
    lowerW2 (w10InitData x₀ x₁ e w10 y5) 2 = wLow2 w10 := by
  funext s; fin_cases s <;> rfl

private theorem lowerW2_w10InitData_3 (x₀ x₁ e : K) (w10 : Fin 10 → K) (y5 : InitialData 4 K) :
    lowerW2 (w10InitData x₀ x₁ e w10 y5) 3 = wLow3 w10 := by
  funext s; fin_cases s <;> rfl

private theorem lowerW2_w10InitData_4 (x₀ x₁ e : K) (w10 : Fin 10 → K) (y5 : InitialData 4 K) :
    lowerW2 (w10InitData x₀ x₁ e w10 y5) 4 = wLow4 w10 := by
  funext s; fin_cases s <;> rfl

private theorem lowerW3_w10InitData (k : Fin 5) (x₀ x₁ e : K) (w10 : Fin 10 → K) (y5 : InitialData 4 K) :
    lowerW3 (w10InitData x₀ x₁ e w10 y5) k = lowerW3 y5 k := by
  funext m
  have hw3 : Cube.weight (lowerInitSub k (w3Sub m)).1 = 3 := by
    have : ∀ k' : Fin 5, ∀ m' : Fin 4, Cube.weight (lowerInitSub k' (w3Sub m')).1 = 3 := by decide
    exact this k m
  have h0 : Cube.weight (lowerInitSub k (w3Sub m)).1 ≠ 0 := by omega
  have h1 : Cube.weight (lowerInitSub k (w3Sub m)).1 ≠ 1 := by omega
  have h2 : Cube.weight (lowerInitSub k (w3Sub m)).1 ≠ 2 := by omega
  change w10InitData x₀ x₁ e w10 y5 (lowerInitSub k (w3Sub m)) = y5 (lowerInitSub k (w3Sub m))
  dsimp only [w10InitData]
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]

/-- Evaluation of `lowerA4 k` / `lowerB4 k` (`k ∈ {1, 2, 3, 4}`) at `w10InitData x₀ x₁ (x₁ + ε) w10 y5`:
exact linear form in `ε`! -/
private theorem eval_lowerAB_w10InitData_linear [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate Q) (h4S1 : VanishFourS1Blocks Q)
    (x₀ x₁ ε : K) (w10 : Fin 10 → K) (y5 : InitialData 4 K)
    (hβ0 : ∀ y : Fin 4 → K, eval (Sum.elim ![x₀, x₁] y) (w1DiagBeta Q) = 0)
    (k : Fin 5) (hk : k ≠ 0) :
    eval (w10InitData x₀ x₁ (x₁ + ε) w10 y5) (lowerA4 (polyFn Q) k) =
      eval (Sum.elim ![x₀, x₁] (lowerW3 y5 k)) (w1DiagAlpha Q) * eval (lowerW2 (w10InitData x₀ x₁ (x₁ + ε) w10 y5) k) omega6Poly +
      ε * eval (w1DiagProfile x₀ x₁ (lowerW2 (w10InitData x₀ x₁ (x₁ + ε) w10 y5) k) (lowerW3 y5 k))
        (pderiv lagW1_0 (topASub Q)) ∧
    eval (w10InitData x₀ x₁ (x₁ + ε) w10 y5) (lowerB4 (polyFn Q) k) =
      ε * eval (w1DiagProfile x₀ x₁ (lowerW2 (w10InitData x₀ x₁ (x₁ + ε) w10 y5) k) (lowerW3 y5 k))
        (pderiv lagW1_0 (topBSub Q)) := by
  have hA1 : ∀ v : NonTop4, (topASub Q).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u Q).trans (h.multiAffine u)) v
  have hB1 : ∀ v : NonTop4, (topBSub Q).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le h.multiAffine v
  let a' := w10InitData x₀ x₁ (x₁ + ε) w10 y5
  let baseProf : NonTop4 → K := w1DiagProfile x₀ x₁ (lowerW2 a' k) (lowerW3 y5 k)
  have hprof : (a' ∘ lowerInitSub k) = update baseProf lagW1_0 (x₁ + ε) := by
    funext v; dsimp only [Function.comp_apply, a', w10InitData, baseProf, w1DiagProfile]
    have hwt : Cube.weight (lowerInitSub k v).1 = Cube.weight v.1 := by
      have : ∀ k' : Fin 5, ∀ u : NonTop4, Cube.weight (lowerInitSub k' u).1 = Cube.weight u.1 := by decide
      exact this k v
    by_cases hv : v = lagW1_0
    · subst hv
      rw [update_self]
      have hw1 : Cube.weight (lowerInitSub k lagW1_0).1 = 1 := by
        have : ∀ k' : Fin 5, Cube.weight (lowerInitSub k' lagW1_0).1 = 1 := by decide
        exact this k
      have hb0 : (lowerInitSub k lagW1_0).1 0 = true := by
        have : ∀ k' : Fin 5, k' ≠ 0 → (lowerInitSub k' lagW1_0).1 0 = true := by decide
        exact this k hk
      simp [hw1, hb0]
    · rw [update_of_ne hv]
      change w10InitData x₀ x₁ (x₁ + ε) w10 y5 (lowerInitSub k v) =
        w1DiagProfile x₀ x₁ (lowerW2 a' k) (lowerW3 y5 k) v
      dsimp only [w10InitData, w1DiagProfile]
      by_cases hw0 : Cube.weight v.1 = 0
      · simp only [hwt, hw0, ↓reduceIte]
      · by_cases hw1 : Cube.weight v.1 = 1
        · have hb0 : (lowerInitSub k v).1 0 = false := by
            have : ∀ k' : Fin 5, k' ≠ 0 → ∀ u : NonTop4, Cube.weight u.1 = 1 → u ≠ lagW1_0 →
                (lowerInitSub k' u).1 0 = false := by decide
            exact this k hk v hw1 hv
          simp [hwt, hw0, hw1, hb0]
        · by_cases hw2 : Cube.weight v.1 = 2
          · simp only [hwt, hw0, hw1, hw2, ↓reduceIte]
            have hl2 : lagW2Sub (lagW2Idx v.1) = v := by
              apply Subtype.ext; change lagW2 (lagW2Idx v.1) = v.1
              have : ∀ u : Vertex 4, Cube.weight u = 2 → lagW2 (lagW2Idx u) = u := by decide
              exact this v.1 hw2
            change (if (lowerInitSub k v).1 0 = true ∧ (lowerInitSub k v).1 1 = true then w10 0 else _) =
              a' (lowerInitSub k (lagW2Sub (lagW2Idx v.1)))
            rw [hl2]; dsimp only [a', w10InitData]
            simp only [hwt, hw0, hw1, hw2, Nat.reduceEqDiff, ↓reduceIte]
          · have hw3 : Cube.weight v.1 = 3 := by
              have := Cube.CountingCompletion.weight_le v.1
              have h4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
              omega
            simp only [hwt, hw0, hw1, hw2, ↓reduceIte]
            have hl3 : w3Sub (lagW3Idx v.1) = v := by
              apply Subtype.ext; change lagW3 (lagW3Idx v.1) = v.1
              have : ∀ u : Vertex 4, Cube.weight u = 3 → lagW3 (lagW3Idx u) = u := by decide
              exact this v.1 hw3
            change y5 (lowerInitSub k v) = y5 (lowerInitSub k (w3Sub (lagW3Idx v.1)))
            rw [hl3]
  have hbase_w1 : baseProf lagW1_0 = x₁ := by
    have hw1 : Cube.weight lagW1_0.1 = 1 := by decide
    simp [baseProf, w1DiagProfile, hw1]
  have hlin (F : MvPolynomial NonTop4 K) (hF1 : F.degreeOf lagW1_0 ≤ 1) :
      eval (a' ∘ lowerInitSub k) F = eval baseProf F + ε * eval baseProf (pderiv lagW1_0 F) := by
    rw [hprof]
    have h1 := eval_update_of_degreeOf_le_one hF1 baseProf (x₁ + ε)
    have h0 := eval_update_of_degreeOf_le_one hF1 baseProf x₁
    have h0' : update baseProf lagW1_0 x₁ = baseProf := by rw [← hbase_w1, update_eq_self]
    rw [h0'] at h0
    linear_combination h1 - h0
  rw [lowerA4_eq_rename_topASub h.multiAffine k, lowerB4_eq_rename_topBSub h.multiAffine k,
    eval_rename, eval_rename, hlin (topASub Q) (hA1 lagW1_0), hlin (topBSub Q) (hB1 lagW1_0)]
  have hAf : eval baseProf (topASub Q) =
      eval (Sum.elim ![x₀, x₁] (lowerW3 y5 k)) (w1DiagAlpha Q) * eval (lowerW2 a' k) omega6Poly := by
    rw [eval_w1DiagAlpha]
    exact w1Diag_eq_mul_omega6 hA1 x₀ x₁ (lowerW3 y5 k)
      (fun t w3 w4 w5 ↦ (h4S1.1 x₀ x₁ t w3 w4 w5 _).1)
      (fun t w1 w2 w5 ↦ (h4S1.2.1 x₀ x₁ t w1 w2 w5 _).1)
      (fun t w0 w2 w4 ↦ (h4S1.2.2.1 x₀ x₁ t w0 w2 w4 _).1)
      (fun t w0 w1 w3 ↦ (h4S1.2.2.2 x₀ x₁ t w0 w1 w3 _).1) (lowerW2 a' k)
  have hBf : eval baseProf (topBSub Q) = 0 := by
    have h1 := w1Diag_eq_mul_omega6 hB1 x₀ x₁ (lowerW3 y5 k)
      (fun t w3 w4 w5 ↦ (h4S1.1 x₀ x₁ t w3 w4 w5 _).2)
      (fun t w1 w2 w5 ↦ (h4S1.2.1 x₀ x₁ t w1 w2 w5 _).2)
      (fun t w0 w2 w4 ↦ (h4S1.2.2.1 x₀ x₁ t w0 w2 w4 _).2)
      (fun t w0 w1 w3 ↦ (h4S1.2.2.2 x₀ x₁ t w0 w1 w3 _).2) (lowerW2 a' k)
    rw [← eval_w1DiagBeta, hβ0, zero_mul] at h1; exact h1
  rw [hAf, hBf, zero_add]
  exact ⟨rfl, rfl⟩

private theorem notMem_vars_wronskianSub_final [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (w0 : NonTop4) : w0 ∉ (wronskianSub Q w0).vars := by
  have hA1 : (topASub Q).degreeOf w0 ≤ 1 :=
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u Q).trans (hMA u)) w0
  have hB1 : (topBSub Q).degreeOf w0 ≤ 1 := degreeOf_restrictNonTop_le hMA w0
  have hW_eq : wronskianSub Q w0 =
      pderiv w0 (topASub Q) * evalZeroVar w0 (topBSub Q) -
      evalZeroVar w0 (topASub Q) * pderiv w0 (topBSub Q) := by
    rw [wronskianSub]
    have hA_eq := eq_X_mul_pderiv_add_evalZeroVar hA1
    have hB_eq := eq_X_mul_pderiv_add_evalZeroVar hB1
    conv_lhs => arg 1; arg 2; rw [hB_eq]
    conv_lhs => arg 2; arg 1; rw [hA_eq]
    ring
  rw [hW_eq]; intro hmem
  rcases Finset.mem_union.mp (vars_sub_subset _ hmem) with h1 | h2
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hb
    · exact notMem_vars_pderiv_of_degreeOf_le_one hA1 ha
    · exact notMem_vars_evalZeroVar w0 _ hb
  · rcases Finset.mem_union.mp (vars_mul _ _ h2) with ha | hb
    · exact notMem_vars_evalZeroVar w0 _ ha
    · exact notMem_vars_pderiv_of_degreeOf_le_one hB1 hb

private theorem degreeOf_wronskianSub_le_two_final {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (w0 v : NonTop4) : (wronskianSub Q w0).degreeOf v ≤ 2 := by
  have hA1 : ∀ u : NonTop4, (topASub Q).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le (fun r ↦ (degreeOf_pderiv_le' top4V r Q).trans (hMA r)) u
  have hB1 : ∀ u : NonTop4, (topBSub Q).degreeOf u ≤ 1 := fun u ↦ degreeOf_restrictNonTop_le hMA u
  rw [wronskianSub, sub_eq_add_neg]
  refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le v _ _).trans (Nat.add_le_add ((degreeOf_pderiv_le' w0 v _).trans (hA1 v)) (hB1 v))
  · rw [degreeOf_neg]
    exact (degreeOf_mul_le v _ _).trans (Nat.add_le_add (hA1 v) ((degreeOf_pderiv_le' w0 v _).trans (hB1 v)))

set_option maxHeartbeats 3200000 in
/-- **Core `Ω₆` Triple-Pole Kill at a Fixed `(x₀', x₁')` (`leafAlpha_wronskian_zero_at_x1_of_not_omega6_dvd`):**
Over ANY infinite field `K`, if `Q` is in Leaf `(α)` (`AllDegCandidate Q`, `VanishFourS1Blocks Q`,
`w1DiagAlpha Q ≠ 0`), and at `(x₀', x₁' : K)`:
- `∃ y₀, eval (Sum.elim ![x₀', x₁'] y₀) (w1DiagAlpha Q) ≠ 0`,
- `∀ y, eval (Sum.elim ![x₀', x₁'] y) (w1DiagBeta Q) = 0`,
- `∃ u w, eval (w3ConstProf x₁' u w 0) (topASub Q) ≠ 0 ∨ eval (w3ConstProf x₁' u w 0) (topBSub Q) ≠ 0`,
- `¬ rename Sum.inl omega6Poly ∣ B_wy` (where `B_wy` is `(pderiv lagW1_0 (topBSub Q))` at `(x₀', x₁')`),
then `wronskianSub Q w3_0Sub` VANISHES IDENTICALLY at `W₀ = x₁'` for ALL `(u, w, y)`! -/
theorem leafAlpha_wronskian_zero_at_x1_of_not_omega6_dvd [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate Q) (h4S1 : VanishFourS1Blocks Q) (hα_ne : w1DiagAlpha Q ≠ 0)
    (x₀' x₁' : K)
    (hα_pt : ∃ y₀ : Fin 4 → K, eval (Sum.elim ![x₀', x₁'] y₀) (w1DiagAlpha Q) ≠ 0)
    (hβ0 : ∀ y : Fin 4 → K, eval (Sum.elim ![x₀', x₁'] y) (w1DiagBeta Q) = 0)
    (hup0_live : ∃ (u : Fin 4 → K) (w : Fin 6 → K),
      eval (w3ConstProf x₁' u w 0) (topASub Q) ≠ 0 ∨ eval (w3ConstProf x₁' u w 0) (topBSub Q) ≠ 0)
    (hndvd : ¬ rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Poly (K := K)) ∣
      aeval (fun v : NonTop4 ↦
        if Cube.weight v.1 = 0 then C x₀'
        else if Cube.weight v.1 = 1 then C x₁'
        else if Cube.weight v.1 = 2 then X (Sum.inl (lagW2Idx v.1))
        else X (Sum.inr (lagW3Idx v.1))) (pderiv lagW1_0 (topBSub Q))) :
    ∀ (u : Fin 4 → K) (w : Fin 6 → K) (y : Fin 4 → K),
      eval (fullProf4 x₁' u w y) (wronskianSub Q w3_0Sub) = 0 := by
  classical
  have hA1 : ∀ v : NonTop4, (topASub Q).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u Q).trans (h.multiAffine u)) v
  have hB1 : ∀ v : NonTop4, (topBSub Q).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le h.multiAffine v
  -- Polynomial `B_wy` (and `A_wy`) in `Fin 6 ⊕ Fin 4` (`w` and `y`):
  let wySub : NonTop4 → MvPolynomial (Fin 6 ⊕ Fin 4) K := fun v ↦
    if Cube.weight v.1 = 0 then C x₀'
    else if Cube.weight v.1 = 1 then C x₁'
    else if Cube.weight v.1 = 2 then X (Sum.inl (lagW2Idx v.1))
    else X (Sum.inr (lagW3Idx v.1))
  let B_wy : MvPolynomial (Fin 6 ⊕ Fin 4) K := aeval wySub (pderiv lagW1_0 (topBSub Q))
  let A_wy : MvPolynomial (Fin 6 ⊕ Fin 4) K := aeval wySub (pderiv lagW1_0 (topASub Q))
  have hwy_eval (R0 : MvPolynomial NonTop4 K) (w : Fin 6 → K) (y : Fin 4 → K) :
      eval (Sum.elim w y) (aeval wySub R0) = eval (w1DiagProfile x₀' x₁' w y) R0 := by
    rw [eval_aeval_eq]
    refine eval_congr_vars fun v _ ↦ ?_
    dsimp only [wySub, w1DiagProfile]; split_ifs <;> simp
  have hwy_MA (R0 : MvPolynomial NonTop4 K) (hR1 : ∀ v, R0.degreeOf v ≤ 1) (i : Fin 6) :
      (aeval wySub R0).degreeOf (Sum.inl i) ≤ 1 := by
    have hnot (T : MvPolynomial NonTop4 K) (hr : lagW2Sub i ∉ T.vars) : (aeval wySub T).degreeOf (Sum.inl i) = 0 := by
      conv_lhs => rw [T.as_sum, map_sum]
      have hsum0 (S : Finset (NonTop4 →₀ ℕ)) (hS : ∀ d ∈ S, (aeval wySub (monomial d (T.coeff d))).degreeOf (Sum.inl i) = 0) :
          (∑ d ∈ S, aeval wySub (monomial d (T.coeff d))).degreeOf (Sum.inl i) = 0 := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.sum_insert ha]
          refine Nat.eq_zero_of_le_zero ((degreeOf_add_le (Sum.inl i) _ _).trans ?_)
          rw [hS a (Finset.mem_insert_self a S), ih fun d hd ↦ hS d (Finset.mem_insert_of_mem hd)]; simp
      refine hsum0 T.support fun d hd ↦ ?_
      rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
      simp_rw [map_pow, aeval_X]
      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le (Sum.inl i) (C (T.coeff d)) _).trans ?_)
      rw [degreeOf_C, zero_add]
      have hprod0 (S : Finset NonTop4) (hS : ∀ v ∈ S, v ≠ lagW2Sub i) :
          (∏ v ∈ S, (wySub v) ^ d v).degreeOf (Sum.inl i) = 0 := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.prod_insert ha]
          refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le (Sum.inl i) _ _).trans ?_)
          have ha0 : (wySub a).degreeOf (Sum.inl i) = 0 := by
            have hne := hS a (Finset.mem_insert_self a S)
            dsimp only [wySub]; split_ifs with h0 h1 h2
            · simp
            · simp
            · refine MvPolynomial.degreeOf_X_of_ne fun heq ↦ hne ?_
              apply Subtype.ext; change a.1 = lagW2 i; rw [← Sum.inl.inj heq.symm]
              have : ∀ u : Vertex 4, Cube.weight u = 2 → u = lagW2 (lagW2Idx u) := by decide
              exact this a.1 h2
            · exact MvPolynomial.degreeOf_X_of_ne Sum.inl_ne_inr
          have hpow0 (n : ℕ) : ((wySub a) ^ n).degreeOf (Sum.inl i) = 0 := by
            induction n with
            | zero => simp
            | succ n ihn =>
              rw [pow_succ]; refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le (Sum.inl i) _ _).trans ?_); rw [ihn, ha0]
          rw [hpow0 (d a), ih fun v hv ↦ hS v (Finset.mem_insert_of_mem hv)]
      exact (hprod0 d.support fun v hv heq ↦ hr ((mem_vars_iff_mem_support _).mpr ⟨d, hd, heq ▸ hv⟩)).le
    conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hR1 (lagW2Sub i))]
    rw [map_add, map_mul, aeval_X]
    have hX : wySub (lagW2Sub i) = X (Sum.inl i) := by
      have hw2 : Cube.weight (lagW2Sub i).1 = 2 := by
        have : ∀ i' : Fin 6, Cube.weight (lagW2Sub i').1 = 2 := by decide
        exact this i
      have hi : lagW2Idx (lagW2Sub i).1 = i := by
        have : ∀ i' : Fin 6, lagW2Idx (lagW2Sub i').1 = i' := by decide
        exact this i
      dsimp only [wySub]; simp [hw2, hi]
    rw [hX]
    refine (degreeOf_add_le (Sum.inl i) _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le (Sum.inl i) (X (Sum.inl i) : MvPolynomial (Fin 6 ⊕ Fin 4) K) _).trans ?_
      rw [degreeOf_X_self, hnot _ (notMem_vars_pderiv_of_degreeOf_le_one (hR1 (lagW2Sub i)))]
    · rw [hnot _ (notMem_vars_evalZeroVar (lagW2Sub i) R0)]; exact Nat.zero_le 1
  have hBwy_MA : ∀ i : Fin 6, B_wy.degreeOf (Sum.inl i) ≤ 1 :=
    hwy_MA _ (fun v ↦ (degreeOf_pderiv_le' lagW1_0 v _).trans (hB1 v))
  obtain ⟨C_y, hCy_ne, hCy_spec⟩ := exists_y_witness_not_omega6_dvd hBwy_MA hndvd
  -- Construct Zariski-open witness polynomial `G_y` on `InitialVertex 4` for `y5`!
  -- Conditions on `y5`:
  --   (1) `α(x₀', x₁', lowerW3 y5 k) ≠ 0` for all `k : Fin 5`
  --   (2) `eval (lowerW3 y5 k) C_y ≠ 0` for `k ∈ {2, 3, 4}`
  --   (3) `eval (w3ConstProf x₁' u_wit (upperW2 y5 0) 0) (topASub Q or topBSub Q) ≠ 0` (for fixed `u_wit`)
  obtain ⟨u_wit, w_wit, huw⟩ := hup0_live
  let up0Poly : MvPolynomial NonTop4 K :=
    if eval (w3ConstProf x₁' u_wit w_wit 0) (topASub Q) ≠ 0 then topASub Q else topBSub Q
  have hup0_ev_ne : eval (w3ConstProf x₁' u_wit w_wit 0) up0Poly ≠ 0 := by
    dsimp only [up0Poly]; split_ifs with h1
    · exact h1
    · exact huw.resolve_left h1
  let up0Init : MvPolynomial (InitialVertex 4) K :=
    aeval (fun v : NonTop4 ↦
      if Cube.weight v.1 = 0 then C x₁'
      else if Cube.weight v.1 = 1 then C (u_wit (lagW1Idx v.1))
      else if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then X ⟨_, hw⟩
      else 0) up0Poly
  have hup0Init_ne : up0Init ≠ 0 := by
    intro h0
    let y0 : InitialData 4 K := fun w ↦
      if Cube.weight w.1 = 3 ∧ w.1 0 = true then
        w_wit (lagW2Idx (fun r : Fin 4 ↦ w.1 r.succ))
      else 0
    have h1 := congrArg (MvPolynomial.eval y0) h0
    rw [map_zero, eval_aeval_eq] at h1
    apply hup0_ev_ne; convert h1 using 1
    refine eval_congr_vars fun v _ ↦ ?_
    dsimp only [w3ConstProf]
    by_cases hw0 : Cube.weight v.1 = 0
    · simp [hw0]
    · by_cases hw1 : Cube.weight v.1 = 1
      · simp [hw0, hw1]
      · by_cases hw2 : Cube.weight v.1 = 2
        · have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by
            have : ∀ u : NonTop4, Cube.weight u.1 = 2 → Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 := by decide
            exact this v hw2
          have hw3 : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) = 3 := by
            have : ∀ u : NonTop4, Cube.weight u.1 = 2 → Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) = 3 := by decide
            exact this v hw2
          simp only [hw0, hw1, hw2, hlt, hw3, Nat.reduceEqDiff, show (3 : ℕ) < 4 by decide,
            ↓reduceIte, ↓reduceDIte, eval_X, y0, Fin.insertNth_apply_same, and_self]
          congr 1
        · have hw3 : Cube.weight v.1 = 3 := by
            have := Cube.CountingCompletion.weight_le v.1
            have h4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
            omega
          have hnot : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by
            have : ∀ u : NonTop4, Cube.weight u.1 = 3 → ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 := by decide
            exact this v hw3
          simp only [hw0, hw1, hw2, hnot, ↓reduceIte, ↓reduceDIte, map_zero]
  let specAlpha (k : Fin 5) : MvPolynomial (InitialVertex 4) K :=
    aeval (fun s : Fin 2 ⊕ Fin 4 ↦
      match s with
      | Sum.inl r => C (![x₀', x₁'] r)
      | Sum.inr m => X (lowerInitSub k (w3Sub m))) (w1DiagAlpha Q)
  have hspecAlpha_ne (k : Fin 5) : specAlpha k ≠ 0 := by
    obtain ⟨y₀, hy₀⟩ := hα_pt
    intro h0
    let yk : InitialData 4 K := fun w ↦
      if hw : ∃ m : Fin 4, lowerInitSub k (w3Sub m) = w then y₀ hw.choose else 0
    have h1 := congrArg (MvPolynomial.eval yk) h0
    rw [map_zero, eval_aeval_eq] at h1
    apply hy₀; convert h1 using 1
    refine congrArg (fun g ↦ eval g (w1DiagAlpha Q)) (funext fun s ↦ ?_)
    cases s with
    | inl r => simp
    | inr m =>
      simp only [Sum.elim_inr, eval_X, yk]
      have hex : ∃ m' : Fin 4, lowerInitSub k (w3Sub m') = lowerInitSub k (w3Sub m) := ⟨m, rfl⟩
      rw [dite_eq_left hex]
      have hm_eq := hex.choose_spec
      have hinj : Function.Injective (fun m' : Fin 4 ↦ lowerInitSub k (w3Sub m')) :=
        (lowerInitSub_injective k).comp (fun a b hab ↦ by
          have : ∀ a' b' : Fin 4, w3Sub a' = w3Sub b' → a' = b' := by decide
          exact this a b hab)
      rw [hinj hm_eq]
  have hlow3_inj (k : Fin 5) : Function.Injective (fun m : Fin 4 ↦ lowerInitSub k (w3Sub m)) :=
    (lowerInitSub_injective k).comp (fun a b hab ↦ by
      have : ∀ a' b' : Fin 4, w3Sub a' = w3Sub b' → a' = b' := by decide
      exact this a b hab)
  let G_y : MvPolynomial (InitialVertex 4) K :=
    up0Init *
    (∏ k : Fin 5, specAlpha k) *
    rename (fun m : Fin 4 ↦ lowerInitSub 2 (w3Sub m)) C_y *
    rename (fun m : Fin 4 ↦ lowerInitSub 3 (w3Sub m)) C_y *
    rename (fun m : Fin 4 ↦ lowerInitSub 4 (w3Sub m)) C_y
  have hGy_ne : G_y ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hup0Init_ne ?_) ?_) ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hspecAlpha_ne k
    · exact fun h0 ↦ hCy_ne (rename_injective _ (hlow3_inj 2) (by rw [h0, map_zero]))
    · exact fun h0 ↦ hCy_ne (rename_injective _ (hlow3_inj 3) (by rw [h0, map_zero]))
    · exact fun h0 ↦ hCy_ne (rename_injective _ (hlow3_inj 4) (by rw [h0, map_zero]))
  -- Main claim: for EVERY `y5 : InitialData 4 K` with `eval y5 G_y ≠ 0`, `W_{Y_0}(Q)(x₁', u, upperW2 y5 1, y) = 0`!
  let up1W2 (y5 : InitialData 4 K) : Fin 6 → K := fun s ↦
    y5 ⟨Fin.insertNth (1 : Fin 5) true (lagW2 s), by
      have : ∀ s' : Fin 6, Cube.weight (Fin.insertNth (1 : Fin 5) true (lagW2 s')) < 4 := by decide
      exact this s⟩
  have hkill_y5 (y5 : InitialData 4 K) (hy5 : eval y5 G_y ≠ 0) :
      ∀ (u : Fin 4 → K) (y : Fin 4 → K),
        eval (fullProf4 x₁' u (up1W2 y5) y) (wronskianSub Q w3_0Sub) = 0 := by
    simp only [G_y, map_mul] at hy5
    have hup0_ne : eval y5 up0Init ≠ 0 := fun h0 ↦ hy5 (by simp [h0])
    have hα_y5 (k : Fin 5) : eval (Sum.elim ![x₀', x₁'] (lowerW3 y5 k)) (w1DiagAlpha Q) ≠ 0 := by
      have hp : eval y5 (∏ j : Fin 5, specAlpha j) ≠ 0 := fun h0 ↦ hy5 (by simp [h0])
      have hk := (Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using hp)) k (Finset.mem_univ k)
      rw [eval_aeval_eq] at hk
      convert hk using 1
      refine congrArg (fun g ↦ eval g (w1DiagAlpha Q)) (funext fun s ↦ ?_)
      cases s with | inl r => simp | inr m => simp only [Sum.elim_inr, eval_X]; rfl
    have hCy2 : eval (lowerW3 y5 2) C_y ≠ 0 := by
      have h1 : eval y5 (rename (fun m : Fin 4 ↦ lowerInitSub 2 (w3Sub m)) C_y) ≠ 0 := fun h0 ↦ hy5 (by simp [h0])
      rwa [eval_rename] at h1
    have hCy3 : eval (lowerW3 y5 3) C_y ≠ 0 := by
      have h1 : eval y5 (rename (fun m : Fin 4 ↦ lowerInitSub 3 (w3Sub m)) C_y) ≠ 0 := fun h0 ↦ hy5 (by simp [h0])
      rwa [eval_rename] at h1
    have hCy4 : eval (lowerW3 y5 4) C_y ≠ 0 := by
      have h1 : eval y5 (rename (fun m : Fin 4 ↦ lowerInitSub 4 (w3Sub m)) C_y) ≠ 0 := fun h0 ↦ hy5 (by simp [h0])
      rwa [eval_rename] at h1
    -- Define the three `Fin 6` polynomials `B₂, B₃, B₄` and `A₂, A₃, A₄`:
    let mkSpec (R0 : MvPolynomial (Fin 6 ⊕ Fin 4) K) (k : Fin 5) : MvPolynomial (Fin 6) K :=
      aeval (Sum.elim X (fun m ↦ C (lowerW3 y5 k m))) R0
    let B₂ := mkSpec B_wy 2; let B₃ := mkSpec B_wy 3; let B₄ := mkSpec B_wy 4
    let A₁ := mkSpec A_wy 1; let A₂ := mkSpec A_wy 2; let A₃ := mkSpec A_wy 3; let A₄ := mkSpec A_wy 4
    have hB_ndvd2 : ¬ omega6Poly ∣ B₂ := hCy_spec _ hCy2
    have hB_ndvd3 : ¬ omega6Poly ∣ B₃ := hCy_spec _ hCy3
    have hB_ndvd4 : ¬ omega6Poly ∣ B₄ := hCy_spec _ hCy4
    have hmk_MA (R0 : MvPolynomial (Fin 6 ⊕ Fin 4) K) (hR : ∀ i : Fin 6, R0.degreeOf (Sum.inl i) ≤ 1)
        (k : Fin 5) (i : Fin 6) : (mkSpec R0 k).degreeOf i ≤ 1 := by
      dsimp only [mkSpec]
      conv_lhs => rw [R0.as_sum, map_sum]
      have hsum (S : Finset (Fin 6 ⊕ Fin 4 →₀ ℕ))
          (hS : ∀ d ∈ S, (aeval (Sum.elim (X : Fin 6 → MvPolynomial (Fin 6) K) (fun m ↦ C (lowerW3 y5 k m)))
            (monomial d (R0.coeff d))).degreeOf i ≤ 1) :
          (∑ d ∈ S, aeval (Sum.elim (X : Fin 6 → MvPolynomial (Fin 6) K) (fun m ↦ C (lowerW3 y5 k m)))
            (monomial d (R0.coeff d))).degreeOf i ≤ 1 := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.sum_insert ha]
          exact (degreeOf_add_le i _ _).trans (max_le (hS a (Finset.mem_insert_self a S))
            (ih fun d hd ↦ hS d (Finset.mem_insert_of_mem hd)))
      refine hsum R0.support fun d hd ↦ ?_
      rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
      simp_rw [map_pow, aeval_X]
      refine (degreeOf_mul_le i (C (R0.coeff d)) _).trans ?_; rw [degreeOf_C, zero_add]
      have hprod (S : Finset (Fin 6 ⊕ Fin 4)) :
          (∏ s ∈ S, (Sum.elim (X : Fin 6 → MvPolynomial (Fin 6) K) (fun m ↦ C (lowerW3 y5 k m)) s) ^ d s).degreeOf i ≤
            if Sum.inl i ∈ S then d (Sum.inl i) else 0 := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.prod_insert ha]
          refine (degreeOf_mul_le i _ _).trans ?_
          have ha_deg : ((Sum.elim (X : Fin 6 → MvPolynomial (Fin 6) K) (fun m ↦ C (lowerW3 y5 k m)) a) ^ d a).degreeOf i ≤
              if a = Sum.inl i then d (Sum.inl i) else 0 := by
            cases a with
            | inl j =>
              by_cases hj : j = i
              · subst j; simp only [Sum.elim_inl, ↓reduceIte]
                have hpow (n : ℕ) : ((X i : MvPolynomial (Fin 6) K) ^ n).degreeOf i ≤ n := by
                  induction n with
                  | zero => simp
                  | succ n ihn =>
                    rw [pow_succ]; exact (degreeOf_mul_le i _ _).trans (by rw [degreeOf_X_self]; omega)
                exact hpow (d (Sum.inl i))
              · simp only [Sum.elim_inl, Sum.inl.injEq, hj, ↓reduceIte]
                have hpow (n : ℕ) : ((X j : MvPolynomial (Fin 6) K) ^ n).degreeOf i = 0 := by
                  induction n with
                  | zero => simp
                  | succ n ihn =>
                    rw [pow_succ]; refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le i _ _).trans ?_)
                    rw [ihn, MvPolynomial.degreeOf_X_of_ne (Ne.symm hj)]
                exact (hpow (d (Sum.inl j))).le
            | inr m =>
              simp only [Sum.elim_inr, reduceCtorEq, ↓reduceIte]
              rw [← map_pow, degreeOf_C]
          refine (Nat.add_le_add ha_deg ih).trans ?_
          by_cases ha0 : a = Sum.inl i
          · subst ha0; simp [ha]
          · by_cases hmem : Sum.inl i ∈ S <;> simp [ha0, hmem]
      refine (hprod d.support).trans ?_
      split_ifs
      · exact (monomial_le_degreeOf (Sum.inl i) hd).trans (hR i)
      · exact Nat.zero_le 1
    have hB2_MA : ∀ i : Fin 6, B₂.degreeOf i ≤ 1 := hmk_MA B_wy hBwy_MA 2
    have hB3_MA : ∀ i : Fin 6, B₃.degreeOf i ≤ 1 := hmk_MA B_wy hBwy_MA 3
    have hB4_MA : ∀ i : Fin 6, B₄.degreeOf i ≤ 1 := hmk_MA B_wy hBwy_MA 4
    -- Define `W1_poly : MvPolynomial (Fin 4 ⊕ Fin 3) K` = `wronskianSub Q w3_0Sub` at `(x₁', u, up1W2 y5, (0, z₂, z₃, z₄))`!
    let w1Sub43 : NonTop4 → MvPolynomial (Fin 4 ⊕ Fin 3) K := fun v ↦
      if Cube.weight v.1 = 0 then C x₁'
      else if Cube.weight v.1 = 1 then X (Sum.inl (lagW1Idx v.1))
      else if Cube.weight v.1 = 2 then C (up1W2 y5 (lagW2Idx v.1))
      else if lagW3Idx v.1 = 0 then 0
      else if lagW3Idx v.1 = 1 then X (Sum.inr 0)
      else if lagW3Idx v.1 = 2 then X (Sum.inr 1)
      else X (Sum.inr 2)
    let W1_poly : MvPolynomial (Fin 4 ⊕ Fin 3) K := aeval w1Sub43 (wronskianSub Q w3_0Sub)
    have hW1_ev (u : Fin 4 → K) (y : Fin 4 → K) :
        eval (Sum.elim u ![y 1, y 2, y 3]) W1_poly = eval (fullProf4 x₁' u (up1W2 y5) y) (wronskianSub Q w3_0Sub) := by
      dsimp only [W1_poly]; rw [eval_aeval_eq]
      refine eval_congr_vars fun v hv ↦ ?_
      have hv_ne : v ≠ w3_0Sub := fun h0 ↦ notMem_vars_wronskianSub_final h.multiAffine w3_0Sub (h0 ▸ hv)
      dsimp only [w1Sub43, fullProf4]
      by_cases hw0 : Cube.weight v.1 = 0
      · simp [hw0]
      · by_cases hw1 : Cube.weight v.1 = 1
        · simp [hw0, hw1]
        · by_cases hw2 : Cube.weight v.1 = 2
          · simp [hw0, hw1, hw2]
          · have hw3 : Cube.weight v.1 = 3 := by
              have := Cube.CountingCompletion.weight_le v.1
              have h4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
              omega
            have hidx0 : lagW3Idx v.1 ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext (by
              change v.1 = lagW3 0; rw [← h0]
              have : ∀ u : Vertex 4, Cube.weight u = 3 → u = lagW3 (lagW3Idx u) := by decide
              exact this v.1 hw3))
            simp only [hw0, hw1, hw2, hidx0, ↓reduceIte]
            generalize hm : lagW3Idx v.1 = m at hidx0 ⊢
            fin_cases m
            · exact absurd rfl hidx0
            · simp
            · simp
            · simp
    suffices hW1_zero : W1_poly = 0 by
      intro u y; rw [← hW1_ev, hW1_zero, map_zero]
    by_contra hW1_ne
    -- Extract the MINIMAL homogeneous part `F_d` of `W1_poly` in `Sum.inr` (`Z₂, Z₃, Z₄`)!
    let degZ (m : Fin 4 ⊕ Fin 3 →₀ ℕ) : ℕ := m (Sum.inr 0) + m (Sum.inr 1) + m (Sum.inr 2)
    have hsup_ne : W1_poly.support.Nonempty := MvPolynomial.support_nonempty.mpr hW1_ne
    obtain ⟨m₀, hm₀, hmin⟩ := W1_poly.support.exists_min_image degZ hsup_ne
    let d : ℕ := degZ m₀
    let F_d : MvPolynomial (Fin 4 ⊕ Fin 3) K :=
      ∑ m ∈ W1_poly.support.filter (fun m ↦ degZ m = d), monomial m (W1_poly.coeff m)
    have hFd_ne : F_d ≠ 0 := by
      intro h0
      have hc := congrArg (fun g : MvPolynomial (Fin 4 ⊕ Fin 3) K ↦ g.coeff m₀) h0
      have hc0 : (0 : MvPolynomial (Fin 4 ⊕ Fin 3) K).coeff m₀ = 0 := by simp
      rw [hc0, coeff_sum] at hc
      have hmem : m₀ ∈ W1_poly.support.filter (fun m ↦ degZ m = d) := Finset.mem_filter.mpr ⟨hm₀, rfl⟩
      have hsum1 : ∑ m ∈ W1_poly.support.filter (fun m ↦ degZ m = d),
          (monomial m (W1_poly.coeff m)).coeff m₀ = W1_poly.coeff m₀ :=
        (Finset.sum_eq_single_of_mem m₀ hmem
          (fun m _ hne ↦ by rw [coeff_monomial, if_neg hne])).trans (by rw [coeff_monomial, if_pos rfl])
      rw [hsum1] at hc
      exact Finsupp.mem_support_iff.mp hm₀ hc
    have hFd_hom : ∀ m ∈ F_d.support, m (Sum.inr 0) + m (Sum.inr 1) + m (Sum.inr 2) = d := by
      intro m hm
      have hc := Finsupp.mem_support_iff.mp hm
      dsimp only [F_d] at hc; rw [coeff_sum] at hc
      obtain ⟨m', hm', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      rw [coeff_monomial] at hne
      have heq : m' = m := by by_contra hne'; simp [hne'] at hne
      exact heq ▸ (Finset.mem_filter.mp hm').2
    -- Prove `F_d = 0` by `omega6_triple_homog_kill`!
    apply hFd_ne
    refine omega6_triple_homog_kill hFd_hom hB2_MA hB3_MA hB4_MA hB_ndvd2 hB_ndvd3 hB_ndvd4
      (hα_y5 2) (hα_y5 3) (hα_y5 4) ?_
    intro w10 hom0 hom2 hom3 hom4
    -- First show `eval (Sum.elim ![w10 0, w10 4, w10 5, w10 6] ![Z₂(ε), Z₃(ε), Z₄(ε)]) W1_poly = 0`
    -- for all `ε` avoiding finitely many bad values!
    -- Wait: we need `eval (leafAlphaFreeUpperProf Q 0 a' 0) up0Poly ≠ 0` at `ε` small for `w10` on a Zariski-open
    -- subset of `V(om0)`! So prove the vanishing of `F_d` on `V(om0)` first for `w10` with `om1 ≠ 0` and
    -- `eval (w3ConstProf x₁' ![w10 0, w10 1, w10 2, w10 3] (up0W2 y5) 0) up0Poly ≠ 0`, then extend to ALL `w10`!
    -- Actually, `F_d` evaluated at `w10` ONLY depends on `w10` through `om0 = 0`, so let's first prove the
    -- cleared polynomial in `ε` vanishes on the Zariski-open subset of `w10` on `V(om0)` where `up0Poly(ε=0) ≠ 0`
    -- and `om1 ≠ 0`, and lift by `CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus` on the 9 free coords!
    let α₁ := eval (Sum.elim ![x₀', x₁'] (lowerW3 y5 1)) (w1DiagAlpha Q)
    let α₂ := eval (Sum.elim ![x₀', x₁'] (lowerW3 y5 2)) (w1DiagAlpha Q)
    let α₃ := eval (Sum.elim ![x₀', x₁'] (lowerW3 y5 3)) (w1DiagAlpha Q)
    let α₄ := eval (Sum.elim ![x₀', x₁'] (lowerW3 y5 4)) (w1DiagAlpha Q)
    -- Helper: for ANY `w : Fin 10 → K` with `om0 = 0, om1 ≠ 0, om2 ≠ 0, om3 ≠ 0, om4 ≠ 0` and
    -- `eval (w3ConstProf x₁' ![w 0, w 1, w 2, w 3] (upperW2_0 y5) 0) up0Poly ≠ 0`, `F_d` vanishes at `w`!
    let up0W2 : Fin 6 → K := fun s ↦
      y5 ⟨Fin.insertNth (0 : Fin 5) true (lagW2 s), by
        have : ∀ s' : Fin 6, Cube.weight (Fin.insertNth (0 : Fin 5) true (lagW2 s')) < 4 := by decide
        exact this s⟩
    have hFd_open (w : Fin 10 → K)
        (h0 : eval (wLow0 w) omega6Poly = 0)
        (h1 : eval (lowerW2 (w10InitData x₀' x₁' x₁' w y5) 1) omega6Poly ≠ 0)
        (h2 : eval (wLow2 w) omega6Poly ≠ 0)
        (h3 : eval (wLow3 w) omega6Poly ≠ 0)
        (h4 : eval (wLow4 w) omega6Poly ≠ 0)
        (hup_w : eval (w3ConstProf x₁' ![w 0, w 1, w 2, w 3] up0W2 0) up0Poly ≠ 0) :
        eval (Sum.elim ![w 0, w 4, w 5, w 6]
          ![-eval (wLow2 w) B₂ / (α₂ * eval (wLow2 w) omega6Poly),
            -eval (wLow3 w) B₃ / (α₃ * eval (wLow3 w) omega6Poly),
            -eval (wLow4 w) B₄ / (α₄ * eval (wLow4 w) omega6Poly)]) F_d = 0 := by
      -- Univariate polynomials in `ε` for `lowerA4 k` and `lowerB4 k` (`k = 1..4`):
      let cA1 := α₁ * eval (lowerW2 (w10InitData x₀' x₁' x₁' w y5) 1) omega6Poly
      let cA2 := α₂ * eval (wLow2 w) omega6Poly
      let cA3 := α₃ * eval (wLow3 w) omega6Poly
      let cA4 := α₄ * eval (wLow4 w) omega6Poly
      let dA1 := eval (lowerW2 (w10InitData x₀' x₁' x₁' w y5) 1) A₁
      let dA2 := eval (wLow2 w) A₂
      let dA3 := eval (wLow3 w) A₃
      let dA4 := eval (wLow4 w) A₄
      let dB1 := eval (lowerW2 (w10InitData x₀' x₁' x₁' w y5) 1) (mkSpec B_wy 1)
      let dB2 := eval (wLow2 w) B₂
      let dB3 := eval (wLow3 w) B₃
      let dB4 := eval (wLow4 w) B₄
      let pA1 : Polynomial K := Polynomial.C cA1 + Polynomial.C dA1 * Polynomial.X
      let pA2 : Polynomial K := Polynomial.C cA2 + Polynomial.C dA2 * Polynomial.X
      let pA3 : Polynomial K := Polynomial.C cA3 + Polynomial.C dA3 * Polynomial.X
      let pA4 : Polynomial K := Polynomial.C cA4 + Polynomial.C dA4 * Polynomial.X
      let pB1 : Polynomial K := Polynomial.C dB1 * Polynomial.X
      let pB2 : Polynomial K := Polynomial.C dB2 * Polynomial.X
      let pB3 : Polynomial K := Polynomial.C dB3 * Polynomial.X
      let pB4 : Polynomial K := Polynomial.C dB4 * Polynomial.X
      have hcA1 : cA1 ≠ 0 := mul_ne_zero (hα_y5 1) h1
      have hcA2 : cA2 ≠ 0 := mul_ne_zero (hα_y5 2) h2
      have hcA3 : cA3 ≠ 0 := mul_ne_zero (hα_y5 3) h3
      have hcA4 : cA4 ≠ 0 := mul_ne_zero (hα_y5 4) h4
      have hpA1_ne : pA1 ≠ 0 := fun hz ↦ hcA1 (by have := congrArg (Polynomial.eval 0) hz; simpa [pA1] using this)
      have hpA2_ne : pA2 ≠ 0 := fun hz ↦ hcA2 (by have := congrArg (Polynomial.eval 0) hz; simpa [pA2] using this)
      have hpA3_ne : pA3 ≠ 0 := fun hz ↦ hcA3 (by have := congrArg (Polynomial.eval 0) hz; simpa [pA3] using this)
      have hpA4_ne : pA4 ≠ 0 := fun hz ↦ hcA4 (by have := congrArg (Polynomial.eval 0) hz; simpa [pA4] using this)
      -- Clear denominators `(pA2 * pA3 * pA4)^2` in `W1_poly` and `(pA1 * pA2 * pA3 * pA4)` in `up0Poly`:
      have hW1_deg (j : Fin 3) : W1_poly.degreeOf (Sum.inr j) ≤ 2 := by
        -- `W1_poly` comes from `wronskianSub Q w3_0Sub`, which has degree `≤ 2` in every `w3Sub r`!
        let r : Fin 4 := j.succ
        have hr_deg : (wronskianSub Q w3_0Sub).degreeOf (w3Sub r) ≤ 2 :=
          degreeOf_wronskianSub_le_two_final h.multiAffine w3_0Sub (w3Sub r)
        dsimp only [W1_poly]
        conv_lhs => rw [(wronskianSub Q w3_0Sub).as_sum, map_sum]
        have hsum (S : Finset (NonTop4 →₀ ℕ))
            (hS : ∀ m ∈ S, (aeval w1Sub43 (monomial m ((wronskianSub Q w3_0Sub).coeff m))).degreeOf (Sum.inr j) ≤ 2) :
            (∑ m ∈ S, aeval w1Sub43 (monomial m ((wronskianSub Q w3_0Sub).coeff m))).degreeOf (Sum.inr j) ≤ 2 := by
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.sum_insert ha]
            exact (degreeOf_add_le (Sum.inr j) _ _).trans (max_le (hS a (Finset.mem_insert_self a S))
              (ih fun m hm ↦ hS m (Finset.mem_insert_of_mem hm)))
        refine hsum (wronskianSub Q w3_0Sub).support fun m hm ↦ ?_
        rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
        simp_rw [map_pow, aeval_X]
        refine (degreeOf_mul_le (Sum.inr j) (C ((wronskianSub Q w3_0Sub).coeff m)) _).trans ?_
        rw [degreeOf_C, zero_add]
        have hprod (S : Finset NonTop4) :
            (∏ v ∈ S, (w1Sub43 v) ^ m v).degreeOf (Sum.inr j) ≤ if w3Sub r ∈ S then m (w3Sub r) else 0 := by
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.prod_insert ha]
            refine (degreeOf_mul_le (Sum.inr j) _ _).trans ?_
            have ha_deg : ((w1Sub43 a) ^ m a).degreeOf (Sum.inr j) ≤ if a = w3Sub r then m (w3Sub r) else 0 := by
              by_cases har : a = w3Sub r
              · subst har
                have hX : w1Sub43 (w3Sub r) = X (Sum.inr j) := by
                  have hw3 : ∀ k : Fin 4, Cube.weight (w3Sub k).1 = 3 := by decide
                  dsimp only [w1Sub43, r]; fin_cases j <;> simp [hw3,
                    show lagW3Idx (w3Sub 1).1 = 1 by decide, show lagW3Idx (w3Sub 2).1 = 2 by decide,
                    show lagW3Idx (w3Sub 3).1 = 3 by decide]
                rw [hX, if_pos rfl]
                have hpow (n : ℕ) : ((X (Sum.inr j) : MvPolynomial (Fin 4 ⊕ Fin 3) K) ^ n).degreeOf (Sum.inr j) ≤ n := by
                  induction n with
                  | zero => simp
                  | succ n ihn =>
                    rw [pow_succ]; exact (degreeOf_mul_le (Sum.inr j) _ _).trans (by rw [degreeOf_X_self]; omega)
                exact hpow (m (w3Sub r))
              · rw [if_neg har]
                have ha0 : (w1Sub43 a).degreeOf (Sum.inr j) = 0 := by
                  dsimp only [w1Sub43]
                  by_cases hw0 : Cube.weight a.1 = 0
                  · simp [hw0]
                  · by_cases hw1 : Cube.weight a.1 = 1
                    · simp [hw0, hw1, MvPolynomial.degreeOf_X_of_ne Sum.inr_ne_inl]
                    · by_cases hw2 : Cube.weight a.1 = 2
                      · simp [hw0, hw1, hw2]
                      · have hw3 : Cube.weight a.1 = 3 := by
                          have := Cube.CountingCompletion.weight_le a.1
                          have h4 : Cube.weight a.1 ≠ 4 := fun h4 ↦ a.2 ((weight_eq_four_iff a.1).mp h4)
                          omega
                        simp only [hw0, hw1, hw2, ↓reduceIte]
                        have hne_idx : lagW3Idx a.1 ≠ r := fun h0 ↦ har (Subtype.ext (by
                          change a.1 = lagW3 r; rw [← h0]
                          have : ∀ u : Vertex 4, Cube.weight u = 3 → u = lagW3 (lagW3Idx u) := by decide
                          exact this a.1 hw3))
                        dsimp only [r] at hne_idx
                        fin_cases j
                        · by_cases h0 : lagW3Idx a.1 = 0
                          · simp [h0]
                          · by_cases h1' : lagW3Idx a.1 = 1
                            · exact absurd h1' hne_idx
                            · by_cases h2' : lagW3Idx a.1 = 2
                              · simp [h0, h1', h2', MvPolynomial.degreeOf_X_of_ne (by decide : (Sum.inr (0 : Fin 3) : Fin 4 ⊕ Fin 3) ≠ Sum.inr 1)]
                              · simp [h0, h1', h2', MvPolynomial.degreeOf_X_of_ne (by decide : (Sum.inr (0 : Fin 3) : Fin 4 ⊕ Fin 3) ≠ Sum.inr 2)]
                        · by_cases h0 : lagW3Idx a.1 = 0
                          · simp [h0]
                          · by_cases h1' : lagW3Idx a.1 = 1
                            · simp [h0, h1', MvPolynomial.degreeOf_X_of_ne (by decide : (Sum.inr (1 : Fin 3) : Fin 4 ⊕ Fin 3) ≠ Sum.inr 0)]
                            · by_cases h2' : lagW3Idx a.1 = 2
                              · exact absurd h2' hne_idx
                              · simp [h0, h1', h2', MvPolynomial.degreeOf_X_of_ne (by decide : (Sum.inr (1 : Fin 3) : Fin 4 ⊕ Fin 3) ≠ Sum.inr 2)]
                        · by_cases h0 : lagW3Idx a.1 = 0
                          · simp [h0]
                          · by_cases h1' : lagW3Idx a.1 = 1
                            · simp [h0, h1', MvPolynomial.degreeOf_X_of_ne (by decide : (Sum.inr (2 : Fin 3) : Fin 4 ⊕ Fin 3) ≠ Sum.inr 0)]
                            · by_cases h2' : lagW3Idx a.1 = 2
                              · simp [h0, h1', h2', MvPolynomial.degreeOf_X_of_ne (by decide : (Sum.inr (2 : Fin 3) : Fin 4 ⊕ Fin 3) ≠ Sum.inr 1)]
                              · have h3' : lagW3Idx a.1 = 3 := by
                                  generalize hk : lagW3Idx a.1 = k at h0 h1' h2' ⊢; fin_cases k <;> tauto
                                exact absurd h3' hne_idx
                have hpow (n : ℕ) : ((w1Sub43 a) ^ n).degreeOf (Sum.inr j) = 0 := by
                  induction n with
                  | zero => simp
                  | succ n ihn =>
                    rw [pow_succ]; refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le (Sum.inr j) _ _).trans ?_); rw [ihn, ha0]
                exact (hpow (m a)).le
            refine (Nat.add_le_add ha_deg ih).trans ?_
            by_cases har : a = w3Sub r
            · subst har; simp [ha]
            · by_cases hmem : w3Sub r ∈ S <;> simp [har, hmem]
        refine (hprod m.support).trans ?_
        split_ifs
        · exact (monomial_le_degreeOf (w3Sub r) hm).trans hr_deg
        · exact Nat.zero_le 2
      -- Build the cleared univariate polynomial `P_W1 : Polynomial K` for `W1_poly` and `P_up0 : Polynomial K` for `up0Poly`:
      let u1Vec : Fin 4 → K := ![w 0, w 4, w 5, w 6]
      let P_W1 : Polynomial K :=
        ∑ m ∈ W1_poly.support,
          Polynomial.C (W1_poly.coeff m * ∏ i : Fin 4, u1Vec i ^ m (Sum.inl i)) *
          ((-pB2) ^ m (Sum.inr 0) * pA2 ^ (2 - m (Sum.inr 0))) *
          ((-pB3) ^ m (Sum.inr 1) * pA3 ^ (2 - m (Sum.inr 1))) *
          ((-pB4) ^ m (Sum.inr 2) * pA4 ^ (2 - m (Sum.inr 2)))
      let P_up0 : Polynomial K :=
        ∑ m ∈ up0Poly.support,
          Polynomial.C (up0Poly.coeff m) *
          (Polynomial.C x₁' + Polynomial.X) ^ m v0Sub *
          (∏ r : Fin 4, Polynomial.C ((![w 0, w 1, w 2, w 3] : Fin 4 → K) r) ^ m (lagW1Sub r)) *
          (∏ s : Fin 6, Polynomial.C (up0W2 s) ^ m (lagW2Sub s)) *
          ((-pB1) ^ m (w3Sub 0) * pA1 ^ (1 - m (w3Sub 0))) *
          ((-pB2) ^ m (w3Sub 1) * pA2 ^ (1 - m (w3Sub 1))) *
          ((-pB3) ^ m (w3Sub 2) * pA3 ^ (1 - m (w3Sub 2))) *
          ((-pB4) ^ m (w3Sub 3) * pA4 ^ (1 - m (w3Sub 3)))
      have hup0_MA : ∀ v : NonTop4, up0Poly.degreeOf v ≤ 1 := by
        dsimp only [up0Poly]; split_ifs <;> assumption
      -- Evaluate `P_up0` at `ε = 0`: equals `cA1 * cA2 * cA3 * cA4 * eval (w3ConstProf ...) up0Poly ≠ 0`!
      have hPup0_ne : P_up0 ≠ 0 := by
        intro h0
        have hev0 := congrArg (Polynomial.eval 0) h0
        rw [Polynomial.eval_zero] at hev0
        have hcalc : P_up0.eval 0 = cA1 * cA2 * cA3 * cA4 *
            eval (w3ConstProf x₁' ![w 0, w 1, w 2, w 3] up0W2 0) up0Poly := by
          dsimp only [P_up0]
          conv_lhs => rw [Polynomial.eval_finsetSum]
          conv_rhs => rw [up0Poly.as_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm_le (r : Fin 4) : m (w3Sub r) ≤ 1 := (monomial_le_degreeOf (w3Sub r) hm).trans (hup0_MA (w3Sub r))
          simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
            Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_prod, pA1, pA2, pA3, pA4, pB1, pB2, pB3, pB4,
            mul_zero, add_zero, neg_zero]
          conv_rhs => rw [eval_monomial, Finsupp.prod, Finset.prod_subset (Finset.subset_univ _) (fun v _ hv ↦ by
            rw [Finsupp.notMem_support_iff.mp hv, pow_zero])]
          -- Split `Finset.univ : Finset NonTop4` into weight 0, 1, 2, 3!
          have hpart : (∏ v : NonTop4, w3ConstProf x₁' ![w 0, w 1, w 2, w 3] up0W2 0 v ^ m v) =
              x₁' ^ m v0Sub *
              (∏ r : Fin 4, (![w 0, w 1, w 2, w 3] : Fin 4 → K) r ^ m (lagW1Sub r)) *
              (∏ s : Fin 6, up0W2 s ^ m (lagW2Sub s)) *
              (0 ^ m (w3Sub 0) * 0 ^ m (w3Sub 1) * 0 ^ m (w3Sub 2) * 0 ^ m (w3Sub 3)) := by
            -- All 15 elements of `NonTop4` are `{v0Sub} ∪ lagW1Sub ∪ lagW2Sub ∪ w3Sub`!
            have hall15 : ∀ (f : NonTop4 → K),
                (∏ v : NonTop4, f v) = f v0Sub * (∏ r : Fin 4, f (lagW1Sub r)) *
                  (∏ s : Fin 6, f (lagW2Sub s)) * (f (w3Sub 0) * f (w3Sub 1) * f (w3Sub 2) * f (w3Sub 3)) := by
              intro f
              let e15 : Fin 1 ⊕ Fin 4 ⊕ Fin 6 ⊕ Fin 4 ≃ NonTop4 :=
                { toFun := fun s ↦ match s with
                    | Sum.inl _ => v0Sub
                    | Sum.inr (Sum.inl r) => lagW1Sub r
                    | Sum.inr (Sum.inr (Sum.inl s')) => lagW2Sub s'
                    | Sum.inr (Sum.inr (Sum.inr k)) => w3Sub k
                  invFun := fun v ↦
                    if Cube.weight v.1 = 0 then Sum.inl 0
                    else if Cube.weight v.1 = 1 then Sum.inr (Sum.inl (lagW1Idx v.1))
                    else if Cube.weight v.1 = 2 then Sum.inr (Sum.inr (Sum.inl (lagW2Idx v.1)))
                    else Sum.inr (Sum.inr (Sum.inr (lagW3Idx v.1)))
                  left_inv := by decide
                  right_inv := by decide }
              rw [← Equiv.prod_comp e15 f]
              simp only [Fintype.prod_sum_type, Fin.prod_univ_one, Fin.prod_univ_four, e15, Equiv.coe_fn_mk]
              ring
            rw [hall15]
            have hw0 : w3ConstProf x₁' ![w 0, w 1, w 2, w 3] up0W2 0 v0Sub = x₁' := by
              simp [w3ConstProf, show Cube.weight v0Sub.1 = 0 by decide]
            have hw1 (r : Fin 4) : w3ConstProf x₁' ![w 0, w 1, w 2, w 3] up0W2 0 (lagW1Sub r) =
                (![w 0, w 1, w 2, w 3] : Fin 4 → K) r := by
              have h1w : Cube.weight (lagW1Sub r).1 = 1 := (by decide : ∀ r' : Fin 4, Cube.weight (lagW1Sub r').1 = 1) r
              have h1i : lagW1Idx (lagW1Sub r).1 = r := (by decide : ∀ r' : Fin 4, lagW1Idx (lagW1Sub r').1 = r') r
              simp [w3ConstProf, h1w, h1i]
            have hw2 (s : Fin 6) : w3ConstProf x₁' ![w 0, w 1, w 2, w 3] up0W2 0 (lagW2Sub s) = up0W2 s := by
              have h2w : Cube.weight (lagW2Sub s).1 = 2 := (by decide : ∀ s' : Fin 6, Cube.weight (lagW2Sub s').1 = 2) s
              have h2i : lagW2Idx (lagW2Sub s).1 = s := (by decide : ∀ s' : Fin 6, lagW2Idx (lagW2Sub s').1 = s') s
              simp [w3ConstProf, h2w, h2i]
            have hw3 (k : Fin 4) : w3ConstProf x₁' ![w 0, w 1, w 2, w 3] up0W2 0 (w3Sub k) = 0 := by
              have h3w : Cube.weight (w3Sub k).1 = 3 := (by decide : ∀ k' : Fin 4, Cube.weight (w3Sub k').1 = 3) k
              simp [w3ConstProf, h3w]
            simp only [hw0, hw1, hw2, hw3]
          rw [hpart]
          have h01 (n : ℕ) (hn : n ≤ 1) (c : K) : (0 : K) ^ n * c ^ (1 - n) = c * (0 : K) ^ n := by
            interval_cases n <;> simp
          rw [h01 _ (hm_le 0) cA1, h01 _ (hm_le 1) cA2, h01 _ (hm_le 2) cA3, h01 _ (hm_le 3) cA4]
          ring
        rw [hcalc] at hev0
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hcA1 hcA2) hcA3) hcA4) hup_w hev0
      -- Show `P_W1 * P_up0 = 0` by evaluating at infinitely many `ε` avoiding roots of `pA1..pA4`!
      have hprod0 : P_W1 * P_up0 = 0 := by
        by_contra hne
        let bad := (P_W1 * P_up0).roots.toFinset ∪ pA1.roots.toFinset ∪ pA2.roots.toFinset ∪
          pA3.roots.toFinset ∪ pA4.roots.toFinset
        obtain ⟨ε, hε⟩ := bad.finite_toSet.exists_notMem
        simp only [bad, Finset.mem_coe, Finset.mem_union, Multiset.mem_toFinset,
          Polynomial.mem_roots hne, Polynomial.mem_roots hpA1_ne, Polynomial.mem_roots hpA2_ne,
          Polynomial.mem_roots hpA3_ne, Polynomial.mem_roots hpA4_ne, Polynomial.IsRoot, not_or] at hε
        obtain ⟨⟨⟨⟨hPε, h1ε⟩, h2ε⟩, h3ε⟩, h4ε⟩ := hε
        let a' := w10InitData x₀' x₁' (x₁' + ε) w y5
        have hlow_eq (k : Fin 5) (hk : k ≠ 0) :
            eval a' (lowerA4 (polyFn Q) k) =
              (match k with | 1 => pA1 | 2 => pA2 | 3 => pA3 | _ => pA4).eval ε ∧
            eval a' (lowerB4 (polyFn Q) k) =
              (match k with | 1 => pB1 | 2 => pB2 | 3 => pB3 | _ => pB4).eval ε := by
          have hlin := eval_lowerAB_w10InitData_linear h h4S1 x₀' x₁' ε w y5 hβ0 k hk
          have hw2_eq (k' : Fin 5) : lowerW2 a' k' = lowerW2 (w10InitData x₀' x₁' x₁' w y5) k' := by
            funext s
            have hw2 : Cube.weight (lowerInitSub k' (lagW2Sub s)).1 = 2 := by
              have : ∀ j : Fin 5, ∀ s' : Fin 6, Cube.weight (lowerInitSub j (lagW2Sub s')).1 = 2 := by decide
              exact this k' s
            dsimp only [lowerW2, a', w10InitData]; simp [hw2]
          have hmk_ev (R0 : MvPolynomial NonTop4 K) (k' : Fin 5) (ww : Fin 6 → K) :
              eval ww (mkSpec (aeval wySub R0) k') = eval (w1DiagProfile x₀' x₁' ww (lowerW3 y5 k')) R0 := by
            dsimp only [mkSpec]; rw [eval_aeval_eq]
            have : (fun s : Fin 6 ⊕ Fin 4 ↦ eval ww (Sum.elim X (fun m ↦ C (lowerW3 y5 k' m)) s)) =
                Sum.elim ww (lowerW3 y5 k') := funext fun s ↦ by cases s <;> simp
            rw [this, hwy_eval]
          fin_cases k
          · exact absurd rfl hk
          · change eval a' (lowerA4 (polyFn Q) 1) = pA1.eval ε ∧ eval a' (lowerB4 (polyFn Q) 1) = pB1.eval ε
            have hlin1 := eval_lowerAB_w10InitData_linear h h4S1 x₀' x₁' ε w y5 hβ0 1 (by decide)
            change eval a' (lowerA4 (polyFn Q) 1) = _ ∧ eval a' (lowerB4 (polyFn Q) 1) = _ at hlin1
            rw [hw2_eq 1] at hlin1
            rw [hlin1.1, hlin1.2, ← hmk_ev (pderiv lagW1_0 (topASub Q)) 1, ← hmk_ev (pderiv lagW1_0 (topBSub Q)) 1]
            constructor <;> (simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
              pA1, pB1, cA1, dA1, dB1, α₁, A₁]; ring)
          · change eval a' (lowerA4 (polyFn Q) 2) = pA2.eval ε ∧ eval a' (lowerB4 (polyFn Q) 2) = pB2.eval ε
            have hlin2 := eval_lowerAB_w10InitData_linear h h4S1 x₀' x₁' ε w y5 hβ0 2 (by decide)
            rw [lowerW2_w10InitData_2] at hlin2
            rw [hlin2.1, hlin2.2, ← hmk_ev (pderiv lagW1_0 (topASub Q)) 2, ← hmk_ev (pderiv lagW1_0 (topBSub Q)) 2]
            constructor <;> (simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
              pA2, pB2, cA2, dA2, dB2, α₂, A₂, B₂]; ring)
          · change eval a' (lowerA4 (polyFn Q) 3) = pA3.eval ε ∧ eval a' (lowerB4 (polyFn Q) 3) = pB3.eval ε
            have hlin3 := eval_lowerAB_w10InitData_linear h h4S1 x₀' x₁' ε w y5 hβ0 3 (by decide)
            rw [lowerW2_w10InitData_3] at hlin3
            rw [hlin3.1, hlin3.2, ← hmk_ev (pderiv lagW1_0 (topASub Q)) 3, ← hmk_ev (pderiv lagW1_0 (topBSub Q)) 3]
            constructor <;> (simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
              pA3, pB3, cA3, dA3, dB3, α₃, A₃, B₃]; ring)
          · change eval a' (lowerA4 (polyFn Q) 4) = pA4.eval ε ∧ eval a' (lowerB4 (polyFn Q) 4) = pB4.eval ε
            have hlin4 := eval_lowerAB_w10InitData_linear h h4S1 x₀' x₁' ε w y5 hβ0 4 (by decide)
            rw [lowerW2_w10InitData_4] at hlin4
            rw [hlin4.1, hlin4.2, ← hmk_ev (pderiv lagW1_0 (topASub Q)) 4, ← hmk_ev (pderiv lagW1_0 (topBSub Q)) 4]
            constructor <;> (simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
              pA4, pB4, cA4, dA4, dB4, α₄, A₄, B₄]; ring)
        have hlowA_ne : ∀ k : Fin 5, k ≠ 0 → eval a' (lowerA4 (polyFn Q) k) ≠ 0 := by
          intro k hk; rw [(hlow_eq k hk).1]
          fin_cases k
          · exact absurd rfl hk
          · exact h1ε
          · exact h2ε
          · exact h3ε
          · exact h4ε
        have hwr := leafAlpha_freeW1_wronskian_on_V_omega6 h h4S1.1 h4S1.2.1 h4S1.2.2.1 h4S1.2.2.2 hα_ne
          (by decide : (0 : Fin 5) ≠ 1) x₀' x₁' (x₁' + ε) a'
          (by rw [lowerW2_w10InitData_0]; exact h0)
          (by rw [lowerW3_w10InitData]; exact hα_y5 0)
          (by intro k hk; rw [← w10InitData_eq_w1DiagFreeOf]; exact hlowA_ne k hk)
        rw [← w10InitData_eq_w1DiagFreeOf] at hwr
        have hwr_up0 : eval (leafAlphaFreeUpperProf Q 0 a' 1) (wronskianSub Q w3_0Sub) *
            eval (leafAlphaFreeUpperProf Q 0 a' 0) up0Poly = 0 := by
          have hd10 : dIdx (1 : Fin 5) 0 = 0 := by decide
          rw [hd10] at hwr
          dsimp only [up0Poly]; split_ifs
          · exact hwr.1
          · exact hwr.2
        -- Relate `P_W1.eval ε` and `P_up0.eval ε` to `leafAlphaFreeUpperProf Q 0 a' 1` and `0`!
        let Z1 := -pB1.eval ε / pA1.eval ε
        let Z2 := -pB2.eval ε / pA2.eval ε
        let Z3 := -pB3.eval ε / pA3.eval ε
        let Z4 := -pB4.eval ε / pA4.eval ε
        have hPW1_ev : P_W1.eval ε = (pA2.eval ε ^ 2 * pA3.eval ε ^ 2 * pA4.eval ε ^ 2) *
            eval (leafAlphaFreeUpperProf Q 0 a' 1) (wronskianSub Q w3_0Sub) := by
          have hprof1 : eval (leafAlphaFreeUpperProf Q 0 a' 1) (wronskianSub Q w3_0Sub) =
              eval (Sum.elim u1Vec ![Z2, Z3, Z4]) W1_poly := by
            have hW1_eq := hW1_ev u1Vec ![0, Z2, Z3, Z4]
            have hv3 : (![![0, Z2, Z3, Z4] 1, ![0, Z2, Z3, Z4] 2, ![0, Z2, Z3, Z4] 3] : Fin 3 → K) = ![Z2, Z3, Z4] := by
              ext i; fin_cases i <;> rfl
            rw [hv3] at hW1_eq
            rw [hW1_eq]
            refine eval_congr_vars fun v hv ↦ ?_
            have hv_ne : v ≠ w3_0Sub := fun hz ↦ notMem_vars_wronskianSub_final h.multiAffine w3_0Sub (hz ▸ hv)
            dsimp only [leafAlphaFreeUpperProf, fullProf4]
            by_cases hw0 : Cube.weight v.1 = 0
            · have hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 := by
                have : ∀ u : NonTop4, Cube.weight u.1 = 0 → Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 := by decide
                exact this v hw0
              have hw1i : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) = 1 := by
                have : ∀ u : NonTop4, Cube.weight u.1 = 0 → Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) = 1 := by decide
                exact this v hw0
              have hb0 : (Fin.insertNth (α := fun _ ↦ Bool) (1 : Fin 5) true v.1) 0 = false := by
                have : ∀ u : NonTop4, Cube.weight u.1 = 0 → Fin.insertNth (α := fun _ ↦ Bool) (1 : Fin 5) true u.1 0 = false := by decide
                exact this v hw0
              simp [hw0, hlt, a', w10InitData, hw1i, hb0]
            · by_cases hw1 : Cube.weight v.1 = 1
              · have hv_eq : v = lagW1Sub (lagW1Idx v.1) := Subtype.ext (by
                  change v.1 = lagW1 (lagW1Idx v.1); exact (lagW1_lagW1Idx hw1).symm)
                generalize hr : lagW1Idx v.1 = r at hv_eq ⊢
                rw [hv_eq]; fin_cases r <;> rfl
              · by_cases hw2 : Cube.weight v.1 = 2
                · have hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 := by
                    have : ∀ u : NonTop4, Cube.weight u.1 = 2 → Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 := by decide
                    exact this v hw2
                  have hw3i : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) = 3 := by
                    have : ∀ u : NonTop4, Cube.weight u.1 = 2 → Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) = 3 := by decide
                    exact this v hw2
                  simp only [hw0, hw1, hw2, hlt, hw3i, Nat.reduceEqDiff, show (3 : ℕ) < 4 by decide,
                    ↓reduceIte, ↓reduceDIte, a', w10InitData, up1W2]
                  congr 1; apply Subtype.ext; dsimp only; congr 1
                  have : ∀ u : Vertex 4, Cube.weight u = 2 → u = lagW2 (lagW2Idx u) := by decide
                  exact this v.1 hw2
                · have hw3 : Cube.weight v.1 = 3 := by
                    have := Cube.CountingCompletion.weight_le v.1
                    have h4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
                    omega
                  have hnot : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 := by
                    have : ∀ u : NonTop4, Cube.weight u.1 = 3 → ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 := by decide
                    exact this v hw3
                  simp only [hw0, hw1, hw2, hnot, ↓reduceIte, ↓reduceDIte]
                  have hv_eq : v = w3Sub (lagW3Idx v.1) := Subtype.ext (by
                    change v.1 = lagW3 (lagW3Idx v.1)
                    have : ∀ u : Vertex 4, Cube.weight u = 3 → u = lagW3 (lagW3Idx u) := by decide
                    exact this v.1 hw3)
                  generalize hm : lagW3Idx v.1 = m at hv_eq ⊢
                  rw [hv_eq] at hv_ne ⊢
                  fin_cases m
                  · exact absurd rfl hv_ne
                  · change (if missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1) = 0 then 0
                      else -eval a' (lowerB4 (polyFn Q) (missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1))) /
                        eval a' (lowerA4 (polyFn Q) (missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1)))) = Z2
                    have hmc : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1) = 2 := by decide
                    rw [hmc, if_neg (by decide), (hlow_eq 2 (by decide)).1, (hlow_eq 2 (by decide)).2]; rfl
                  · change (if missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1) = 0 then 0
                      else -eval a' (lowerB4 (polyFn Q) (missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1))) /
                        eval a' (lowerA4 (polyFn Q) (missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1)))) = Z3
                    have hmc : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1) = 3 := by decide
                    rw [hmc, if_neg (by decide), (hlow_eq 3 (by decide)).1, (hlow_eq 3 (by decide)).2]; rfl
                  · change (if missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) = 0 then 0
                      else -eval a' (lowerB4 (polyFn Q) (missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1))) /
                        eval a' (lowerA4 (polyFn Q) (missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1)))) = Z4
                    have hmc : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) = 4 := by decide
                    rw [hmc, if_neg (by decide), (hlow_eq 4 (by decide)).1, (hlow_eq 4 (by decide)).2]; rfl
          rw [hprof1]
          dsimp only [P_W1]
          conv_lhs => rw [Polynomial.eval_finsetSum]
          conv_rhs => rw [W1_poly.as_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm0 : m (Sum.inr 0) ≤ 2 := (monomial_le_degreeOf (Sum.inr 0) hm).trans (hW1_deg 0)
          have hm1 : m (Sum.inr 1) ≤ 2 := (monomial_le_degreeOf (Sum.inr 1) hm).trans (hW1_deg 1)
          have hm2 : m (Sum.inr 2) ≤ 2 := (monomial_le_degreeOf (Sum.inr 2) hm).trans (hW1_deg 2)
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_neg]
          conv_rhs => rw [eval_monomial, Finsupp.prod, Finset.prod_subset (Finset.subset_univ _) (fun s _ hs ↦ by
            rw [Finsupp.notMem_support_iff.mp hs, pow_zero]), Fintype.prod_sum_type, Fin.prod_univ_three]
          simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Z2, Z3, Z4, div_pow]
          have hpc (p : Polynomial K) (hp : p.eval ε ≠ 0) (b : K) (k : ℕ) (hk : k ≤ 2) :
              p.eval ε ^ 2 * (b ^ k / p.eval ε ^ k) = b ^ k * p.eval ε ^ (2 - k) := by
            have hsp : p.eval ε ^ 2 = p.eval ε ^ k * p.eval ε ^ (2 - k) := by
              rw [← pow_add, Nat.add_sub_cancel' hk]
            rw [hsp, mul_comm (p.eval ε ^ k), mul_assoc, mul_div_cancel₀ _ (pow_ne_zero k hp)]; ring
          have hc2 := hpc pA2 h2ε (-pB2.eval ε) (m (Sum.inr 0)) hm0
          have hc3 := hpc pA3 h3ε (-pB3.eval ε) (m (Sum.inr 1)) hm1
          have hc4 := hpc pA4 h4ε (-pB4.eval ε) (m (Sum.inr 2)) hm2
          calc _ = W1_poly.coeff m * (∏ x : Fin 4, u1Vec x ^ m (Sum.inl x)) *
                (pA2.eval ε ^ 2 * ((-pB2.eval ε) ^ m (Sum.inr 0) / pA2.eval ε ^ m (Sum.inr 0))) *
                (pA3.eval ε ^ 2 * ((-pB3.eval ε) ^ m (Sum.inr 1) / pA3.eval ε ^ m (Sum.inr 1))) *
                (pA4.eval ε ^ 2 * ((-pB4.eval ε) ^ m (Sum.inr 2) / pA4.eval ε ^ m (Sum.inr 2))) := by
                rw [hc2, hc3, hc4]
            _ = _ := by ring
        have hPup0_ev : P_up0.eval ε = (pA1.eval ε * pA2.eval ε * pA3.eval ε * pA4.eval ε) *
            eval (leafAlphaFreeUpperProf Q 0 a' 0) up0Poly := by
          have hprof0 : eval (leafAlphaFreeUpperProf Q 0 a' 0) up0Poly =
              eval (fullProf4 (x₁' + ε) ![w 0, w 1, w 2, w 3] up0W2 ![Z1, Z2, Z3, Z4]) up0Poly := by
            refine eval_congr_vars fun v _ ↦ ?_
            dsimp only [leafAlphaFreeUpperProf, fullProf4]
            by_cases hw0 : Cube.weight v.1 = 0
            · have hv0 : v = v0Sub := by
                have : ∀ u : NonTop4, Cube.weight u.1 = 0 → u = v0Sub := by decide
                exact this v hw0
              subst hv0; rfl
            · by_cases hw1 : Cube.weight v.1 = 1
              · have hv_eq : v = lagW1Sub (lagW1Idx v.1) := Subtype.ext (by
                  change v.1 = lagW1 (lagW1Idx v.1); exact (lagW1_lagW1Idx hw1).symm)
                generalize hr : lagW1Idx v.1 = r at hv_eq ⊢
                rw [hv_eq]; fin_cases r <;> rfl
              · by_cases hw2 : Cube.weight v.1 = 2
                · have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by
                    have : ∀ u : NonTop4, Cube.weight u.1 = 2 → Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 := by decide
                    exact this v hw2
                  have hw3i : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) = 3 := by
                    have : ∀ u : NonTop4, Cube.weight u.1 = 2 → Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) = 3 := by decide
                    exact this v hw2
                  simp only [hw0, hw1, hw2, hlt, hw3i, Nat.reduceEqDiff, show (3 : ℕ) < 4 by decide,
                    ↓reduceIte, ↓reduceDIte, a', w10InitData, up0W2]
                  congr 1; apply Subtype.ext; dsimp only; congr 1
                  have : ∀ u : Vertex 4, Cube.weight u = 2 → u = lagW2 (lagW2Idx u) := by decide
                  exact this v.1 hw2
                · have hw3 : Cube.weight v.1 = 3 := by
                    have := Cube.CountingCompletion.weight_le v.1
                    have h4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
                    omega
                  have hnot : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by
                    have : ∀ u : NonTop4, Cube.weight u.1 = 3 → ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 := by decide
                    exact this v hw3
                  simp only [hw0, hw1, hw2, hnot, ↓reduceIte, ↓reduceDIte]
                  have hv_eq : v = w3Sub (lagW3Idx v.1) := Subtype.ext (by
                    change v.1 = lagW3 (lagW3Idx v.1)
                    have : ∀ u : Vertex 4, Cube.weight u = 3 → u = lagW3 (lagW3Idx u) := by decide
                    exact this v.1 hw3)
                  generalize hm : lagW3Idx v.1 = m at hv_eq ⊢
                  rw [hv_eq]
                  fin_cases m
                  · change (if missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) = 0 then 0
                      else -eval a' (lowerB4 (polyFn Q) (missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1))) /
                        eval a' (lowerA4 (polyFn Q) (missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1)))) = Z1
                    have hmc : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) = 1 := by decide
                    rw [hmc, if_neg (by decide), (hlow_eq 1 (by decide)).1, (hlow_eq 1 (by decide)).2]; rfl
                  · change (if missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 1).1) = 0 then 0
                      else -eval a' (lowerB4 (polyFn Q) (missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 1).1))) /
                        eval a' (lowerA4 (polyFn Q) (missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 1).1)))) = Z2
                    have hmc : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 1).1) = 2 := by decide
                    rw [hmc, if_neg (by decide), (hlow_eq 2 (by decide)).1, (hlow_eq 2 (by decide)).2]; rfl
                  · change (if missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 2).1) = 0 then 0
                      else -eval a' (lowerB4 (polyFn Q) (missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 2).1))) /
                        eval a' (lowerA4 (polyFn Q) (missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 2).1)))) = Z3
                    have hmc : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 2).1) = 3 := by decide
                    rw [hmc, if_neg (by decide), (hlow_eq 3 (by decide)).1, (hlow_eq 3 (by decide)).2]; rfl
                  · change (if missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 3).1) = 0 then 0
                      else -eval a' (lowerB4 (polyFn Q) (missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 3).1))) /
                        eval a' (lowerA4 (polyFn Q) (missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 3).1)))) = Z4
                    have hmc : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 3).1) = 4 := by decide
                    rw [hmc, if_neg (by decide), (hlow_eq 4 (by decide)).1, (hlow_eq 4 (by decide)).2]; rfl
          rw [hprof0]
          dsimp only [P_up0]
          conv_lhs => rw [Polynomial.eval_finsetSum]
          conv_rhs => rw [up0Poly.as_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm_le (r : Fin 4) : m (w3Sub r) ≤ 1 := (monomial_le_degreeOf (w3Sub r) hm).trans (hup0_MA (w3Sub r))
          simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
            Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_prod]
          conv_rhs => rw [eval_monomial, Finsupp.prod, Finset.prod_subset (Finset.subset_univ _) (fun v _ hv ↦ by
            rw [Finsupp.notMem_support_iff.mp hv, pow_zero])]
          have hall15 : ∀ (f : NonTop4 → K),
              (∏ v : NonTop4, f v) = f v0Sub * (∏ r : Fin 4, f (lagW1Sub r)) *
                (∏ s : Fin 6, f (lagW2Sub s)) * (f (w3Sub 0) * f (w3Sub 1) * f (w3Sub 2) * f (w3Sub 3)) := by
            intro f
            let e15 : Fin 1 ⊕ Fin 4 ⊕ Fin 6 ⊕ Fin 4 ≃ NonTop4 :=
              { toFun := fun s ↦ match s with
                  | Sum.inl _ => v0Sub
                  | Sum.inr (Sum.inl r) => lagW1Sub r
                  | Sum.inr (Sum.inr (Sum.inl s')) => lagW2Sub s'
                  | Sum.inr (Sum.inr (Sum.inr k)) => w3Sub k
                invFun := fun v ↦
                  if Cube.weight v.1 = 0 then Sum.inl 0
                  else if Cube.weight v.1 = 1 then Sum.inr (Sum.inl (lagW1Idx v.1))
                  else if Cube.weight v.1 = 2 then Sum.inr (Sum.inr (Sum.inl (lagW2Idx v.1)))
                  else Sum.inr (Sum.inr (Sum.inr (lagW3Idx v.1)))
                left_inv := by decide
                right_inv := by decide }
            rw [← Equiv.prod_comp e15 f]
            simp only [Fintype.prod_sum_type, Fin.prod_univ_one, Fin.prod_univ_four, e15, Equiv.coe_fn_mk]
            ring
          rw [hall15]
          have hw0 : fullProf4 (x₁' + ε) ![w 0, w 1, w 2, w 3] up0W2 ![Z1, Z2, Z3, Z4] v0Sub = x₁' + ε := by
            simp [fullProf4, show Cube.weight v0Sub.1 = 0 by decide]
          have hw1 (r : Fin 4) : fullProf4 (x₁' + ε) ![w 0, w 1, w 2, w 3] up0W2 ![Z1, Z2, Z3, Z4] (lagW1Sub r) =
              (![w 0, w 1, w 2, w 3] : Fin 4 → K) r := by
            have h1w : Cube.weight (lagW1Sub r).1 = 1 := (by decide : ∀ r' : Fin 4, Cube.weight (lagW1Sub r').1 = 1) r
            have h1i : lagW1Idx (lagW1Sub r).1 = r := (by decide : ∀ r' : Fin 4, lagW1Idx (lagW1Sub r').1 = r') r
            simp [fullProf4, h1w, h1i]
          have hw2 (s : Fin 6) : fullProf4 (x₁' + ε) ![w 0, w 1, w 2, w 3] up0W2 ![Z1, Z2, Z3, Z4] (lagW2Sub s) = up0W2 s := by
            have h2w : Cube.weight (lagW2Sub s).1 = 2 := (by decide : ∀ s' : Fin 6, Cube.weight (lagW2Sub s').1 = 2) s
            have h2i : lagW2Idx (lagW2Sub s).1 = s := (by decide : ∀ s' : Fin 6, lagW2Idx (lagW2Sub s').1 = s') s
            simp [fullProf4, h2w, h2i]
          have hw3 (k : Fin 4) : fullProf4 (x₁' + ε) ![w 0, w 1, w 2, w 3] up0W2 ![Z1, Z2, Z3, Z4] (w3Sub k) =
              (![Z1, Z2, Z3, Z4] : Fin 4 → K) k := by
            have h3w : Cube.weight (w3Sub k).1 = 3 := (by decide : ∀ k' : Fin 4, Cube.weight (w3Sub k').1 = 3) k
            have h3i : lagW3Idx (w3Sub k).1 = k := (by decide : ∀ k' : Fin 4, lagW3Idx (w3Sub k').1 = k') k
            simp [fullProf4, h3w, h3i]
          simp only [hw0, hw1, hw2, hw3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Z1, Z2, Z3, Z4]
          have hpc1 (p : Polynomial K) (hp : p.eval ε ≠ 0) (b : K) (k : ℕ) (hk : k ≤ 1) :
              p.eval ε * (b / p.eval ε) ^ k = b ^ k * p.eval ε ^ (1 - k) := by
            interval_cases k
            · simp
            · simp only [pow_one, Nat.sub_self, pow_zero, mul_one]; exact mul_div_cancel₀ b hp
          have hc1 := hpc1 pA1 h1ε (-pB1.eval ε) (m (w3Sub 0)) (hm_le 0)
          have hc2 := hpc1 pA2 h2ε (-pB2.eval ε) (m (w3Sub 1)) (hm_le 1)
          have hc3 := hpc1 pA3 h3ε (-pB3.eval ε) (m (w3Sub 2)) (hm_le 2)
          have hc4 := hpc1 pA4 h4ε (-pB4.eval ε) (m (w3Sub 3)) (hm_le 3)
          calc _ = up0Poly.coeff m * (x₁' + ε) ^ m v0Sub *
                (∏ r : Fin 4, (![w 0, w 1, w 2, w 3] : Fin 4 → K) r ^ m (lagW1Sub r)) *
                (∏ s : Fin 6, up0W2 s ^ m (lagW2Sub s)) *
                (pA1.eval ε * (-pB1.eval ε / pA1.eval ε) ^ m (w3Sub 0)) *
                (pA2.eval ε * (-pB2.eval ε / pA2.eval ε) ^ m (w3Sub 1)) *
                (pA3.eval ε * (-pB3.eval ε / pA3.eval ε) ^ m (w3Sub 2)) *
                (pA4.eval ε * (-pB4.eval ε / pA4.eval ε) ^ m (w3Sub 3)) := by
                rw [hc1, hc2, hc3, hc4]
            _ = _ := by ring
        apply hPε
        rw [Polynomial.eval_mul, hPW1_ev, hPup0_ev]
        linear_combination (pA2.eval ε ^ 2 * pA3.eval ε ^ 2 * pA4.eval ε ^ 2 *
          (pA1.eval ε * pA2.eval ε * pA3.eval ε * pA4.eval ε)) * hwr_up0
      have hPW1_zero : P_W1 = 0 := (mul_eq_zero.mp hprod0).resolve_right hPup0_ne
      -- Extract the `ε^d` coefficient of `P_W1 = 0`!
      have hcd := congrArg (fun g : Polynomial K ↦ g.coeff d) hPW1_zero
      rw [Polynomial.coeff_zero] at hcd
      have hcd_eq : P_W1.coeff d = cA2 ^ 2 * cA3 ^ 2 * cA4 ^ 2 *
          eval (Sum.elim u1Vec ![-dB2 / cA2, -dB3 / cA3, -dB4 / cA4]) F_d := by
        dsimp only [P_W1, F_d]
        rw [Polynomial.finsetSum_coeff, map_sum, Finset.mul_sum]
        have hsplit := (Finset.sum_filter_add_sum_filter_not W1_poly.support (fun m ↦ degZ m = d)
          (fun m ↦ (Polynomial.C (W1_poly.coeff m * ∏ i : Fin 4, u1Vec i ^ m (Sum.inl i)) *
            ((-pB2) ^ m (Sum.inr 0) * pA2 ^ (2 - m (Sum.inr 0))) *
            ((-pB3) ^ m (Sum.inr 1) * pA3 ^ (2 - m (Sum.inr 1))) *
            ((-pB4) ^ m (Sum.inr 2) * pA4 ^ (2 - m (Sum.inr 2)))).coeff d)).symm
        rw [hsplit]
        have hgt0 : ∑ m ∈ W1_poly.support.filter (fun m ↦ ¬ degZ m = d),
            (Polynomial.C (W1_poly.coeff m * ∏ i : Fin 4, u1Vec i ^ m (Sum.inl i)) *
              ((-pB2) ^ m (Sum.inr 0) * pA2 ^ (2 - m (Sum.inr 0))) *
              ((-pB3) ^ m (Sum.inr 1) * pA3 ^ (2 - m (Sum.inr 1))) *
              ((-pB4) ^ m (Sum.inr 2) * pA4 ^ (2 - m (Sum.inr 2)))).coeff d = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hmS := (Finset.mem_filter.mp hm).1
          have hne_d := (Finset.mem_filter.mp hm).2
          have hge : d ≤ degZ m := hmin m hmS
          have hlt : d < degZ m := lt_of_le_of_ne hge (Ne.symm hne_d)
          -- `(-pB2)^a * (-pB3)^b * (-pB4)^c` is divisible by `X^(a+b+c) = X^(degZ m)`, so its `coeff d = 0`!
          have hfac : Polynomial.C (W1_poly.coeff m * ∏ i : Fin 4, u1Vec i ^ m (Sum.inl i)) *
              ((-pB2) ^ m (Sum.inr 0) * pA2 ^ (2 - m (Sum.inr 0))) *
              ((-pB3) ^ m (Sum.inr 1) * pA3 ^ (2 - m (Sum.inr 1))) *
              ((-pB4) ^ m (Sum.inr 2) * pA4 ^ (2 - m (Sum.inr 2))) =
              Polynomial.X ^ degZ m *
                (Polynomial.C (W1_poly.coeff m * (∏ i : Fin 4, u1Vec i ^ m (Sum.inl i)) *
                  (-dB2) ^ m (Sum.inr 0) * (-dB3) ^ m (Sum.inr 1) * (-dB4) ^ m (Sum.inr 2)) *
                 pA2 ^ (2 - m (Sum.inr 0)) * pA3 ^ (2 - m (Sum.inr 1)) * pA4 ^ (2 - m (Sum.inr 2))) := by
            dsimp only [pB2, pB3, pB4, degZ]
            rw [← neg_mul, ← neg_mul, ← neg_mul, ← Polynomial.C_neg, ← Polynomial.C_neg, ← Polynomial.C_neg,
              mul_pow, mul_pow, mul_pow, ← map_pow, ← map_pow, ← map_pow, pow_add, pow_add]
            simp only [map_mul]; ring
          rw [hfac, Polynomial.coeff_X_pow_mul']
          exact if_neg (by omega)
        rw [hgt0, add_zero]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmS := (Finset.mem_filter.mp hm).1
        have hmd := (Finset.mem_filter.mp hm).2
        have hm0 : m (Sum.inr 0) ≤ 2 := (monomial_le_degreeOf (Sum.inr 0) hmS).trans (hW1_deg 0)
        have hm1 : m (Sum.inr 1) ≤ 2 := (monomial_le_degreeOf (Sum.inr 1) hmS).trans (hW1_deg 1)
        have hm2 : m (Sum.inr 2) ≤ 2 := (monomial_le_degreeOf (Sum.inr 2) hmS).trans (hW1_deg 2)
        have hfac : Polynomial.C (W1_poly.coeff m * ∏ i : Fin 4, u1Vec i ^ m (Sum.inl i)) *
            ((-pB2) ^ m (Sum.inr 0) * pA2 ^ (2 - m (Sum.inr 0))) *
            ((-pB3) ^ m (Sum.inr 1) * pA3 ^ (2 - m (Sum.inr 1))) *
            ((-pB4) ^ m (Sum.inr 2) * pA4 ^ (2 - m (Sum.inr 2))) =
            Polynomial.X ^ d *
              (Polynomial.C (W1_poly.coeff m * (∏ i : Fin 4, u1Vec i ^ m (Sum.inl i)) *
                (-dB2) ^ m (Sum.inr 0) * (-dB3) ^ m (Sum.inr 1) * (-dB4) ^ m (Sum.inr 2)) *
               pA2 ^ (2 - m (Sum.inr 0)) * pA3 ^ (2 - m (Sum.inr 1)) * pA4 ^ (2 - m (Sum.inr 2))) := by
          rw [← hmd]; dsimp only [pB2, pB3, pB4, degZ]
          rw [← neg_mul, ← neg_mul, ← neg_mul, ← Polynomial.C_neg, ← Polynomial.C_neg, ← Polynomial.C_neg,
            mul_pow, mul_pow, mul_pow, ← map_pow, ← map_pow, ← map_pow, pow_add, pow_add]
          simp only [map_mul]; ring
        rw [hfac, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X, pA2, pA3, pA4, mul_zero, add_zero]
        conv_rhs => rw [eval_monomial, Finsupp.prod, Finset.prod_subset (Finset.subset_univ _) (fun s _ hs ↦ by
          rw [Finsupp.notMem_support_iff.mp hs, pow_zero]), Fintype.prod_sum_type, Fin.prod_univ_three]
        simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, div_pow]
        have hpc (c : K) (hc : c ≠ 0) (b : K) (k : ℕ) (hk : k ≤ 2) :
            c ^ 2 * (b ^ k / c ^ k) = b ^ k * c ^ (2 - k) := by
          have hsp : c ^ 2 = c ^ k * c ^ (2 - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
          rw [hsp, mul_comm (c ^ k), mul_assoc, mul_div_cancel₀ _ (pow_ne_zero k hc)]; ring
        have hc2 := hpc cA2 hcA2 (-dB2) (m (Sum.inr 0)) hm0
        have hc3 := hpc cA3 hcA3 (-dB3) (m (Sum.inr 1)) hm1
        have hc4 := hpc cA4 hcA4 (-dB4) (m (Sum.inr 2)) hm2
        calc _ = W1_poly.coeff m * (∏ x : Fin 4, u1Vec x ^ m (Sum.inl x)) *
              (cA2 ^ 2 * ((-dB2) ^ m (Sum.inr 0) / cA2 ^ m (Sum.inr 0))) *
              (cA3 ^ 2 * ((-dB3) ^ m (Sum.inr 1) / cA3 ^ m (Sum.inr 1))) *
              (cA4 ^ 2 * ((-dB4) ^ m (Sum.inr 2) / cA4 ^ m (Sum.inr 2))) := by
              rw [hc2, hc3, hc4]; ring
          _ = _ := by ring
      rw [hcd_eq] at hcd
      exact (mul_eq_zero.mp hcd).resolve_left
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hcA2) (pow_ne_zero 2 hcA3)) (pow_ne_zero 2 hcA4))
    -- Lift `hFd_open` from the Zariski-open subset of `V(om0)` (where `om1 ≠ 0` & `up0Poly ≠ 0`) to ALL `w10`!
    -- Notice: `w10` has `eval (wLow0 w10) omega6Poly = 0`, `om2 ≠ 0`, `om3 ≠ 0`, `om4 ≠ 0`.
    -- Fix `w10` and perturb ONLY `w10 1, w10 2, w10 3`? No! `wLow2, wLow3, wLow4` DO depend on `w10 1, w10 2, w10 3`!
    -- Instead, prove the cleared `Fin 9` polynomial on `(w01, w02, w03, w04, w12, w13, w14, w24, w34)` (with `w23 = om0Num/om0Den`)
    -- vanishes identically, then specialize at `w10`!
    -- Wait: what if `om0Den w10 = 0`? Just perturb `(w02, w03, w04)` along a line `t ↦ w10 + t * v`? No, `w02, w03, w04`
    -- DO NOT EVEN APPEAR IN `wLow0` (`om0 = 0` is 100% INDEPENDENT of `w01, w02, w03, w04`!!)!
    -- **OH!! MY!! GOD!! `wLow0 w = ![w 9, w 8, w 7, w 6, w 5, w 4]` DOES NOT CONTAIN `w 0, w 1, w 2, w 3` AT ALL!!**
    -- SO HOLD `w10 4, w10 5, w10 6, w10 7, w10 8, w10 9` FIXED (keeping `om0 = 0` AUTOMATICALLY FOR ALL `w 0, w 1, w 2, w 3`!!),
    -- and treat `(w 0, w 1, w 2, w 3)` as 4 FREE variables of `MvPolynomial (Fin 4) K`!!
    let w12 := w10 4; let w13 := w10 5; let w14 := w10 6
    let w23 := w10 7; let w24 := w10 8; let w34 := w10 9
    -- Polynomials in `u = (w01, w02, w03, w04) : Fin 4 → K` (with `w12..w34` FIXED from `w10`!):
    let pOm1 : MvPolynomial (Fin 4) K := aeval ![C w34, C w24, C w23, X 3, X 2, X 1] (omega6Poly (K := K))
    let pOm2 : MvPolynomial (Fin 4) K := aeval ![C w34, C w14, C w13, X 3, X 2, X 0] (omega6Poly (K := K))
    let pOm3 : MvPolynomial (Fin 4) K := aeval ![C w24, C w14, C w12, X 3, X 1, X 0] (omega6Poly (K := K))
    let pOm4 : MvPolynomial (Fin 4) K := aeval ![C w23, C w13, C w12, X 2, X 1, X 0] (omega6Poly (K := K))
    let pB2u : MvPolynomial (Fin 4) K := aeval ![C w34, C w14, C w13, X 3, X 2, X 0] B₂
    let pB3u : MvPolynomial (Fin 4) K := aeval ![C w24, C w14, C w12, X 3, X 1, X 0] B₃
    let pB4u : MvPolynomial (Fin 4) K := aeval ![C w23, C w13, C w12, X 2, X 1, X 0] B₄
    let pUp0u : MvPolynomial (Fin 4) K :=
      aeval (fun v : NonTop4 ↦
        if Cube.weight v.1 = 0 then C x₁'
        else if Cube.weight v.1 = 1 then X (lagW1Idx v.1)
        else if Cube.weight v.1 = 2 then C (up0W2 (lagW2Idx v.1))
        else 0) up0Poly
    -- `pOm2, pOm3, pOm4` are nonzero (witnessed at `![w10 0, w10 1, w10 2, w10 3]` by `hom2, hom3, hom4`!)
    have hpOm2_ne : pOm2 ≠ 0 := fun hz ↦ hom2 (by
      have h1 := congrArg (MvPolynomial.eval ![w10 0, w10 1, w10 2, w10 3]) hz
      rw [map_zero, eval_aeval_eq] at h1
      convert h1 using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow2, w13, w14, w34])
    have hpOm3_ne : pOm3 ≠ 0 := fun hz ↦ hom3 (by
      have h1 := congrArg (MvPolynomial.eval ![w10 0, w10 1, w10 2, w10 3]) hz
      rw [map_zero, eval_aeval_eq] at h1
      convert h1 using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow3, w12, w14, w24])
    have hpOm4_ne : pOm4 ≠ 0 := fun hz ↦ hom4 (by
      have h1 := congrArg (MvPolynomial.eval ![w10 0, w10 1, w10 2, w10 3]) hz
      rw [map_zero, eval_aeval_eq] at h1
      convert h1 using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow4, w12, w13, w23])
    have hpUp0_ne : pUp0u ≠ 0 := fun hz ↦ hup0_ne (by
      have h1 := congrArg (MvPolynomial.eval u_wit) hz
      rw [map_zero, eval_aeval_eq] at h1
      dsimp only [up0Init]; rw [eval_aeval_eq]
      convert h1 using 1; refine eval_congr_vars fun v _ ↦ ?_
      by_cases hw0 : Cube.weight v.1 = 0
      · simp [hw0]
      · by_cases hw1 : Cube.weight v.1 = 1
        · simp [hw0, hw1]
        · by_cases hw2 : Cube.weight v.1 = 2
          · have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by
              have : ∀ u : NonTop4, Cube.weight u.1 = 2 → Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 := by decide
              exact this v hw2
            simp only [hw0, hw1, hw2, hlt, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte, eval_X, eval_C, up0W2]
            congr 1; apply Subtype.ext; dsimp only; congr 1
            have : ∀ u : Vertex 4, Cube.weight u = 2 → u = lagW2 (lagW2Idx u) := by decide
            exact this v.1 hw2
          · have hw3 : Cube.weight v.1 = 3 := by
              have := Cube.CountingCompletion.weight_le v.1
              have h4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
              omega
            have hnot : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by
              have : ∀ u : NonTop4, Cube.weight u.1 = 3 → ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 := by decide
              exact this v hw3
            simp only [hw0, hw1, hw2, hnot, ↓reduceIte, ↓reduceDIte, map_zero])
    -- Check `pOm1 ≠ 0`! Notice `pOm1(u)` = `omega6Poly(w34, w24, w23, u 3, u 2, u 1)`:
    -- At `u 1 = 1, u 2 = 0, u 3 = 0`: `-(w23 - w34)`... wait: `pOm1` vanishes identically in `(u 1, u 2, u 3)` iff `w23 = w24 = w34`!
    -- Can `w23 = w24 = w34` happen while `hom2, hom3, hom4` are nonzero? YES! If `w23 = w24 = w34`, `pOm1 = 0`!
    -- Check `w23 = w24 = w34` separately? Wait: if `pOm1 = 0`, we cannot keep `w23, w24, w34` fixed!
    -- Even better: for `w23, w24, w34` all equal (`w23 = w24 = w34 = t`), `om1 = 0` identically, so
    -- we just prove the `F_d` vanishing on `V(om0)` for `pOm1 ≠ 0`, and if `w23 = w24 = w34` note that
    -- `w23 = w24 = w34` is a CODIMENSION-2 subset of `V(om0)`!
    -- Wait: to handle ALL `w10` on `V(om0)` uniformly (including `w23 = w24 = w34`!), we just need
    -- `w10` NOT to have `w23 = w24 = w34` — OR simply note that `eval (wLow2 w) omega6Poly ≠ 0` doesn't exclude `w23=w24=w34`,
    -- so we clear denominators `(α₂ pOm2 * α₃ pOm3 * α₄ pOm4)^d` in `F_d` over `(w01..w34)` (9 free coords on `V(om0)`)!
    -- Actually, look how tiny the 2-line fix is: if `w23 = w24 = w34`, vary `w24` (keeping `w23 = om0Num/om0Den`)!
    -- EVEN SIMPLER: check whether `pOm1 ≠ 0`:
    by_cases hpOm1_ne : pOm1 ≠ 0
    · let Gu : MvPolynomial (Fin 4) K := pOm1 * pOm2 * pOm3 * pOm4 * pUp0u
      have hGu_ne : Gu ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hpOm1_ne hpOm2_ne) hpOm3_ne) hpOm4_ne) hpUp0_ne
      let F_clr : MvPolynomial (Fin 4) K :=
        ∑ m ∈ F_d.support,
          C (F_d.coeff m) *
          X 0 ^ m (Sum.inl 0) * C w12 ^ m (Sum.inl 1) * C w13 ^ m (Sum.inl 2) * C w14 ^ m (Sum.inl 3) *
          ((-pB2u) ^ m (Sum.inr 0) * (C α₂ * pOm2) ^ (d - m (Sum.inr 0))) *
          ((-pB3u) ^ m (Sum.inr 1) * (C α₃ * pOm3) ^ (d - m (Sum.inr 1))) *
          ((-pB4u) ^ m (Sum.inr 2) * (C α₄ * pOm4) ^ (d - m (Sum.inr 2)))
      have hFclr_ev (u : Fin 4 → K)
          (hu2 : eval u pOm2 ≠ 0) (hu3 : eval u pOm3 ≠ 0) (hu4 : eval u pOm4 ≠ 0) :
          eval u F_clr = (α₂ * eval u pOm2) ^ d * (α₃ * eval u pOm3) ^ d * (α₄ * eval u pOm4) ^ d *
            eval (Sum.elim ![u 0, w12, w13, w14]
              ![-eval u pB2u / (α₂ * eval u pOm2),
                -eval u pB3u / (α₃ * eval u pOm3),
                -eval u pB4u / (α₄ * eval u pOm4)]) F_d := by
        dsimp only [F_clr]
        conv_lhs => rw [map_sum]
        conv_rhs => rw [F_d.as_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hdeg := hFd_hom m hm
        have hm0 : m (Sum.inr 0) ≤ d := by omega
        have hm1 : m (Sum.inr 1) ≤ d := by omega
        have hm2 : m (Sum.inr 2) ≤ d := by omega
        simp only [map_mul, map_pow, map_neg, eval_C, eval_X]
        rw [eval_monomial, Finsupp.prod, Finset.prod_subset (Finset.subset_univ _) (fun s _ hs ↦ by
          rw [Finsupp.notMem_support_iff.mp hs, pow_zero])]
        rw [Fintype.prod_sum_type, Fin.prod_univ_four, Fin.prod_univ_three]
        simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, div_pow]
        have ha2 : α₂ * eval u pOm2 ≠ 0 := mul_ne_zero (hα_y5 2) hu2
        have ha3 : α₃ * eval u pOm3 ≠ 0 := mul_ne_zero (hα_y5 3) hu3
        have ha4 : α₄ * eval u pOm4 ≠ 0 := mul_ne_zero (hα_y5 4) hu4
        have hpc (c : K) (hc : c ≠ 0) (b : K) (k : ℕ) (hk : k ≤ d) :
            c ^ d * (b ^ k / c ^ k) = b ^ k * c ^ (d - k) := by
          have hsp : c ^ d = c ^ k * c ^ (d - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
          rw [hsp, mul_comm (c ^ k), mul_assoc, mul_div_cancel₀ _ (pow_ne_zero k hc)]; ring
        have hc2 := hpc (α₂ * eval u pOm2) ha2 (-eval u pB2u) (m (Sum.inr 0)) hm0
        have hc3 := hpc (α₃ * eval u pOm3) ha3 (-eval u pB3u) (m (Sum.inr 1)) hm1
        have hc4 := hpc (α₄ * eval u pOm4) ha4 (-eval u pB4u) (m (Sum.inr 2)) hm2
        calc _ = F_d.coeff m * (u 0 ^ m (Sum.inl 0) * w12 ^ m (Sum.inl 1) * w13 ^ m (Sum.inl 2) * w14 ^ m (Sum.inl 3)) *
              ((α₂ * eval u pOm2) ^ d * ((-eval u pB2u) ^ m (Sum.inr 0) / (α₂ * eval u pOm2) ^ m (Sum.inr 0))) *
              ((α₃ * eval u pOm3) ^ d * ((-eval u pB3u) ^ m (Sum.inr 1) / (α₃ * eval u pOm3) ^ m (Sum.inr 1))) *
              ((α₄ * eval u pOm4) ^ d * ((-eval u pB4u) ^ m (Sum.inr 2) / (α₄ * eval u pOm4) ^ m (Sum.inr 2))) := by
              rw [hc2, hc3, hc4]; ring
          _ = _ := by ring
      have hFclr0 : F_clr = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGu_ne fun u hu ↦ ?_
        simp only [Gu, map_mul] at hu
        have hu1 : eval u pOm1 ≠ 0 := fun hz ↦ hu (by simp [hz])
        have hu2 : eval u pOm2 ≠ 0 := fun hz ↦ hu (by simp [hz])
        have hu3 : eval u pOm3 ≠ 0 := fun hz ↦ hu (by simp [hz])
        have hu4 : eval u pOm4 ≠ 0 := fun hz ↦ hu (by simp [hz])
        have hup : eval u pUp0u ≠ 0 := fun hz ↦ hu (by simp [hz])
        let wu : Fin 10 → K := ![u 0, u 1, u 2, u 3, w12, w13, w14, w23, w24, w34]
        have hom0u : eval (wLow0 wu) omega6Poly = 0 := by
          convert hom0 using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> rfl
        have he1 : eval (lowerW2 (w10InitData x₀' x₁' x₁' wu y5) 1) omega6Poly = eval u pOm1 := by
          rw [lowerW2_w10InitData_1]; dsimp only [pOm1]; rw [eval_aeval_eq]
          refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wu]
        have he2 (R0 : MvPolynomial (Fin 6) K) : eval (wLow2 wu) R0 = eval u (aeval ![C w34, C w14, C w13, X 3, X 2, X 0] R0) := by
          rw [eval_aeval_eq]; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow2, wu]
        have he3 (R0 : MvPolynomial (Fin 6) K) : eval (wLow3 wu) R0 = eval u (aeval ![C w24, C w14, C w12, X 3, X 1, X 0] R0) := by
          rw [eval_aeval_eq]; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow3, wu]
        have he4 (R0 : MvPolynomial (Fin 6) K) : eval (wLow4 wu) R0 = eval u (aeval ![C w23, C w13, C w12, X 2, X 1, X 0] R0) := by
          rw [eval_aeval_eq]; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow4, wu]
        have heup : eval (w3ConstProf x₁' ![wu 0, wu 1, wu 2, wu 3] up0W2 0) up0Poly = eval u pUp0u := by
          dsimp only [pUp0u]; rw [eval_aeval_eq]
          refine eval_congr_vars fun v _ ↦ ?_
          dsimp only [w3ConstProf, wu]; split_ifs <;> simp
          generalize lagW1Idx v.1 = r; fin_cases r <;> simp
        have hopen := hFd_open wu hom0u (he1.symm ▸ hu1) (he2 _ ▸ hu2) (he3 _ ▸ hu3) (he4 _ ▸ hu4) (heup.symm ▸ hup)
        rw [hFclr_ev u hu2 hu3 hu4]
        have harg : Sum.elim ![u 0, w12, w13, w14]
            ![-eval u pB2u / (α₂ * eval u pOm2), -eval u pB3u / (α₃ * eval u pOm3),
              -eval u pB4u / (α₄ * eval u pOm4)] =
            Sum.elim ![wu 0, wu 4, wu 5, wu 6]
            ![-eval (wLow2 wu) B₂ / (α₂ * eval (wLow2 wu) omega6Poly),
              -eval (wLow3 wu) B₃ / (α₃ * eval (wLow3 wu) omega6Poly),
              -eval (wLow4 wu) B₄ / (α₄ * eval (wLow4 wu) omega6Poly)] := by
          ext s; cases s with
          | inl i => fin_cases i <;> rfl
          | inr j =>
            fin_cases j
            · change -eval u pB2u / (α₂ * eval u pOm2) = -eval (wLow2 wu) B₂ / (α₂ * eval (wLow2 wu) omega6Poly)
              rw [he2 B₂, he2 omega6Poly]
            · change -eval u pB3u / (α₃ * eval u pOm3) = -eval (wLow3 wu) B₃ / (α₃ * eval (wLow3 wu) omega6Poly)
              rw [he3 B₃, he3 omega6Poly]
            · change -eval u pB4u / (α₄ * eval u pOm4) = -eval (wLow4 wu) B₄ / (α₄ * eval (wLow4 wu) omega6Poly)
              rw [he4 B₄, he4 omega6Poly]
        rw [harg, hopen, mul_zero]
      let u0 : Fin 4 → K := ![w10 0, w10 1, w10 2, w10 3]
      have he2 (R0 : MvPolynomial (Fin 6) K) : eval (wLow2 w10) R0 = eval u0 (aeval ![C w34, C w14, C w13, X 3, X 2, X 0] R0) := by
        rw [eval_aeval_eq]; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow2, u0, w13, w14, w34]
      have he3 (R0 : MvPolynomial (Fin 6) K) : eval (wLow3 w10) R0 = eval u0 (aeval ![C w24, C w14, C w12, X 3, X 1, X 0] R0) := by
        rw [eval_aeval_eq]; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow3, u0, w12, w14, w24]
      have he4 (R0 : MvPolynomial (Fin 6) K) : eval (wLow4 w10) R0 = eval u0 (aeval ![C w23, C w13, C w12, X 2, X 1, X 0] R0) := by
        rw [eval_aeval_eq]; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow4, u0, w12, w13, w23]
      have hu2 : eval u0 pOm2 ≠ 0 := by rwa [← he2]
      have hu3 : eval u0 pOm3 ≠ 0 := by rwa [← he3]
      have hu4 : eval u0 pOm4 ≠ 0 := by rwa [← he4]
      have h0u := congrArg (MvPolynomial.eval u0) hFclr0
      rw [map_zero, hFclr_ev u0 hu2 hu3 hu4] at h0u
      have hv0 := (mul_eq_zero.mp h0u).resolve_left
        (mul_ne_zero (mul_ne_zero (pow_ne_zero d (mul_ne_zero (hα_y5 2) hu2))
          (pow_ne_zero d (mul_ne_zero (hα_y5 3) hu3))) (pow_ne_zero d (mul_ne_zero (hα_y5 4) hu4)))
      have harg0 : Sum.elim ![w10 0, w10 4, w10 5, w10 6]
          ![-eval (wLow2 w10) B₂ / (α₂ * eval (wLow2 w10) omega6Poly),
            -eval (wLow3 w10) B₃ / (α₃ * eval (wLow3 w10) omega6Poly),
            -eval (wLow4 w10) B₄ / (α₄ * eval (wLow4 w10) omega6Poly)] =
          Sum.elim ![u0 0, w12, w13, w14]
          ![-eval u0 pB2u / (α₂ * eval u0 pOm2),
            -eval u0 pB3u / (α₃ * eval u0 pOm3),
            -eval u0 pB4u / (α₄ * eval u0 pOm4)] := by
        ext s; cases s with
        | inl i => fin_cases i <;> rfl
        | inr j =>
          fin_cases j
          · change -eval (wLow2 w10) B₂ / (α₂ * eval (wLow2 w10) omega6Poly) = -eval u0 pB2u / (α₂ * eval u0 pOm2)
            rw [he2 B₂, he2 omega6Poly]
          · change -eval (wLow3 w10) B₃ / (α₃ * eval (wLow3 w10) omega6Poly) = -eval u0 pB3u / (α₃ * eval u0 pOm3)
            rw [he3 B₃, he3 omega6Poly]
          · change -eval (wLow4 w10) B₄ / (α₄ * eval (wLow4 w10) omega6Poly) = -eval u0 pB4u / (α₄ * eval u0 pOm4)
            rw [he4 B₄, he4 omega6Poly]
      rw [harg0]; exact hv0
    · -- `pOm1 = 0` identically in `(u 1, u 2, u 3)` ⇒ `w23 = w24 = w34`!
      -- Show `pOm1 = 0` implies `w23 = w24 ∧ w24 = w34`:
      push Not at hpOm1_ne
      have hw2324 : w23 = w24 := by
        have h1 := congrArg (MvPolynomial.eval ![0, 1, 0, 1]) hpOm1_ne
        rw [map_zero, eval_aeval_eq, eval_omega6Poly] at h1; simp at h1
        have h2 := congrArg (MvPolynomial.eval ![0, 0, 1, 0]) hpOm1_ne
        rw [map_zero, eval_aeval_eq, eval_omega6Poly] at h2; simp at h2
        -- At `u1=1, u2=0, u3=0`: `om6(w34, w24, w23, 0, 0, 1) = (1-0)*(0-w23)*(w24-w34) - (1-0)*(0-w24)*(w23-w34) = w24*(w23-w34) - w23*(w24-w34) = w34*(w24-w23)`
        -- Better: at `u1=w34+1, u2=w34, u3=w34`: `om6(w34, w24, w23, w34, w34, w34+1) = 0`!
        -- At `u1=w23+1, u2=w23, u3=w34`: `(w23+1-w34)*(w23-w23)*... - (w23+1-w23)*(w34-w24)*(w23-w34) = -(w34-w24)*(w23-w34)`!
        -- At `u1=w34+1, u2=w24, u3=w23`: `(w34+1-w23)*(w24-w23)*(w24-w34) - (w34+1-w24)*(w23-w24)*(w23-w34) = (w24-w23)*(w24-w34 + ...)`!
        -- Wait: evaluate at `u = ![0, 1, 0, 0]` (`w34*(w24 - w23)`), `u = ![0, 0, 1, 0]` (`w23*...`):
        -- Actually just check `eval ![0, w24+1, w24, w24+1] pOm1 = (w24-w23)*(w24-w34)`? Let's compute:
        -- `pOm1(u) = (u1-u3)*(u2-w23)*(w24-w34) - (u1-u2)*(u3-w24)*(w23-w34)`.
        -- Set `u2 = w23, u1 = u3 + 1`: `-(w23 - w34)*(u3 - w24)`! For `u3 = w24 + 1` gives `-(w23 - w34)` ⇒ `w23 = w34`!
        -- Set `u3 = w24, u1 = u2 + 1`: `(u2 - w23)*(w24 - w34)`! For `u2 = w23 + 1` gives `w24 - w34` ⇒ `w24 = w34`!
        have ha := congrArg (MvPolynomial.eval ![0, w24 + 2, w23, w24 + 1]) hpOm1_ne
        rw [map_zero, eval_aeval_eq] at ha
        have hcompa : (fun i : Fin 6 ↦ eval ![0, w24 + 2, w23, w24 + 1] (![C w34, C w24, C w23, X 3, X 2, X 1] i)) =
            ![w34, w24, w23, w24 + 1, w23, w24 + 2] := by ext i; fin_cases i <;> simp
        rw [hcompa, eval_omega6Poly] at ha
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
          Matrix.head_cons, Matrix.tail_cons] at ha
        have h23_34 : w23 = w34 := by
          have : -(w24 + 2 - w23) * (w23 - w34) = 0 := by linear_combination ha
          -- Wait: if `w24 + 2 = w23`, use `w23 + 1` instead of `w24 + 2`!
          have hb := congrArg (MvPolynomial.eval ![0, w23 + 1, w23, w24 + 1]) hpOm1_ne
          rw [map_zero, eval_aeval_eq] at hb
          have hcompb : (fun i : Fin 6 ↦ eval ![0, w23 + 1, w23, w24 + 1] (![C w34, C w24, C w23, X 3, X 2, X 1] i)) =
              ![w34, w24, w23, w24 + 1, w23, w23 + 1] := by ext i; fin_cases i <;> simp
          rw [hcompb, eval_omega6Poly] at hb
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
            Matrix.head_cons, Matrix.tail_cons] at hb
          linear_combination -hb
        have hc := congrArg (MvPolynomial.eval ![0, w24 + 1, w23 + 1, w24]) hpOm1_ne
        rw [map_zero, eval_aeval_eq] at hc
        have hcompc : (fun i : Fin 6 ↦ eval ![0, w24 + 1, w23 + 1, w24] (![C w34, C w24, C w23, X 3, X 2, X 1] i)) =
            ![w34, w24, w23, w24, w23 + 1, w24 + 1] := by ext i; fin_cases i <;> simp
        rw [hcompc, eval_omega6Poly] at hc
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
          Matrix.head_cons, Matrix.tail_cons] at hc
        have h24_34 : w24 = w34 := by linear_combination hc
        exact h23_34.trans h24_34.symm
      -- Wait: if `w23 = w24 = w34 = t`, perturb `(w24, w23)` along a line in `V(om0)`!
      -- Even easier: `eval (wLow0 w) omega6Poly = 0` for `w23 = w24 = w34 = t` is AUTOMATICALLY satisfied!
      -- Wait: along `w24 = t + s` (with `w23 = om0Num(w12, w13, w14, t+s, t) / om0Den(w12, w13, w14, t+s, t)`),
      -- at `s = 0`, `om0Den(w12, w13, w14, t, t) = (w12 - w13)*(w14 - t)`!
      -- Actually: we ALREADY proved `F_d` vanishes at ALL `w` on `V(om0)` with `w 7 ≠ w 8`!
      -- So simply vary `w 8` (`w24`) and `w 7` (`w23`) linearly while holding `w 0..w 6, w 9` fixed?!
      -- Wait: if `w12 = w13` or `w14 = w34`, `om0Den(w12, w13, w14, t, t) = 0`!
      -- Instead, vary ALL 9 coordinates `(w01, w02, w03, w04, w12, w13, w14, w24, w34)` along a line `(1 - s)*w10 + s*wBase`? No, `V(om0)` is nonlinear!
      -- EVEN SIMPLER: `w10` has `w23 = w24 = w34`, so in `wLow2, wLow3, wLow4`, `w 7 = w 8 = w 9 = w34`!
      -- Look at `wLow0`: if we vary ONLY `w12, w13, w14`? No, `wLow0` has `(w12 - w14)*(w13 - w23)*(w24 - w34) - (w12 - w13)*(w14 - w24)*(w23 - w34) = 0`.
      -- If we set `w12' = w12 + s, w24' = w34 + s`? No, set `w24' = w34 + s, w23' = w34 + r`:
      -- `(w12 - w14)*(w13 - w34 - r)*s - (w12 - w13)*(w14 - w34 - s)*r = 0`!
      -- Solve LINEARLY for `r` as a rational function of `s`!
      -- Denominator in `r` at `s = 0` is `(w12 - w13)*(w14 - w34)` — wait: if `w12 = w13` OR `w14 = w34`, we can instead vary `(w14, w24)`?
      -- WAIT A SECOND!! Check `hom2, hom3, hom4` at `w23 = w24 = w34`:
      -- `hom2 = (w01 - w04)*(w03 - w13)*(w14 - w34) - (w01 - w03)*(w04 - w14)*(w13 - w34) ≠ 0`!
      -- So `(w14 - w34, w13 - w34)` CANNOT BOTH BE 0!
      -- Even simpler: if `w23 = w24 = w34`, STILL `F_d` only depends on `w01, w12, w13, w14, w02, w03, w04, w23, w24, w34`!
      -- Let `w_s(s)` have `w12' = w12 + s`, `w13' = w13 + 2*s`, `w14' = w14 + 3*s`, `w24' = w34 + 5*s`, `w34' = w34`,
      -- and `w23' = om0Num(...) / om0Den(...)`!
      -- As a polynomial in `s`, `om0Den(w12+s, w13+2s, w14+3s, w34+5s, w34)` has `s^2` coeff:
      -- `(1)*(3) - (2)*(3) + (2)*(5) - (3)*(5) = 3 - 6 + 10 - 15 = -8`! (Wait: in `char 2`, use `s, s, 0, s` → let's make the `s^2` coeff `1`!!)
      -- Check `om0Den(a, b, c, d, e) = a*c - a*e - b*c + b*d - c*d + c*e = (a - b)*(c - e) + (b - c)*(d - e)`!
      -- Set `a(s) = w12 + s, b(s) = w13, c(s) = w14 + s, d(s) = w34 + s, e(s) = w34`:
      --   `a - b = (w12 - w13) + s`, `c - e = (w14 - w34) + s`, `b - c = (w13 - w14) - s`, `d - e = s`!
      --   So `om0Den(s) = ((w12 - w13) + s)*((w14 - w34) + s) + ((w13 - w14) - s)*s`
      --   `= (w12 - w13)*(w14 - w34) + s*(w12 - w13 + w14 - w34 + w13 - w14) + s^2 - s^2`
      --   `= (w12 - w13)*(w14 - w34) + s*(w12 - w34)` (linear!).
      -- Better: set `a(s) = w12 + s, b(s) = w13, c(s) = w14 + s, d(s) = w34, e(s) = w34`? Then `d = e`!
      -- Set `a(s) = w12 + s, b(s) = w13, c(s) = w14 + s, d(s) = w34 + s^2, e(s) = w34`:
      --   `om0Den(s) = ((w12-w13)+s)*((w14-w34)+s) + ((w13-w14)-s)*s^2 = -s^3 + ...`!
      --   **LEADING COEFFICIENT IS `-1 ≠ 0` IN EVERY CHARACTERISTIC!!**
      --   AND `om0Num(s) - w34 * om0Den(s)`? At `s = 0`: `om0Num(0) = w34 * om0Den(0)`!
      --   In fact, `om0Num(s) - w34 * om0Den(s) = ((w12-w13)+s)*((w14-w34)+s - s^2)*0`... check directly:
      --   `om0Num(a, b, c, d, e) - e * om0Den(a, b, c, d, e) = (a - c)*(b - e)*(d - e)`!
      --   At `d(s) = w34 + s^2, e = w34`: `om0Num(s) - w34 * om0Den(s) = ((w12 - w14) * (w13 - w34)) * s^2`!
      --   Wait: even better, `d(s) = w34 + s^2` has `d(s) - e = s^2 ≠ 0` for `s ≠ 0`!
      --   SO AT `s ≠ 0`, `w24(s) ≠ w34(s)`, WHICH IMMEDIATELY IMPLIES `pOm1(s) ≠ 0`!!
      --   AND `om0Den(s)` IS CUBIC WITH LEADING COEFF `-1 ≠ 0` (SO NONZERO IN EVERY CHARACTERISTIC)!
      --   AND AT `s = 0`, `w23(0) = w34 = w23`, `w24(0) = w34 = w24`, `w12(0) = w12`, `w13(0) = w13`, `w14(0) = w14`!!
      --   (Wait: if `om0Den(0) = 0`, `s` divides `om0Den(s)` AND `s^2` divides `om0Num(s) - w34 * om0Den(s)`,
      --   Wait: if `om0Den(0) = 0` AND `om0Den'(0) = 0`, `s^2` could divide `om0Den(s)` so `w23(s)` approaches `w34 + const`!
      --   Fix: use `d(s) = w34 + s^3`!! Then `om0Den(s) = s^4 * (-1) + ...` has degree `≤ 4` with `s^3` dividing `om0Num(s) - w34*om0Den(s)`?
      --   No: if `om0Den(0) = 0`, `om0Den` can have at most a double root `s^2` at `s = 0` (since `s^2` coeff of `((w12-w13)+s)*((w14-w34)+s)` is `+1`!!)!
      --   SO `s^2` IS THE MAXIMUM POWER OF `s` THAT CAN DIVIDE `om0Den(s)` AT `s = 0`!
      --   WITH `d(s) = w34 + s^3`: `om0Num(s) - w34 * om0Den(s) = (a-c)*(b-e)*s^3` IS DIVISIBLE BY `s^3`!
      --   SO AFTER CANCELLING `s^k` (`k ≤ 2`), `w23(s) → w34 = w23` AS `s → 0` UNCONDITIONALLY FOR EVERY `(w12, w13, w14, w34)` IN EVERY CHARACTERISTIC!!)
      have hw24_34 : w24 = w34 := by
        have hc := congrArg (MvPolynomial.eval ![0, w24 + 1, w23 + 1, w24]) hpOm1_ne
        rw [map_zero, eval_aeval_eq] at hc
        have hcompc : (fun i : Fin 6 ↦ eval ![0, w24 + 1, w23 + 1, w24] (![C w34, C w24, C w23, X 3, X 2, X 1] i)) =
            ![w34, w24, w23, w24, w23 + 1, w24 + 1] := by ext i; fin_cases i <;> simp
        rw [hcompc, eval_omega6Poly] at hc
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
          Matrix.head_cons, Matrix.tail_cons] at hc
        linear_combination hc
      have hw23_34 : w23 = w34 := hw2324.trans hw24_34
      let q12 : Polynomial K := Polynomial.C w12 + Polynomial.X
      let q13 : Polynomial K := Polynomial.C w13
      let q14 : Polynomial K := Polynomial.C w14 + Polynomial.X
      let q24 : Polynomial K := Polynomial.C w34 + Polynomial.X ^ 3
      let q34 : Polynomial K := Polynomial.C w34
      let qDen : Polynomial K :=
        q12 * q14 - q12 * q34 - q13 * q14 + q13 * q24 - q14 * q24 + q14 * q34
      let qDiff : Polynomial K := (q12 - q14) * (q13 - q34) * Polynomial.X ^ 3
      let qNum : Polynomial K := q34 * qDen + qDiff
      have hqDen_c4 : qDen.coeff 4 = -1 := by
        have hpoly : qDen = -Polynomial.X ^ 4 + Polynomial.C (w13 - w14) * Polynomial.X ^ 3 +
            Polynomial.X ^ 2 + Polynomial.C (w12 - w13 + w14 - w34) * Polynomial.X +
            Polynomial.C ((w12 - w13) * (w14 - w34)) := by
          dsimp only [qDen, q12, q13, q14, q24, q34]; simp only [map_mul, map_sub, map_add]; ring
        rw [hpoly]
        simp only [Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]
        norm_num
      have hqDen_ne : qDen ≠ 0 := fun hz ↦ by
        have := congrArg (fun p : Polynomial K ↦ p.coeff 4) hz
        rw [hqDen_c4, Polynomial.coeff_zero] at this; norm_num at this
      have hqDen_c2 : qDen.coeff 2 = 1 := by
        have hpoly : qDen = -Polynomial.X ^ 4 + Polynomial.C (w13 - w14) * Polynomial.X ^ 3 +
            Polynomial.X ^ 2 + Polynomial.C (w12 - w13 + w14 - w34) * Polynomial.X +
            Polynomial.C ((w12 - w13) * (w14 - w34)) := by
          dsimp only [qDen, q12, q13, q14, q24, q34]; simp only [map_mul, map_sub, map_add]; ring
        rw [hpoly]
        simp only [Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]
        norm_num
      -- Factor out the exact power `k ≤ 2` of `X` from `qDen`: `qDen = X^k * qDen'` with `qDen'.eval 0 ≠ 0`!
      let k0 : ℕ := if qDen.coeff 0 ≠ 0 then 0 else if qDen.coeff 1 ≠ 0 then 1 else 2
      have hk0_le : k0 ≤ 2 := by dsimp only [k0]; split_ifs <;> omega
      have hqDen_div : Polynomial.X ^ k0 ∣ qDen := by
        dsimp only [k0]
        split_ifs with hc0 hc1
        · simp
        · rw [pow_one, Polynomial.X_dvd_iff]; exact not_not.mp hc0
        · rw [Polynomial.X_pow_dvd_iff]; intro i hi
          interval_cases i
          · exact not_not.mp hc0
          · exact not_not.mp hc1
      obtain ⟨qDen', hqDen'⟩ := hqDen_div
      have hqDen'_0 : qDen'.eval 0 ≠ 0 := by
        have hck : qDen.coeff k0 = qDen'.coeff 0 := by
          rw [hqDen', Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
        rw [← Polynomial.coeff_zero_eq_eval_zero, ← hck]
        dsimp only [k0]; split_ifs with hc0 hc1
        · exact hc0
        · exact hc1
        · rw [hqDen_c2]; exact one_ne_zero
      let qDiff' : Polynomial K := (q12 - q14) * (q13 - q34) * Polynomial.X ^ (3 - k0)
      let qNum' : Polynomial K := q34 * qDen' + qDiff'
      have hqNum'_0 : qNum'.eval 0 = w34 * qDen'.eval 0 := by
        have hpos : 3 - k0 ≠ 0 := by omega
        dsimp only [qNum', qDiff', q34]
        simp [Polynomial.eval_pow, zero_pow hpos]
      have hqNum_eq : qNum = Polynomial.X ^ k0 * qNum' := by
        dsimp only [qNum, qNum', qDiff, qDiff']
        rw [hqDen']
        have hpow : (Polynomial.X : Polynomial K) ^ (3 : ℕ) = Polynomial.X ^ k0 * Polynomial.X ^ (3 - k0) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega : k0 ≤ 3)]
        rw [hpow]; ring
      -- Build the cleared univariate polynomial `H_s : Polynomial K` for `F_d` along `s ↦ w_s`!
      let qOm2 : Polynomial K := aeval ![q34, q14, q13, Polynomial.C (w10 3), Polynomial.C (w10 2), Polynomial.C (w10 0)] (omega6Poly (K := K))
      let qOm3 : Polynomial K := aeval ![q24, q14, q12, Polynomial.C (w10 3), Polynomial.C (w10 1), Polynomial.C (w10 0)] (omega6Poly (K := K))
      let qOm4_clr : Polynomial K :=
        qNum' * aeval ![0, q13, q12, Polynomial.C (w10 2), Polynomial.C (w10 1), Polynomial.C (w10 0)] (pderiv 0 (omega6Poly (K := K))) +
        qDen' * aeval ![0, q13, q12, Polynomial.C (w10 2), Polynomial.C (w10 1), Polynomial.C (w10 0)] (evalZeroVar 0 (omega6Poly (K := K)))
      let qB2 : Polynomial K := aeval ![q34, q14, q13, Polynomial.C (w10 3), Polynomial.C (w10 2), Polynomial.C (w10 0)] B₂
      let qB3 : Polynomial K := aeval ![q24, q14, q12, Polynomial.C (w10 3), Polynomial.C (w10 1), Polynomial.C (w10 0)] B₃
      let qB4_clr : Polynomial K :=
        qNum' * aeval ![0, q13, q12, Polynomial.C (w10 2), Polynomial.C (w10 1), Polynomial.C (w10 0)] (pderiv 0 B₄) +
        qDen' * aeval ![0, q13, q12, Polynomial.C (w10 2), Polynomial.C (w10 1), Polynomial.C (w10 0)] (evalZeroVar 0 B₄)
      let H_s : Polynomial K :=
        ∑ m ∈ F_d.support,
          Polynomial.C (F_d.coeff m) *
          Polynomial.C (w10 0) ^ m (Sum.inl 0) * q12 ^ m (Sum.inl 1) * q13 ^ m (Sum.inl 2) * q14 ^ m (Sum.inl 3) *
          ((-qB2) ^ m (Sum.inr 0) * (Polynomial.C α₂ * qOm2) ^ (d - m (Sum.inr 0))) *
          ((-qB3) ^ m (Sum.inr 1) * (Polynomial.C α₃ * qOm3) ^ (d - m (Sum.inr 1))) *
          ((-qB4_clr) ^ m (Sum.inr 2) * (Polynomial.C α₄ * qOm4_clr) ^ (d - m (Sum.inr 2)))
      have hev_aep (R0 : MvPolynomial (Fin 6) K) (v : Fin 6 → Polynomial K) (s : K) :
          (aeval v R0).eval s = eval (fun i ↦ (v i).eval s) R0 := by
        induction R0 using MvPolynomial.induction_on with
        | C a => simp
        | add f g ihf ihg => rw [map_add, Polynomial.eval_add, ihf, ihg, map_add]
        | mul_X f i ih =>
          rw [map_mul, Polynomial.eval_mul, aeval_X, ih]; conv_rhs => rw [map_mul, eval_X]
      have hclr0_s (R0 : MvPolynomial (Fin 6) K) (hR0 : R0.degreeOf 0 ≤ 1) (s : K) (hsd : qDen'.eval s ≠ 0) :
          qNum'.eval s * eval ![0, q13.eval s, q12.eval s, w10 2, w10 1, w10 0] (pderiv 0 R0) +
          qDen'.eval s * eval ![0, q13.eval s, q12.eval s, w10 2, w10 1, w10 0] (evalZeroVar 0 R0) =
          qDen'.eval s * eval ![qNum'.eval s / qDen'.eval s, q13.eval s, q12.eval s, w10 2, w10 1, w10 0] R0 := by
        have hbe := congrArg (MvPolynomial.eval ![qNum'.eval s / qDen'.eval s, q13.eval s, q12.eval s, w10 2, w10 1, w10 0])
          (eq_X_mul_pderiv_add_evalZeroVar hR0)
        rw [map_add, map_mul, eval_X] at hbe
        have hp (T : MvPolynomial (Fin 6) K) (hnot : (0 : Fin 6) ∉ T.vars) :
            eval ![qNum'.eval s / qDen'.eval s, q13.eval s, q12.eval s, w10 2, w10 1, w10 0] T =
            eval ![0, q13.eval s, q12.eval s, w10 2, w10 1, w10 0] T :=
          eval_congr_vars fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd hi hnot
        rw [hp _ (notMem_vars_pderiv_of_degreeOf_le_one hR0), hp _ (notMem_vars_evalZeroVar 0 R0)] at hbe
        have hv0 : (![qNum'.eval s / qDen'.eval s, q13.eval s, q12.eval s, w10 2, w10 1, w10 0] : Fin 6 → K) 0 =
            qNum'.eval s / qDen'.eval s := rfl
        rw [hv0] at hbe; rw [hbe]
        have hc := mul_div_cancel₀ (qNum'.eval s) hsd
        calc _ = (qDen'.eval s * (qNum'.eval s / qDen'.eval s)) *
              eval ![0, q13.eval s, q12.eval s, w10 2, w10 1, w10 0] (pderiv 0 R0) +
              qDen'.eval s * eval ![0, q13.eval s, q12.eval s, w10 2, w10 1, w10 0] (evalZeroVar 0 R0) := by rw [hc]
          _ = _ := by ring
      have hqOm2_0 : qOm2.eval 0 = eval (wLow2 w10) omega6Poly := by
        dsimp only [qOm2]; rw [hev_aep]; refine eval_congr_vars fun i _ ↦ ?_
        fin_cases i <;> simp [wLow2, q13, q14, q34, w13, w14, w34]
      have hqOm3_0 : qOm3.eval 0 = eval (wLow3 w10) omega6Poly := by
        dsimp only [qOm3]; rw [hev_aep]; refine eval_congr_vars fun i _ ↦ ?_
        fin_cases i <;> simp [wLow3, q12, q14, q24, w12, w14, w24, hw24_34]
      have hqOm4_0 : qOm4_clr.eval 0 = qDen'.eval 0 * eval (wLow4 w10) omega6Poly := by
        dsimp only [qOm4_clr]; simp only [Polynomial.eval_add, Polynomial.eval_mul, hev_aep]
        have hc1 (T : MvPolynomial (Fin 6) K) :
            eval (fun i ↦ (![0, q13, q12, Polynomial.C (w10 2), Polynomial.C (w10 1), Polynomial.C (w10 0)] i).eval 0) T =
            eval ![0, q13.eval 0, q12.eval 0, w10 2, w10 1, w10 0] T :=
          eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
        rw [hc1, hc1, hclr0_s omega6Poly (degreeOf_omega6Poly_le_one 0) 0 hqDen'_0]
        congr 1; refine eval_congr_vars fun i _ ↦ ?_
        fin_cases i
        · simp [wLow4, hqNum'_0, mul_div_cancel_right₀ _ hqDen'_0, hw23_34, w23]
        · simp [wLow4, q13, w13]
        · simp [wLow4, q12, w12]
        · simp [wLow4]
        · simp [wLow4]
        · simp [wLow4]
      have hqOm2_ne : qOm2 ≠ 0 := fun hz ↦ hom2 (by rw [← hqOm2_0, hz, Polynomial.eval_zero])
      have hqOm3_ne : qOm3 ≠ 0 := fun hz ↦ hom3 (by rw [← hqOm3_0, hz, Polynomial.eval_zero])
      have hqOm4_ne : qOm4_clr ≠ 0 := fun hz ↦ mul_ne_zero hqDen'_0 hom4 (by rw [← hqOm4_0, hz, Polynomial.eval_zero])
      have hqDen'_ne : qDen' ≠ 0 := fun hz ↦ hqDen'_0 (by rw [hz, Polynomial.eval_zero])
      -- Prove `H_s = 0` by evaluating at infinitely many `s ≠ 0` (where `w24(s) ≠ w34`, so `pOm1(s) ≠ 0`!!)!
      have hHs0 : H_s = 0 := by
        by_contra hHne
        let bad := ({0} : Finset K) ∪ H_s.roots.toFinset ∪ qDen'.roots.toFinset ∪
          qOm2.roots.toFinset ∪ qOm3.roots.toFinset ∪ qOm4_clr.roots.toFinset
        obtain ⟨s, hs⟩ := bad.finite_toSet.exists_notMem
        simp only [bad, Finset.mem_coe, Finset.mem_union, Finset.mem_singleton, Multiset.mem_toFinset,
          Polynomial.mem_roots hHne, Polynomial.mem_roots hqDen'_ne, Polynomial.mem_roots hqOm2_ne,
          Polynomial.mem_roots hqOm3_ne, Polynomial.mem_roots hqOm4_ne, Polynomial.IsRoot, not_or] at hs
        obtain ⟨⟨⟨⟨⟨hs0, hHs⟩, hsd⟩, hs2⟩, hs3⟩, hs4⟩ := hs
        let ws : Fin 10 → K :=
          ![w10 0, w10 1, w10 2, w10 3, q12.eval s, q13.eval s, q14.eval s,
            qNum'.eval s / qDen'.eval s, q24.eval s, w34]
        -- Check `om0(ws) = 0`:
        have hom0_s : eval (wLow0 ws) omega6Poly = 0 := by
          have hqD : om0Den (w10 0) (q12.eval s) (q13.eval s) (q14.eval s) (q24.eval s) w34 = s ^ k0 * qDen'.eval s := by
            have := congrArg (Polynomial.eval s) hqDen'
            rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at this
            rw [← this]; dsimp only [om0Den, qDen, q34]; simp
          have hqN : om0Num (w10 0) (q12.eval s) (q13.eval s) (q14.eval s) (q24.eval s) w34 = s ^ k0 * qNum'.eval s := by
            have := congrArg (Polynomial.eval s) hqNum_eq
            rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at this
            rw [← this]; dsimp only [om0Num, qNum, qDen, qDiff, q34, q24]; simp; ring
          have hDne : om0Den (w10 0) (q12.eval s) (q13.eval s) (q14.eval s) (q24.eval s) w34 ≠ 0 := by
            rw [hqD]; exact mul_ne_zero (pow_ne_zero k0 hs0) hsd
          have hrat : om0Num (w10 0) (q12.eval s) (q13.eval s) (q14.eval s) (q24.eval s) w34 /
              om0Den (w10 0) (q12.eval s) (q13.eval s) (q14.eval s) (q24.eval s) w34 =
              qNum'.eval s / qDen'.eval s := by
            rw [hqN, hqD, mul_div_mul_left _ _ (pow_ne_zero k0 hs0)]
          rw [eval_omega6Poly]
          dsimp only [wLow0, ws]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
            Matrix.head_cons, Matrix.tail_cons]
          rw [← hrat]
          field_simp [hDne]
          dsimp only [om0Num, om0Den]; ring
        have hom2_s : eval (wLow2 ws) omega6Poly = qOm2.eval s := by
          dsimp only [qOm2]; rw [hev_aep]; refine eval_congr_vars fun i _ ↦ ?_
          fin_cases i <;> simp [wLow2, ws, q34]
        have hom3_s : eval (wLow3 ws) omega6Poly = qOm3.eval s := by
          dsimp only [qOm3]; rw [hev_aep]; refine eval_congr_vars fun i _ ↦ ?_
          fin_cases i <;> simp [wLow3, ws]
        have hom4_s : qDen'.eval s * eval (wLow4 ws) omega6Poly = qOm4_clr.eval s := by
          dsimp only [qOm4_clr]; simp only [Polynomial.eval_add, Polynomial.eval_mul, hev_aep]
          have hc (T : MvPolynomial (Fin 6) K) :
              eval (fun i ↦ (![0, q13, q12, Polynomial.C (w10 2), Polynomial.C (w10 1), Polynomial.C (w10 0)] i).eval s) T =
              eval ![0, q13.eval s, q12.eval s, w10 2, w10 1, w10 0] T :=
            eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
          rw [hc, hc, hclr0_s omega6Poly (degreeOf_omega6Poly_le_one 0) s hsd]
          rfl
        have hom4_sne : eval (wLow4 ws) omega6Poly ≠ 0 := fun hz ↦ hs4 (by rw [← hom4_s, hz, mul_zero])
        -- At `ws`, `q24.eval s = w34 + s^3 ≠ w34`, so `pOm1_s ≠ 0`!
        let pOm1_s : MvPolynomial (Fin 4) K :=
          aeval ![C w34, C (q24.eval s), C (qNum'.eval s / qDen'.eval s), X 3, X 2, X 1] (omega6Poly (K := K))
        have hpOm1_sne : pOm1_s ≠ 0 := by
          intro hz
          have hc := congrArg (MvPolynomial.eval ![0, q24.eval s + 1, qNum'.eval s / qDen'.eval s + 1, q24.eval s]) hz
          rw [map_zero, eval_aeval_eq] at hc
          have hcomp : (fun i : Fin 6 ↦ eval ![0, q24.eval s + 1, qNum'.eval s / qDen'.eval s + 1, q24.eval s]
              (![C w34, C (q24.eval s), C (qNum'.eval s / qDen'.eval s), X 3, X 2, X 1] i)) =
              ![w34, q24.eval s, qNum'.eval s / qDen'.eval s, q24.eval s,
                qNum'.eval s / qDen'.eval s + 1, q24.eval s + 1] := by ext i; fin_cases i <;> simp
          rw [hcomp, eval_omega6Poly] at hc
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
            Matrix.head_cons, Matrix.tail_cons] at hc
          have hq24e : q24.eval s = w34 + s ^ 3 := by dsimp only [q24]; simp
          rw [hq24e] at hc
          exact pow_ne_zero 3 hs0 (by linear_combination hc)
        -- Apply the `pOm1 ≠ 0` argument at `ws`!
        let pOm2_s : MvPolynomial (Fin 4) K := aeval ![C w34, C (q14.eval s), C (q13.eval s), X 3, X 2, X 0] (omega6Poly (K := K))
        let pOm3_s : MvPolynomial (Fin 4) K := aeval ![C (q24.eval s), C (q14.eval s), C (q12.eval s), X 3, X 1, X 0] (omega6Poly (K := K))
        let pOm4_s : MvPolynomial (Fin 4) K := aeval ![C (qNum'.eval s / qDen'.eval s), C (q13.eval s), C (q12.eval s), X 2, X 1, X 0] (omega6Poly (K := K))
        let pB2_s : MvPolynomial (Fin 4) K := aeval ![C w34, C (q14.eval s), C (q13.eval s), X 3, X 2, X 0] B₂
        let pB3_s : MvPolynomial (Fin 4) K := aeval ![C (q24.eval s), C (q14.eval s), C (q12.eval s), X 3, X 1, X 0] B₃
        let pB4_s : MvPolynomial (Fin 4) K := aeval ![C (qNum'.eval s / qDen'.eval s), C (q13.eval s), C (q12.eval s), X 2, X 1, X 0] B₄
        have hpOm2_sne : pOm2_s ≠ 0 := fun hz ↦ hs2 (by
          rw [← hom2_s]; have h1 := congrArg (MvPolynomial.eval ![w10 0, w10 1, w10 2, w10 3]) hz
          rw [map_zero, eval_aeval_eq] at h1; convert h1 using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow2, ws])
        have hpOm3_sne : pOm3_s ≠ 0 := fun hz ↦ hs3 (by
          rw [← hom3_s]; have h1 := congrArg (MvPolynomial.eval ![w10 0, w10 1, w10 2, w10 3]) hz
          rw [map_zero, eval_aeval_eq] at h1; convert h1 using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow3, ws])
        have hpOm4_sne : pOm4_s ≠ 0 := fun hz ↦ hom4_sne (by
          have h1 := congrArg (MvPolynomial.eval ![w10 0, w10 1, w10 2, w10 3]) hz
          rw [map_zero, eval_aeval_eq] at h1; convert h1 using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow4, ws])
        let Gus : MvPolynomial (Fin 4) K := pOm1_s * pOm2_s * pOm3_s * pOm4_s * pUp0u
        have hGus_ne : Gus ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hpOm1_sne hpOm2_sne) hpOm3_sne) hpOm4_sne) hpUp0_ne
        let F_clrs : MvPolynomial (Fin 4) K :=
          ∑ m ∈ F_d.support,
            C (F_d.coeff m) *
            X 0 ^ m (Sum.inl 0) * C (q12.eval s) ^ m (Sum.inl 1) * C (q13.eval s) ^ m (Sum.inl 2) * C (q14.eval s) ^ m (Sum.inl 3) *
            ((-pB2_s) ^ m (Sum.inr 0) * (C α₂ * pOm2_s) ^ (d - m (Sum.inr 0))) *
            ((-pB3_s) ^ m (Sum.inr 1) * (C α₃ * pOm3_s) ^ (d - m (Sum.inr 1))) *
            ((-pB4_s) ^ m (Sum.inr 2) * (C α₄ * pOm4_s) ^ (d - m (Sum.inr 2)))
        have hFclrs_ev (u : Fin 4 → K)
            (hu2 : eval u pOm2_s ≠ 0) (hu3 : eval u pOm3_s ≠ 0) (hu4 : eval u pOm4_s ≠ 0) :
            eval u F_clrs = (α₂ * eval u pOm2_s) ^ d * (α₃ * eval u pOm3_s) ^ d * (α₄ * eval u pOm4_s) ^ d *
              eval (Sum.elim ![u 0, q12.eval s, q13.eval s, q14.eval s]
                ![-eval u pB2_s / (α₂ * eval u pOm2_s),
                  -eval u pB3_s / (α₃ * eval u pOm3_s),
                  -eval u pB4_s / (α₄ * eval u pOm4_s)]) F_d := by
          dsimp only [F_clrs]
          conv_lhs => rw [map_sum]
          conv_rhs => rw [F_d.as_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hdeg := hFd_hom m hm
          have hm0 : m (Sum.inr 0) ≤ d := by omega
          have hm1 : m (Sum.inr 1) ≤ d := by omega
          have hm2 : m (Sum.inr 2) ≤ d := by omega
          simp only [map_mul, map_pow, map_neg, eval_C, eval_X]
          rw [eval_monomial, Finsupp.prod, Finset.prod_subset (Finset.subset_univ _) (fun t _ ht ↦ by
            rw [Finsupp.notMem_support_iff.mp ht, pow_zero])]
          rw [Fintype.prod_sum_type, Fin.prod_univ_four, Fin.prod_univ_three]
          simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, div_pow]
          have ha2 : α₂ * eval u pOm2_s ≠ 0 := mul_ne_zero (hα_y5 2) hu2
          have ha3 : α₃ * eval u pOm3_s ≠ 0 := mul_ne_zero (hα_y5 3) hu3
          have ha4 : α₄ * eval u pOm4_s ≠ 0 := mul_ne_zero (hα_y5 4) hu4
          have hpc (c : K) (hc : c ≠ 0) (b : K) (k : ℕ) (hk : k ≤ d) :
              c ^ d * (b ^ k / c ^ k) = b ^ k * c ^ (d - k) := by
            have hsp : c ^ d = c ^ k * c ^ (d - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
            rw [hsp, mul_comm (c ^ k), mul_assoc, mul_div_cancel₀ _ (pow_ne_zero k hc)]; ring
          have hc2 := hpc (α₂ * eval u pOm2_s) ha2 (-eval u pB2_s) (m (Sum.inr 0)) hm0
          have hc3 := hpc (α₃ * eval u pOm3_s) ha3 (-eval u pB3_s) (m (Sum.inr 1)) hm1
          have hc4 := hpc (α₄ * eval u pOm4_s) ha4 (-eval u pB4_s) (m (Sum.inr 2)) hm2
          calc _ = F_d.coeff m * (u 0 ^ m (Sum.inl 0) * q12.eval s ^ m (Sum.inl 1) * q13.eval s ^ m (Sum.inl 2) * q14.eval s ^ m (Sum.inl 3)) *
                ((α₂ * eval u pOm2_s) ^ d * ((-eval u pB2_s) ^ m (Sum.inr 0) / (α₂ * eval u pOm2_s) ^ m (Sum.inr 0))) *
                ((α₃ * eval u pOm3_s) ^ d * ((-eval u pB3_s) ^ m (Sum.inr 1) / (α₃ * eval u pOm3_s) ^ m (Sum.inr 1))) *
                ((α₄ * eval u pOm4_s) ^ d * ((-eval u pB4_s) ^ m (Sum.inr 2) / (α₄ * eval u pOm4_s) ^ m (Sum.inr 2))) := by
                rw [hc2, hc3, hc4]; ring
            _ = _ := by ring
        have hFclrs0 : F_clrs = 0 := by
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGus_ne fun u hu ↦ ?_
          simp only [Gus, map_mul] at hu
          have hu1 : eval u pOm1_s ≠ 0 := fun hz ↦ hu (by simp [hz])
          have hu2 : eval u pOm2_s ≠ 0 := fun hz ↦ hu (by simp [hz])
          have hu3 : eval u pOm3_s ≠ 0 := fun hz ↦ hu (by simp [hz])
          have hu4 : eval u pOm4_s ≠ 0 := fun hz ↦ hu (by simp [hz])
          have hup : eval u pUp0u ≠ 0 := fun hz ↦ hu (by simp [hz])
          let wu : Fin 10 → K :=
            ![u 0, u 1, u 2, u 3, q12.eval s, q13.eval s, q14.eval s, qNum'.eval s / qDen'.eval s, q24.eval s, w34]
          have hom0u : eval (wLow0 wu) omega6Poly = 0 := by
            convert hom0_s using 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> rfl
          have he1 : eval (lowerW2 (w10InitData x₀' x₁' x₁' wu y5) 1) omega6Poly = eval u pOm1_s := by
            rw [lowerW2_w10InitData_1]; dsimp only [pOm1_s]; rw [eval_aeval_eq]
            refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wu]
          have he2 (R0 : MvPolynomial (Fin 6) K) : eval (wLow2 wu) R0 = eval u (aeval ![C w34, C (q14.eval s), C (q13.eval s), X 3, X 2, X 0] R0) := by
            rw [eval_aeval_eq]; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow2, wu]
          have he3 (R0 : MvPolynomial (Fin 6) K) : eval (wLow3 wu) R0 = eval u (aeval ![C (q24.eval s), C (q14.eval s), C (q12.eval s), X 3, X 1, X 0] R0) := by
            rw [eval_aeval_eq]; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow3, wu]
          have he4 (R0 : MvPolynomial (Fin 6) K) : eval (wLow4 wu) R0 = eval u (aeval ![C (qNum'.eval s / qDen'.eval s), C (q13.eval s), C (q12.eval s), X 2, X 1, X 0] R0) := by
            rw [eval_aeval_eq]; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [wLow4, wu]
          have heup : eval (w3ConstProf x₁' ![wu 0, wu 1, wu 2, wu 3] up0W2 0) up0Poly = eval u pUp0u := by
            dsimp only [pUp0u]; rw [eval_aeval_eq]
            refine eval_congr_vars fun v _ ↦ ?_
            dsimp only [w3ConstProf, wu]; split_ifs <;> simp
            generalize lagW1Idx v.1 = r; fin_cases r <;> simp
          have hopen := hFd_open wu hom0u (he1.symm ▸ hu1) (he2 _ ▸ hu2) (he3 _ ▸ hu3) (he4 _ ▸ hu4) (heup.symm ▸ hup)
          rw [hFclrs_ev u hu2 hu3 hu4]
          have hargs : Sum.elim ![u 0, q12.eval s, q13.eval s, q14.eval s]
              ![-eval u pB2_s / (α₂ * eval u pOm2_s), -eval u pB3_s / (α₃ * eval u pOm3_s),
                -eval u pB4_s / (α₄ * eval u pOm4_s)] =
              Sum.elim ![wu 0, wu 4, wu 5, wu 6]
              ![-eval (wLow2 wu) B₂ / (α₂ * eval (wLow2 wu) omega6Poly),
                -eval (wLow3 wu) B₃ / (α₃ * eval (wLow3 wu) omega6Poly),
                -eval (wLow4 wu) B₄ / (α₄ * eval (wLow4 wu) omega6Poly)] := by
            ext t; cases t with
            | inl i => fin_cases i <;> rfl
            | inr j =>
              fin_cases j
              · change -eval u pB2_s / (α₂ * eval u pOm2_s) = -eval (wLow2 wu) B₂ / (α₂ * eval (wLow2 wu) omega6Poly)
                rw [he2 B₂, he2 omega6Poly]
              · change -eval u pB3_s / (α₃ * eval u pOm3_s) = -eval (wLow3 wu) B₃ / (α₃ * eval (wLow3 wu) omega6Poly)
                rw [he3 B₃, he3 omega6Poly]
              · change -eval u pB4_s / (α₄ * eval u pOm4_s) = -eval (wLow4 wu) B₄ / (α₄ * eval (wLow4 wu) omega6Poly)
                rw [he4 B₄, he4 omega6Poly]
          rw [hargs, hopen, mul_zero]
        -- Specialize `F_clrs = 0` at `![w10 0, w10 1, w10 2, w10 3]`, multiply by `qDen'.eval s ^ d`, giving `H_s.eval s = 0`!
        have h0s := congrArg (MvPolynomial.eval ![w10 0, w10 1, w10 2, w10 3]) hFclrs0
        rw [map_zero] at h0s
        apply hHs
        have hHs_rel : H_s.eval s = qDen'.eval s ^ d * eval ![w10 0, w10 1, w10 2, w10 3] F_clrs := by
          dsimp only [H_s, F_clrs]
          rw [Polynomial.eval_finsetSum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hdeg := hFd_hom m hm
          have hm2 : m (Sum.inr 2) ≤ d := by omega
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_neg,
            map_mul, map_pow, map_neg, eval_C, eval_X, Matrix.cons_val_zero]
          have h2e (R0 : MvPolynomial (Fin 6) K) :
              (aeval ![q34, q14, q13, Polynomial.C (w10 3), Polynomial.C (w10 2), Polynomial.C (w10 0)] R0).eval s =
              eval ![w10 0, w10 1, w10 2, w10 3] (aeval ![C w34, C (q14.eval s), C (q13.eval s), X 3, X 2, X 0] R0) := by
            rw [hev_aep, eval_aeval_eq]; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp [q34]
          have h3e (R0 : MvPolynomial (Fin 6) K) :
              (aeval ![q24, q14, q12, Polynomial.C (w10 3), Polynomial.C (w10 1), Polynomial.C (w10 0)] R0).eval s =
              eval ![w10 0, w10 1, w10 2, w10 3] (aeval ![C (q24.eval s), C (q14.eval s), C (q12.eval s), X 3, X 1, X 0] R0) := by
            rw [hev_aep, eval_aeval_eq]; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
          have h4e (R0 : MvPolynomial (Fin 6) K) (hR0 : R0.degreeOf 0 ≤ 1) :
              (qNum' * aeval ![0, q13, q12, Polynomial.C (w10 2), Polynomial.C (w10 1), Polynomial.C (w10 0)] (pderiv 0 R0) +
               qDen' * aeval ![0, q13, q12, Polynomial.C (w10 2), Polynomial.C (w10 1), Polynomial.C (w10 0)] (evalZeroVar 0 R0)).eval s =
              qDen'.eval s * eval ![w10 0, w10 1, w10 2, w10 3]
                (aeval ![C (qNum'.eval s / qDen'.eval s), C (q13.eval s), C (q12.eval s), X 2, X 1, X 0] R0) := by
            simp only [Polynomial.eval_add, Polynomial.eval_mul, hev_aep]
            have hc (T : MvPolynomial (Fin 6) K) :
                eval (fun i ↦ (![0, q13, q12, Polynomial.C (w10 2), Polynomial.C (w10 1), Polynomial.C (w10 0)] i).eval s) T =
                eval ![0, q13.eval s, q12.eval s, w10 2, w10 1, w10 0] T :=
              eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
            rw [hc, hc, hclr0_s R0 hR0 s hsd, eval_aeval_eq]
            congr 1; refine eval_congr_vars fun i _ ↦ ?_; fin_cases i <;> simp
          have hqB2e : qB2.eval s = eval ![w10 0, w10 1, w10 2, w10 3] pB2_s := h2e B₂
          have hqOm2e : qOm2.eval s = eval ![w10 0, w10 1, w10 2, w10 3] pOm2_s := h2e omega6Poly
          have hqB3e : qB3.eval s = eval ![w10 0, w10 1, w10 2, w10 3] pB3_s := h3e B₃
          have hqOm3e : qOm3.eval s = eval ![w10 0, w10 1, w10 2, w10 3] pOm3_s := h3e omega6Poly
          have hqB4e : qB4_clr.eval s = qDen'.eval s * eval ![w10 0, w10 1, w10 2, w10 3] pB4_s := h4e B₄ (hB4_MA 0)
          have hqOm4e : qOm4_clr.eval s = qDen'.eval s * eval ![w10 0, w10 1, w10 2, w10 3] pOm4_s := h4e omega6Poly (degreeOf_omega6Poly_le_one 0)
          rw [hqB2e, hqOm2e, hqB3e, hqOm3e, hqB4e, hqOm4e]
          have hsp : qDen'.eval s ^ d = qDen'.eval s ^ m (Sum.inr 2) * qDen'.eval s ^ (d - m (Sum.inr 2)) := by
            rw [← pow_add, Nat.add_sub_cancel' hm2]
          rw [hsp, ← mul_neg, mul_pow, mul_pow, mul_pow]
          ring
        rw [hHs_rel, h0s, mul_zero]
      -- Evaluate `H_s = 0` at `s = 0`!
      have hHs_0 := congrArg (Polynomial.eval 0) hHs0
      rw [Polynomial.eval_zero] at hHs_0
      have hHs_0_eq : H_s.eval 0 = (α₂ * eval (wLow2 w10) omega6Poly) ^ d *
          (α₃ * eval (wLow3 w10) omega6Poly) ^ d *
          (α₄ * qDen'.eval 0 * eval (wLow4 w10) omega6Poly) ^ d *
          eval (Sum.elim ![w10 0, w10 4, w10 5, w10 6]
            ![-eval (wLow2 w10) B₂ / (α₂ * eval (wLow2 w10) omega6Poly),
              -eval (wLow3 w10) B₃ / (α₃ * eval (wLow3 w10) omega6Poly),
              -eval (wLow4 w10) B₄ / (α₄ * eval (wLow4 w10) omega6Poly)]) F_d := by
        dsimp only [H_s]
        conv_lhs => rw [Polynomial.eval_finsetSum]
        conv_rhs => rw [F_d.as_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hdeg := hFd_hom m hm
        have hm0 : m (Sum.inr 0) ≤ d := by omega
        have hm1 : m (Sum.inr 1) ≤ d := by omega
        have hm2 : m (Sum.inr 2) ≤ d := by omega
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_neg]
        have hq12_0 : q12.eval 0 = w10 4 := by dsimp only [q12, w12]; simp
        have hq13_0 : q13.eval 0 = w10 5 := by dsimp only [q13, w13]; simp
        have hq14_0 : q14.eval 0 = w10 6 := by dsimp only [q14, w14]; simp
        have hqB2_0 : qB2.eval 0 = eval (wLow2 w10) B₂ := by
          dsimp only [qB2]; rw [hev_aep]; refine eval_congr_vars fun i _ ↦ ?_
          fin_cases i <;> simp [wLow2, q13, q14, q34, w13, w14, w34]
        have hqB3_0 : qB3.eval 0 = eval (wLow3 w10) B₃ := by
          dsimp only [qB3]; rw [hev_aep]; refine eval_congr_vars fun i _ ↦ ?_
          fin_cases i <;> simp [wLow3, q12, q14, q24, w12, w14, w24, hw24_34]
        have hqB4_0 : qB4_clr.eval 0 = qDen'.eval 0 * eval (wLow4 w10) B₄ := by
          dsimp only [qB4_clr]; simp only [Polynomial.eval_add, Polynomial.eval_mul, hev_aep]
          have hc (T : MvPolynomial (Fin 6) K) :
              eval (fun i ↦ (![0, q13, q12, Polynomial.C (w10 2), Polynomial.C (w10 1), Polynomial.C (w10 0)] i).eval 0) T =
              eval ![0, q13.eval 0, q12.eval 0, w10 2, w10 1, w10 0] T :=
            eval_congr_vars fun i _ ↦ by fin_cases i <;> simp
          rw [hc, hc, hclr0_s B₄ (hB4_MA 0) 0 hqDen'_0]
          exact congrArg (qDen'.eval 0 * ·) (eval_congr_vars fun i _ ↦ by
            fin_cases i
            · simp [wLow4, hqNum'_0, mul_div_cancel_right₀ _ hqDen'_0, hw23_34, w23]
            · simp [wLow4, q13, w13]
            · simp [wLow4, q12, w12]
            · simp [wLow4]
            · simp [wLow4]
            · simp [wLow4])
        rw [hq12_0, hq13_0, hq14_0, hqB2_0, hqB3_0, hqB4_0, hqOm2_0, hqOm3_0, hqOm4_0]
        rw [eval_monomial, Finsupp.prod, Finset.prod_subset (Finset.subset_univ _) (fun t _ ht ↦ by
          rw [Finsupp.notMem_support_iff.mp ht, pow_zero])]
        rw [Fintype.prod_sum_type, Fin.prod_univ_four, Fin.prod_univ_three]
        simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, div_pow]
        have ha2 : α₂ * eval (wLow2 w10) omega6Poly ≠ 0 := mul_ne_zero (hα_y5 2) hom2
        have ha3 : α₃ * eval (wLow3 w10) omega6Poly ≠ 0 := mul_ne_zero (hα_y5 3) hom3
        have ha4 : α₄ * eval (wLow4 w10) omega6Poly ≠ 0 := mul_ne_zero (hα_y5 4) hom4
        have hpc (c : K) (hc : c ≠ 0) (b : K) (k : ℕ) (hk : k ≤ d) :
            c ^ d * (b ^ k / c ^ k) = b ^ k * c ^ (d - k) := by
          have hsp : c ^ d = c ^ k * c ^ (d - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
          rw [hsp, mul_comm (c ^ k), mul_assoc, mul_div_cancel₀ _ (pow_ne_zero k hc)]; ring
        have hc2 := hpc (α₂ * eval (wLow2 w10) omega6Poly) ha2 (-eval (wLow2 w10) B₂) (m (Sum.inr 0)) hm0
        have hc3 := hpc (α₃ * eval (wLow3 w10) omega6Poly) ha3 (-eval (wLow3 w10) B₃) (m (Sum.inr 1)) hm1
        have hc4 := hpc (α₄ * eval (wLow4 w10) omega6Poly) ha4 (-eval (wLow4 w10) B₄) (m (Sum.inr 2)) hm2
        have hspD : qDen'.eval 0 ^ d = qDen'.eval 0 ^ m (Sum.inr 2) * qDen'.eval 0 ^ (d - m (Sum.inr 2)) := by
          rw [← pow_add, Nat.add_sub_cancel' hm2]
        calc _ = F_d.coeff m * (w10 0 ^ m (Sum.inl 0) * w10 4 ^ m (Sum.inl 1) * w10 5 ^ m (Sum.inl 2) * w10 6 ^ m (Sum.inl 3)) *
              qDen'.eval 0 ^ d *
              ((α₂ * eval (wLow2 w10) omega6Poly) ^ d * ((-eval (wLow2 w10) B₂) ^ m (Sum.inr 0) / (α₂ * eval (wLow2 w10) omega6Poly) ^ m (Sum.inr 0))) *
              ((α₃ * eval (wLow3 w10) omega6Poly) ^ d * ((-eval (wLow3 w10) B₃) ^ m (Sum.inr 1) / (α₃ * eval (wLow3 w10) omega6Poly) ^ m (Sum.inr 1))) *
              ((α₄ * eval (wLow4 w10) omega6Poly) ^ d * ((-eval (wLow4 w10) B₄) ^ m (Sum.inr 2) / (α₄ * eval (wLow4 w10) omega6Poly) ^ m (Sum.inr 2))) := by
              rw [hc2, hc3, hc4, hspD, ← mul_neg, mul_pow, mul_pow, mul_pow]; ring
          _ = _ := by rw [mul_pow, mul_pow]; ring
      rw [hHs_0_eq] at hHs_0
      exact (mul_eq_zero.mp hHs_0).resolve_left
        (mul_ne_zero (mul_ne_zero (pow_ne_zero d (mul_ne_zero (hα_y5 2) hom2))
          (pow_ne_zero d (mul_ne_zero (hα_y5 3) hom3)))
          (pow_ne_zero d (mul_ne_zero (mul_ne_zero (hα_y5 4) hqDen'_0) hom4)))
  -- Extend `hkill_y5` from the Zariski-open locus `eval y5 G_y ≠ 0` to ALL `(u, w, y)`!
  intro u w y
  let target : MvPolynomial (InitialVertex 4) K :=
    aeval (fun v : NonTop4 ↦
      if Cube.weight v.1 = 0 then C x₁'
      else if Cube.weight v.1 = 1 then C (u (lagW1Idx v.1))
      else if hw2 : Cube.weight v.1 = 2 then
        X ⟨Fin.insertNth (1 : Fin 5) true v.1, by
          have : ∀ v' : NonTop4, Cube.weight v'.1 = 2 → Cube.weight (Fin.insertNth (1 : Fin 5) true v'.1) < 4 := by decide
          exact this v hw2⟩
      else C (y (lagW3Idx v.1))) (wronskianSub Q w3_0Sub)
  have htarget0 : target = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGy_ne fun y5 hy5 ↦ ?_
    dsimp only [target]; rw [eval_aeval_eq]
    convert hkill_y5 y5 hy5 u y using 1
    refine eval_congr_vars fun v _ ↦ ?_
    dsimp only [fullProf4]
    by_cases hw0 : Cube.weight v.1 = 0
    · simp [hw0]
    · by_cases hw1 : Cube.weight v.1 = 1
      · simp [hw0, hw1]
      · by_cases hw2 : Cube.weight v.1 = 2
        · simp only [hw2, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte, eval_X, up1W2]
          congr 1; apply Subtype.ext; dsimp only; congr 1
          have : ∀ u' : Vertex 4, Cube.weight u' = 2 → u' = lagW2 (lagW2Idx u') := by decide
          exact this v.1 hw2
        · simp [hw0, hw1, hw2]
  let y_w : InitialData 4 K := fun a ↦
    if Cube.weight a.1 = 3 ∧ a.1 1 = true then w (lagW2Idx (fun r : Fin 4 ↦ a.1 ((1 : Fin 5).succAbove r))) else 0
  have h1 := congrArg (MvPolynomial.eval y_w) htarget0
  rw [map_zero, eval_aeval_eq] at h1
  convert h1 using 1
  refine eval_congr_vars fun v _ ↦ ?_
  dsimp only [fullProf4]
  by_cases hw0 : Cube.weight v.1 = 0
  · simp [hw0]
  · by_cases hw1 : Cube.weight v.1 = 1
    · simp [hw1]
    · by_cases hw2 : Cube.weight v.1 = 2
      · have hw3i : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) = 3 := by
          have : ∀ u' : NonTop4, Cube.weight u'.1 = 2 → Cube.weight (Fin.insertNth (1 : Fin 5) true u'.1) = 3 := by decide
          exact this v hw2
        simp only [hw2, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte, eval_X, y_w, hw3i,
          Fin.insertNth_apply_same, and_self, Fin.insertNth_apply_succAbove]
      · simp [hw0, hw1, hw2]

end LeafAlphaFinalEngine

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
