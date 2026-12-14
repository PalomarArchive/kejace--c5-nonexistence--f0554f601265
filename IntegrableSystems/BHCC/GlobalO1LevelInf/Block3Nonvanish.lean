module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.Block3NonvanishCore

/-!
# Unconditional Nonvanishing of `W_{lagW3 s}(P)` on `Block3(0)` (`Block3Nonvanish`)

This module proves unconditionally over **ANY infinite field `K`** (arbitrary characteristic,
arbitrary degree `d ≤ 16`, ZERO Jacobians!) that for EVERY `AllDegCandidate P` and EVERY `s : Fin 4`:
```lean
∃ (x₁' : K) (f : NonTop4 → K),
  eval (block3Profile 0 x₁' f) (wronskianSub P ⟨lagW3 s, lagW3_ne_top4V s⟩) ≠ 0
```
### Proof outline (pure-kernel, 4-hyperplane pigeonhole + triangular sweep)
1. **Nonconstant Rational Image & Triangular Sweep (`eval_zero_of_triangular_sweep`):**
   Any nonconstant rational function `p(t)/q(t)` over an infinite field `K` takes infinitely many
   values avoiding any finite bad set (6-line proof via domain property of `Polynomial K`).
   Chaining this 4 times along a lower-triangular 4-variable sweep proves that any `F : MvPolynomial NonTop4 K`
   vanishing on `upper r` along a coordinate collapse `φ` (injective on the 11 `< 4`-weight vertices of
   `upper r`) MUST vanish identically on all of `K^15`!
2. **Self-Pair Hyperplane Collapse (`ratio_only_dep_y_on_w2Pair`):**
   For any codim-1 `W₂`-hyperplane `H = {w_{a,b} = w_{a,c}}` with missing vertex `d` (`(a, {b,c}, d)`),
   if `W_{lagW3 d}(P) = 0` on `H`, placing `H` on `Q₅` with adjacent faces `s = d, t = d + 1` makes
   both `lower s` and `lower t` lie on `H` while `lower p, q, r` are 100% unconstrained.
   - Step 1 (`upper q`, `upper r` with `e_{s,t}`): forces `W_{lagW3 b}(P) = 0` and `W_{lagW3 c}(P) = 0` on `H`.
   - Step 2 (`upper t` with `e_{q,t}`): forces `B/A` on `H` independent of all 8 `bit_d = 0` vertices.
   - Step 3 (`upper q`, `upper r` with disjoint triangular sweeps): forces `B/A` on `H` independent of
     all `bit_d = 1` vertices except possibly `lagW3 a`, hence `B * (a₀ + a₁ y_a) = A * (b₀ + b₁ y_a)` on `H`!
3. **Component-1 Propagation (`wronskian_zero_propagate_pair`) & 4-Hyperplane Pigeonhole:**
   If `W_{lagW3 3}(P) = 0` on `N₃ = {w_{01} = w_{02}}`, `Q₅` propagation forces `W_{lagW3 d}(P) = 0` on
   all four Component-1 hyperplanes `N₃ = {w_{01}=w_{02}}`, `N₂ = {w_{01}=w_{03}}`, `N₁ = {w_{02}=w_{03}}`,
   `N₀ = {w_{12}=w_{13}}`. By multiaffinity, `(A, B)|_{N₀}` can vanish on at most ONE of `N₃, N₂, N₁`,
   so on at least TWO of `{N₃, N₂, N₁}` the `y₀`-ratio equals the `y₁`-ratio on `N₀`, forcing both to
   be the SAME constant `c₀ : K`! Then `B + c₀ A` vanishes on two of `{w_{01}=w_{02}, w_{01}=w_{03}, w_{02}=w_{03}}`,
   so `B + c₀ A = 0` identically, contradicting `coprime_topABSub`!
4. **Lift from `{w_{01} = w_{02}}` to `Block3(0)` (`wronskian_lagW3_ne_zero_on_block3_zero`):**
   Placing `w_{01} = w_{02} = w_{03}` on `Q₅` puts `lower 4` on `Block3(0)`, `lower 0` unconstrained,
   and `lower 1, 2, 3` all on `N₃ = {w_{01} = w_{02}}` (with `e_{k,4}` at slot `3`!). Since `W_{lagW3 3}(P) ≠ 0`
   on `N₃`, `upper 4` sweeps all of `K^15` diagonally, forcing `W_{lagW3 s}(P) ≠ 0` on `Block3(0)` for ALL `s : Fin 4`!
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

section Block3Nonvanish

variable {K : Type*} [Field K]

/-- Value of `mapDomain` at a point whose only preimage is itself (file-local helper). -/
private theorem mapDomain_apply_of_preimage_b3 {α : Type*} [DecidableEq α] (f : α → α) (d : α →₀ ℕ) (a : α)
    (h : ∀ x, f x = a → x = a) (hfa : f a = a) : Finsupp.mapDomain f d a = d a := by
  have h1 : Finsupp.mapDomain f d a = d.sum fun x m ↦ Finsupp.single (f x) m a := by
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
  rw [h1, Finsupp.sum]
  rw [Finset.sum_eq_single a]
  · simp [hfa]
  · intro x _ hx; rw [Finsupp.single_apply, ite_eq_right_iff]; intro hh; exact absurd (h x hh) hx
  · intro ha; simp [Finsupp.notMem_support_iff.mp ha]

/-- Injectivity of a triple of pairwise distinct values (file-local helper). -/
private theorem vec3_inj_b3 {α : Type*} {a b c : α} (h01 : a ≠ b) (h02 : a ≠ c) (h12 : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- Evaluating a polynomial substitution `aeval f p` at `s` (file-local helper). -/
private theorem poly_eval_aeval_b3 {σ : Type*} (f : σ → Polynomial K) (s : K) (p : MvPolynomial σ K) :
    (aeval f p).eval s = MvPolynomial.eval (fun w ↦ (f w).eval s) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q ip iq => simp only [map_add, Polynomial.eval_add, ip, iq]
  | mul_X p u ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]

set_option maxHeartbeats 40000000 in
/-- Helper: if `A ≠ 0` and `B` satisfy `B * p = A * q` where `p, q` depend ONLY on a single variable `u₀`
(with `p ≠ 0 ∨ q ≠ 0`), and `p', q'` depend ONLY on a DIFFERENT variable `u₁ ≠ u₀` (with `p' ≠ 0 ∨ q' ≠ 0`)
and `B * p' = A * q'` on a locus where `(A, B) ≠ (0, 0)`, then `p/q` is CONSTANT!
More directly: if `eval f (topBSub P) * eval f R_A = eval f (topASub P) * eval f R_B` on `N₀ ∩ N_k`
with `R_A, R_B` depending on `S₀` and `R'_A, R'_B` depending on `S_k`, then if `topASub P` or `topBSub P`
is nonzero on `N₀ ∩ N_k`, we get `R_B * R'_A = R_A * R'_B` on `N₀ ∩ N_k`! -/
private theorem not_wronskianZeroOnPair_N3_of_topA_ne [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hA_N3 : rename (pairCollapse4 (w2Sub 0 1 (by decide)) (w2Sub 0 2 (by decide))) (topASub P) ≠ 0) :
    ¬ WronskianZeroOnPair P (w2Sub 0 1 (by decide)) (w2Sub 0 2 (by decide)) ⟨lagW3 3, lagW3_ne_top4V 3⟩ := by
  letI := Classical.decEq (MvPolynomial (InitialVertex 4) K)
  intro hW_N3
  set w01 : NonTop4 := w2Sub 0 1 (by decide)
  set w02 : NonTop4 := w2Sub 0 2 (by decide)
  set w03 : NonTop4 := w2Sub 0 3 (by decide)
  set w12 : NonTop4 := w2Sub 1 2 (by decide)
  set w13 : NonTop4 := w2Sub 1 3 (by decide)
  set w23 : NonTop4 := w2Sub 2 3 (by decide)
  set y0 : NonTop4 := ⟨lagW3 0, lagW3_ne_top4V 0⟩
  set y1 : NonTop4 := ⟨lagW3 1, lagW3_ne_top4V 1⟩
  have hne_w01_w02 : w01 ≠ w02 := by decide
  have hne_w02_w01 : w02 ≠ w01 := hne_w01_w02.symm
  have hne_w01_w03 : w01 ≠ w03 := by decide
  have hne_w03_w01 : w03 ≠ w01 := hne_w01_w03.symm
  have hne_w01_w12 : w01 ≠ w12 := by decide
  have hne_w12_w01 : w12 ≠ w01 := hne_w01_w12.symm
  have hne_w01_w13 : w01 ≠ w13 := by decide
  have hne_w13_w01 : w13 ≠ w01 := hne_w01_w13.symm
  have hne_w01_w23 : w01 ≠ w23 := by decide
  have hne_w23_w01 : w23 ≠ w01 := hne_w01_w23.symm
  have hne_w01_y0 : w01 ≠ y0 := by decide
  have hne_y0_w01 : y0 ≠ w01 := hne_w01_y0.symm
  have hne_w01_y1 : w01 ≠ y1 := by decide
  have hne_y1_w01 : y1 ≠ w01 := hne_w01_y1.symm
  have hne_w02_w03 : w02 ≠ w03 := by decide
  have hne_w03_w02 : w03 ≠ w02 := hne_w02_w03.symm
  have hne_w02_w12 : w02 ≠ w12 := by decide
  have hne_w12_w02 : w12 ≠ w02 := hne_w02_w12.symm
  have hne_w02_w13 : w02 ≠ w13 := by decide
  have hne_w13_w02 : w13 ≠ w02 := hne_w02_w13.symm
  have hne_w02_w23 : w02 ≠ w23 := by decide
  have hne_w23_w02 : w23 ≠ w02 := hne_w02_w23.symm
  have hne_w02_y0 : w02 ≠ y0 := by decide
  have hne_y0_w02 : y0 ≠ w02 := hne_w02_y0.symm
  have hne_w02_y1 : w02 ≠ y1 := by decide
  have hne_y1_w02 : y1 ≠ w02 := hne_w02_y1.symm
  have hne_w03_w12 : w03 ≠ w12 := by decide
  have hne_w12_w03 : w12 ≠ w03 := hne_w03_w12.symm
  have hne_w03_w13 : w03 ≠ w13 := by decide
  have hne_w13_w03 : w13 ≠ w03 := hne_w03_w13.symm
  have hne_w03_w23 : w03 ≠ w23 := by decide
  have hne_w23_w03 : w23 ≠ w03 := hne_w03_w23.symm
  have hne_w03_y0 : w03 ≠ y0 := by decide
  have hne_y0_w03 : y0 ≠ w03 := hne_w03_y0.symm
  have hne_w03_y1 : w03 ≠ y1 := by decide
  have hne_y1_w03 : y1 ≠ w03 := hne_w03_y1.symm
  have hne_w12_w13 : w12 ≠ w13 := by decide
  have hne_w13_w12 : w13 ≠ w12 := hne_w12_w13.symm
  have hne_w12_w23 : w12 ≠ w23 := by decide
  have hne_w23_w12 : w23 ≠ w12 := hne_w12_w23.symm
  have hne_w12_y0 : w12 ≠ y0 := by decide
  have hne_y0_w12 : y0 ≠ w12 := hne_w12_y0.symm
  have hne_w12_y1 : w12 ≠ y1 := by decide
  have hne_y1_w12 : y1 ≠ w12 := hne_w12_y1.symm
  have hne_w13_w23 : w13 ≠ w23 := by decide
  have hne_w23_w13 : w23 ≠ w13 := hne_w13_w23.symm
  have hne_w13_y0 : w13 ≠ y0 := by decide
  have hne_y0_w13 : y0 ≠ w13 := hne_w13_y0.symm
  have hne_w13_y1 : w13 ≠ y1 := by decide
  have hne_y1_w13 : y1 ≠ w13 := hne_w13_y1.symm
  have hne_w23_y0 : w23 ≠ y0 := by decide
  have hne_y0_w23 : y0 ≠ w23 := hne_w23_y0.symm
  have hne_w23_y1 : w23 ≠ y1 := by decide
  have hne_y1_w23 : y1 ≠ w23 := hne_w23_y1.symm
  have hne_y0_y1 : y0 ≠ y1 := by decide
  have hne_y1_y0 : y1 ≠ y0 := hne_y0_y1.symm
  -- Propagate `hW_N3` to `N₀ = {w12 = w13}`, `N₂ = {w01 = w03}`, `N₁ = {w02 = w03}`!
  have hW_N0 : WronskianZeroOnPair P w12 w13 ⟨lagW3 0, lagW3_ne_top4V 0⟩ :=
    wronskian_zero_propagate_pair h (p := 1) (q₁ := 2) (q₂ := 3) (r₁ := 0) (r₂ := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hA_N3 hW_N3
  have hW_N2 : WronskianZeroOnPair P w01 w03 ⟨lagW3 2, lagW3_ne_top4V 2⟩ :=
    wronskian_zero_propagate_pair h (p := 0) (q₁ := 1) (q₂ := 3) (r₁ := 2) (r₂ := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hA_N3 hW_N3
  have hW_N1 : WronskianZeroOnPair P w02 w03 ⟨lagW3 1, lagW3_ne_top4V 1⟩ :=
    wronskian_zero_propagate_pair h (p := 0) (q₁ := 2) (q₂ := 3) (r₁ := 1) (r₂ := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hA_N3 hW_N3
  -- Apply Claim I (`selfPair_ratio_only_dep_3vars`) to all 4 Component-1 hyperplanes!
  obtain ⟨A0, B0, hAB0_ne, hdeg0, heq0⟩ :=
    selfPair_ratio_only_dep_3vars h 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hW_N0
  obtain ⟨A3, B3, hAB3_ne, hdeg3, heq3⟩ :=
    selfPair_ratio_only_dep_3vars h 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hW_N3
  obtain ⟨A2, B2, hAB2_ne, hdeg2, heq2⟩ :=
    selfPair_ratio_only_dep_3vars h 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hW_N2
  obtain ⟨A1, B1, hAB1_ne, hdeg1, heq1⟩ :=
    selfPair_ratio_only_dep_3vars h 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hW_N1
  -- Helper: on `N₀ = {w12 = w13}`, `(topASub P, topBSub P)` CANNOT vanish on BOTH `N₀ ∩ N_i` and `N₀ ∩ N_j`
  -- for two distinct `i, j ∈ {1, 2, 3}` (by `eq_zero_of_deg_le_one_vanish_two_eqs` on `w01` or `w02`)!
  let Surv (u v : NonTop4) : Prop :=
    ∃ f : NonTop4 → K, f w12 = f w13 ∧ f u = f v ∧ (eval f (topASub P) ≠ 0 ∨ eval f (topBSub P) ≠ 0)
  have hAdeg : ∀ u : NonTop4, (topASub P).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (h.multiAffine w)) u
  have hBdeg : ∀ u : NonTop4, (topBSub P).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le h.multiAffine u
  have hnot_both_dead (u v w : NonTop4) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (hu12 : u ≠ w12) (hu13 : u ≠ w13) (hv13 : v ≠ w13) (hw13 : w ≠ w13) :
      Surv u v ∨ Surv u w := by
    by_contra hboth; dsimp only [Surv] at hboth; push Not at hboth
    have hkill (R : MvPolynomial NonTop4 K) (hRdeg : R.degreeOf u ≤ 1)
        (hR1 : ∀ f, f w12 = f w13 → f u = f v → eval f R = 0)
        (hR2 : ∀ f, f w12 = f w13 → f u = f w → eval f R = 0) :
        rename (pairCollapse4 w12 w13) R = 0 := by
      have hdeg_ren : (rename (pairCollapse4 w12 w13) R).degreeOf u ≤ 1 := by
        rw [R.as_sum, map_sum]
        refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd ↦ ?_)
        rw [rename_monomial, degreeOf_monomial_eq _ _ (mem_support_iff.mp hd)]
        have hsum : (Finsupp.mapDomain (pairCollapse4 w12 w13) d) u = d u := by
          rw [Finsupp.mapDomain, Finsupp.sum_apply]
          have hpre : ∀ x : NonTop4, pairCollapse4 w12 w13 x = u → x = u := by
            intro x hx; dsimp only [pairCollapse4] at hx
            split_ifs at hx with hx13
            · exact absurd hx.symm hu12
            · exact hx
          by_cases hdu : u ∈ d.support
          · rw [Finsupp.sum, Finset.sum_eq_single u]
            · simp [pairCollapse4, hu13]
            · intro x _ hxu
              simp only [Finsupp.single_apply, ite_eq_right_iff]
              intro heq; exact absurd (hpre x heq) hxu
            · intro hu'; exact absurd hdu hu'
          · rw [Finsupp.notMem_support_iff.mp hdu, Finsupp.sum]
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            simp only [Finsupp.single_apply, ite_eq_right_iff]
            intro heq; exact absurd (hpre x heq ▸ hx) hdu
        rw [hsum]; exact (monomial_le_degreeOf u hd).trans hRdeg
      refine eq_zero_of_deg_le_one_vanish_two_eqs hdeg_ren huv huw hvw (fun f hf ↦ ?_) (fun f hf ↦ ?_)
      · rw [eval_rename]; refine hR1 _ (by simp [pairCollapse4]) ?_
        simp [pairCollapse4, hu13, hv13, hf]
      · rw [eval_rename]; refine hR2 _ (by simp [pairCollapse4]) ?_
        simp [pairCollapse4, hu13, hw13, hf]
    have hA0_N0 := hkill (topASub P) (hAdeg u)
      (fun f h1 h2 ↦ (hboth.1 f h1 h2).1) (fun f h1 h2 ↦ (hboth.2 f h1 h2).1)
    have hB0_N0 := hkill (topBSub P) (hBdeg u)
      (fun f h1 h2 ↦ (hboth.1 f h1 h2).2) (fun f h1 h2 ↦ (hboth.2 f h1 h2).2)
    rcases not_topABSub_both_zero_on_pair h (u₁ := w12) (u₂ := w13) (by decide) with hA | hB
    · exact hA hA0_N0
    · exact hB hB0_N0
  -- Helper: if `B * R_A = A * R_B` on `N₀` and `B * R'_A = A * R'_B` on `{u = v}` (disjoint from `{w12, w13}`),
  -- AND `Surv u v`, then `B0 * R'_A = A0 * R'_B` on `{f w12 = f w13 ∧ f u = f v}`!
  have hratio_eq_on_inter (u v : NonTop4) (A' B' : MvPolynomial NonTop4 K)
      (hdisj_uv : u ≠ w12 ∧ u ≠ w13 ∧ v ≠ w12 ∧ v ≠ w13)
      (heq' : ∀ f, f u = f v → eval f (topBSub P) * eval f A' = eval f (topASub P) * eval f B')
      (hsurv : Surv u v) :
      ∀ f : NonTop4 → K, f w12 = f w13 → f u = f v →
        eval f B0 * eval f A' = eval f A0 * eval f B' := by
    let coll2 : NonTop4 → NonTop4 := pairCollapse4 u v ∘ pairCollapse4 w12 w13
    have hcoll_eq (f : NonTop4 → K) : (f ∘ coll2) w12 = (f ∘ coll2) w13 ∧ (f ∘ coll2) u = (f ∘ coll2) v := by
      refine ⟨?_, ?_⟩
      · dsimp only [Function.comp_apply, coll2, pairCollapse4]
        simp [hdisj_uv.2.2.1.symm, hdisj_uv.2.2.2.symm]
      · dsimp only [Function.comp_apply, coll2, pairCollapse4]
        simp [hdisj_uv.2.1, hdisj_uv.2.2.2]
    have hcoll_id (f : NonTop4 → K) (h1 : f w12 = f w13) (h2 : f u = f v) : f ∘ coll2 = f := by
      funext x; dsimp only [Function.comp_apply, coll2, pairCollapse4]
      by_cases hx13 : x = w13
      · subst hx13; rw [ite_eq_left rfl, ite_eq_right hdisj_uv.2.2.1.symm, h1]
      · rw [ite_eq_right hx13]; by_cases hxv : x = v
        · subst hxv; rw [ite_eq_left rfl, h2]
        · rw [ite_eq_right hxv]
    rcases hsurv with ⟨f₀, hf0_1, hf0_2, hAB_f0⟩
    have hD0 : rename coll2 (B0 * A' - A0 * B') = 0 := by
      rcases hAB_f0 with hA_f0 | hB_f0
      · have hne : rename coll2 (topASub P) ≠ 0 := fun h0 ↦ hA_f0 (by
          have := congrArg (MvPolynomial.eval f₀) h0
          rwa [map_zero, eval_rename, hcoll_id f₀ hf0_1 hf0_2] at this)
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hne fun f hf ↦ ?_
        rw [eval_rename] at hf
        have h1 := heq0 (f ∘ coll2) (hcoll_eq f).1
        have h2 := heq' (f ∘ coll2) (hcoll_eq f).2
        rw [eval_rename, map_sub, map_mul, map_mul]
        have hmul : eval (f ∘ coll2) (topASub P) *
            (eval (f ∘ coll2) B0 * eval (f ∘ coll2) A' - eval (f ∘ coll2) A0 * eval (f ∘ coll2) B') = 0 := by
          linear_combination eval (f ∘ coll2) A0 * h2 - eval (f ∘ coll2) A' * h1
        exact (mul_eq_zero.mp hmul).resolve_left hf
      · have hne : rename coll2 (topBSub P) ≠ 0 := fun h0 ↦ hB_f0 (by
          have := congrArg (MvPolynomial.eval f₀) h0
          rwa [map_zero, eval_rename, hcoll_id f₀ hf0_1 hf0_2] at this)
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hne fun f hf ↦ ?_
        rw [eval_rename] at hf
        have h1 := heq0 (f ∘ coll2) (hcoll_eq f).1
        have h2 := heq' (f ∘ coll2) (hcoll_eq f).2
        rw [eval_rename, map_sub, map_mul, map_mul]
        have hmul : eval (f ∘ coll2) (topBSub P) *
            (eval (f ∘ coll2) B0 * eval (f ∘ coll2) A' - eval (f ∘ coll2) A0 * eval (f ∘ coll2) B') = 0 := by
          linear_combination eval (f ∘ coll2) B0 * h2 - eval (f ∘ coll2) B' * h1
        exact (mul_eq_zero.mp hmul).resolve_left hf
    intro f hf1 hf2
    have hev := congrArg (MvPolynomial.eval f) hD0
    rw [map_zero, eval_rename, hcoll_id f hf1 hf2, map_sub, map_mul, map_mul] at hev
    exact sub_eq_zero.mp hev
  -- Helper: if `(c_A, c_B) ≠ (0, 0)` are CONSTANTS such that `B * c_A = A * c_B` on two pairs `{u = v}` and `{u = w}`,
  -- then `B * C c_A - A * C c_B = 0` on ALL of `K^15` -> contradicts `wronskianSub_ne_zero`!
  have hkill_const_ratio (u v w : NonTop4) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (cA cB : K) (hc : cA ≠ 0 ∨ cB ≠ 0)
      (h1 : ∀ f, f u = f v → eval f (topBSub P) * cA = eval f (topASub P) * cB)
      (h2 : ∀ f, f u = f w → eval f (topBSub P) * cA = eval f (topASub P) * cB) :
      False := by
    let F : MvPolynomial NonTop4 K := topBSub P * C cA - topASub P * C cB
    have hFdeg : F.degreeOf u ≤ 1 := by
      refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
      · exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, add_zero]; exact hBdeg u)
      · exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, add_zero]; exact hAdeg u)
    have hF0 : F = 0 := eq_zero_of_deg_le_one_vanish_two_eqs hFdeg huv huw hvw
      (fun f hf ↦ by dsimp only [F]; rw [map_sub, map_mul, map_mul, eval_C, eval_C]; exact sub_eq_zero.mpr (h1 f hf))
      (fun f hf ↦ by dsimp only [F]; rw [map_sub, map_mul, map_mul, eval_C, eval_C]; exact sub_eq_zero.mpr (h2 f hf))
    have hW0 : wronskianSub P y0 = 0 := by
      have hpd := congrArg (pderiv y0) hF0
      dsimp only [F] at hpd
      rw [map_zero, map_sub, Derivation.leibniz, Derivation.leibniz, pderiv_C, pderiv_C,
        smul_zero, smul_zero, zero_add, zero_add, smul_eq_mul, smul_eq_mul] at hpd
      rcases hc with hcA | hcB
      · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun f _ ↦ ?_
        have hev1 := congrArg (MvPolynomial.eval f) hF0
        have hev2 := congrArg (MvPolynomial.eval f) hpd
        dsimp only [F] at hev1
        rw [map_zero, map_sub, map_mul, map_mul, eval_C, eval_C] at hev1
        rw [map_zero, map_sub, map_mul, map_mul, eval_C, eval_C] at hev2
        rw [wronskianSub, map_sub, map_mul, map_mul]
        have hmul : cA * (eval f (pderiv y0 (topASub P)) * eval f (topBSub P) -
            eval f (topASub P) * eval f (pderiv y0 (topBSub P))) = 0 := by
          linear_combination eval f (pderiv y0 (topASub P)) * hev1 - eval f (topASub P) * hev2
        exact (mul_eq_zero.mp hmul).resolve_left hcA
      · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun f _ ↦ ?_
        have hev1 := congrArg (MvPolynomial.eval f) hF0
        have hev2 := congrArg (MvPolynomial.eval f) hpd
        dsimp only [F] at hev1
        rw [map_zero, map_sub, map_mul, map_mul, eval_C, eval_C] at hev1
        rw [map_zero, map_sub, map_mul, map_mul, eval_C, eval_C] at hev2
        rw [wronskianSub, map_sub, map_mul, map_mul]
        have hmul : cB * (eval f (pderiv y0 (topASub P)) * eval f (topBSub P) -
            eval f (topASub P) * eval f (pderiv y0 (topBSub P))) = 0 := by
          linear_combination eval f (pderiv y0 (topBSub P)) * hev1 - eval f (topBSub P) * hev2
        exact (mul_eq_zero.mp hmul).resolve_left hcB
    exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine y0 hW0
  -- Helper: if `∀ f, f u = f v → B(f)*A'(f) = A(f)*B'(f)` AND `A' ≠ 0 ∨ B' ≠ 0` AND
  -- `∀ f, B'(f)*cA = A'(f)*cB` with `(cA, cB) ≠ (0, 0)`, then `∀ f, f u = f v → B(f)*cA = A(f)*cB`!
  -- Wait: careful when `A' = B' = 0` on a proper Zariski closed subset of `{u = v}`: since `A' ≠ 0 ∨ B' ≠ 0`
  -- on `{u = v}` (specifically when `v ∉ vars A' ∪ vars B'`!), `rename (pairCollapse4 u v) A' ≠ 0 ∨ ...`!
  have htransfer_const (u v : NonTop4) (A' B' : MvPolynomial NonTop4 K)
      (hAB'_pair : rename (pairCollapse4 u v) A' ≠ 0 ∨ rename (pairCollapse4 u v) B' ≠ 0)
      (heq' : ∀ f, f u = f v → eval f (topBSub P) * eval f A' = eval f (topASub P) * eval f B')
      (cA cB : K)
      (hconst : ∀ f, f u = f v → eval f B' * cA = eval f A' * cB) :
      ∀ f, f u = f v → eval f (topBSub P) * cA = eval f (topASub P) * cB := by
    have hD0 : rename (pairCollapse4 u v) (topBSub P * C cA - topASub P * C cB) = 0 := by
      rcases hAB'_pair with hA' | hB'
      · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hA' fun f hf ↦ ?_
        rw [eval_rename] at hf
        have hfp : (f ∘ pairCollapse4 u v) u = (f ∘ pairCollapse4 u v) v := by simp [pairCollapse4]
        have h1 := heq' (f ∘ pairCollapse4 u v) hfp
        have h2 := hconst (f ∘ pairCollapse4 u v) hfp
        rw [eval_rename, map_sub, map_mul, map_mul, eval_C, eval_C]
        have hmul : eval (f ∘ pairCollapse4 u v) A' *
            (eval (f ∘ pairCollapse4 u v) (topBSub P) * cA - eval (f ∘ pairCollapse4 u v) (topASub P) * cB) = 0 := by
          linear_combination cA * h1 + eval (f ∘ pairCollapse4 u v) (topASub P) * h2
        exact (mul_eq_zero.mp hmul).resolve_left hf
      · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hB' fun f hf ↦ ?_
        rw [eval_rename] at hf
        have hfp : (f ∘ pairCollapse4 u v) u = (f ∘ pairCollapse4 u v) v := by simp [pairCollapse4]
        have h1 := heq' (f ∘ pairCollapse4 u v) hfp
        have h2 := hconst (f ∘ pairCollapse4 u v) hfp
        rw [eval_rename, map_sub, map_mul, map_mul, eval_C, eval_C]
        have hmul : eval (f ∘ pairCollapse4 u v) B' *
            (eval (f ∘ pairCollapse4 u v) (topBSub P) * cA - eval (f ∘ pairCollapse4 u v) (topASub P) * cB) = 0 := by
          linear_combination cB * h1 + eval (f ∘ pairCollapse4 u v) (topBSub P) * h2
        exact (mul_eq_zero.mp hmul).resolve_left hf
    intro f hfv
    have hcomp : f ∘ pairCollapse4 u v = f := by
      funext x; dsimp only [Function.comp_apply, pairCollapse4]; split_ifs with hx
      · subst hx; exact hfv
      · rfl
    have hev := congrArg (MvPolynomial.eval f) hD0
    rw [map_zero, eval_rename, hcomp, map_sub, map_mul, map_mul, eval_C, eval_C] at hev
    exact sub_eq_zero.mp hev
  -- Notice `A3, B3` don't depend on `w02`, `A2, B2` don't depend on `w03`, `A1, B1` don't depend on `w03`,
  -- so `rename (pairCollapse4 u v)` is injective on them!
  have hAB3_pair : rename (pairCollapse4 w01 w02) A3 ≠ 0 ∨ rename (pairCollapse4 w01 w02) B3 ≠ 0 := by
    have hren (R : MvPolynomial NonTop4 K) (hR : R.degreeOf w02 = 0) : rename (pairCollapse4 w01 w02) R = R := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun f _ ↦ ?_)
      rw [map_sub, eval_rename]; refine sub_eq_zero.mpr (eval_eq_of_eq_on_vars_b3 R _ _ fun v hv ↦ ?_)
      have hne : v ≠ w02 := fun heq ↦ (mem_vars_iff_degreeOf_ne_zero.mp (heq ▸ hv)) hR
      simp [pairCollapse4, hne]
    have h3 : w02 ∉ ({w01, w12, y0} : Finset NonTop4) := by decide
    rcases hAB3_ne with hA | hB
    · exact Or.inl (by rw [hren A3 (hdeg3 w02 h3).1]; exact hA)
    · exact Or.inr (by rw [hren B3 (hdeg3 w02 h3).2]; exact hB)
  have hAB2_pair : rename (pairCollapse4 w01 w03) A2 ≠ 0 ∨ rename (pairCollapse4 w01 w03) B2 ≠ 0 := by
    have hren (R : MvPolynomial NonTop4 K) (hR : R.degreeOf w03 = 0) : rename (pairCollapse4 w01 w03) R = R := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun f _ ↦ ?_)
      rw [map_sub, eval_rename]; refine sub_eq_zero.mpr (eval_eq_of_eq_on_vars_b3 R _ _ fun v hv ↦ ?_)
      have hne : v ≠ w03 := fun heq ↦ (mem_vars_iff_degreeOf_ne_zero.mp (heq ▸ hv)) hR
      simp [pairCollapse4, hne]
    have h2 : w03 ∉ ({w01, w13, y0} : Finset NonTop4) := by decide
    rcases hAB2_ne with hA | hB
    · exact Or.inl (by rw [hren A2 (hdeg2 w03 h2).1]; exact hA)
    · exact Or.inr (by rw [hren B2 (hdeg2 w03 h2).2]; exact hB)
  have hAB1_pair : rename (pairCollapse4 w02 w03) A1 ≠ 0 ∨ rename (pairCollapse4 w02 w03) B1 ≠ 0 := by
    have hren (R : MvPolynomial NonTop4 K) (hR : R.degreeOf w03 = 0) : rename (pairCollapse4 w02 w03) R = R := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun f _ ↦ ?_)
      rw [map_sub, eval_rename]; refine sub_eq_zero.mpr (eval_eq_of_eq_on_vars_b3 R _ _ fun v hv ↦ ?_)
      have hne : v ≠ w03 := fun heq ↦ (mem_vars_iff_degreeOf_ne_zero.mp (heq ▸ hv)) hR
      simp [pairCollapse4, hne]
    have h1 : w03 ∉ ({w02, w23, y0} : Finset NonTop4) := by decide
    rcases hAB1_ne with hA | hB
    · exact Or.inl (by rw [hren A1 (hdeg1 w03 h1).1]; exact hA)
    · exact Or.inr (by rw [hren B1 (hdeg1 w03 h1).2]; exact hB)
  -- Pick witness points `g0, g1, g2, g3` where `(A_k, B_k) ≠ (0, 0)`!
  have hex_pt (R₁ R₂ : MvPolynomial NonTop4 K) (hR : R₁ ≠ 0 ∨ R₂ ≠ 0) :
      ∃ g : NonTop4 → K, eval g R₁ ≠ 0 ∨ eval g R₂ ≠ 0 := by
    rcases hR with h1 | h2
    · obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr h1; exact ⟨g, Or.inl hg⟩
    · obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr h2; exact ⟨g, Or.inr hg⟩
  obtain ⟨g0, hg0⟩ := hex_pt A0 B0 hAB0_ne
  obtain ⟨g1, hg1⟩ := hex_pt A1 B1 hAB1_ne
  obtain ⟨g2, hg2⟩ := hex_pt A2 B2 hAB2_ne
  obtain ⟨g3, hg3⟩ := hex_pt A3 B3 hAB3_ne
  -- Case split on `Surv w02 w03`!
  by_cases hS1 : Surv w02 w03
  · -- `N₁` survives! By `hnot_both_dead`, AT LEAST ONE of `N₃` (`Surv w01 w02`) or `N₂` (`Surv w01 w03`) survives!
    have h01_eq := hratio_eq_on_inter w02 w03 A1 B1 (by decide) heq1 hS1
    rcases hnot_both_dead w01 w02 w03 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) with hS3 | hS2
    · -- Case A: BOTH `N₁` and `N₃` survive!
      have h03_eq := hratio_eq_on_inter w01 w02 A3 B3 (by decide) heq3 hS3
      -- Fix `(w12, w23, y1) = g0` to get constant `(cA, cB) = (eval g0 A0, eval g0 B0) ≠ (0, 0)`!
      -- Wait: `g0` fixes `w12 = g0 w12` AND `w23 = g0 w23`, so on `N₀ ∩ N₃` we first eliminate `w23, y1`,
      -- and on `N₀ ∩ N₁` we eliminate `w12, y1`, giving `B0/A0 = eval g0 B0 / eval g0 A0` CONSTANT!
      let cA : K := eval g0 A0
      let cB : K := eval g0 B0
      -- First: for any `f`, `eval f B3 * cA = eval f A3 * cB` (by comparing via `g1` at `w23 = g0 w23`!):
      have hA0_dep_w12 (f : NonTop4 → K) :
          eval f B0 * eval (update g3 w12 (f w12)) A3 = eval f A0 * eval (update g3 w12 (f w12)) B3 := by
        let f' : NonTop4 → K := fun x ↦
          if x = w12 ∨ x = w13 then f w12
          else if x = w23 then f w23
          else if x = y1 then f y1
          else if x = w01 ∨ x = w02 then g3 w01
          else g3 y0
        have heq_f' := h03_eq f' (by simp [f'])
          (by simp [f', hne_w01_w12, hne_w01_w13, hne_w01_w23,
            hne_w01_y1, hne_w02_w12, hne_w02_w13,
            hne_w02_w23, hne_w02_y1])
        have h0_eqB : eval f' B0 = eval f B0 :=
          eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).2) fun v hv ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl <;> simp [f', hne_w23_w12, hne_w23_w13,
              hne_y1_w12, hne_y1_w13, hne_y1_w23]
        have h0_eqA : eval f' A0 = eval f A0 :=
          eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).1) fun v hv ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl <;> simp [f', hne_w23_w12, hne_w23_w13,
              hne_y1_w12, hne_y1_w13, hne_y1_w23]
        have h3_eqA : eval f' A3 = eval (update g3 w12 (f w12)) A3 :=
          eval_eq_of_eq_on_finset (S := {w01, w12, y0}) (fun v hv ↦ (hdeg3 v hv).1) fun v hv ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl <;> simp [f', hne_w01_w12, hne_w01_w13,
              hne_w01_w23, hne_w01_y1, hne_y0_w12, hne_y0_w13,
              hne_y0_w23, hne_y0_y1, hne_y0_w01, hne_y0_w02]
        have h3_eqB : eval f' B3 = eval (update g3 w12 (f w12)) B3 :=
          eval_eq_of_eq_on_finset (S := {w01, w12, y0}) (fun v hv ↦ (hdeg3 v hv).2) fun v hv ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl <;> simp [f', hne_w01_w12, hne_w01_w13,
              hne_w01_w23, hne_w01_y1, hne_y0_w12, hne_y0_w13,
              hne_y0_w23, hne_y0_y1, hne_y0_w01, hne_y0_w02]
        rwa [h0_eqA, h0_eqB, h3_eqA, h3_eqB] at heq_f'
      -- Now for any `t : K`, `eval (update g0 w23 t) B0 * cA = eval (update g0 w23 t) A0 * cB` (actually `eval f B0 * cA = eval f A0 * cB`!):
      have h0_const : ∀ f : NonTop4 → K, eval f B0 * cA = eval f A0 * cB := by
        -- Compare `(f w12, f w23, f y1)` to `(f w12, g0 w23, g0 y1)` (via `N₀ ∩ N₃`, fixing `w12`),
        -- then `(f w12, g0 w23, g0 y1)` to `(g0 w12, g0 w23, g0 y1)` (via `N₀ ∩ N₁`, fixing `w23`)!
        -- Wait: we need `(A3, B3)` nonzero at `w12 = f w12` and `(A1, B1)` nonzero at `w23 = g0 w23`!
        -- Use polynomial nonvanishing: `B0 * C cA - A0 * C cB = 0` on the Zariski-open locus where
        -- `A3(g3[w12:=X]) ≠ 0 ∨ B3(g3[w12:=X]) ≠ 0` AND `A1(g1[w23:=X]) ≠ 0 ∨ B1(g1[w23:=X]) ≠ 0`!
        let p3 : MvPolynomial NonTop4 K := aeval (fun x ↦ if x = w12 then X w12 else C (g3 x)) A3
        let q3 : MvPolynomial NonTop4 K := aeval (fun x ↦ if x = w12 then X w12 else C (g3 x)) B3
        have hpq3_ne : p3 ≠ 0 ∨ q3 ≠ 0 := by
          rcases hg3 with hA | hB
          · left; intro h0; have := congrArg (MvPolynomial.eval g3) h0
            rw [map_zero, eval_aeval_eq] at this
            exact hA ((congrArg (fun g ↦ MvPolynomial.eval g A3) (funext fun x ↦ by
              split_ifs with hx <;> simp [hx])).trans this)
          · right; intro h0; have := congrArg (MvPolynomial.eval g3) h0
            rw [map_zero, eval_aeval_eq] at this
            exact hB ((congrArg (fun g ↦ MvPolynomial.eval g B3) (funext fun x ↦ by
              split_ifs with hx <;> simp [hx])).trans this)
        -- Pick ONE `g0'` where `(eval g0' A0, eval g0' B0) ≠ (0, 0)` AND `(eval g0' p3, eval g0' q3) ≠ (0, 0)`
        -- Wait: even simpler! Show `B0 * C (eval g0' A0) = A0 * C (eval g0' B0)` for a generic `g0'`, then apply at `g0`!
        let p1 : MvPolynomial NonTop4 K := aeval (fun x ↦ if x = w23 then X w23 else C (g1 x)) A1
        let q1 : MvPolynomial NonTop4 K := aeval (fun x ↦ if x = w23 then X w23 else C (g1 x)) B1
        have hpq1_ne : p1 ≠ 0 ∨ q1 ≠ 0 := by
          rcases hg1 with hA | hB
          · left; intro h0; have := congrArg (MvPolynomial.eval g1) h0
            rw [map_zero, eval_aeval_eq] at this
            exact hA ((congrArg (fun g ↦ MvPolynomial.eval g A1) (funext fun x ↦ by
              split_ifs with hx <;> simp [hx])).trans this)
          · right; intro h0; have := congrArg (MvPolynomial.eval g1) h0
            rw [map_zero, eval_aeval_eq] at this
            exact hB ((congrArg (fun g ↦ MvPolynomial.eval g B1) (funext fun x ↦ by
              split_ifs with hx <;> simp [hx])).trans this)
        have h0_eq_p3q3 (f : NonTop4 → K) : eval f B0 * eval f p3 = eval f A0 * eval f q3 := by
          have hev3 (R : MvPolynomial NonTop4 K) :
              eval f (aeval (fun x ↦ if x = w12 then X w12 else C (g3 x)) R) = eval (update g3 w12 (f w12)) R := by
            rw [eval_aeval_eq]; refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun x ↦ ?_)
            by_cases hx : x = w12
            · subst hx; simp
            · simp [hx, update_of_ne hx]
          rw [hev3 A3, hev3 B3]; exact hA0_dep_w12 f
        have h0_eq_p1q1 (f : NonTop4 → K) : eval f B0 * eval f p1 = eval f A0 * eval f q1 := by
          have hev1 (R : MvPolynomial NonTop4 K) :
              eval f (aeval (fun x ↦ if x = w23 then X w23 else C (g1 x)) R) = eval (update g1 w23 (f w23)) R := by
            rw [eval_aeval_eq]; refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun x ↦ ?_)
            by_cases hx : x = w23
            · subst hx; simp
            · simp [hx, update_of_ne hx]
          rw [hev1 A1, hev1 B1]
          let f' : NonTop4 → K := fun x ↦
            if x = w12 ∨ x = w13 then f w12
            else if x = w23 then f w23
            else if x = y1 then f y1
            else if x = w02 ∨ x = w03 then g1 w02
            else g1 y0
          have heq_f' := h01_eq f' (by simp [f'])
            (by simp [f', hne_w02_w12, hne_w02_w13, hne_w02_w23,
              hne_w02_y1, hne_w03_w12, hne_w03_w13,
              hne_w03_w23, hne_w03_y1])
          have h0A : eval f' A0 = eval f A0 :=
            eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).1) fun v hv ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl <;> simp [f', hne_w23_w12, hne_w23_w13,
                hne_y1_w12, hne_y1_w13, hne_y1_w23]
          have h0B : eval f' B0 = eval f B0 :=
            eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).2) fun v hv ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl <;> simp [f', hne_w23_w12, hne_w23_w13,
                hne_y1_w12, hne_y1_w13, hne_y1_w23]
          have h1A : eval f' A1 = eval (update g1 w23 (f w23)) A1 :=
            eval_eq_of_eq_on_finset (S := {w02, w23, y0}) (fun v hv ↦ (hdeg1 v hv).1) fun v hv ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl <;> simp [f', hne_w02_w12, hne_w02_w13,
                hne_w02_w23, hne_w02_y1, hne_w23_w12, hne_w23_w13,
                hne_y0_w12, hne_y0_w13,
                hne_y0_w23, hne_y0_y1, hne_y0_w02, hne_y0_w03]
          have h1B : eval f' B1 = eval (update g1 w23 (f w23)) B1 :=
            eval_eq_of_eq_on_finset (S := {w02, w23, y0}) (fun v hv ↦ (hdeg1 v hv).2) fun v hv ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl <;> simp [f', hne_w02_w12, hne_w02_w13,
                hne_w02_w23, hne_w02_y1, hne_w23_w12, hne_w23_w13,
                hne_y0_w12, hne_y0_w13,
                hne_y0_w23, hne_y0_y1, hne_y0_w02, hne_y0_w03]
          rwa [h0A, h0B, h1A, h1B] at heq_f'
        -- Now `q3 * p1 = p3 * q1` identically (since `A0 ≠ 0 ∨ B0 ≠ 0`!), and `p3, q3` depend ONLY on `w12`,
        -- while `p1, q1` depend ONLY on `w23`!
        have hpq_cross : q3 * p1 = p3 * q1 := by
          refine sub_eq_zero.mp ?_
          rcases hAB0_ne with hA0 | hB0
          · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hA0 fun f hf ↦ ?_
            rw [map_sub, map_mul, map_mul]
            have hmul : eval f A0 * (eval f q3 * eval f p1 - eval f p3 * eval f q1) = 0 := by
              linear_combination -eval f p1 * h0_eq_p3q3 f + eval f p3 * h0_eq_p1q1 f
            exact (mul_eq_zero.mp hmul).resolve_left hf
          · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hB0 fun f hf ↦ ?_
            rw [map_sub, map_mul, map_mul]
            have hmul : eval f B0 * (eval f q3 * eval f p1 - eval f p3 * eval f q1) = 0 := by
              linear_combination eval f q3 * h0_eq_p1q1 f - eval f q1 * h0_eq_p3q3 f
            exact (mul_eq_zero.mp hmul).resolve_left hf
        obtain ⟨h1_pt, hh1_pt⟩ := hex_pt p1 q1 hpq1_ne
        let dA : K := eval h1_pt p1
        let dB : K := eval h1_pt q1
        have h3_c (f : NonTop4 → K) : eval f q3 * dA = eval f p3 * dB := by
          have hev := congrArg (MvPolynomial.eval (update h1_pt w12 (f w12))) hpq_cross
          rw [map_mul, map_mul] at hev
          have hp1_eq : eval (update h1_pt w12 (f w12)) p1 = dA := by
            dsimp only [p1, dA]; rw [eval_aeval_eq, eval_aeval_eq]
            refine congrArg (fun g ↦ MvPolynomial.eval g A1) (funext fun x ↦ ?_)
            by_cases hx : x = w23
            · subst hx; simp [update_of_ne (hne_w23_w12)]
            · simp [hx]
          have hq1_eq : eval (update h1_pt w12 (f w12)) q1 = dB := by
            dsimp only [q1, dB]; rw [eval_aeval_eq, eval_aeval_eq]
            refine congrArg (fun g ↦ MvPolynomial.eval g B1) (funext fun x ↦ ?_)
            by_cases hx : x = w23
            · subst hx; simp [update_of_ne (hne_w23_w12)]
            · simp [hx]
          have hp3_eq : eval (update h1_pt w12 (f w12)) p3 = eval f p3 := by
            dsimp only [p3]; rw [eval_aeval_eq, eval_aeval_eq]
            refine congrArg (fun g ↦ MvPolynomial.eval g A3) (funext fun x ↦ ?_)
            by_cases hx : x = w12
            · subst hx; simp
            · simp [hx]
          have hq3_eq : eval (update h1_pt w12 (f w12)) q3 = eval f q3 := by
            dsimp only [q3]; rw [eval_aeval_eq, eval_aeval_eq]
            refine congrArg (fun g ↦ MvPolynomial.eval g B3) (funext fun x ↦ ?_)
            by_cases hx : x = w12
            · subst hx; simp
            · simp [hx]
          rwa [hp1_eq, hq1_eq, hp3_eq, hq3_eq] at hev
        have h0_d (f : NonTop4 → K) : eval f B0 * dA = eval f A0 * dB := by
          have hD0 : B0 * C dA - A0 * C dB = 0 := by
            rcases hpq3_ne with hp3 | hq3
            · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hp3 fun f' hf' ↦ ?_
              rw [map_sub, map_mul, map_mul, eval_C, eval_C]
              have hmul : eval f' p3 * (eval f' B0 * dA - eval f' A0 * dB) = 0 := by
                linear_combination dA * h0_eq_p3q3 f' + eval f' A0 * h3_c f'
              exact (mul_eq_zero.mp hmul).resolve_left hf'
            · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hq3 fun f' hf' ↦ ?_
              rw [map_sub, map_mul, map_mul, eval_C, eval_C]
              have hmul : eval f' q3 * (eval f' B0 * dA - eval f' A0 * dB) = 0 := by
                linear_combination dB * h0_eq_p3q3 f' + eval f' B0 * h3_c f'
              exact (mul_eq_zero.mp hmul).resolve_left hf'
          have := congrArg (MvPolynomial.eval f) hD0
          rw [map_zero, map_sub, map_mul, map_mul, eval_C, eval_C] at this
          exact sub_eq_zero.mp this
        intro f
        have h1 := h0_d f
        have h2 := h0_d g0
        rcases hh1_pt with hdA | hdB
        · have hmul : dA * (eval f B0 * cA - eval f A0 * cB) = 0 := by
            linear_combination cA * h1 - eval f A0 * h2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hdA)
        · have hmul : dB * (eval f B0 * cA - eval f A0 * cB) = 0 := by
            linear_combination cB * h1 - eval f B0 * h2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hdB)
      -- Transfer constant `(cA, cB)` to `N₃ = {w01 = w02}` and `N₁ = {w02 = w03}`!
      have h3_const (f : NonTop4 → K) (hf : f w01 = f w02) : eval f B3 * cA = eval f A3 * cB := by
        let f' : NonTop4 → K := fun x ↦
          if x = w12 ∨ x = w13 then f w12
          else if x = w23 then g0 w23
          else if x = y1 then g0 y1
          else if x = w01 ∨ x = w02 then f w01
          else f y0
        have heq_f' := h03_eq f' (by simp [f'])
          (by simp [f', hne_w01_w12, hne_w01_w13, hne_w01_w23,
            hne_w01_y1, hne_w02_w12, hne_w02_w13,
            hne_w02_w23, hne_w02_y1])
        have h0_c := h0_const f'
        have h3A : eval f' A3 = eval f A3 :=
          eval_eq_of_eq_on_finset (S := {w01, w12, y0}) (fun v hv ↦ (hdeg3 v hv).1) fun v hv ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl <;> simp [f', hne_w01_w12, hne_w01_w13,
              hne_w01_w23, hne_w01_y1, hne_y0_w12, hne_y0_w13,
              hne_y0_w23, hne_y0_y1, hne_y0_w01, hne_y0_w02]
        have h3B : eval f' B3 = eval f B3 :=
          eval_eq_of_eq_on_finset (S := {w01, w12, y0}) (fun v hv ↦ (hdeg3 v hv).2) fun v hv ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl <;> simp [f', hne_w01_w12, hne_w01_w13,
              hne_w01_w23, hne_w01_y1, hne_y0_w12, hne_y0_w13,
              hne_y0_w23, hne_y0_y1, hne_y0_w01, hne_y0_w02]
        -- Even cleaner: vary `g0` on `w23, y1` via `A0 ≠ 0 ∨ B0 ≠ 0`! Actually just prove polynomial `B3 * C cA - A3 * C cB = 0`!
        have hD3 : B3 * C cA - A3 * C cB = 0 := by
          rcases hAB0_ne with hA0 | hB0
          · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hA0 fun q hq ↦ ?_
            let q' : NonTop4 → K := fun x ↦ if x = w13 then q w12 else if x = w02 then q w01 else q x
            have h0A : eval q' A0 = eval q A0 :=
              eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).1) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w12_w13, hne_w12_w02,
                  hne_w23_w13, hne_w23_w02, hne_y1_w13, hne_y1_w02]
            have h0B : eval q' B0 = eval q B0 :=
              eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).2) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w12_w13, hne_w12_w02,
                  hne_w23_w13, hne_w23_w02, hne_y1_w13, hne_y1_w02]
            have h3A' : eval q' A3 = eval q A3 :=
              eval_eq_of_eq_on_finset (S := {w01, w12, y0}) (fun v hv ↦ (hdeg3 v hv).1) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w01_w13, hne_w01_w02,
                  hne_w12_w13, hne_w12_w02, hne_y0_w13, hne_y0_w02]
            have h3B' : eval q' B3 = eval q B3 :=
              eval_eq_of_eq_on_finset (S := {w01, w12, y0}) (fun v hv ↦ (hdeg3 v hv).2) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w01_w13, hne_w01_w02,
                  hne_w12_w13, hne_w12_w02, hne_y0_w13, hne_y0_w02]
            have hcr := h03_eq q' (by simp [q', hne_w12_w13, hne_w12_w02])
              (by simp [q', hne_w01_w13, hne_w01_w02, hne_w02_w13])
            rw [h0A, h0B, h3A', h3B'] at hcr
            have hc := h0_const q
            rw [map_sub, map_mul, map_mul, eval_C, eval_C]
            have hmul : eval q A0 * (eval q B3 * cA - eval q A3 * cB) = 0 := by
              linear_combination -cA * hcr + eval q A3 * hc
            exact (mul_eq_zero.mp hmul).resolve_left hq
          · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hB0 fun q hq ↦ ?_
            let q' : NonTop4 → K := fun x ↦ if x = w13 then q w12 else if x = w02 then q w01 else q x
            have h0A : eval q' A0 = eval q A0 :=
              eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).1) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w12_w13, hne_w12_w02,
                  hne_w23_w13, hne_w23_w02, hne_y1_w13, hne_y1_w02]
            have h0B : eval q' B0 = eval q B0 :=
              eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).2) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w12_w13, hne_w12_w02,
                  hne_w23_w13, hne_w23_w02, hne_y1_w13, hne_y1_w02]
            have h3A' : eval q' A3 = eval q A3 :=
              eval_eq_of_eq_on_finset (S := {w01, w12, y0}) (fun v hv ↦ (hdeg3 v hv).1) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w01_w13, hne_w01_w02,
                  hne_w12_w13, hne_w12_w02, hne_y0_w13, hne_y0_w02]
            have h3B' : eval q' B3 = eval q B3 :=
              eval_eq_of_eq_on_finset (S := {w01, w12, y0}) (fun v hv ↦ (hdeg3 v hv).2) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w01_w13, hne_w01_w02,
                  hne_w12_w13, hne_w12_w02, hne_y0_w13, hne_y0_w02]
            have hcr := h03_eq q' (by simp [q', hne_w12_w13, hne_w12_w02])
              (by simp [q', hne_w01_w13, hne_w01_w02, hne_w02_w13])
            rw [h0A, h0B, h3A', h3B'] at hcr
            have hc := h0_const q
            rw [map_sub, map_mul, map_mul, eval_C, eval_C]
            have hmul : eval q B0 * (eval q B3 * cA - eval q A3 * cB) = 0 := by
              linear_combination -cB * hcr + eval q B3 * hc
            exact (mul_eq_zero.mp hmul).resolve_left hq
        have := congrArg (MvPolynomial.eval f) hD3
        rw [map_zero, map_sub, map_mul, map_mul, eval_C, eval_C] at this
        exact sub_eq_zero.mp this
      have h1_const (f : NonTop4 → K) (hf : f w02 = f w03) : eval f B1 * cA = eval f A1 * cB := by
        have hD1 : B1 * C cA - A1 * C cB = 0 := by
          rcases hAB0_ne with hA0 | hB0
          · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hA0 fun q hq ↦ ?_
            let q' : NonTop4 → K := fun x ↦ if x = w13 then q w12 else if x = w03 then q w02 else q x
            have h0A : eval q' A0 = eval q A0 :=
              eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).1) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w12_w13, hne_w12_w03,
                  hne_w23_w13, hne_w23_w03, hne_y1_w13, hne_y1_w03]
            have h0B : eval q' B0 = eval q B0 :=
              eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).2) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w12_w13, hne_w12_w03,
                  hne_w23_w13, hne_w23_w03, hne_y1_w13, hne_y1_w03]
            have h1A' : eval q' A1 = eval q A1 :=
              eval_eq_of_eq_on_finset (S := {w02, w23, y0}) (fun v hv ↦ (hdeg1 v hv).1) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w02_w13, hne_w02_w03,
                  hne_w23_w13, hne_w23_w03, hne_y0_w13, hne_y0_w03]
            have h1B' : eval q' B1 = eval q B1 :=
              eval_eq_of_eq_on_finset (S := {w02, w23, y0}) (fun v hv ↦ (hdeg1 v hv).2) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w02_w13, hne_w02_w03,
                  hne_w23_w13, hne_w23_w03, hne_y0_w13, hne_y0_w03]
            have hcr := h01_eq q' (by simp [q', hne_w12_w13, hne_w12_w03])
              (by simp [q', hne_w02_w13, hne_w02_w03, hne_w03_w13])
            rw [h0A, h0B, h1A', h1B'] at hcr
            have hc := h0_const q
            rw [map_sub, map_mul, map_mul, eval_C, eval_C]
            have hmul : eval q A0 * (eval q B1 * cA - eval q A1 * cB) = 0 := by
              linear_combination -cA * hcr + eval q A1 * hc
            exact (mul_eq_zero.mp hmul).resolve_left hq
          · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hB0 fun q hq ↦ ?_
            let q' : NonTop4 → K := fun x ↦ if x = w13 then q w12 else if x = w03 then q w02 else q x
            have h0A : eval q' A0 = eval q A0 :=
              eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).1) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w12_w13, hne_w12_w03,
                  hne_w23_w13, hne_w23_w03, hne_y1_w13, hne_y1_w03]
            have h0B : eval q' B0 = eval q B0 :=
              eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).2) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w12_w13, hne_w12_w03,
                  hne_w23_w13, hne_w23_w03, hne_y1_w13, hne_y1_w03]
            have h1A' : eval q' A1 = eval q A1 :=
              eval_eq_of_eq_on_finset (S := {w02, w23, y0}) (fun v hv ↦ (hdeg1 v hv).1) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w02_w13, hne_w02_w03,
                  hne_w23_w13, hne_w23_w03, hne_y0_w13, hne_y0_w03]
            have h1B' : eval q' B1 = eval q B1 :=
              eval_eq_of_eq_on_finset (S := {w02, w23, y0}) (fun v hv ↦ (hdeg1 v hv).2) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w02_w13, hne_w02_w03,
                  hne_w23_w13, hne_w23_w03, hne_y0_w13, hne_y0_w03]
            have hcr := h01_eq q' (by simp [q', hne_w12_w13, hne_w12_w03])
              (by simp [q', hne_w02_w13, hne_w02_w03, hne_w03_w13])
            rw [h0A, h0B, h1A', h1B'] at hcr
            have hc := h0_const q
            rw [map_sub, map_mul, map_mul, eval_C, eval_C]
            have hmul : eval q B0 * (eval q B1 * cA - eval q A1 * cB) = 0 := by
              linear_combination -cB * hcr + eval q B1 * hc
            exact (mul_eq_zero.mp hmul).resolve_left hq
        have := congrArg (MvPolynomial.eval f) hD1
        rw [map_zero, map_sub, map_mul, map_mul, eval_C, eval_C] at this
        exact sub_eq_zero.mp this
      exact hkill_const_ratio w02 w01 w03 (by decide) (by decide) (by decide) cA cB hg0
        (fun f hf ↦ htransfer_const w01 w02 A3 B3 hAB3_pair heq3 cA cB h3_const f hf.symm)
        (htransfer_const w02 w03 A1 B1 hAB1_pair heq1 cA cB h1_const)
    · -- Case B: BOTH `N₁` and `N₂` survive!
      have h02_eq := hratio_eq_on_inter w01 w03 A2 B2 (by decide) heq2 hS2
      let cA : K := eval g0 A0
      let cB : K := eval g0 B0
      have h0_const : ∀ f : NonTop4 → K, eval f B0 * cA = eval f A0 * cB := by
        let p2 : MvPolynomial NonTop4 K := aeval (fun x ↦ if x = w13 then X w12 else C (g2 x)) A2
        let q2 : MvPolynomial NonTop4 K := aeval (fun x ↦ if x = w13 then X w12 else C (g2 x)) B2
        have hpq2_ne : p2 ≠ 0 ∨ q2 ≠ 0 := by
          rcases hg2 with hA | hB
          · left; intro h0; have := congrArg (MvPolynomial.eval (update g2 w12 (g2 w13))) h0
            rw [map_zero, eval_aeval_eq] at this
            exact hA ((congrArg (fun g ↦ MvPolynomial.eval g A2) (funext fun x ↦ by
              split_ifs with hx <;> simp [hx])).trans this)
          · right; intro h0; have := congrArg (MvPolynomial.eval (update g2 w12 (g2 w13))) h0
            rw [map_zero, eval_aeval_eq] at this
            exact hB ((congrArg (fun g ↦ MvPolynomial.eval g B2) (funext fun x ↦ by
              split_ifs with hx <;> simp [hx])).trans this)
        let p1 : MvPolynomial NonTop4 K := aeval (fun x ↦ if x = w23 then X w23 else C (g1 x)) A1
        let q1 : MvPolynomial NonTop4 K := aeval (fun x ↦ if x = w23 then X w23 else C (g1 x)) B1
        have hpq1_ne : p1 ≠ 0 ∨ q1 ≠ 0 := by
          rcases hg1 with hA | hB
          · left; intro h0; have := congrArg (MvPolynomial.eval g1) h0
            rw [map_zero, eval_aeval_eq] at this
            exact hA ((congrArg (fun g ↦ MvPolynomial.eval g A1) (funext fun x ↦ by
              split_ifs with hx <;> simp [hx])).trans this)
          · right; intro h0; have := congrArg (MvPolynomial.eval g1) h0
            rw [map_zero, eval_aeval_eq] at this
            exact hB ((congrArg (fun g ↦ MvPolynomial.eval g B1) (funext fun x ↦ by
              split_ifs with hx <;> simp [hx])).trans this)
        have h0_eq_p2q2 (f : NonTop4 → K) : eval f B0 * eval f p2 = eval f A0 * eval f q2 := by
          have hev2 (R : MvPolynomial NonTop4 K) :
              eval f (aeval (fun x ↦ if x = w13 then X w12 else C (g2 x)) R) = eval (update g2 w13 (f w12)) R := by
            rw [eval_aeval_eq]; refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun x ↦ ?_)
            by_cases hx : x = w13
            · subst hx; simp
            · simp [hx, update_of_ne hx]
          rw [hev2 A2, hev2 B2]
          let f' : NonTop4 → K := fun x ↦
            if x = w12 ∨ x = w13 then f w12
            else if x = w23 then f w23
            else if x = y1 then f y1
            else if x = w01 ∨ x = w03 then g2 w01
            else g2 y0
          have heq_f' := h02_eq f' (by simp [f'])
            (by simp [f', hne_w01_w12, hne_w01_w13, hne_w01_w23,
              hne_w01_y1, hne_w03_w12, hne_w03_w13,
              hne_w03_w23, hne_w03_y1])
          have h0A : eval f' A0 = eval f A0 :=
            eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).1) fun v hv ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl <;> simp [f', hne_w23_w12, hne_w23_w13,
                hne_y1_w12, hne_y1_w13, hne_y1_w23]
          have h0B : eval f' B0 = eval f B0 :=
            eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).2) fun v hv ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl <;> simp [f', hne_w23_w12, hne_w23_w13,
                hne_y1_w12, hne_y1_w13, hne_y1_w23]
          have h2A : eval f' A2 = eval (update g2 w13 (f w12)) A2 :=
            eval_eq_of_eq_on_finset (S := {w01, w13, y0}) (fun v hv ↦ (hdeg2 v hv).1) fun v hv ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl <;> simp [f', hne_w01_w12, hne_w01_w13,
                hne_w01_w23, hne_w01_y1, hne_y0_w12, hne_y0_w13,
                hne_y0_w23, hne_y0_y1, hne_y0_w01, hne_y0_w03]
          have h2B : eval f' B2 = eval (update g2 w13 (f w12)) B2 :=
            eval_eq_of_eq_on_finset (S := {w01, w13, y0}) (fun v hv ↦ (hdeg2 v hv).2) fun v hv ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl <;> simp [f', hne_w01_w12, hne_w01_w13,
                hne_w01_w23, hne_w01_y1, hne_y0_w12, hne_y0_w13,
                hne_y0_w23, hne_y0_y1, hne_y0_w01, hne_y0_w03]
          rwa [h0A, h0B, h2A, h2B] at heq_f'
        have h0_eq_p1q1 (f : NonTop4 → K) : eval f B0 * eval f p1 = eval f A0 * eval f q1 := by
          have hev1 (R : MvPolynomial NonTop4 K) :
              eval f (aeval (fun x ↦ if x = w23 then X w23 else C (g1 x)) R) = eval (update g1 w23 (f w23)) R := by
            rw [eval_aeval_eq]; refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun x ↦ ?_)
            by_cases hx : x = w23
            · subst hx; simp
            · simp [hx, update_of_ne hx]
          rw [hev1 A1, hev1 B1]
          let f' : NonTop4 → K := fun x ↦
            if x = w12 ∨ x = w13 then f w12
            else if x = w23 then f w23
            else if x = y1 then f y1
            else if x = w02 ∨ x = w03 then g1 w02
            else g1 y0
          have heq_f' := h01_eq f' (by simp [f'])
            (by simp [f', hne_w02_w12, hne_w02_w13, hne_w02_w23,
              hne_w02_y1, hne_w03_w12, hne_w03_w13,
              hne_w03_w23, hne_w03_y1])
          have h0A : eval f' A0 = eval f A0 :=
            eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).1) fun v hv ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl <;> simp [f', hne_w23_w12, hne_w23_w13,
                hne_y1_w12, hne_y1_w13, hne_y1_w23]
          have h0B : eval f' B0 = eval f B0 :=
            eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).2) fun v hv ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl <;> simp [f', hne_w23_w12, hne_w23_w13,
                hne_y1_w12, hne_y1_w13, hne_y1_w23]
          have h1A : eval f' A1 = eval (update g1 w23 (f w23)) A1 :=
            eval_eq_of_eq_on_finset (S := {w02, w23, y0}) (fun v hv ↦ (hdeg1 v hv).1) fun v hv ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl <;> simp [f', hne_w02_w12, hne_w02_w13,
                hne_w02_w23, hne_w02_y1, hne_w23_w12, hne_w23_w13,
                hne_y0_w12, hne_y0_w13,
                hne_y0_w23, hne_y0_y1, hne_y0_w02, hne_y0_w03]
          have h1B : eval f' B1 = eval (update g1 w23 (f w23)) B1 :=
            eval_eq_of_eq_on_finset (S := {w02, w23, y0}) (fun v hv ↦ (hdeg1 v hv).2) fun v hv ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl <;> simp [f', hne_w02_w12, hne_w02_w13,
                hne_w02_w23, hne_w02_y1, hne_w23_w12, hne_w23_w13,
                hne_y0_w12, hne_y0_w13,
                hne_y0_w23, hne_y0_y1, hne_y0_w02, hne_y0_w03]
          rwa [h0A, h0B, h1A, h1B] at heq_f'
        have hpq_cross : q2 * p1 = p2 * q1 := by
          refine sub_eq_zero.mp ?_
          rcases hAB0_ne with hA0 | hB0
          · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hA0 fun f hf ↦ ?_
            rw [map_sub, map_mul, map_mul]
            have hmul : eval f A0 * (eval f q2 * eval f p1 - eval f p2 * eval f q1) = 0 := by
              linear_combination -eval f p1 * h0_eq_p2q2 f + eval f p2 * h0_eq_p1q1 f
            exact (mul_eq_zero.mp hmul).resolve_left hf
          · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hB0 fun f hf ↦ ?_
            rw [map_sub, map_mul, map_mul]
            have hmul : eval f B0 * (eval f q2 * eval f p1 - eval f p2 * eval f q1) = 0 := by
              linear_combination eval f q2 * h0_eq_p1q1 f - eval f q1 * h0_eq_p2q2 f
            exact (mul_eq_zero.mp hmul).resolve_left hf
        obtain ⟨h1_pt, hh1_pt⟩ := hex_pt p1 q1 hpq1_ne
        let dA : K := eval h1_pt p1
        let dB : K := eval h1_pt q1
        have h2_c (f : NonTop4 → K) : eval f q2 * dA = eval f p2 * dB := by
          have hev := congrArg (MvPolynomial.eval (update h1_pt w12 (f w12))) hpq_cross
          rw [map_mul, map_mul] at hev
          have hp1_eq : eval (update h1_pt w12 (f w12)) p1 = dA := by
            dsimp only [p1, dA]; rw [eval_aeval_eq, eval_aeval_eq]
            refine congrArg (fun g ↦ MvPolynomial.eval g A1) (funext fun x ↦ ?_)
            by_cases hx : x = w23
            · subst hx; simp [update_of_ne (hne_w23_w12)]
            · simp [hx]
          have hq1_eq : eval (update h1_pt w12 (f w12)) q1 = dB := by
            dsimp only [q1, dB]; rw [eval_aeval_eq, eval_aeval_eq]
            refine congrArg (fun g ↦ MvPolynomial.eval g B1) (funext fun x ↦ ?_)
            by_cases hx : x = w23
            · subst hx; simp [update_of_ne (hne_w23_w12)]
            · simp [hx]
          have hp2_eq : eval (update h1_pt w12 (f w12)) p2 = eval f p2 := by
            dsimp only [p2]; rw [eval_aeval_eq, eval_aeval_eq]
            refine congrArg (fun g ↦ MvPolynomial.eval g A2) (funext fun x ↦ ?_)
            by_cases hx : x = w13
            · subst hx; simp
            · simp [hx]
          have hq2_eq : eval (update h1_pt w12 (f w12)) q2 = eval f q2 := by
            dsimp only [q2]; rw [eval_aeval_eq, eval_aeval_eq]
            refine congrArg (fun g ↦ MvPolynomial.eval g B2) (funext fun x ↦ ?_)
            by_cases hx : x = w13
            · subst hx; simp
            · simp [hx]
          rwa [hp1_eq, hq1_eq, hp2_eq, hq2_eq] at hev
        have h0_d (f : NonTop4 → K) : eval f B0 * dA = eval f A0 * dB := by
          have hD0 : B0 * C dA - A0 * C dB = 0 := by
            rcases hpq2_ne with hp2 | hq2
            · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hp2 fun f' hf' ↦ ?_
              rw [map_sub, map_mul, map_mul, eval_C, eval_C]
              have hmul : eval f' p2 * (eval f' B0 * dA - eval f' A0 * dB) = 0 := by
                linear_combination dA * h0_eq_p2q2 f' + eval f' A0 * h2_c f'
              exact (mul_eq_zero.mp hmul).resolve_left hf'
            · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hq2 fun f' hf' ↦ ?_
              rw [map_sub, map_mul, map_mul, eval_C, eval_C]
              have hmul : eval f' q2 * (eval f' B0 * dA - eval f' A0 * dB) = 0 := by
                linear_combination dB * h0_eq_p2q2 f' + eval f' B0 * h2_c f'
              exact (mul_eq_zero.mp hmul).resolve_left hf'
          have := congrArg (MvPolynomial.eval f) hD0
          rw [map_zero, map_sub, map_mul, map_mul, eval_C, eval_C] at this
          exact sub_eq_zero.mp this
        intro f
        have h1 := h0_d f
        have h2 := h0_d g0
        rcases hh1_pt with hdA | hdB
        · have hmul : dA * (eval f B0 * cA - eval f A0 * cB) = 0 := by
            linear_combination cA * h1 - eval f A0 * h2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hdA)
        · have hmul : dB * (eval f B0 * cA - eval f A0 * cB) = 0 := by
            linear_combination cB * h1 - eval f B0 * h2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hdB)
      have h2_const (f : NonTop4 → K) (hf : f w01 = f w03) : eval f B2 * cA = eval f A2 * cB := by
        have hD2 : B2 * C cA - A2 * C cB = 0 := by
          rcases hAB0_ne with hA0 | hB0
          · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
              (show rename (fun x ↦ if x = w12 then w13 else x) A0 ≠ 0 from fun h0 ↦ hA0 (by
                refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun q _ ↦ ?_
                have := congrArg (MvPolynomial.eval (update q w13 (q w12))) h0
                rw [map_zero, eval_rename] at this
                rw [← this]; refine eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).1) fun v hv ↦ ?_
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [hne_w23_w12, hne_w23_w13,
                  hne_y1_w12, hne_y1_w13])) fun q hq ↦ ?_
            rw [eval_rename] at hq
            let q' : NonTop4 → K := fun x ↦ if x = w12 then q w13 else if x = w03 then q w01 else q x
            have h0A : eval q' A0 = eval (q ∘ fun x ↦ if x = w12 then w13 else x) A0 :=
              eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).1) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w23_w12, hne_w23_w03,
                  hne_y1_w12, hne_y1_w03]
            have h0B : eval q' B0 = eval (q ∘ fun x ↦ if x = w12 then w13 else x) B0 :=
              eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).2) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w23_w12, hne_w23_w03,
                  hne_y1_w12, hne_y1_w03]
            have h2A' : eval q' A2 = eval q A2 :=
              eval_eq_of_eq_on_finset (S := {w01, w13, y0}) (fun v hv ↦ (hdeg2 v hv).1) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w01_w12, hne_w01_w03,
                  hne_w13_w12, hne_w13_w03, hne_y0_w12, hne_y0_w03]
            have h2B' : eval q' B2 = eval q B2 :=
              eval_eq_of_eq_on_finset (S := {w01, w13, y0}) (fun v hv ↦ (hdeg2 v hv).2) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w01_w12, hne_w01_w03,
                  hne_w13_w12, hne_w13_w03, hne_y0_w12, hne_y0_w03]
            have hcr := h02_eq q' (by simp [q', hne_w13_w12, hne_w13_w03])
              (by simp [q', hne_w01_w12, hne_w01_w03, hne_w03_w12])
            rw [h0A, h0B, h2A', h2B'] at hcr
            have hc := h0_const (q ∘ fun x ↦ if x = w12 then w13 else x)
            rw [map_sub, map_mul, map_mul, eval_C, eval_C]
            have hmul : eval (q ∘ fun x ↦ if x = w12 then w13 else x) A0 * (eval q B2 * cA - eval q A2 * cB) = 0 := by
              linear_combination -cA * hcr + eval q A2 * hc
            exact (mul_eq_zero.mp hmul).resolve_left hq
          · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
              (show rename (fun x ↦ if x = w12 then w13 else x) B0 ≠ 0 from fun h0 ↦ hB0 (by
                refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun q _ ↦ ?_
                have := congrArg (MvPolynomial.eval (update q w13 (q w12))) h0
                rw [map_zero, eval_rename] at this
                rw [← this]; refine eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).2) fun v hv ↦ ?_
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [hne_w23_w12, hne_w23_w13,
                  hne_y1_w12, hne_y1_w13])) fun q hq ↦ ?_
            rw [eval_rename] at hq
            let q' : NonTop4 → K := fun x ↦ if x = w12 then q w13 else if x = w03 then q w01 else q x
            have h0A : eval q' A0 = eval (q ∘ fun x ↦ if x = w12 then w13 else x) A0 :=
              eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).1) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w23_w12, hne_w23_w03,
                  hne_y1_w12, hne_y1_w03]
            have h0B : eval q' B0 = eval (q ∘ fun x ↦ if x = w12 then w13 else x) B0 :=
              eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).2) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w23_w12, hne_w23_w03,
                  hne_y1_w12, hne_y1_w03]
            have h2A' : eval q' A2 = eval q A2 :=
              eval_eq_of_eq_on_finset (S := {w01, w13, y0}) (fun v hv ↦ (hdeg2 v hv).1) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w01_w12, hne_w01_w03,
                  hne_w13_w12, hne_w13_w03, hne_y0_w12, hne_y0_w03]
            have h2B' : eval q' B2 = eval q B2 :=
              eval_eq_of_eq_on_finset (S := {w01, w13, y0}) (fun v hv ↦ (hdeg2 v hv).2) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w01_w12, hne_w01_w03,
                  hne_w13_w12, hne_w13_w03, hne_y0_w12, hne_y0_w03]
            have hcr := h02_eq q' (by simp [q', hne_w13_w12, hne_w13_w03])
              (by simp [q', hne_w01_w12, hne_w01_w03, hne_w03_w12])
            rw [h0A, h0B, h2A', h2B'] at hcr
            have hc := h0_const (q ∘ fun x ↦ if x = w12 then w13 else x)
            rw [map_sub, map_mul, map_mul, eval_C, eval_C]
            have hmul : eval (q ∘ fun x ↦ if x = w12 then w13 else x) B0 * (eval q B2 * cA - eval q A2 * cB) = 0 := by
              linear_combination -cB * hcr + eval q B2 * hc
            exact (mul_eq_zero.mp hmul).resolve_left hq
        have := congrArg (MvPolynomial.eval f) hD2
        rw [map_zero, map_sub, map_mul, map_mul, eval_C, eval_C] at this
        exact sub_eq_zero.mp this
      have h1_const (f : NonTop4 → K) (hf : f w02 = f w03) : eval f B1 * cA = eval f A1 * cB := by
        have hD1 : B1 * C cA - A1 * C cB = 0 := by
          rcases hAB0_ne with hA0 | hB0
          · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hA0 fun q hq ↦ ?_
            let q' : NonTop4 → K := fun x ↦ if x = w13 then q w12 else if x = w03 then q w02 else q x
            have h0A : eval q' A0 = eval q A0 :=
              eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).1) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w12_w13, hne_w12_w03,
                  hne_w23_w13, hne_w23_w03, hne_y1_w13, hne_y1_w03]
            have h0B : eval q' B0 = eval q B0 :=
              eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).2) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w12_w13, hne_w12_w03,
                  hne_w23_w13, hne_w23_w03, hne_y1_w13, hne_y1_w03]
            have h1A' : eval q' A1 = eval q A1 :=
              eval_eq_of_eq_on_finset (S := {w02, w23, y0}) (fun v hv ↦ (hdeg1 v hv).1) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w02_w13, hne_w02_w03,
                  hne_w23_w13, hne_w23_w03, hne_y0_w13, hne_y0_w03]
            have h1B' : eval q' B1 = eval q B1 :=
              eval_eq_of_eq_on_finset (S := {w02, w23, y0}) (fun v hv ↦ (hdeg1 v hv).2) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w02_w13, hne_w02_w03,
                  hne_w23_w13, hne_w23_w03, hne_y0_w13, hne_y0_w03]
            have hcr := h01_eq q' (by simp [q', hne_w12_w13, hne_w12_w03])
              (by simp [q', hne_w02_w13, hne_w02_w03, hne_w03_w13])
            rw [h0A, h0B, h1A', h1B'] at hcr
            have hc := h0_const q
            rw [map_sub, map_mul, map_mul, eval_C, eval_C]
            have hmul : eval q A0 * (eval q B1 * cA - eval q A1 * cB) = 0 := by
              linear_combination -cA * hcr + eval q A1 * hc
            exact (mul_eq_zero.mp hmul).resolve_left hq
          · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hB0 fun q hq ↦ ?_
            let q' : NonTop4 → K := fun x ↦ if x = w13 then q w12 else if x = w03 then q w02 else q x
            have h0A : eval q' A0 = eval q A0 :=
              eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).1) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w12_w13, hne_w12_w03,
                  hne_w23_w13, hne_w23_w03, hne_y1_w13, hne_y1_w03]
            have h0B : eval q' B0 = eval q B0 :=
              eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).2) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w12_w13, hne_w12_w03,
                  hne_w23_w13, hne_w23_w03, hne_y1_w13, hne_y1_w03]
            have h1A' : eval q' A1 = eval q A1 :=
              eval_eq_of_eq_on_finset (S := {w02, w23, y0}) (fun v hv ↦ (hdeg1 v hv).1) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w02_w13, hne_w02_w03,
                  hne_w23_w13, hne_w23_w03, hne_y0_w13, hne_y0_w03]
            have h1B' : eval q' B1 = eval q B1 :=
              eval_eq_of_eq_on_finset (S := {w02, w23, y0}) (fun v hv ↦ (hdeg1 v hv).2) fun v hv ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> simp [q', hne_w02_w13, hne_w02_w03,
                  hne_w23_w13, hne_w23_w03, hne_y0_w13, hne_y0_w03]
            have hcr := h01_eq q' (by simp [q', hne_w12_w13, hne_w12_w03])
              (by simp [q', hne_w02_w13, hne_w02_w03, hne_w03_w13])
            rw [h0A, h0B, h1A', h1B'] at hcr
            have hc := h0_const q
            rw [map_sub, map_mul, map_mul, eval_C, eval_C]
            have hmul : eval q B0 * (eval q B1 * cA - eval q A1 * cB) = 0 := by
              linear_combination -cB * hcr + eval q B1 * hc
            exact (mul_eq_zero.mp hmul).resolve_left hq
        have := congrArg (MvPolynomial.eval f) hD1
        rw [map_zero, map_sub, map_mul, map_mul, eval_C, eval_C] at this
        exact sub_eq_zero.mp this
      exact hkill_const_ratio w03 w01 w02 (by decide) (by decide) (by decide) cA cB hg0
        (fun f hf ↦ htransfer_const w01 w03 A2 B2 hAB2_pair heq2 cA cB h2_const f hf.symm)
        (fun f hf ↦ htransfer_const w02 w03 A1 B1 hAB1_pair heq1 cA cB h1_const f hf.symm)
  · -- Case C: `¬ Surv w02 w03` -> BOTH `Surv w01 w02` (`N₃`) AND `Surv w01 w03` (`N₂`) MUST hold!
    have hS3 : Surv w01 w02 :=
      (hnot_both_dead w02 w01 w03 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).elim
        (fun ⟨f, h1, h2, hAB⟩ ↦ ⟨f, h1, h2.symm, hAB⟩) (fun hs ↦ absurd hs hS1)
    have hS2 : Surv w01 w03 :=
      (hnot_both_dead w03 w01 w02 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).elim
        (fun ⟨f, h1, h2, hAB⟩ ↦ ⟨f, h1, h2.symm, hAB⟩) (fun ⟨f, h1, h2, hAB⟩ ↦ absurd ⟨f, h1, h2.symm, hAB⟩ hS1)
    have h03_eq := hratio_eq_on_inter w01 w02 A3 B3 (by decide) heq3 hS3
    have h02_eq := hratio_eq_on_inter w01 w03 A2 B2 (by decide) heq2 hS2
    -- Define 1-variable `p0(w12), q0(w12)` from `A0, B0` by fixing `(w23, y1) := (g0 w23, g0 y1)`!
    let p0 : MvPolynomial NonTop4 K := aeval (fun x ↦ if x = w12 then X w12 else C (g0 x)) A0
    let q0 : MvPolynomial NonTop4 K := aeval (fun x ↦ if x = w12 then X w12 else C (g0 x)) B0
    have hpq0_ne : p0 ≠ 0 ∨ q0 ≠ 0 := by
      rcases hg0 with hA | hB
      · left; intro h0; have := congrArg (MvPolynomial.eval g0) h0
        rw [map_zero, eval_aeval_eq] at this
        exact hA ((congrArg (fun g ↦ MvPolynomial.eval g A0) (funext fun x ↦ by
          split_ifs with hx <;> simp [hx])).trans this)
      · right; intro h0; have := congrArg (MvPolynomial.eval g0) h0
        rw [map_zero, eval_aeval_eq] at this
        exact hB ((congrArg (fun g ↦ MvPolynomial.eval g B0) (funext fun x ↦ by
          split_ifs with hx <;> simp [hx])).trans this)
    -- On `N₃`, `B * p0 = A * q0`! And on `N₂`, `B * p0[w12↦w13] = A * q0[w12↦w13]`!
    let p0_13 : MvPolynomial NonTop4 K := aeval (fun x ↦ if x = w12 then X w13 else C (g0 x)) A0
    let q0_13 : MvPolynomial NonTop4 K := aeval (fun x ↦ if x = w12 then X w13 else C (g0 x)) B0
    have hN3_p0 : ∀ f, f w01 = f w02 → eval f (topBSub P) * eval f p0 = eval f (topASub P) * eval f q0 := by
      have h3_p0 (f : NonTop4 → K) : eval f B3 * eval f p0 = eval f A3 * eval f q0 := by
        let f' : NonTop4 → K := fun x ↦
          if x = w12 ∨ x = w13 then f w12
          else if x = w23 then g0 w23
          else if x = y1 then g0 y1
          else if x = w01 ∨ x = w02 then f w01
          else f y0
        have heq_f' := h03_eq f' (by simp [f'])
          (by simp [f', hne_w01_w12, hne_w01_w13, hne_w01_w23,
            hne_w01_y1, hne_w02_w12, hne_w02_w13,
            hne_w02_w23, hne_w02_y1])
        have h0A : eval f' A0 = eval f p0 := by
          dsimp only [p0]; rw [eval_aeval_eq]
          refine eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).1) fun v hv ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp [f', hne_w23_w12, hne_w23_w13,
            hne_y1_w12, hne_y1_w13, hne_y1_w23]
        have h0B : eval f' B0 = eval f q0 := by
          dsimp only [q0]; rw [eval_aeval_eq]
          refine eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).2) fun v hv ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp [f', hne_w23_w12, hne_w23_w13,
            hne_y1_w12, hne_y1_w13, hne_y1_w23]
        have h3A : eval f' A3 = eval f A3 :=
          eval_eq_of_eq_on_finset (S := {w01, w12, y0}) (fun v hv ↦ (hdeg3 v hv).1) fun v hv ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl <;> simp [f', hne_w01_w12, hne_w01_w13,
              hne_w01_w23, hne_w01_y1, hne_y0_w12, hne_y0_w13,
              hne_y0_w23, hne_y0_y1, hne_y0_w01, hne_y0_w02]
        have h3B : eval f' B3 = eval f B3 :=
          eval_eq_of_eq_on_finset (S := {w01, w12, y0}) (fun v hv ↦ (hdeg3 v hv).2) fun v hv ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl <;> simp [f', hne_w01_w12, hne_w01_w13,
              hne_w01_w23, hne_w01_y1, hne_y0_w12, hne_y0_w13,
              hne_y0_w23, hne_y0_y1, hne_y0_w01, hne_y0_w02]
        rw [h0A, h0B, h3A, h3B] at heq_f'; linear_combination -heq_f'
      have hD0 : rename (pairCollapse4 w01 w02) (topBSub P * p0 - topASub P * q0) = 0 := by
        rcases hAB3_pair with hA3 | hB3
        · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hA3 fun f hf ↦ ?_
          rw [eval_rename] at hf
          have h1 := heq3 (f ∘ pairCollapse4 w01 w02) (by change (f ∘ pairCollapse4 w01 w02) w01 = (f ∘ pairCollapse4 w01 w02) w02; simp [pairCollapse4])
          have h2 := h3_p0 (f ∘ pairCollapse4 w01 w02)
          rw [eval_rename, map_sub, map_mul, map_mul]
          have hmul : eval (f ∘ pairCollapse4 w01 w02) A3 *
              (eval (f ∘ pairCollapse4 w01 w02) (topBSub P) * eval (f ∘ pairCollapse4 w01 w02) p0 -
               eval (f ∘ pairCollapse4 w01 w02) (topASub P) * eval (f ∘ pairCollapse4 w01 w02) q0) = 0 := by
            linear_combination eval (f ∘ pairCollapse4 w01 w02) p0 * h1 +
              eval (f ∘ pairCollapse4 w01 w02) (topASub P) * h2
          exact (mul_eq_zero.mp hmul).resolve_left hf
        · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hB3 fun f hf ↦ ?_
          rw [eval_rename] at hf
          have h1 := heq3 (f ∘ pairCollapse4 w01 w02) (by change (f ∘ pairCollapse4 w01 w02) w01 = (f ∘ pairCollapse4 w01 w02) w02; simp [pairCollapse4])
          have h2 := h3_p0 (f ∘ pairCollapse4 w01 w02)
          rw [eval_rename, map_sub, map_mul, map_mul]
          have hmul : eval (f ∘ pairCollapse4 w01 w02) B3 *
              (eval (f ∘ pairCollapse4 w01 w02) (topBSub P) * eval (f ∘ pairCollapse4 w01 w02) p0 -
               eval (f ∘ pairCollapse4 w01 w02) (topASub P) * eval (f ∘ pairCollapse4 w01 w02) q0) = 0 := by
            linear_combination eval (f ∘ pairCollapse4 w01 w02) q0 * h1 +
              eval (f ∘ pairCollapse4 w01 w02) (topBSub P) * h2
          exact (mul_eq_zero.mp hmul).resolve_left hf
      intro f hf
      have hcomp : f ∘ pairCollapse4 w01 w02 = f := by
        funext x; dsimp only [Function.comp_apply, pairCollapse4]; split_ifs with hx
        · subst hx; exact hf
        · rfl
      have hev := congrArg (MvPolynomial.eval f) hD0
      rw [map_zero, eval_rename, hcomp, map_sub, map_mul, map_mul] at hev
      exact sub_eq_zero.mp hev
    have hN2_p0 : ∀ f, f w01 = f w03 → eval f (topBSub P) * eval f p0_13 = eval f (topASub P) * eval f q0_13 := by
      have h2_p0 (f : NonTop4 → K) : eval f B2 * eval f p0_13 = eval f A2 * eval f q0_13 := by
        let f' : NonTop4 → K := fun x ↦
          if x = w12 ∨ x = w13 then f w13
          else if x = w23 then g0 w23
          else if x = y1 then g0 y1
          else if x = w01 ∨ x = w03 then f w01
          else f y0
        have heq_f' := h02_eq f' (by simp [f'])
          (by simp [f', hne_w01_w12, hne_w01_w13, hne_w01_w23,
            hne_w01_y1, hne_w03_w12, hne_w03_w13,
            hne_w03_w23, hne_w03_y1])
        have h0A : eval f' A0 = eval f p0_13 := by
          dsimp only [p0_13]; rw [eval_aeval_eq]
          refine eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).1) fun v hv ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp [f', hne_w23_w12, hne_w23_w13,
            hne_y1_w12, hne_y1_w13, hne_y1_w23]
        have h0B : eval f' B0 = eval f q0_13 := by
          dsimp only [q0_13]; rw [eval_aeval_eq]
          refine eval_eq_of_eq_on_finset (S := {w12, w23, y1}) (fun v hv ↦ (hdeg0 v hv).2) fun v hv ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp [f', hne_w23_w12, hne_w23_w13,
            hne_y1_w12, hne_y1_w13, hne_y1_w23]
        have h2A : eval f' A2 = eval f A2 :=
          eval_eq_of_eq_on_finset (S := {w01, w13, y0}) (fun v hv ↦ (hdeg2 v hv).1) fun v hv ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl <;> simp [f', hne_w01_w12, hne_w01_w13,
              hne_w01_w23, hne_w01_y1, hne_y0_w12, hne_y0_w13,
              hne_y0_w23, hne_y0_y1, hne_y0_w01, hne_y0_w03]
        have h2B : eval f' B2 = eval f B2 :=
          eval_eq_of_eq_on_finset (S := {w01, w13, y0}) (fun v hv ↦ (hdeg2 v hv).2) fun v hv ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl <;> simp [f', hne_w01_w12, hne_w01_w13,
              hne_w01_w23, hne_w01_y1, hne_y0_w12, hne_y0_w13,
              hne_y0_w23, hne_y0_y1, hne_y0_w01, hne_y0_w03]
        rw [h0A, h0B, h2A, h2B] at heq_f'; linear_combination -heq_f'
      have hD0 : rename (pairCollapse4 w01 w03) (topBSub P * p0_13 - topASub P * q0_13) = 0 := by
        rcases hAB2_pair with hA2 | hB2
        · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hA2 fun f hf ↦ ?_
          rw [eval_rename] at hf
          have h1 := heq2 (f ∘ pairCollapse4 w01 w03) (by change (f ∘ pairCollapse4 w01 w03) w01 = (f ∘ pairCollapse4 w01 w03) w03; simp [pairCollapse4])
          have h2 := h2_p0 (f ∘ pairCollapse4 w01 w03)
          rw [eval_rename, map_sub, map_mul, map_mul]
          have hmul : eval (f ∘ pairCollapse4 w01 w03) A2 *
              (eval (f ∘ pairCollapse4 w01 w03) (topBSub P) * eval (f ∘ pairCollapse4 w01 w03) p0_13 -
               eval (f ∘ pairCollapse4 w01 w03) (topASub P) * eval (f ∘ pairCollapse4 w01 w03) q0_13) = 0 := by
            linear_combination eval (f ∘ pairCollapse4 w01 w03) p0_13 * h1 +
              eval (f ∘ pairCollapse4 w01 w03) (topASub P) * h2
          exact (mul_eq_zero.mp hmul).resolve_left hf
        · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hB2 fun f hf ↦ ?_
          rw [eval_rename] at hf
          have h1 := heq2 (f ∘ pairCollapse4 w01 w03) (by change (f ∘ pairCollapse4 w01 w03) w01 = (f ∘ pairCollapse4 w01 w03) w03; simp [pairCollapse4])
          have h2 := h2_p0 (f ∘ pairCollapse4 w01 w03)
          rw [eval_rename, map_sub, map_mul, map_mul]
          have hmul : eval (f ∘ pairCollapse4 w01 w03) B2 *
              (eval (f ∘ pairCollapse4 w01 w03) (topBSub P) * eval (f ∘ pairCollapse4 w01 w03) p0_13 -
               eval (f ∘ pairCollapse4 w01 w03) (topASub P) * eval (f ∘ pairCollapse4 w01 w03) q0_13) = 0 := by
            linear_combination eval (f ∘ pairCollapse4 w01 w03) q0_13 * h1 +
              eval (f ∘ pairCollapse4 w01 w03) (topBSub P) * h2
          exact (mul_eq_zero.mp hmul).resolve_left hf
      intro f hf
      have hcomp : f ∘ pairCollapse4 w01 w03 = f := by
        funext x; dsimp only [Function.comp_apply, pairCollapse4]; split_ifs with hx
        · subst hx; exact hf
        · rfl
      have hev := congrArg (MvPolynomial.eval f) hD0
      rw [map_zero, eval_rename, hcomp, map_sub, map_mul, map_mul] at hev
      exact sub_eq_zero.mp hev
    -- Subcase split: is `q0(w12) / p0(w12)` CONSTANT or NONCONSTANT in `w12`?
    by_cases hconst_q0 : ∀ t₁ t₂ : K,
        eval (update g0 w12 t₁) q0 * eval (update g0 w12 t₂) p0 =
        eval (update g0 w12 t₂) q0 * eval (update g0 w12 t₁) p0
    · -- CONSTANT ratio `(cA, cB) = (eval g0 p0, eval g0 q0) ≠ (0, 0)` on BOTH `N₃` and `N₂` -> `False`!
      let cA : K := eval g0 p0
      let cB : K := eval g0 q0
      have hc_ne : cA ≠ 0 ∨ cB ≠ 0 := by
        have hpe : eval g0 p0 = eval g0 A0 := by
          dsimp only [p0]; rw [eval_aeval_eq]
          exact congrArg (fun g ↦ MvPolynomial.eval g A0) (funext fun x ↦ by split_ifs with hx <;> simp [hx])
        have hqe : eval g0 q0 = eval g0 B0 := by
          dsimp only [q0]; rw [eval_aeval_eq]
          exact congrArg (fun g ↦ MvPolynomial.eval g B0) (funext fun x ↦ by split_ifs with hx <;> simp [hx])
        dsimp only [cA, cB]; rwa [hpe, hqe]
      have hp0_eq (f : NonTop4 → K) : eval f p0 = eval (update g0 w12 (f w12)) p0 := by
        dsimp only [p0]; rw [eval_aeval_eq, eval_aeval_eq]
        refine congrArg (fun g ↦ MvPolynomial.eval g A0) (funext fun x ↦ ?_)
        by_cases hx : x = w12 <;> simp [hx]
      have hq0_eq (f : NonTop4 → K) : eval f q0 = eval (update g0 w12 (f w12)) q0 := by
        dsimp only [q0]; rw [eval_aeval_eq, eval_aeval_eq]
        refine congrArg (fun g ↦ MvPolynomial.eval g B0) (funext fun x ↦ ?_)
        by_cases hx : x = w12 <;> simp [hx]
      have hp0_13_eq (f : NonTop4 → K) : eval f p0_13 = eval (update g0 w12 (f w13)) p0 := by
        dsimp only [p0_13, p0]; rw [eval_aeval_eq, eval_aeval_eq]
        refine congrArg (fun g ↦ MvPolynomial.eval g A0) (funext fun x ↦ ?_)
        by_cases hx : x = w12 <;> simp [hx]
      have hq0_13_eq (f : NonTop4 → K) : eval f q0_13 = eval (update g0 w12 (f w13)) q0 := by
        dsimp only [q0_13, q0]; rw [eval_aeval_eq, eval_aeval_eq]
        refine congrArg (fun g ↦ MvPolynomial.eval g B0) (funext fun x ↦ ?_)
        by_cases hx : x = w12 <;> simp [hx]
      have hp0_pair3 : rename (pairCollapse4 w01 w02) p0 ≠ 0 ∨ rename (pairCollapse4 w01 w02) q0 ≠ 0 := by
        have hren (R : MvPolynomial NonTop4 K) (hR : ∀ f, eval f R = eval (update g0 w12 (f w12)) R) :
            rename (pairCollapse4 w01 w02) R = R := by
          refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
            (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun f _ ↦ ?_)
          rw [map_sub, eval_rename, hR (f ∘ pairCollapse4 w01 w02), hR f]
          simp [Function.comp_apply, pairCollapse4, hne_w12_w02]
        rcases hpq0_ne with h1 | h2
        · exact Or.inl (by rw [hren p0 hp0_eq]; exact h1)
        · exact Or.inr (by rw [hren q0 hq0_eq]; exact h2)
      have hp0_pair2 : rename (pairCollapse4 w01 w03) p0_13 ≠ 0 ∨ rename (pairCollapse4 w01 w03) q0_13 ≠ 0 := by
        have hpq13_ne : p0_13 ≠ 0 ∨ q0_13 ≠ 0 := by
          rcases hc_ne with h1 | h2
          · left; intro h0; have := congrArg (MvPolynomial.eval (update g0 w13 (g0 w12))) h0
            rw [map_zero, hp0_13_eq, update_self, update_eq_self] at this; exact h1 this
          · right; intro h0; have := congrArg (MvPolynomial.eval (update g0 w13 (g0 w12))) h0
            rw [map_zero, hq0_13_eq, update_self, update_eq_self] at this; exact h2 this
        -- Direct 3-line version for `p0_13` and `q0_13`:
        rcases hpq13_ne with h1 | h2
        · left; intro h0; refine h1 (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
            (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun f _ ↦ ?_)
          have := congrArg (MvPolynomial.eval f) h0
          rw [map_zero, eval_rename, hp0_13_eq] at this
          rw [hp0_13_eq]; simpa [pairCollapse4, hne_w13_w03] using this
        · right; intro h0; refine h2 (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
            (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun f _ ↦ ?_)
          have := congrArg (MvPolynomial.eval f) h0
          rw [map_zero, eval_rename, hq0_13_eq] at this
          rw [hq0_13_eq]; simpa [pairCollapse4, hne_w13_w03] using this
      have hN3_c := htransfer_const w01 w02 p0 q0 hp0_pair3 hN3_p0 cA cB fun f _ ↦ by
        rw [hp0_eq, hq0_eq]; dsimp only [cA, cB]
        have h1 := hconst_q0 (f w12) (g0 w12); rw [update_eq_self] at h1; linear_combination h1
      have hN2_c := htransfer_const w01 w03 p0_13 q0_13 hp0_pair2 hN2_p0 cA cB fun f _ ↦ by
        rw [hp0_13_eq, hq0_13_eq]; dsimp only [cA, cB]
        have h1 := hconst_q0 (f w13) (g0 w12); rw [update_eq_self] at h1; linear_combination h1
      exact hkill_const_ratio w01 w02 w03 (by decide) (by decide) (by decide) cA cB hc_ne hN3_c hN2_c
    · -- NONCONSTANT `q0(w12)/p0(w12)` in `w12`!
      push_neg at hconst_q0
      rcases hconst_q0 with ⟨t₁, t₂, ht_nc⟩
      -- Helper: for any `R`, `eval f p0` depends ONLY on `f w12`, so on `N₃`, `Z` is nonconstant in `w12`
      -- AND independent of `y_0 = lagW3 0`, AND on `N₂`, `Z` is nonconstant in `w13` AND independent of `y_0`!
      -- Step C1: On `N₃` self-pair `e₁ = w2Init 0 1, e₂ = w2Init 0 2` (`r₁ = 3, r₂ = 0`), show `A = B = 0` on `{u_0 = u_1, y_2 = y_3}`!
      -- Step C2: On `N₂` self-pair `e₁ = w2Init 0 1, e₂ = w2Init 0 4` (`r₁ = 2, r₂ = 0`), show `A = B = 0` on `{u_0 = u_3, y_1 = y_2}`!
      -- Step C3: Intersecting `{u_0 = u_1 = u_3}` -> `A = B = 0` on `{u_0 = u_1 = u_3}` (by `eq_zero_of_deg_le_one_vanish_two_eqs` on `y_2`)!
      -- Step C4: Kill `A = B = 0` on `{u_0 = u_1 = u_3}` on `Q₅` via `w1Init 0 = w1Init 1 = w1Init 3` (`IndetElim` + 3-var sweep)!
      have hN3_pair_indep_y0 : WronskianZeroOnPair P w01 w02 y0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun f _ ↦ ?_
        -- Directly prove `rename (pairCollapse4 w01 w02) (wronskianSub P y0) = 0` using `eval_update_of_degreeOf_le_one`!
        have hp0_ne_pair : rename (pairCollapse4 w01 w02) p0 ≠ 0 ∨ rename (pairCollapse4 w01 w02) q0 ≠ 0 := by
          rcases hpq0_ne with h1 | h2
          · left; intro h0; refine h1 (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
              (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun g _ ↦ ?_)
            have := congrArg (MvPolynomial.eval g) h0
            rw [map_zero, eval_rename] at this
            rw [← this]; dsimp only [p0]; rw [eval_aeval_eq, eval_aeval_eq]
            refine congrArg (fun g' ↦ MvPolynomial.eval g' A0) (funext fun x ↦ ?_)
            by_cases hx : x = w12 <;> simp [hx, pairCollapse4, hne_w12_w02]
          · right; intro h0; refine h2 (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
              (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun g _ ↦ ?_)
            have := congrArg (MvPolynomial.eval g) h0
            rw [map_zero, eval_rename] at this
            rw [← this]; dsimp only [q0]; rw [eval_aeval_eq, eval_aeval_eq]
            refine congrArg (fun g' ↦ MvPolynomial.eval g' B0) (funext fun x ↦ ?_)
            by_cases hx : x = w12 <;> simp [hx, pairCollapse4, hne_w12_w02]
        have hW0_poly : rename (pairCollapse4 w01 w02) (wronskianSub P y0) = 0 := by
          have hstep (g : NonTop4 → K) (hgp : eval (g ∘ pairCollapse4 w01 w02) p0 ≠ 0 ∨
              eval (g ∘ pairCollapse4 w01 w02) q0 ≠ 0) :
              eval (g ∘ pairCollapse4 w01 w02) (wronskianSub P y0) = 0 := by
            let g' := g ∘ pairCollapse4 w01 w02
            let t := g' y0 + 1
            have ht_ne : t ≠ g' y0 := by simp [t]
            have h1 := hN3_p0 g' (by simp [g', pairCollapse4])
            have h2 := hN3_p0 (update g' y0 t) (by
              simp [g', pairCollapse4, update_of_ne (hne_w01_y0), update_of_ne (hne_w02_y0)])
            have hp_eq : eval (update g' y0 t) p0 = eval g' p0 := by
              dsimp only [p0]; rw [eval_aeval_eq, eval_aeval_eq]
              refine congrArg (fun q ↦ MvPolynomial.eval q A0) (funext fun x ↦ ?_)
              by_cases hx : x = w12 <;> simp [hx, update_of_ne (hne_w12_y0)]
            have hq_eq : eval (update g' y0 t) q0 = eval g' q0 := by
              dsimp only [q0]; rw [eval_aeval_eq, eval_aeval_eq]
              refine congrArg (fun q ↦ MvPolynomial.eval q B0) (funext fun x ↦ ?_)
              by_cases hx : x = w12 <;> simp [hx, update_of_ne (hne_w12_y0)]
            rw [hp_eq, hq_eq] at h2
            have hAB_eq : eval g' (topASub P) * eval (update g' y0 t) (topBSub P) =
                eval g' (topBSub P) * eval (update g' y0 t) (topASub P) := by
              rcases hgp with hp | hq
              · have hmul : eval g' p0 * (eval g' (topASub P) * eval (update g' y0 t) (topBSub P) -
                    eval g' (topBSub P) * eval (update g' y0 t) (topASub P)) = 0 := by
                  linear_combination eval g' (topASub P) * h2 - eval (update g' y0 t) (topASub P) * h1
                exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hp)
              · have hmul : eval g' q0 * (eval g' (topASub P) * eval (update g' y0 t) (topBSub P) -
                    eval g' (topBSub P) * eval (update g' y0 t) (topASub P)) = 0 := by
                  linear_combination eval g' (topBSub P) * h2 - eval (update g' y0 t) (topBSub P) * h1
                exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hq)
            have hA1 := eval_update_of_degreeOf_le_one (hAdeg y0) g' t
            have hA0 := eval_update_of_degreeOf_le_one (hAdeg y0) g' (g' y0); rw [update_eq_self] at hA0
            have hB1 := eval_update_of_degreeOf_le_one (hBdeg y0) g' t
            have hB0 := eval_update_of_degreeOf_le_one (hBdeg y0) g' (g' y0); rw [update_eq_self] at hB0
            have hmul : (t - g' y0) * eval g' (wronskianSub P y0) = 0 := by
              rw [wronskianSub, map_sub, map_mul, map_mul]
              linear_combination -hAB_eq + eval g' (topASub P) * (hB1 - hB0) - eval g' (topBSub P) * (hA1 - hA0)
            exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ht_ne)
          rcases hp0_ne_pair with hp | hq
          · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hp fun g hg ↦ ?_
            rw [eval_rename] at hg ⊢; exact hstep g (Or.inl hg)
          · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hq fun g hg ↦ ?_
            rw [eval_rename] at hg ⊢; exact hstep g (Or.inr hg)
        exact congrArg (MvPolynomial.eval f) hW0_poly
      -- Similarly `WronskianZeroOnPair P w01 w03 y0` (on `N₂`)!
      have hN2_pair_indep_y0 : WronskianZeroOnPair P w01 w03 y0 := by
        have hp13_ne_pair : rename (pairCollapse4 w01 w03) p0_13 ≠ 0 ∨ rename (pairCollapse4 w01 w03) q0_13 ≠ 0 := by
          rcases hpq0_ne with h1 | h2
          · left; intro h0; refine h1 (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
              (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun g _ ↦ ?_)
            have := congrArg (MvPolynomial.eval (update g w13 (g w12))) h0
            rw [map_zero, eval_rename] at this
            rw [← this]; dsimp only [p0, p0_13]; rw [eval_aeval_eq, eval_aeval_eq]
            refine congrArg (fun g' ↦ MvPolynomial.eval g' A0) (funext fun x ↦ ?_)
            by_cases hx : x = w12 <;> simp [hx, pairCollapse4, hne_w13_w03]
          · right; intro h0; refine h2 (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
              (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun g _ ↦ ?_)
            have := congrArg (MvPolynomial.eval (update g w13 (g w12))) h0
            rw [map_zero, eval_rename] at this
            rw [← this]; dsimp only [q0, q0_13]; rw [eval_aeval_eq, eval_aeval_eq]
            refine congrArg (fun g' ↦ MvPolynomial.eval g' B0) (funext fun x ↦ ?_)
            by_cases hx : x = w12 <;> simp [hx, pairCollapse4, hne_w13_w03]
        have hstep (g : NonTop4 → K) (hgp : eval (g ∘ pairCollapse4 w01 w03) p0_13 ≠ 0 ∨
            eval (g ∘ pairCollapse4 w01 w03) q0_13 ≠ 0) :
            eval (g ∘ pairCollapse4 w01 w03) (wronskianSub P y0) = 0 := by
          let g' := g ∘ pairCollapse4 w01 w03
          let t := g' y0 + 1
          have ht_ne : t ≠ g' y0 := by simp [t]
          have h1 := hN2_p0 g' (by simp [g', pairCollapse4])
          have h2 := hN2_p0 (update g' y0 t) (by
            simp [g', pairCollapse4, update_of_ne (hne_w01_y0), update_of_ne (hne_w03_y0)])
          have hp_eq : eval (update g' y0 t) p0_13 = eval g' p0_13 := by
            dsimp only [p0_13]; rw [eval_aeval_eq, eval_aeval_eq]
            refine congrArg (fun q ↦ MvPolynomial.eval q A0) (funext fun x ↦ ?_)
            by_cases hx : x = w12 <;> simp [hx, update_of_ne (hne_w13_y0)]
          have hq_eq : eval (update g' y0 t) q0_13 = eval g' q0_13 := by
            dsimp only [q0_13]; rw [eval_aeval_eq, eval_aeval_eq]
            refine congrArg (fun q ↦ MvPolynomial.eval q B0) (funext fun x ↦ ?_)
            by_cases hx : x = w12 <;> simp [hx, update_of_ne (hne_w13_y0)]
          rw [hp_eq, hq_eq] at h2
          have hAB_eq : eval g' (topASub P) * eval (update g' y0 t) (topBSub P) =
              eval g' (topBSub P) * eval (update g' y0 t) (topASub P) := by
            rcases hgp with hp | hq
            · have hmul : eval g' p0_13 * (eval g' (topASub P) * eval (update g' y0 t) (topBSub P) -
                  eval g' (topBSub P) * eval (update g' y0 t) (topASub P)) = 0 := by
                linear_combination eval g' (topASub P) * h2 - eval (update g' y0 t) (topASub P) * h1
              exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hp)
            · have hmul : eval g' q0_13 * (eval g' (topASub P) * eval (update g' y0 t) (topBSub P) -
                  eval g' (topBSub P) * eval (update g' y0 t) (topASub P)) = 0 := by
                linear_combination eval g' (topBSub P) * h2 - eval (update g' y0 t) (topBSub P) * h1
              exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hq)
          have hA1 := eval_update_of_degreeOf_le_one (hAdeg y0) g' t
          have hA0 := eval_update_of_degreeOf_le_one (hAdeg y0) g' (g' y0); rw [update_eq_self] at hA0
          have hB1 := eval_update_of_degreeOf_le_one (hBdeg y0) g' t
          have hB0 := eval_update_of_degreeOf_le_one (hBdeg y0) g' (g' y0); rw [update_eq_self] at hB0
          have hmul : (t - g' y0) * eval g' (wronskianSub P y0) = 0 := by
            rw [wronskianSub, map_sub, map_mul, map_mul]
            linear_combination -hAB_eq + eval g' (topASub P) * (hB1 - hB0) - eval g' (topBSub P) * (hA1 - hA0)
          exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ht_ne)
        rcases hp13_ne_pair with hp | hq
        · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hp fun g hg ↦ ?_
          rw [eval_rename] at hg ⊢; exact hstep g (Or.inl hg)
        · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hq fun g hg ↦ ?_
          rw [eval_rename] at hg ⊢; exact hstep g (Or.inr hg)
      -- Also `topASub P` on `N₂` must be nonzero? Wait: if `topASub P = 0` on `N₂`, then since `p0_13, q0_13` is nonconstant,
      -- `topBSub P * p0_13 = 0` on `N₂` -> `topBSub P = 0` on `N₂` (if `p0_13 ≠ 0`, else `p0 = 0` contradicting `ht_nc`!) -> contradicts `not_topABSub_both_zero_on_pair`!
      have hp0_ne : p0 ≠ 0 := by
        intro h0; have h1 := congrArg (MvPolynomial.eval (update g0 w12 t₁)) h0
        have h2 := congrArg (MvPolynomial.eval (update g0 w12 t₂)) h0
        rw [map_zero] at h1 h2; rw [h1, h2, mul_zero, mul_zero] at ht_nc; exact ht_nc rfl
      have hA_N2 : rename (pairCollapse4 w01 w03) (topASub P) ≠ 0 := by
        intro hA2_0
        have hB2_0 : rename (pairCollapse4 w01 w03) (topBSub P) = 0 := by
          have hp13_ne : rename (pairCollapse4 w01 w03) p0_13 ≠ 0 := by
            intro h0; refine hp0_ne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
              (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun g _ ↦ ?_)
            have := congrArg (MvPolynomial.eval (update g w13 (g w12))) h0
            rw [map_zero, eval_rename] at this
            rw [← this]; dsimp only [p0, p0_13]; rw [eval_aeval_eq, eval_aeval_eq]
            refine congrArg (fun g' ↦ MvPolynomial.eval g' A0) (funext fun x ↦ ?_)
            by_cases hx : x = w12 <;> simp [hx, pairCollapse4, hne_w13_w03]
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hp13_ne fun f hf ↦ ?_
          rw [eval_rename] at hf ⊢
          have h1 := hN2_p0 (f ∘ pairCollapse4 w01 w03) (by simp [pairCollapse4])
          have hA0' : eval (f ∘ pairCollapse4 w01 w03) (topASub P) = 0 := by
            rw [← eval_rename, hA2_0, map_zero]
          rw [hA0', zero_mul] at h1
          exact (mul_eq_zero.mp h1).resolve_right hf
        rcases not_topABSub_both_zero_on_pair h (u₁ := w01) (u₂ := w03) (by decide) with hA | hB
        · exact hA hA2_0
        · exact hB hB2_0
      -- Step C1 & C2 unified helper: given a `W₂`-pair `(q₁, q₂)` with `p = 0`, `{r₁, r₂} = {1,2,3,4}\{q₁, q₂}`
      -- such that `lower r₁` and `lower r₂` are BOTH `N_H` (`w01 = w02` for `(q₁,q₂)=(1,2)`, or `w01 = w03` for `(q₁,q₂)=(1,4)`),
      -- with `B * p_w = A * q_w` nonconstant in `W_{q₁, q₂}` (`w12` or `w13`) and `W_{y0} = 0` on `N_H`,
      -- we get `A = B = 0` on `{u_{0} = u_{q2-1}, y_{r1-1} = y_{r2-1}}`!
      have hvanish_w1_y_pair (q₁ q₂ r₁ r₂ : Fin 5) (hq1 : (0 : Fin 5) ≠ q₁) (hq2 : (0 : Fin 5) ≠ q₂)
          (hqq : q₁ ≠ q₂) (hr : r₁ ≠ r₂)
          (hdisj : ({(0 : Fin 5), q₁, q₂, r₁, r₂} : Finset (Fin 5)).card = 5)
          (u₁ u₂ wVar : NonTop4) (pW qW : MvPolynomial NonTop4 K)
          (hu1_1 : lowerInitSub r₁ u₁ = w2Init 0 q₁ hq1) (hu2_1 : lowerInitSub r₁ u₂ = w2Init 0 q₂ hq2)
          (hu1_2 : lowerInitSub r₂ u₁ = w2Init 0 q₁ hq1) (hu2_2 : lowerInitSub r₂ u₂ = w2Init 0 q₂ hq2)
          (hw_1 : lowerInitSub r₁ wVar = w2Init q₁ q₂ hqq) (hw_2 : lowerInitSub r₂ wVar = w2Init q₁ q₂ hqq)
          (hA_H : rename (pairCollapse4 u₁ u₂) (topASub P) ≠ 0)
          (hW_y0_H : WronskianZeroOnPair P u₁ u₂ y0)
          (hH_pq : ∀ f, f u₁ = f u₂ → eval f (topBSub P) * eval f pW = eval f (topASub P) * eval f qW)
          (hpW_eq : ∀ f, eval f pW = eval (update g0 w12 (f wVar)) p0)
          (hqW_eq : ∀ f, eval f qW = eval (update g0 w12 (f wVar)) q0) :
          ∀ f : NonTop4 → K,
            f (w1Sub (dIdx 0 q₁)) = f (w1Sub (dIdx 0 q₂)) →
            f ⟨lagW3 (dIdx 0 r₁), lagW3_ne_top4V _⟩ = f ⟨lagW3 (dIdx 0 r₂), lagW3_ne_top4V _⟩ →
            eval f (topASub P) = 0 ∧ eval f (topBSub P) = 0 := by
        have ⟨_, _, h0r1, h0r2, _, hq1r1, hq1r2, hq2r1, hq2r2, _⟩ := fin5_card5_pairs hdisj
        set e₁ := w2Init 0 q₁ hq1
        set e₂ := w2Init 0 q₂ hq2
        set φ := pairCollapse5 e₁ e₂
        set eW := w2Init q₁ q₂ hqq
        have hφ_low_r1 (u : NonTop4) : φ (lowerInitSub r₁ u) = lowerInitSub r₁ (pairCollapse4 u₁ u₂ u) := by
          dsimp only [φ, pairCollapse5, pairCollapse4]
          by_cases h2 : u = u₂
          · subst h2; rw [hu2_1, ite_eq_left rfl, ite_eq_left rfl, hu1_1]
          · have hne : lowerInitSub r₁ u ≠ e₂ := fun heq ↦ h2 (lowerInitSub_injective r₁ (heq.trans hu2_1.symm))
            rw [ite_eq_right hne, ite_eq_right h2]
        have hφ_low_r2 (u : NonTop4) : φ (lowerInitSub r₂ u) = lowerInitSub r₂ (pairCollapse4 u₁ u₂ u) := by
          dsimp only [φ, pairCollapse5, pairCollapse4]
          by_cases h2 : u = u₂
          · subst h2; rw [hu2_2, ite_eq_left rfl, ite_eq_left rfl, hu1_2]
          · have hne : lowerInitSub r₂ u ≠ e₂ := fun heq ↦ h2 (lowerInitSub_injective r₂ (heq.trans hu2_2.symm))
            rw [ite_eq_right hne, ite_eq_right h2]
        have hlow_A_ne (m : Fin 5) : rename φ (lowerA4 (polyFn P) m) ≠ 0 := by
          rw [lowerA4_eq_rename_topASub h.multiAffine, rename_rename]
          by_cases hm1 : m = r₁
          · rcases hm1.symm with rfl; intro h0
            rw [show (φ ∘ lowerInitSub r₁) = (lowerInitSub r₁ ∘ pairCollapse4 u₁ u₂) from funext hφ_low_r1,
              ← rename_rename] at h0
            exact hA_H (rename_injective _ (lowerInitSub_injective r₁) (by rw [h0, map_zero]))
          · by_cases hm2 : m = r₂
            · rcases hm2.symm with rfl; intro h0
              rw [show (φ ∘ lowerInitSub r₂) = (lowerInitSub r₂ ∘ pairCollapse4 u₁ u₂) from funext hφ_low_r2,
                ← rename_rename] at h0
              exact hA_H (rename_injective _ (lowerInitSub_injective r₂) (by rw [h0, map_zero]))
            · have hmem : m = 0 ∨ m = q₁ ∨ m = q₂ := fin5_mem_of_card5_ne2 hdisj hm1 hm2
              intro h0
              exact (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).1
                (rename_injective _ (pairCollapse5_w2_lower_inj hq1 hq2 hqq hdisj hmem) (by rw [h0, map_zero]))
        -- First prove `clearedCollapseUpper P φ 0 (topASub P) = 0 ∧ clearedCollapseUpper P φ 0 (topBSub P) = 0`!
        -- Otherwise `wronskian_zero_at_collapseUpper_of_edgeY5` on `(r₁, 0)` kills `wronskianSub P y0` on `upper r₁`,
        -- which sweeps all of `K^15` via `(eW, edgeY5 r₁ 0, edgeY5 r₁ q₁, edgeY5 r₁ q₂)`!
        have hup0_both_zero : clearedCollapseUpper P φ 0 (topASub P) = 0 ∧ clearedCollapseUpper P φ 0 (topBSub P) = 0 := by
          by_contra hne0
          have hAB0_or : clearedCollapseUpper P φ 0 (topASub P) ≠ 0 ∨ clearedCollapseUpper P φ 0 (topBSub P) ≠ 0 :=
            not_and_or.mp hne0
          obtain ⟨G0, hG0_ne, hG0_eval⟩ : ∃ G0 : MvPolynomial (InitialVertex 4) K, G0 ≠ 0 ∧
              ∀ a0 : InitialData 4 K, (∀ k : Fin 5, eval (a0 ∘ φ) (lowerA4 (polyFn P) k) ≠ 0) → eval a0 G0 ≠ 0 →
                (eval (collapseUpperProf P φ a0 0) (topASub P) ≠ 0 ∨
                  eval (collapseUpperProf P φ a0 0) (topBSub P) ≠ 0) := by
            rcases hAB0_or with h1 | h1
            · exact ⟨_, h1, fun a0 ha0_low hG ↦ by
                rw [eval_clearedCollapseUpper φ 0 _ hAdeg a0 ha0_low] at hG; exact Or.inl (right_ne_zero_of_mul hG)⟩
            · exact ⟨_, h1, fun a0 ha0_low hG ↦ by
                rw [eval_clearedCollapseUpper φ 0 _ hBdeg a0 ha0_low] at hG; exact Or.inr (right_ne_zero_of_mul hG)⟩
          have hr1_ne_0 : r₁ ≠ 0 := h0r1.symm
          have hr1_ne_q1 : r₁ ≠ q₁ := hq1r1.symm
          have hr1_ne_q2 : r₁ ≠ q₂ := hq2r1.symm
          let Gopen : MvPolynomial (InitialVertex 4) K :=
            G0 * rename (φ ∘ lowerInitSub 0) (wronskianSub P ⟨lagW3 (dIdx 0 r₁), lagW3_ne_top4V _⟩)
          have hGopen_ne : Gopen ≠ 0 := by
            refine mul_ne_zero hG0_ne fun h0 ↦ wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _
              (rename_injective _ (pairCollapse5_w2_lower_inj hq1 hq2 hqq hdisj (Or.inl rfl)) (by rw [h0, map_zero]))
          -- Build 4-var triangular sweep on `upper r₁`: `0 ↦ r₂ (var eW)`, `1 ↦ 0 (edgeY5 r₁ 0)`, `2 ↦ q₁`, `3 ↦ q₂`!
          let k4 : Fin 4 → Fin 5 := ![r₂, 0, q₁, q₂]
          obtain ⟨π, hπ_succ⟩ : ∃ π : Fin 4 ≃ Fin 4, ∀ i : Fin 4, r₁.succAbove (π i) = k4 i := by
            have hk_ne (t : Fin 4) : k4 t ≠ r₁ := by
              fin_cases t <;> dsimp only [k4]
              · exact hr.symm
              · exact h0r1
              · exact hq1r1
              · exact hq2r1
            have hinj : Function.Injective (fun i : Fin 4 ↦ dIdx r₁ (k4 i)) := by
              have hne_lt (i j : Fin 4) (hij : i < j) : k4 i ≠ k4 j :=
                fin4_lt_cases (P := fun a b ↦ k4 a ≠ k4 b) h0r2.symm hq1r2.symm hq2r2.symm hq1 hq2 hqq i j hij
              intro i j heq
              have heq' := dIdx_injective_on_ne (hk_ne i) (hk_ne j) heq
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact hne_lt i j hlt heq'
              · exact hne_lt j i hgt heq'.symm
            refine ⟨Equiv.ofBijective (fun i : Fin 4 ↦ dIdx r₁ (k4 i)) ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩, fun i ↦ ?_⟩
            exact succAbove_dIdx_b3 r₁ (k4 i) (hk_ne i)
          let v4 : Fin 4 → InitialVertex 4 :=
            ![eW, edgeY5 r₁ 0 hr1_ne_0, edgeY5 r₁ q₁ hr1_ne_q1, edgeY5 r₁ q₂ hr1_ne_q2]
          -- Clean 10-line choice of `t₁', t₂'` avoiding roots of `lowerA4 r₂` in `wVar` AND keeping `p0(t₁') q0(t₂') ≠ p0(t₂') q0(t₁')`!
          have hex_t12 : ∃ (a₀ : InitialData 4 K) (s₁ s₂ : K),
              eval a₀ Gopen ≠ 0 ∧
              (∀ m : Fin 5, eval (a₀ ∘ φ) (lowerA4 (polyFn P) m) ≠ 0) ∧
              eval (a₀ ∘ φ ∘ lowerInitSub 0) (wronskianSub P ⟨lagW3 (dIdx 0 r₁), lagW3_ne_top4V _⟩) ≠ 0 ∧
              eval (a₀ ∘ φ ∘ lowerInitSub q₁) (wronskianSub P ⟨lagW3 (dIdx q₁ r₁), lagW3_ne_top4V _⟩) ≠ 0 ∧
              eval (a₀ ∘ φ ∘ lowerInitSub q₂) (wronskianSub P ⟨lagW3 (dIdx q₂ r₁), lagW3_ne_top4V _⟩) ≠ 0 ∧
              eval (update a₀ eW s₁ ∘ φ) (lowerB4 (polyFn P) r₂) * eval (update a₀ eW s₂ ∘ φ) (lowerA4 (polyFn P) r₂) ≠
              eval (update a₀ eW s₂ ∘ φ) (lowerB4 (polyFn P) r₂) * eval (update a₀ eW s₁ ∘ φ) (lowerA4 (polyFn P) r₂) := by
            let ProdW : MvPolynomial (InitialVertex 4) K :=
              Gopen * (∏ m : Fin 5, rename φ (lowerA4 (polyFn P) m)) *
              rename (φ ∘ lowerInitSub q₁) (wronskianSub P ⟨lagW3 (dIdx q₁ r₁), lagW3_ne_top4V _⟩) *
              rename (φ ∘ lowerInitSub q₂) (wronskianSub P ⟨lagW3 (dIdx q₂ r₁), lagW3_ne_top4V _⟩)
            have hProdW_ne : ProdW ≠ 0 := by
              refine mul_ne_zero (mul_ne_zero (mul_ne_zero hGopen_ne
                (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow_A_ne m)) ?_) ?_
              · intro h0; exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _
                  (rename_injective _ (pairCollapse5_w2_lower_inj hq1 hq2 hqq hdisj (Or.inr (Or.inl rfl))) (by rw [h0, map_zero]))
              · intro h0; exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _
                  (rename_injective _ (pairCollapse5_w2_lower_inj hq1 hq2 hqq hdisj (Or.inr (Or.inr rfl))) (by rw [h0, map_zero]))
            obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hProdW_ne
            dsimp only [ProdW] at ha₀; rw [map_mul, map_mul, map_mul, map_prod] at ha₀
            have ha₀_G : eval a₀ Gopen ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).1).1
            have ha₀_low (m : Fin 5) : eval (a₀ ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
              have hm := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
                (mul_ne_zero_iff.mp ha₀).1).1).2) m (Finset.mem_univ m)
              rwa [eval_rename] at hm
            have ha₀_W0 : eval (a₀ ∘ φ ∘ lowerInitSub 0) (wronskianSub P ⟨lagW3 (dIdx 0 r₁), lagW3_ne_top4V _⟩) ≠ 0 := by
              dsimp only [Gopen] at ha₀_G; rw [map_mul, eval_rename] at ha₀_G; exact (mul_ne_zero_iff.mp ha₀_G).2
            have ha₀_Wq1 : eval (a₀ ∘ φ ∘ lowerInitSub q₁) (wronskianSub P ⟨lagW3 (dIdx q₁ r₁), lagW3_ne_top4V _⟩) ≠ 0 := by
              have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).2; rwa [eval_rename] at h1
            have ha₀_Wq2 : eval (a₀ ∘ φ ∘ lowerInitSub q₂) (wronskianSub P ⟨lagW3 (dIdx q₂ r₁), lagW3_ne_top4V _⟩) ≠ 0 := by
              have h1 := (mul_ne_zero_iff.mp ha₀).2; rwa [eval_rename] at h1
            -- Now look at univariate polynomials `fA(x) = lowerA4 r₂(a₀[eW := x] ∘ φ)`, `fp(x) = p0(g0[w12 := x])`, `fq(x) = q0(g0[w12 := x])`!
            let fA : Polynomial K := aeval (fun w ↦ if w = eW then Polynomial.X else Polynomial.C (a₀ w)) (rename φ (lowerA4 (polyFn P) r₂))
            let fp : Polynomial K := aeval (fun x ↦ if x = w12 then Polynomial.X else Polynomial.C (g0 x)) p0
            let fq : Polynomial K := aeval (fun x ↦ if x = w12 then Polynomial.X else Polynomial.C (g0 x)) q0
            have hev_fA (s : K) : fA.eval s = eval (update a₀ eW s ∘ φ) (lowerA4 (polyFn P) r₂) := by
              dsimp only [fA]
              have h1 : (aeval (fun w ↦ if w = eW then Polynomial.X else Polynomial.C (a₀ w)) (rename φ (lowerA4 (polyFn P) r₂))).eval s =
                  eval (fun w ↦ (if w = eW then Polynomial.X else Polynomial.C (a₀ w)).eval s) (rename φ (lowerA4 (polyFn P) r₂)) := by
                exact poly_eval_aeval_b3 _ _ _
              rw [h1, eval_rename]; refine congrArg (fun g ↦ MvPolynomial.eval (g ∘ φ) (lowerA4 (polyFn P) r₂)) (funext fun w ↦ ?_)
              by_cases hw : w = eW <;> simp [hw, update_of_ne]
            have hev_fp (s : K) : fp.eval s = eval (update g0 w12 s) p0 := by
              dsimp only [fp]
              have h1 : (aeval (fun x ↦ if x = w12 then Polynomial.X else Polynomial.C (g0 x)) p0).eval s =
                  eval (fun x ↦ (if x = w12 then Polynomial.X else Polynomial.C (g0 x)).eval s) p0 := by
                exact poly_eval_aeval_b3 _ _ _
              rw [h1]; refine congrArg (fun g ↦ MvPolynomial.eval g p0) (funext fun x ↦ ?_)
              by_cases hx : x = w12 <;> simp [hx, update_of_ne]
            have hev_fq (s : K) : fq.eval s = eval (update g0 w12 s) q0 := by
              dsimp only [fq]
              have h1 : (aeval (fun x ↦ if x = w12 then Polynomial.X else Polynomial.C (g0 x)) q0).eval s =
                  eval (fun x ↦ (if x = w12 then Polynomial.X else Polynomial.C (g0 x)).eval s) q0 := by
                exact poly_eval_aeval_b3 _ _ _
              rw [h1]; refine congrArg (fun g ↦ MvPolynomial.eval g q0) (funext fun x ↦ ?_)
              by_cases hx : x = w12 <;> simp [hx, update_of_ne]
            have hfA_ne : fA ≠ 0 := fun h0 ↦ ha₀_low r₂ (by
              have := congrArg (Polynomial.eval (a₀ eW)) h0; rwa [Polynomial.eval_zero, hev_fA, update_eq_self] at this)
            have hfp_ne : fp ≠ 0 := fun h0 ↦ hp0_ne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
              (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun f _ ↦ by
                have := congrArg (Polynomial.eval (f w12)) h0
                rw [Polynomial.eval_zero, hev_fp] at this
                rw [← this]; dsimp only [p0]; rw [eval_aeval_eq, eval_aeval_eq]
                refine congrArg (fun g ↦ MvPolynomial.eval g A0) (funext fun x ↦ ?_)
                by_cases hx : x = w12 <;> simp [hx])
            have hinf := rat_image_infinite hfp_ne hfA_ne ⟨t₁, t₂, by rwa [hev_fq, hev_fp, hev_fq, hev_fp]⟩
            obtain ⟨z1, hz1⟩ := hinf.nonempty
            obtain ⟨z2, hz2⟩ := (hinf.diff (Set.finite_singleton z1)).nonempty
            rcases hz1 with ⟨s₁, hps1, hAs1, rfl⟩
            rcases hz2.1 with ⟨s₂, hps2, hAs2, hz2_eq⟩
            have hz_ne : -fq.eval s₁ / fp.eval s₁ ≠ -fq.eval s₂ / fp.eval s₂ := fun heq ↦ hz2.2 (hz2_eq.symm.trans heq.symm)
            rw [hev_fA] at hAs1 hAs2
            have hB_rel (s : K) :
                eval (update a₀ eW s ∘ φ) (lowerB4 (polyFn P) r₂) * fp.eval s =
                eval (update a₀ eW s ∘ φ) (lowerA4 (polyFn P) r₂) * fq.eval s := by
              rw [lowerA4_eq_rename_topASub h.multiAffine, lowerB4_eq_rename_topBSub h.multiAffine,
                eval_rename, eval_rename, hev_fp, hev_fq]
              have hcomp : ((update a₀ eW s ∘ φ) ∘ lowerInitSub r₂) u₁ = ((update a₀ eW s ∘ φ) ∘ lowerInitSub r₂) u₂ := by
                dsimp only [Function.comp_apply]; rw [hφ_low_r2 u₁, hφ_low_r2 u₂]; simp [pairCollapse4]
              have hrel := hH_pq ((update a₀ eW s ∘ φ) ∘ lowerInitSub r₂) hcomp
              rw [hpW_eq, hqW_eq] at hrel
              have hwval : ((update a₀ eW s ∘ φ) ∘ lowerInitSub r₂) wVar = s := by
                dsimp only [Function.comp_apply]; rw [hw_2]
                have hne_e2 : eW ≠ e₂ := fun heq ↦ by
                  have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) heq
                  have hb1 : eW.1 0 = false := by dsimp only [eW]; simp [w2Init, hq1, hq2]
                  have hb2 : e₂.1 0 = true := by dsimp only [e₂]; simp [w2Init]
                  exact Bool.false_ne_true (hb1.symm.trans (h1.trans hb2))
                simp [φ, pairCollapse5, hne_e2]
              rwa [hwval] at hrel
            refine ⟨a₀, s₁, s₂, ha₀_G, ha₀_low, ha₀_W0, ha₀_Wq1, ha₀_Wq2, fun heq ↦ hz_ne ?_⟩
            rw [div_eq_div_iff hps1 hps2]
            have h1 := hB_rel s₁; have h2 := hB_rel s₂
            have hmul : (eval (update a₀ eW s₁ ∘ φ) (lowerA4 (polyFn P) r₂) *
                eval (update a₀ eW s₂ ∘ φ) (lowerA4 (polyFn P) r₂)) *
                ((-fq.eval s₁) * fp.eval s₂ - (-fq.eval s₂) * fp.eval s₁) = 0 := by
              linear_combination
                eval (update a₀ eW s₂ ∘ φ) (lowerA4 (polyFn P) r₂) * fp.eval s₂ * h1 -
                eval (update a₀ eW s₁ ∘ φ) (lowerA4 (polyFn P) r₂) * fp.eval s₁ * h2 -
                fp.eval s₁ * fp.eval s₂ * heq
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hAs1 hAs2))
          obtain ⟨a₀, s₁, s₂, ha₀_G, ha₀_low, ha₀_W0, ha₀_Wq1, ha₀_Wq2, hnc_r2⟩ := hex_t12
          have hZ1_indep (a0 : InitialData 4 K) (val : K) :
              eval (update a0 (edgeY5 r₁ 0 hr1_ne_0) val ∘ φ) (lowerB4 (polyFn P) r₁) *
                eval (a0 ∘ φ) (lowerA4 (polyFn P) r₁) =
              eval (a0 ∘ φ) (lowerB4 (polyFn P) r₁) *
                eval (update a0 (edgeY5 r₁ 0 hr1_ne_0) val ∘ φ) (lowerA4 (polyFn P) r₁) := by
            have hslot : lowerInitSub r₁ y0 = edgeY5 r₁ 0 hr1_ne_0 := by
              have hd0 : dIdx r₁ 0 = 0 := (by decide : ∀ r : Fin 5, r ≠ 0 → dIdx r 0 = 0) r₁ hr1_ne_0
              simpa only [y0, hd0] using (edgeY5_eq_lowerInit r₁ 0 hr1_ne_0).symm
            have hupd : ((update a0 (edgeY5 r₁ 0 hr1_ne_0) val ∘ φ) ∘ lowerInitSub r₁) =
                update (a0 ∘ lowerInitSub r₁) y0 val ∘ pairCollapse4 u₁ u₂ := by
              funext u; dsimp only [Function.comp_apply]; rw [hφ_low_r1 u]
              by_cases hu : pairCollapse4 u₁ u₂ u = y0
              · rw [hu, hslot, update_self, update_self]
              · rw [update_of_ne hu, update_of_ne (fun heq ↦ hu (lowerInitSub_injective r₁ (heq.trans hslot.symm)))]; rfl
            have hbase : ((a0 ∘ φ) ∘ lowerInitSub r₁) = (a0 ∘ lowerInitSub r₁) ∘ pairCollapse4 u₁ u₂ :=
              funext fun u ↦ by dsimp only [Function.comp_apply]; rw [hφ_low_r1 u]
            rw [lowerA4_eq_rename_topASub h.multiAffine, lowerB4_eq_rename_topBSub h.multiAffine,
              eval_rename, eval_rename, eval_rename, eval_rename, hupd, hbase]
            exact pair_indep_of_wronskianZeroOnPair h.multiAffine
              (by intro heq; have h1 := congrArg (lowerInitSub r₁) heq; rw [hu1_1] at h1
                  have : Cube.weight (lowerInitSub r₁ y0).1 = 3 := by
                    rw [lowerInitSub_weight]; exact weight_lagW3 0
                  have h2 : Cube.weight (w2Init 0 q₁ hq1).1 = 2 := w2Init_weight_eq 0 q₁ hq1
                  rw [h1] at this; have h3 := this.symm.trans h2; omega)
              (by intro heq; have h1 := congrArg (lowerInitSub r₁) heq; rw [hu2_1] at h1
                  have : Cube.weight (lowerInitSub r₁ y0).1 = 3 := by
                    rw [lowerInitSub_weight]; exact weight_lagW3 0
                  have h2 : Cube.weight (w2Init 0 q₂ hq2).1 = 2 := w2Init_weight_eq 0 q₂ hq2
                  rw [h1] at this; have h3 := this.symm.trans h2; omega)
              hW_y0_H (a0 ∘ lowerInitSub r₁) val
          have hφ_eq_eW (w : InitialVertex 4) : φ w = eW → w = eW := by
            dsimp only [φ, pairCollapse5]; split_ifs with h2
            · intro heq
              have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) heq
              have hb1 : (w2Init 0 q₁ hq1).1 0 = true := by simp [w2Init]
              have hb2 : eW.1 0 = false := by dsimp only [eW]; simp [w2Init, hq1, hq2]
              exact absurd (hb1.symm.trans (h1.trans hb2)) (by decide)
            · exact id
          have hW_y0_all : wronskianSub P ⟨lagW3 (dIdx r₁ 0), lagW3_ne_top4V _⟩ = 0 := by
            refine eval_zero_of_triangular_sweep h.multiAffine φ r₁ π v4
              (pairCollapse5_w2_upper_inj hq1 hq2 hqq hdisj hr1_ne_0)
              (by have hne_lt (i j : Fin 4) (hij : i < j) : v4 i ≠ v4 j := by
                    refine fin4_lt_cases (P := fun a b ↦ v4 a ≠ v4 b) ?_ ?_ ?_ ?_ ?_ ?_ i j hij
                    · intro heq; simp only [v4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                        Matrix.head_cons, Matrix.tail_cons] at heq
                      have h1 := congrArg (fun x : InitialVertex 4 ↦ Cube.weight x.1) heq
                      rw [w2Init_weight_eq, edgeY5_weight_eq] at h1; omega
                    · intro heq; simp only [v4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                        Matrix.head_cons, Matrix.tail_cons] at heq
                      have h1 := congrArg (fun x : InitialVertex 4 ↦ Cube.weight x.1) heq
                      rw [w2Init_weight_eq, edgeY5_weight_eq] at h1; omega
                    · intro heq; simp only [v4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                        Matrix.head_cons, Matrix.tail_cons] at heq
                      have h1 := congrArg (fun x : InitialVertex 4 ↦ Cube.weight x.1) heq
                      rw [w2Init_weight_eq, edgeY5_weight_eq] at h1; omega
                    · intro heq; simp only [v4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                        Matrix.head_cons, Matrix.tail_cons] at heq
                      have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) heq
                      have h2 : (edgeY5 r₁ 0 hr1_ne_0).1 0 = false := by simp [edgeY5_val]
                      have h3 : (edgeY5 r₁ q₁ hr1_ne_q1).1 0 = true := by simp [edgeY5_val, hr1_ne_0.symm, hq1]
                      exact Bool.false_ne_true (h2.symm.trans (h1.trans h3))
                    · intro heq; simp only [v4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                        Matrix.head_cons, Matrix.tail_cons] at heq
                      have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) heq
                      have h2 : (edgeY5 r₁ 0 hr1_ne_0).1 0 = false := by simp [edgeY5_val]
                      have h3 : (edgeY5 r₁ q₂ hr1_ne_q2).1 0 = true := by simp [edgeY5_val, hr1_ne_0.symm, hq2]
                      exact Bool.false_ne_true (h2.symm.trans (h1.trans h3))
                    · intro heq; simp only [v4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                        Matrix.head_cons, Matrix.tail_cons] at heq
                      have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 q₁) heq
                      have h2 : (edgeY5 r₁ q₁ hr1_ne_q1).1 q₁ = false := by simp [edgeY5_val]
                      have h3 : (edgeY5 r₁ q₂ hr1_ne_q2).1 q₁ = true := by simp [edgeY5_val, hr1_ne_q1.symm, hqq]
                      exact Bool.false_ne_true (h2.symm.trans (h1.trans h3))
                  intro i j heq; by_contra hne
                  rcases lt_or_gt_of_ne hne with hlt | hgt
                  · exact hne_lt i j hlt heq
                  · exact hne_lt j i hgt heq.symm)
              (by intro i u hw
                  match i with
                  | 0 =>
                    intro heq; have h0 := hφ_eq_eW _ heq
                    have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 r₁) h0
                    have h2 : eW.1 r₁ = false := by dsimp only [eW]; simp [w2Init, hr1_ne_q1, hr1_ne_q2]
                    simp [h2] at h1
                  | 1 => exact pairCollapse5_w2_upper_ne_edgeY5 hq1 hq2 hr1_ne_0 u hw
                  | 2 => exact pairCollapse5_w2_upper_ne_edgeY5 hq1 hq2 hr1_ne_q1 u hw
                  | 3 => exact pairCollapse5_w2_upper_ne_edgeY5 hq1 hq2 hr1_ne_q2 u hw)
              (by intro i j hij u; rw [hπ_succ i]
                  refine fin4_lt_cases (P := fun a b ↦ φ (lowerInitSub (k4 a) u) ≠ v4 b) ?_ ?_ ?_ ?_ ?_ ?_ i j hij
                  · exact pairCollapse5_w2_lower_ne_edgeY5 hq1 hq2 (hrk := hr1_ne_0) hr.symm h0r2.symm u
                  · exact pairCollapse5_w2_lower_ne_edgeY5 hq1 hq2 (hrk := hr1_ne_q1) hr.symm hq1r2.symm u
                  · exact pairCollapse5_w2_lower_ne_edgeY5 hq1 hq2 (hrk := hr1_ne_q2) hr.symm hq2r2.symm u
                  · exact pairCollapse5_w2_lower_ne_edgeY5 hq1 hq2 (hrk := hr1_ne_q1) h0r1 hq1 u
                  · exact pairCollapse5_w2_lower_ne_edgeY5 hq1 hq2 (hrk := hr1_ne_q2) h0r1 hq2 u
                  · exact pairCollapse5_w2_lower_ne_edgeY5 hq1 hq2 (hrk := hr1_ne_q2) hq1r1 hqq u)
              Gopen a₀ ha₀_G ha₀_low (fun i ↦ ?_) (wronskianSub P ⟨lagW3 (dIdx r₁ 0), lagW3_ne_top4V _⟩) ?_
            · rw [hπ_succ i]; match i with
              | 0 => exact ⟨s₁, s₂, hnc_r2⟩
              | 1 =>
                exact exists_nc_of_wronskian_at_slot h.multiAffine φ 0 (edgeY5 r₁ 0 hr1_ne_0)
                  ⟨lagW3 (dIdx 0 r₁), lagW3_ne_top4V _⟩ (pairCollapse5_w2_lower_eq_edgeY5_iff hq1 hq2 hr1_ne_0) a₀ ha₀_W0
              | 2 =>
                exact exists_nc_of_wronskian_at_slot h.multiAffine φ q₁ (edgeY5 r₁ q₁ hr1_ne_q1)
                  ⟨lagW3 (dIdx q₁ r₁), lagW3_ne_top4V _⟩ (pairCollapse5_w2_lower_eq_edgeY5_iff hq1 hq2 hr1_ne_q1) a₀ ha₀_Wq1
              | 3 =>
                exact exists_nc_of_wronskian_at_slot h.multiAffine φ q₂ (edgeY5 r₁ q₂ hr1_ne_q2)
                  ⟨lagW3 (dIdx q₂ r₁), lagW3_ne_top4V _⟩ (pairCollapse5_w2_lower_eq_edgeY5_iff hq1 hq2 hr1_ne_q2) a₀ ha₀_Wq2
            · intro a0 ha0_G ha0_low
              dsimp only [Gopen] at ha0_G; rw [map_mul, eval_rename] at ha0_G
              have hG0_a : eval a0 G0 ≠ 0 := (mul_ne_zero_iff.mp ha0_G).1
              have hW0_a : eval (a0 ∘ φ ∘ lowerInitSub 0) (wronskianSub P ⟨lagW3 (dIdx 0 r₁), lagW3_ne_top4V _⟩) ≠ 0 :=
                (mul_ne_zero_iff.mp ha0_G).2
              have hAB0_a : eval (collapseUpperProf P φ a0 0) (topASub P) ≠ 0 ∨
                  eval (collapseUpperProf P φ a0 0) (topBSub P) ≠ 0 := hG0_eval a0 ha0_low hG0_a
              exact wronskian_zero_at_collapseUpper_of_edgeY5 h φ hr1_ne_0
                (pairCollapse5_w2_eq_edgeY5_iff hq1 hq2 hr1_ne_0) hZ1_indep a0 ha0_low hW0_a hAB0_a
          exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _ hW_y0_all
        -- Now from `hup0_both_zero`: on `upper 0`, `u_{dIdx 0 q₁} = u_{dIdx 0 q₂}`, `Z_{q₁}, Z_{q₂}` sweep `K²`,
        -- AND `Z_{r₁} = Z_{r₂} = -q0(a eW)/p0(a eW)` sweeps infinitely many values via `eW ∉ upper_lt 0`!
        -- Therefore `A` and `B` BOTH vanish on `{u_{dIdx 0 q₁} = u_{dIdx 0 q₂}, y_{dIdx 0 r₁} = y_{dIdx 0 r₂}}`!
        have hvan_R (R : MvPolynomial NonTop4 K) (hRdeg : ∀ v, R.degreeOf v ≤ 1)
            (hR0 : clearedCollapseUpper P φ 0 R = 0) :
            ∀ f : NonTop4 → K,
              f (w1Sub (dIdx 0 q₁)) = f (w1Sub (dIdx 0 q₂)) →
              f ⟨lagW3 (dIdx 0 r₁), lagW3_ne_top4V _⟩ = f ⟨lagW3 (dIdx 0 r₂), lagW3_ne_top4V _⟩ →
              eval f R = 0 := by
          -- Define the 2-pair collapse `ψ : NonTop4 → NonTop4` collapsing `u_{q2} ↦ u_{q1}` and `y_{r2} ↦ y_{r1}`!
          let uq1 := w1Sub (dIdx 0 q₁)
          let uq2 := w1Sub (dIdx 0 q₂)
          let yr1 : NonTop4 := ⟨lagW3 (dIdx 0 r₁), lagW3_ne_top4V _⟩
          let yr2 : NonTop4 := ⟨lagW3 (dIdx 0 r₂), lagW3_ne_top4V _⟩
          let ψ : NonTop4 → NonTop4 := pairCollapse4 yr1 yr2 ∘ pairCollapse4 uq1 uq2
          suffices hRψ : rename ψ R = 0 by
            intro f hf1 hf2
            have hcomp : f ∘ ψ = f := by
              funext x; dsimp only [Function.comp_apply, ψ, pairCollapse4]
              by_cases hx1 : x = uq2
              · subst hx1
                have hne_uq1_yr2 : uq1 ≠ yr2 := fun heq ↦ by
                  have h1 := congrArg (fun x : NonTop4 ↦ Cube.weight x.1) heq
                  rw [w1Sub_weight, weight_lagW3] at h1; omega
                rw [ite_eq_left rfl, ite_eq_right hne_uq1_yr2, hf1]
              · rw [ite_eq_right hx1]; by_cases hx2 : x = yr2
                · subst hx2; rw [ite_eq_left rfl, hf2]
                · rw [ite_eq_right hx2]
            have := congrArg (MvPolynomial.eval f) hRψ
            rwa [map_zero, eval_rename, hcomp] at this
          -- Lift `a` with `lower 0..4` avoiding `lowerA4 = 0`, sweep `(eW, edgeY5 0 q₁, edgeY5 0 q₂)`!
          let f_to_a (g : NonTop4 → K) : InitialData 4 K := fun w ↦
            if hbit : w.1 0 = true then g ⟨Fin.removeNth 0 w.1, by
              have hlt := w.2
              have hw : Cube.weight (Fin.removeNth 0 w.1) + 1 = Cube.weight w.1 := by
                have := Cube.CountingCompletion.weight_insertNth (0 : Fin 5) true (Fin.removeNth 0 w.1)
                rw [← hbit, Fin.insertNth_self_removeNth] at this; simpa [add_comm] using this.symm
              intro h4; have : Cube.weight (Fin.removeNth 0 w.1) = 4 := by rw [h4]; decide
              omega⟩
            else 0
          -- Even cleaner: prove `aeval sub_z (rename ψ R) = 0` for `z : Fin 3 → K` on the nonempty open set `ProdOpen`,
          -- using 3-step infinite-set peeling on `(eW, edgeY5 0 q₁, edgeY5 0 q₂)`!
          have hProd_ne : (∏ m : Fin 5, rename φ (lowerA4 (polyFn P) m)) *
              rename (φ ∘ lowerInitSub q₁) (wronskianSub P ⟨lagW3 (dIdx q₁ 0), lagW3_ne_top4V _⟩) *
              rename (φ ∘ lowerInitSub q₂) (wronskianSub P ⟨lagW3 (dIdx q₂ 0), lagW3_ne_top4V _⟩) ≠ 0 := by
            refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow_A_ne m) ?_) ?_
            · intro h0; exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _
                (rename_injective _ (pairCollapse5_w2_lower_inj hq1 hq2 hqq hdisj (Or.inr (Or.inl rfl))) (by rw [h0, map_zero]))
            · intro h0; exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _
                (rename_injective _ (pairCollapse5_w2_lower_inj hq1 hq2 hqq hdisj (Or.inr (Or.inr rfl))) (by rw [h0, map_zero]))
          -- Note: `eval (collapseUpperProf P φ a 0) R = 0` for EVERY `a` with `∀ m, eval (a ∘ φ) (lowerA4 m) ≠ 0`!
          have hvan_up0 (a : InitialData 4 K) (ha : ∀ m : Fin 5, eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0) :
              eval (collapseUpperProf P φ a 0) R = 0 := by
            have hev := congrArg (MvPolynomial.eval a) hR0
            rw [map_zero, eval_clearedCollapseUpper φ 0 R hRdeg a ha] at hev
            exact (mul_eq_zero.mp hev).resolve_left (Finset.prod_ne_zero_iff.mpr fun m _ ↦ ha m)
          -- For any `a` with `eval a Prod ≠ 0`, `collapseUpperProf P φ a 0` has `y_{r1} = y_{r2} = -q0(a eW)/p0(a eW)`!
          let yq1 : NonTop4 := ⟨lagW3 (dIdx 0 q₁), lagW3_ne_top4V _⟩
          let yq2 : NonTop4 := ⟨lagW3 (dIdx 0 q₂), lagW3_ne_top4V _⟩
          let e_q1 := edgeY5 0 q₁ hq1
          let e_q2 := edgeY5 0 q₂ hq2
          have hall_z3 (z0 z1 z2 : K) :
              aeval (fun u : NonTop4 ↦
                if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 then
                  X (φ ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩)
                else if u = yq1 then C z1
                else if u = yq2 then C z2
                else C z0) R = 0 := by
            refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hProd_ne fun a ha ↦ ?_
            rw [map_mul, map_mul, map_prod] at ha
            have ha_low (m : Fin 5) : eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
              have hm := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1) m (Finset.mem_univ m)
              rwa [eval_rename] at hm
            have ha_Wq1 : eval (a ∘ φ ∘ lowerInitSub q₁) (wronskianSub P ⟨lagW3 (dIdx q₁ 0), lagW3_ne_top4V _⟩) ≠ 0 := by
              have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2; rwa [eval_rename] at h1
            have ha_Wq2 : eval (a ∘ φ ∘ lowerInitSub q₂) (wronskianSub P ⟨lagW3 (dIdx q₂ 0), lagW3_ne_top4V _⟩) ≠ 0 := by
              have h1 := (mul_ne_zero_iff.mp ha).2; rwa [eval_rename] at h1
            -- Define `Rz : MvPolynomial (Fin 3) K` (`X 0 = z0`, `X 1 = z1`, `X 2 = z2`) and peel `2, 1, 0`!
            let Rz : MvPolynomial (Fin 3) K :=
              aeval (fun u : NonTop4 ↦
                if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 then
                  C (a (φ ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩))
                else if u = yq1 then X 1
                else if u = yq2 then X 2
                else X 0) R
            have hRz_ev (w : Fin 3 → K) :
                eval w Rz = eval (fun u : NonTop4 ↦
                  if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 then
                    a (φ ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩)
                  else if u = yq1 then w 1
                  else if u = yq2 then w 2
                  else w 0) R := by
              dsimp only [Rz]; rw [eval_aeval_eq]; refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun u ↦ ?_)
              split_ifs <;> simp
            let mkA (t : Fin 3 → K) : InitialData 4 K := fun w ↦
              if w = eW then t 0 else if w = e_q1 then t 1 else if w = e_q2 then t 2 else a w
            let subT : InitialVertex 4 → MvPolynomial (Fin 3) K := fun w ↦
              if w = eW then X 0 else if w = e_q1 then X 1 else if w = e_q2 then X 2 else C (a w)
            have hsubT_ev (t : Fin 3 → K) (Q : MvPolynomial (InitialVertex 4) K) :
                eval t (aeval subT Q) = eval (mkA t) Q := by
              rw [eval_aeval_eq]; refine congrArg (fun g ↦ MvPolynomial.eval g Q) (funext fun w ↦ ?_)
              dsimp only [subT, mkA]; split_ifs <;> simp
            have hmkA_self : mkA ![a eW, a e_q1, a e_q2] = a := by
              funext w; dsimp only [mkA]; split_ifs with h0 h1 h2
              · rw [h0]; rfl
              · rw [h1]; rfl
              · rw [h2]; rfl
              · rfl
            let M : MvPolynomial (Fin 3) K :=
              (∏ m : Fin 5, aeval subT (rename φ (lowerA4 (polyFn P) m))) *
              aeval subT (rename (φ ∘ lowerInitSub q₁) (wronskianSub P ⟨lagW3 (dIdx q₁ 0), lagW3_ne_top4V _⟩)) *
              aeval subT (rename (φ ∘ lowerInitSub q₂) (wronskianSub P ⟨lagW3 (dIdx q₂ 0), lagW3_ne_top4V _⟩)) *
              aeval (fun x ↦ if x = w12 then X 0 else C (g0 x)) p0
            have hfp0_ne : aeval (fun x ↦ if x = w12 then (X 0 : MvPolynomial (Fin 3) K) else C (g0 x)) p0 ≠ 0 := by
              intro h0; refine hp0_ne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
                (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun f _ ↦ ?_)
              have := congrArg (MvPolynomial.eval ![f w12, 0, 0]) h0
              rw [map_zero, eval_aeval_eq] at this
              rw [← this]; dsimp only [p0]; rw [eval_aeval_eq, eval_aeval_eq]
              refine congrArg (fun g ↦ MvPolynomial.eval g A0) (funext fun x ↦ ?_)
              by_cases hx : x = w12 <;> simp [hx]
            have hM_ne : M ≠ 0 := by
              refine mul_ne_zero ?_ hfp0_ne
              intro h0; have hev := congrArg (MvPolynomial.eval ![a eW, a e_q1, a e_q2]) h0
              rw [map_zero, map_mul, map_mul, map_prod] at hev
              simp_rw [hsubT_ev, hmkA_self, eval_rename] at hev
              exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ ha_low m) ha_Wq1) ha_Wq2 hev
            -- At any `t` with `eval t M ≠ 0`, `Rz` vanishes at `(-q0(t 0)/p0(t 0), Z_{q1}(t), Z_{q2}(t))`!
            have hRz_van (t : Fin 3 → K) (htM : eval t M ≠ 0) :
                eval ![ -eval (update g0 w12 (t 0)) q0 / eval (update g0 w12 (t 0)) p0,
                        -eval (mkA t ∘ φ) (lowerB4 (polyFn P) q₁) / eval (mkA t ∘ φ) (lowerA4 (polyFn P) q₁),
                        -eval (mkA t ∘ φ) (lowerB4 (polyFn P) q₂) / eval (mkA t ∘ φ) (lowerA4 (polyFn P) q₂) ] Rz = 0 := by
              dsimp only [M] at htM; rw [map_mul, map_mul, map_mul, map_prod] at htM
              have hlow_t (m : Fin 5) : eval (mkA t ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
                have hm := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
                  (mul_ne_zero_iff.mp htM).1).1).1) m (Finset.mem_univ m)
                rwa [hsubT_ev, eval_rename] at hm
              have hp_t : eval (update g0 w12 (t 0)) p0 ≠ 0 := by
                have h1 := (mul_ne_zero_iff.mp htM).2
                rw [eval_aeval_eq] at h1
                convert h1 using 3; funext x; by_cases hx : x = w12 <;> simp [hx, update_of_ne]
              have hZ_r (r : Fin 5) (hφr : ∀ u, φ (lowerInitSub r u) = lowerInitSub r (pairCollapse4 u₁ u₂ u))
                  (hwr : lowerInitSub r wVar = eW) :
                  -eval (mkA t ∘ φ) (lowerB4 (polyFn P) r) / eval (mkA t ∘ φ) (lowerA4 (polyFn P) r) =
                  -eval (update g0 w12 (t 0)) q0 / eval (update g0 w12 (t 0)) p0 := by
                rw [div_eq_div_iff (hlow_t r) hp_t, lowerA4_eq_rename_topASub h.multiAffine,
                  lowerB4_eq_rename_topBSub h.multiAffine, eval_rename, eval_rename]
                have hcomp : ((mkA t ∘ φ) ∘ lowerInitSub r) u₁ = ((mkA t ∘ φ) ∘ lowerInitSub r) u₂ := by
                  dsimp only [Function.comp_apply]; rw [hφr u₁, hφr u₂]; simp [pairCollapse4]
                have hrel := hH_pq ((mkA t ∘ φ) ∘ lowerInitSub r) hcomp
                rw [hpW_eq, hqW_eq] at hrel
                have hwv : ((mkA t ∘ φ) ∘ lowerInitSub r) wVar = t 0 := by
                  dsimp only [Function.comp_apply]; rw [hwr]
                  have hne_e2 : eW ≠ e₂ := fun heq ↦ by
                    have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) heq
                    have hb1 : eW.1 0 = false := by dsimp only [eW]; simp [w2Init, hq1, hq2]
                    have hb2 : e₂.1 0 = true := by dsimp only [e₂]; simp [w2Init]
                    exact Bool.false_ne_true (hb1.symm.trans (h1.trans hb2))
                  simp [φ, pairCollapse5, hne_e2, mkA]
                rw [hwv] at hrel; linear_combination -hrel
              rw [hRz_ev]
              refine (congrArg (fun g ↦ MvPolynomial.eval g R) ?_).trans (hvan_up0 (mkA t) hlow_t)
              funext u; dsimp only [collapseUpperProf]
              split_ifs with hw h1 h2
              · dsimp only [mkA]
                have hneW : φ ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ ≠ eW := fun heq ↦ by
                  have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) heq
                  have hb2 : eW.1 0 = false := by dsimp only [eW]; simp [w2Init, hq1, hq2]
                  dsimp only [φ, pairCollapse5] at h1; split_ifs at h1
                  · have hb1 : e₁.1 0 = true := by dsimp only [e₁]; simp [w2Init]
                    exact Bool.false_ne_true (hb2.symm.trans (h1.symm.trans hb1))
                  · have hb1 : (Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true u.1) 0 = true := by simp
                    exact Bool.false_ne_true (hb2.symm.trans (h1.symm.trans hb1))
                have hne1 : φ ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ ≠ e_q1 :=
                  pairCollapse5_w2_upper_ne_edgeY5 hq1 hq2 hq1 u hw
                have hne2 : φ ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ ≠ e_q2 :=
                  pairCollapse5_w2_upper_ne_edgeY5 hq1 hq2 hq2 u hw
                rw [ite_eq_right hneW, ite_eq_right hne1, ite_eq_right hne2]
              · subst h1
                have hmiss : missCoord (Fin.insertNth (0 : Fin 5) true yq1.1) = q₁ := by
                  rw [missCoord_insertNth_true_wt3' 0 yq1.1 (weight_lagW3 _), lagW3Idx_lagW3]
                  exact succAbove_dIdx_b3 0 q₁ hq1.symm
                rw [hmiss]; rfl
              · subst h2
                have hmiss : missCoord (Fin.insertNth (0 : Fin 5) true yq2.1) = q₂ := by
                  rw [missCoord_insertNth_true_wt3' 0 yq2.1 (weight_lagW3 _), lagW3Idx_lagW3]
                  exact succAbove_dIdx_b3 0 q₂ hq2.symm
                rw [hmiss]; rfl
              · have hw3 : Cube.weight u.1 = 3 := by
                  have := weight_insertNth_true' 0 u.1; have := Cube.CountingCompletion.weight_le u.1
                  have h4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
                  omega
                have hmiss := missCoord_insertNth_true_wt3' 0 u.1 hw3
                have hor : missCoord (Fin.insertNth (0 : Fin 5) true u.1) = r₁ ∨
                    missCoord (Fin.insertNth (0 : Fin 5) true u.1) = r₂ := by
                  have hne0 : missCoord (Fin.insertNth (0 : Fin 5) true u.1) ≠ 0 := by
                    rw [hmiss]; exact Fin.succAbove_ne 0 _
                  have hneq1 : missCoord (Fin.insertNth (0 : Fin 5) true u.1) ≠ q₁ := fun heq ↦
                    h1 (Subtype.ext (by
                      have hsr : (0 : Fin 5).succAbove (dIdx 0 q₁) = q₁ := succAbove_dIdx_b3 0 q₁ hq1.symm
                      have hidx := Fin.succAbove_right_injective ((hmiss.symm.trans heq).trans hsr.symm)
                      rw [← lagW3_lagW3Idx' u.1 hw3, hidx]))
                  have hneq2 : missCoord (Fin.insertNth (0 : Fin 5) true u.1) ≠ q₂ := fun heq ↦
                    h2 (Subtype.ext (by
                      have hsr : (0 : Fin 5).succAbove (dIdx 0 q₂) = q₂ := succAbove_dIdx_b3 0 q₂ hq2.symm
                      have hidx := Fin.succAbove_right_injective ((hmiss.symm.trans heq).trans hsr.symm)
                      rw [← lagW3_lagW3Idx' u.1 hw3, hidx]))
                  set m := missCoord (Fin.insertNth (0 : Fin 5) true u.1)
                  have hmem : m ∈ ({(0 : Fin 5), q₁, q₂, r₁, r₂} : Finset (Fin 5)) := by
                    rw [Finset.eq_univ_of_card ({(0 : Fin 5), q₁, q₂, r₁, r₂} : Finset (Fin 5)) (by rw [hdisj, Fintype.card_fin])]; exact Finset.mem_univ m
                  simp only [Finset.mem_insert, Finset.mem_singleton, hne0, hneq1, hneq2, false_or] at hmem
                  exact hmem
                rcases hor with hm1 | hm2
                · rw [hm1]; exact (hZ_r r₁ hφ_low_r1 hw_1).symm
                · rw [hm2]; exact (hZ_r r₂ hφ_low_r2 hw_2).symm
            -- Peel `t 2` (via `e_q2`, sweeping `Z_{q2}`), then `t 1` (via `e_q1`, sweeping `Z_{q1}`), then `t 0` (via `eW`, sweeping `-q0/p0`)!
            let mkP (i : Fin 3) (t : Fin 3 → K) (Q : MvPolynomial (Fin 3) K) : Polynomial K :=
              aeval (fun j : Fin 3 ↦ if j = i then Polynomial.X else Polynomial.C (t j)) Q
            have hmkP_ev (i : Fin 3) (t : Fin 3 → K) (Q : MvPolynomial (Fin 3) K) (x : K) :
                (mkP i t Q).eval x = eval (update t i x) Q := by
              dsimp only [mkP]
              have h1 : (aeval (fun j : Fin 3 ↦ if j = i then Polynomial.X else Polynomial.C (t j)) Q).eval x =
                  eval (fun j ↦ (if j = i then Polynomial.X else Polynomial.C (t j)).eval x) Q := by
                exact poly_eval_aeval_b3 _ _ _
              rw [h1]; refine congrArg (fun g ↦ MvPolynomial.eval g Q) (funext fun j ↦ ?_)
              by_cases hj : j = i <;> simp [hj, update_of_ne]
            have hupd_mkA (i : Fin 3) (t : Fin 3 → K) (x : K) :
                mkA (update t i x) = update (mkA t) (![eW, e_q1, e_q2] i) x := by
              have hne01 : eW ≠ e_q1 := fun heq ↦ by
                have h1 := congrArg (fun x : InitialVertex 4 ↦ Cube.weight x.1) heq
                rw [w2Init_weight_eq, edgeY5_weight_eq] at h1; omega
              have hne02 : eW ≠ e_q2 := fun heq ↦ by
                have h1 := congrArg (fun x : InitialVertex 4 ↦ Cube.weight x.1) heq
                rw [w2Init_weight_eq, edgeY5_weight_eq] at h1; omega
              have hne12 : e_q1 ≠ e_q2 := fun heq ↦ by
                have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 q₁) heq
                have hb1 : e_q1.1 q₁ = false := by dsimp only [e_q1]; simp [edgeY5_val]
                have hb2 : e_q2.1 q₁ = true := by dsimp only [e_q2]; simp [edgeY5_val, hq1.symm, hqq]
                exact Bool.false_ne_true (hb1.symm.trans (h1.trans hb2))
              funext w; dsimp only [mkA]; match i with
              | 0 => by_cases hw : w = eW <;> simp [hw, hne01, hne01.symm, hne02, hne02.symm, hne12, hne12.symm, update_of_ne]
              | 1 => by_cases hw : w = e_q1 <;> simp [hw, hne01, hne01.symm, hne02, hne02.symm, hne12, hne12.symm, update_of_ne]
              | 2 => by_cases hw : w = e_q2 <;> simp [hw, hne01, hne01.symm, hne02, hne02.symm, hne12, hne12.symm, update_of_ne]
            have hRz0 : Rz = 0 := by
              -- Step 1: peel `2` (`e_q2`, which does NOT appear in `lower q₁` or `p0/q0`!)
              have hpeel2 (t : Fin 3 → K) (htM : eval t M ≠ 0) (y2 : K) :
                  eval ![ -eval (update g0 w12 (t 0)) q0 / eval (update g0 w12 (t 0)) p0,
                          -eval (mkA t ∘ φ) (lowerB4 (polyFn P) q₁) / eval (mkA t ∘ φ) (lowerA4 (polyFn P) q₁), y2 ] Rz = 0 := by
                let w : Fin 3 → K := ![ -eval (update g0 w12 (t 0)) q0 / eval (update g0 w12 (t 0)) p0,
                                        -eval (mkA t ∘ φ) (lowerB4 (polyFn P) q₁) / eval (mkA t ∘ φ) (lowerA4 (polyFn P) q₁), 0 ]
                have hMt : mkP 2 t M ≠ 0 := fun h0 ↦ htM (by
                  have := congrArg (Polynomial.eval (t 2)) h0; rwa [Polynomial.eval_zero, hmkP_ev, update_eq_self] at this)
                have hAq2_t : mkP 2 t (aeval subT (rename φ (lowerA4 (polyFn P) q₂))) ≠ 0 := fun h0 ↦ by
                  have h1 := congrArg (Polynomial.eval (t 2)) h0
                  rw [Polynomial.eval_zero, hmkP_ev, update_eq_self, hsubT_ev, eval_rename] at h1
                  dsimp only [M] at htM; rw [map_mul, map_mul, map_mul, map_prod] at htM
                  have h2 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
                    (mul_ne_zero_iff.mp htM).1).1).1) q₂ (Finset.mem_univ _)
                  rw [hsubT_ev, eval_rename] at h2; exact h2 h1
                have hWq2_t : eval (mkA t ∘ φ ∘ lowerInitSub q₂) (wronskianSub P ⟨lagW3 (dIdx q₂ 0), lagW3_ne_top4V _⟩) ≠ 0 := by
                  dsimp only [M] at htM; rw [map_mul, map_mul, map_mul] at htM
                  have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp htM).1).2
                  rwa [hsubT_ev, eval_rename] at h1
                obtain ⟨s1, s2, hnc2⟩ := exists_nc_of_wronskian_at_slot h.multiAffine φ q₂ e_q2
                  ⟨lagW3 (dIdx q₂ 0), lagW3_ne_top4V _⟩
                  (pairCollapse5_w2_lower_eq_edgeY5_iff hq1 hq2 hq2) (mkA t) hWq2_t
                have hinf2 := rat_image_infinite hAq2_t hMt (p := mkP 2 t (aeval subT (rename φ (lowerB4 (polyFn P) q₂))))
                  ⟨s1, s2, by simp_rw [hmkP_ev, hsubT_ev, eval_rename, hupd_mkA 2]; exact hnc2⟩
                have hp0 : mkP 2 w Rz = 0 := by
                  refine poly_eq_zero_of_eval_zero_on_infinite hinf2 fun z2' hz2' ↦ ?_
                  rcases hz2' with ⟨x, _, hMx, rfl⟩
                  rw [hmkP_ev] at hMx ⊢
                  rw [hmkP_ev, hmkP_ev, hsubT_ev, hsubT_ev, eval_rename, eval_rename]
                  have hv := hRz_van (update t 2 x) hMx
                  refine (congrArg (fun g ↦ MvPolynomial.eval g Rz) ?_).trans hv
                  have hcomp1 : ((mkA (update t 2 x) ∘ φ) ∘ lowerInitSub q₁) = ((mkA t ∘ φ) ∘ lowerInitSub q₁) := by
                    funext u; dsimp only [Function.comp_apply]; rw [hupd_mkA 2]
                    refine update_of_ne ?_ _ _
                    exact fun hh ↦ edgeY5_not_in_lower hq2 hq1.symm hqq u ((pairCollapse5_w2_eq_edgeY5_iff hq1 hq2 hq2 _).mp hh)
                  have hq1A : eval (mkA (update t 2 x) ∘ φ) (lowerA4 (polyFn P) q₁) = eval (mkA t ∘ φ) (lowerA4 (polyFn P) q₁) := by
                    rw [lowerA4_eq_rename_topASub h.multiAffine, eval_rename, eval_rename, hcomp1]
                  have hq1B : eval (mkA (update t 2 x) ∘ φ) (lowerB4 (polyFn P) q₁) = eval (mkA t ∘ φ) (lowerB4 (polyFn P) q₁) := by
                    rw [lowerB4_eq_rename_topBSub h.multiAffine, eval_rename, eval_rename, hcomp1]
                  funext j; match j with | 0 => simp [w] | 1 => simp [w, hq1A, hq1B] | 2 => simp [w]
                have hev := congrArg (Polynomial.eval y2) hp0
                rw [Polynomial.eval_zero, hmkP_ev] at hev
                refine (congrArg (fun g ↦ MvPolynomial.eval g Rz) ?_).trans hev
                funext j; match j with | 0 => simp [w] | 1 => simp [w] | 2 => simp [w]
              -- Step 2: peel `1` (`e_q1`, sweeping `Z_{q1}`!)
              have hpeel1 (t : Fin 3 → K) (htM : eval t M ≠ 0) (y1 y2 : K) :
                  eval ![ -eval (update g0 w12 (t 0)) q0 / eval (update g0 w12 (t 0)) p0, y1, y2 ] Rz = 0 := by
                let w : Fin 3 → K := ![ -eval (update g0 w12 (t 0)) q0 / eval (update g0 w12 (t 0)) p0, 0, y2 ]
                have hMt : mkP 1 t M ≠ 0 := fun h0 ↦ htM (by
                  have := congrArg (Polynomial.eval (t 1)) h0; rwa [Polynomial.eval_zero, hmkP_ev, update_eq_self] at this)
                have hAq1_t : mkP 1 t (aeval subT (rename φ (lowerA4 (polyFn P) q₁))) ≠ 0 := fun h0 ↦ by
                  have h1 := congrArg (Polynomial.eval (t 1)) h0
                  rw [Polynomial.eval_zero, hmkP_ev, update_eq_self, hsubT_ev, eval_rename] at h1
                  dsimp only [M] at htM; rw [map_mul, map_mul, map_mul, map_prod] at htM
                  have h2 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
                    (mul_ne_zero_iff.mp htM).1).1).1) q₁ (Finset.mem_univ _)
                  rw [hsubT_ev, eval_rename] at h2; exact h2 h1
                have hWq1_t : eval (mkA t ∘ φ ∘ lowerInitSub q₁) (wronskianSub P ⟨lagW3 (dIdx q₁ 0), lagW3_ne_top4V _⟩) ≠ 0 := by
                  dsimp only [M] at htM; rw [map_mul, map_mul, map_mul] at htM
                  have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp htM).1).1).2
                  rwa [hsubT_ev, eval_rename] at h1
                obtain ⟨s1, s2, hnc1⟩ := exists_nc_of_wronskian_at_slot h.multiAffine φ q₁ e_q1
                  ⟨lagW3 (dIdx q₁ 0), lagW3_ne_top4V _⟩
                  (pairCollapse5_w2_lower_eq_edgeY5_iff hq1 hq2 hq1) (mkA t) hWq1_t
                have hinf1 := rat_image_infinite hAq1_t hMt (p := mkP 1 t (aeval subT (rename φ (lowerB4 (polyFn P) q₁))))
                  ⟨s1, s2, by simp_rw [hmkP_ev, hsubT_ev, eval_rename, hupd_mkA 1]; exact hnc1⟩
                have hp0 : mkP 1 w Rz = 0 := by
                  refine poly_eq_zero_of_eval_zero_on_infinite hinf1 fun z1' hz1' ↦ ?_
                  rcases hz1' with ⟨x, _, hMx, rfl⟩
                  rw [hmkP_ev] at hMx ⊢
                  rw [hmkP_ev, hmkP_ev, hsubT_ev, hsubT_ev, eval_rename, eval_rename]
                  have hv := hpeel2 (update t 1 x) hMx y2
                  refine (congrArg (fun g ↦ MvPolynomial.eval g Rz) ?_).trans hv
                  funext j; match j with | 0 => simp [w] | 1 => simp [w] | 2 => simp [w]
                have hev := congrArg (Polynomial.eval y1) hp0
                rw [Polynomial.eval_zero, hmkP_ev] at hev
                refine (congrArg (fun g ↦ MvPolynomial.eval g Rz) ?_).trans hev
                funext j; match j with | 0 => simp [w] | 1 => simp [w] | 2 => simp [w]
              -- Step 3: peel `0` (`eW`, sweeping `-q0(t 0)/p0(t 0)`!)
              obtain ⟨t₀, ht₀M⟩ := CubeType.exists_eval_ne_zero_iff.mpr hM_ne
              refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial (Fin 3) K) ≠ 0) fun y _ ↦ ?_
              let w : Fin 3 → K := ![ 0, y 1, y 2 ]
              have hMt : mkP 0 t₀ M ≠ 0 := fun h0 ↦ ht₀M (by
                have := congrArg (Polynomial.eval (t₀ 0)) h0; rwa [Polynomial.eval_zero, hmkP_ev, update_eq_self] at this)
              let fp0 : Polynomial K := mkP 0 t₀ (aeval (fun x ↦ if x = w12 then X 0 else C (g0 x)) p0)
              let fq0 : Polynomial K := mkP 0 t₀ (aeval (fun x ↦ if x = w12 then X 0 else C (g0 x)) q0)
              have hfp0_ev (s : K) : fp0.eval s = eval (update g0 w12 s) p0 := by
                dsimp only [fp0]; rw [hmkP_ev, eval_aeval_eq]
                refine congrArg (fun g ↦ MvPolynomial.eval g p0) (funext fun x ↦ ?_)
                by_cases hx : x = w12 <;> simp [hx, update_of_ne]
              have hfq0_ev (s : K) : fq0.eval s = eval (update g0 w12 s) q0 := by
                dsimp only [fq0]; rw [hmkP_ev, eval_aeval_eq]
                refine congrArg (fun g ↦ MvPolynomial.eval g q0) (funext fun x ↦ ?_)
                by_cases hx : x = w12 <;> simp [hx, update_of_ne]
              have hfp0_ne' : fp0 ≠ 0 := fun h0 ↦ by
                have := congrArg (Polynomial.eval (t₀ 0)) h0
                rw [Polynomial.eval_zero, hfp0_ev] at this
                dsimp only [M] at ht₀M; rw [map_mul, eval_aeval_eq] at ht₀M
                have h2 := (mul_ne_zero_iff.mp ht₀M).2
                exact h2 (by convert this using 3; funext x; by_cases hx : x = w12 <;> simp [hx, update_of_ne])
              have hinf0 := rat_image_infinite hfp0_ne' hMt (p := fq0) ⟨t₁, t₂, by rwa [hfq0_ev, hfp0_ev, hfq0_ev, hfp0_ev]⟩
              have hp0 : mkP 0 w Rz = 0 := by
                refine poly_eq_zero_of_eval_zero_on_infinite hinf0 fun z0' hz0' ↦ ?_
                rcases hz0' with ⟨x, _, hMx, rfl⟩
                rw [hmkP_ev] at hMx ⊢
                rw [hfq0_ev, hfp0_ev]
                have hv := hpeel1 (update t₀ 0 x) hMx (y 1) (y 2)
                refine (congrArg (fun g ↦ MvPolynomial.eval g Rz) ?_).trans hv
                funext j; match j with | 0 => simp [w] | 1 => simp [w] | 2 => simp [w]
              have hev := congrArg (Polynomial.eval (y 0)) hp0
              rw [Polynomial.eval_zero, hmkP_ev] at hev
              refine (congrArg (fun g ↦ MvPolynomial.eval g Rz) ?_).trans hev
              funext j; match j with | 0 => simp [w] | 1 => simp [w] | 2 => simp [w]
            have hev := congrArg (MvPolynomial.eval ![z0, z1, z2]) hRz0
            rw [map_zero, hRz_ev] at hev
            rw [eval_aeval_eq]
            refine (congrArg (fun g ↦ MvPolynomial.eval g R) ?_).trans hev
            funext u; split_ifs <;> simp
          -- Lift ANY `g : NonTop4 → K` to `rename ψ R = 0`!
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
            (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun g _ ↦ ?_
          have hev := congrArg (MvPolynomial.eval (f_to_a g)) (hall_z3 (g yr1) (g yq1) (g yq2))
          rw [map_zero, eval_aeval_eq] at hev
          rw [eval_rename]
          refine (congrArg (fun f' ↦ MvPolynomial.eval f' R) ?_).trans hev
          funext u
          by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4
          · rw [dite_eq_left hw, eval_X]
            dsimp only [Function.comp_apply, ψ, pairCollapse4, φ, pairCollapse5, f_to_a]
            by_cases hu2 : u = uq2
            · subst hu2
              have heq_e2 : (⟨Fin.insertNth (0 : Fin 5) true uq2.1, hw⟩ : InitialVertex 4) = e₂ := by
                apply Subtype.ext; ext k
                by_cases hk0 : k = 0
                · subst hk0; simp [e₂, w2Init]
                · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk0
                  simp only [Fin.insertNth_apply_succAbove, uq2, w1Sub, e₂, w2Init]
                  have hiff : j = dIdx 0 q₂ ↔ (0 : Fin 5).succAbove j = q₂ := by
                    constructor
                    · rintro rfl; exact succAbove_dIdx_b3 0 q₂ hq2.symm
                    · intro h1; exact Fin.succAbove_right_injective (h1.trans (succAbove_dIdx_b3 0 q₂ hq2.symm).symm)
                  simp [Fin.succAbove_ne 0 j, hiff]
              have heq_e1 : (⟨Fin.insertNth (0 : Fin 5) true uq1.1, by
                have := weight_insertNth_true' 0 uq1.1; have h5 : Cube.weight uq1.1 = 1 := w1Sub_weight _; omega⟩ : InitialVertex 4) = e₁ := by
                apply Subtype.ext; ext k
                by_cases hk0 : k = 0
                · subst hk0; simp [e₁, w2Init]
                · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk0
                  simp only [Fin.insertNth_apply_succAbove, uq1, w1Sub, e₁, w2Init]
                  have hiff : j = dIdx 0 q₁ ↔ (0 : Fin 5).succAbove j = q₁ := by
                    constructor
                    · rintro rfl; exact succAbove_dIdx_b3 0 q₁ hq1.symm
                    · intro h1; exact Fin.succAbove_right_injective (h1.trans (succAbove_dIdx_b3 0 q₁ hq1.symm).symm)
                  simp [Fin.succAbove_ne 0 j, hiff]
              have hne_yr2 : uq1 ≠ yr2 := fun heq ↦ by
                have h1 := congrArg (fun x : NonTop4 ↦ Cube.weight x.1) heq
                rw [w1Sub_weight, weight_lagW3] at h1; omega
              rw [ite_eq_left rfl, ite_eq_right hne_yr2, heq_e2, ite_eq_left rfl, ← heq_e1]
              have hbit : (Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true uq1.1) 0 = true := by simp
              rw [dite_eq_left hbit]; congr 1
            · have hne_e2 : (⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ : InitialVertex 4) ≠ e₂ := fun heq ↦ hu2 (by
                apply Subtype.ext
                have h1 := congrArg Subtype.val heq
                have h2 : Fin.insertNth (0 : Fin 5) true uq2.1 = e₂.1 := by
                  ext k; by_cases hk0 : k = 0
                  · subst hk0; simp [e₂, w2Init]
                  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk0
                    simp only [Fin.insertNth_apply_succAbove, uq2, w1Sub, e₂, w2Init]
                    have hiff : j = dIdx 0 q₂ ↔ (0 : Fin 5).succAbove j = q₂ := by
                      constructor
                      · rintro rfl; exact succAbove_dIdx_b3 0 q₂ hq2.symm
                      · intro h1; exact Fin.succAbove_right_injective (h1.trans (succAbove_dIdx_b3 0 q₂ hq2.symm).symm)
                    simp [Fin.succAbove_ne 0 j, hiff]
                have h3 := h1.trans h2.symm
                have h3' : Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true u.1 = Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true uq2.1 := h3
                have h4 := congrArg (Fin.removeNth (0 : Fin 5)) h3'
                rw [Fin.removeNth_insertNth, Fin.removeNth_insertNth] at h4; exact h4)
              have hne_yr2 : u ≠ yr2 := fun heq ↦ by
                subst heq; have := weight_insertNth_true' 0 yr2.1; have h6 : Cube.weight yr2.1 = 3 := weight_lagW3 _; omega
              rw [ite_eq_right hu2, ite_eq_right hne_yr2, ite_eq_right hne_e2]
              have hbit : (Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true u.1) 0 = true := by simp
              rw [dite_eq_left hbit]; congr 1
          · rw [dite_eq_right hw]
            have hw3 : Cube.weight u.1 = 3 := by
              have := weight_insertNth_true' 0 u.1; have := Cube.CountingCompletion.weight_le u.1
              have h4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
              omega
            have hu_ne_uq2 : u ≠ uq2 := fun heq ↦ by rw [heq, w1Sub_weight] at hw3; omega
            dsimp only [Function.comp_apply, ψ, pairCollapse4]; rw [ite_eq_right hu_ne_uq2]
            by_cases h1 : u = yq1
            · subst h1
              have hne_q1r2 : yq1 ≠ yr2 := fun heq ↦ hq1r2 (by
                have h := congrArg (fun x : NonTop4 ↦ lagW3Idx x.1) heq
                simp only [yq1, yr2, lagW3Idx_lagW3] at h
                exact (succAbove_dIdx_b3 0 q₁ hq1.symm).symm.trans ((congrArg (0 : Fin 5).succAbove h).trans (succAbove_dIdx_b3 0 r₂ h0r2.symm)))
              rw [ite_eq_left rfl, eval_C, ite_eq_right hne_q1r2]
            · rw [ite_eq_right h1]; by_cases h2 : u = yq2
              · subst h2
                have hne_q2r2 : yq2 ≠ yr2 := fun heq ↦ hq2r2 (by
                  have h := congrArg (fun x : NonTop4 ↦ lagW3Idx x.1) heq
                  simp only [yq2, yr2, lagW3Idx_lagW3] at h
                  exact (succAbove_dIdx_b3 0 q₂ hq2.symm).symm.trans ((congrArg (0 : Fin 5).succAbove h).trans (succAbove_dIdx_b3 0 r₂ h0r2.symm)))
                rw [ite_eq_left rfl, eval_C, ite_eq_right hne_q2r2]
              · rw [ite_eq_right h2, eval_C]
                by_cases h3 : u = yr2
                · subst h3; rw [ite_eq_left rfl]
                · rw [ite_eq_right h3]
                  have hu_yr1 : u = yr1 := by
                    have hm : (0 : Fin 5).succAbove (lagW3Idx u.1) ∈ ({(0 : Fin 5), q₁, q₂, r₁, r₂} : Finset (Fin 5)) := by
                      rw [Finset.eq_univ_of_card ({(0 : Fin 5), q₁, q₂, r₁, r₂} : Finset (Fin 5)) (by rw [hdisj, Fintype.card_fin])]; exact Finset.mem_univ _
                    have hne0 : (0 : Fin 5).succAbove (lagW3Idx u.1) ≠ 0 := Fin.succAbove_ne 0 _
                    have hneq1 : (0 : Fin 5).succAbove (lagW3Idx u.1) ≠ q₁ := fun heq ↦ h1 (Subtype.ext (by
                      have hidx := Fin.succAbove_right_injective (heq.trans (succAbove_dIdx_b3 0 q₁ hq1.symm).symm)
                      rw [← lagW3_lagW3Idx' u.1 hw3, hidx]))
                    have hneq2 : (0 : Fin 5).succAbove (lagW3Idx u.1) ≠ q₂ := fun heq ↦ h2 (Subtype.ext (by
                      have hidx := Fin.succAbove_right_injective (heq.trans (succAbove_dIdx_b3 0 q₂ hq2.symm).symm)
                      rw [← lagW3_lagW3Idx' u.1 hw3, hidx]))
                    have hner2 : (0 : Fin 5).succAbove (lagW3Idx u.1) ≠ r₂ := fun heq ↦ h3 (Subtype.ext (by
                      have hidx := Fin.succAbove_right_injective (heq.trans (succAbove_dIdx_b3 0 r₂ h0r2.symm).symm)
                      rw [← lagW3_lagW3Idx' u.1 hw3, hidx]))
                    simp only [Finset.mem_insert, Finset.mem_singleton, hne0, hneq1, hneq2, hner2, false_or, or_false] at hm
                    have hidx := Fin.succAbove_right_injective (hm.trans (succAbove_dIdx_b3 0 r₁ h0r1.symm).symm)
                    exact Subtype.ext (by rw [← lagW3_lagW3Idx' u.1 hw3, hidx])
                  rw [hu_yr1]
        intro f hf1 hf2
        exact ⟨hvan_R (topASub P) hAdeg hup0_both_zero.1 f hf1 hf2,
               hvan_R (topBSub P) hBdeg hup0_both_zero.2 f hf1 hf2⟩
      -- Apply `hvanish_w1_y_pair` to `N₃` (`q₁=1, q₂=2, r₁=3, r₂=4`) -> `A=B=0` on `{u_0 = u_1, y_2 = y_3}`!
      have hvan_u01_y23 : ∀ f : NonTop4 → K,
          f (w1Sub 0) = f (w1Sub 1) →
          f ⟨lagW3 2, lagW3_ne_top4V 2⟩ = f ⟨lagW3 3, lagW3_ne_top4V 3⟩ →
          eval f (topASub P) = 0 ∧ eval f (topBSub P) = 0 :=
        hvanish_w1_y_pair 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
          w01 w02 w12 p0 q0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hA_N3 hN3_pair_indep_y0 hN3_p0
          (fun f ↦ by dsimp only [p0]; rw [eval_aeval_eq, eval_aeval_eq]; exact congrArg (fun g ↦ MvPolynomial.eval g A0) (funext fun x ↦ by by_cases hx : x = w12 <;> simp [hx]))
          (fun f ↦ by dsimp only [q0]; rw [eval_aeval_eq, eval_aeval_eq]; exact congrArg (fun g ↦ MvPolynomial.eval g B0) (funext fun x ↦ by by_cases hx : x = w12 <;> simp [hx]))
      -- Step C4: From `hvan_u01_y23` (`A = B = 0` on `{u_0 = u_1, y_2 = y_3}`), kill via `Q₅` collapse
      -- `w1Init 0 = w1Init 1, edgeY5 3 2 = edgeY5 3 4` (`lower 3` indeterminate, `lower 0, 1` unconstrained,
      -- `lower 2, 4` on `{u_0 = u_1}`)!
      -- Substep C4.1: On `{u_0 = u_1}`, AT LEAST ONE of `W_{w12}(P)` or `W_{w13}(P)` is NONZERO!
      have hW_w12_or_w13 :
          rename (pairCollapse4 (w1Sub 0) (w1Sub 1)) (wronskianSub P w12) ≠ 0 ∨
          rename (pairCollapse4 (w1Sub 0) (w1Sub 1)) (wronskianSub P w13) ≠ 0 := by
        by_contra hboth; push_neg at hboth
        -- Helper: if `W_{wVar}(P) = 0` on `{u_0 = u_1}` and `B * pW = A * qW` on `{w01 = wOther}` with nonconstant `qW/pW` in `wVar`,
        -- then `A = B = 0` on `{u_0 = u_1, w01 = wOther}`!
        have hvan_inter (wOther wVar : NonTop4) (pW qW : MvPolynomial NonTop4 K)
            (hw_ne0 : wVar ≠ w1Sub 0) (hw_ne1 : wVar ≠ w1Sub 1)
            (hw_ne01 : wVar ≠ w01) (hw_neO : wVar ≠ wOther)
            (hW_w : WronskianZeroOnPair P (w1Sub 0) (w1Sub 1) wVar)
            (hN_pq : ∀ f, f w01 = f wOther → eval f (topBSub P) * eval f pW = eval f (topASub P) * eval f qW)
            (hpW_eq : ∀ f, eval f pW = eval (update g0 w12 (f wVar)) p0)
            (hqW_eq : ∀ f, eval f qW = eval (update g0 w12 (f wVar)) q0) :
            ∀ f : NonTop4 → K, f (w1Sub 0) = f (w1Sub 1) → f w01 = f wOther →
              eval f (topASub P) = 0 ∧ eval f (topBSub P) = 0 := by
          intro f hf01 hfO
          by_contra hne
          have hAB_ne : eval f (topASub P) ≠ 0 ∨ eval f (topBSub P) ≠ 0 := not_and_or.mp hne
          let fp : Polynomial K := aeval (fun x ↦ if x = w12 then Polynomial.X else Polynomial.C (g0 x)) p0
          let fq : Polynomial K := aeval (fun x ↦ if x = w12 then Polynomial.X else Polynomial.C (g0 x)) q0
          let fA : Polynomial K := aeval (fun x ↦ if x = wVar then Polynomial.X else Polynomial.C (f x)) (topASub P)
          let fB : Polynomial K := aeval (fun x ↦ if x = wVar then Polynomial.X else Polynomial.C (f x)) (topBSub P)
          have hev_p (t : K) : fp.eval t = eval (update g0 w12 t) p0 := by
            dsimp only [fp]
            have h1 : (aeval (fun x ↦ if x = w12 then Polynomial.X else Polynomial.C (g0 x)) p0).eval t =
                eval (fun x ↦ (if x = w12 then Polynomial.X else Polynomial.C (g0 x)).eval t) p0 := by
              exact poly_eval_aeval_b3 _ _ _
            rw [h1]; refine congrArg (fun g ↦ MvPolynomial.eval g p0) (funext fun x ↦ ?_)
            by_cases hx : x = w12 <;> simp [hx, update_of_ne]
          have hev_q (t : K) : fq.eval t = eval (update g0 w12 t) q0 := by
            dsimp only [fq]
            have h1 : (aeval (fun x ↦ if x = w12 then Polynomial.X else Polynomial.C (g0 x)) q0).eval t =
                eval (fun x ↦ (if x = w12 then Polynomial.X else Polynomial.C (g0 x)).eval t) q0 := by
              exact poly_eval_aeval_b3 _ _ _
            rw [h1]; refine congrArg (fun g ↦ MvPolynomial.eval g q0) (funext fun x ↦ ?_)
            by_cases hx : x = w12 <;> simp [hx, update_of_ne]
          have hev_A (t : K) : fA.eval t = eval (update f wVar t) (topASub P) := by
            dsimp only [fA]
            have h1 : (aeval (fun x ↦ if x = wVar then Polynomial.X else Polynomial.C (f x)) (topASub P)).eval t =
                eval (fun x ↦ (if x = wVar then Polynomial.X else Polynomial.C (f x)).eval t) (topASub P) := by
              exact poly_eval_aeval_b3 _ _ _
            rw [h1]; refine congrArg (fun g ↦ MvPolynomial.eval g (topASub P)) (funext fun x ↦ ?_)
            by_cases hx : x = wVar <;> simp [hx, update_of_ne]
          have hev_B (t : K) : fB.eval t = eval (update f wVar t) (topBSub P) := by
            dsimp only [fB]
            have h1 : (aeval (fun x ↦ if x = wVar then Polynomial.X else Polynomial.C (f x)) (topBSub P)).eval t =
                eval (fun x ↦ (if x = wVar then Polynomial.X else Polynomial.C (f x)).eval t) (topBSub P) := by
              exact poly_eval_aeval_b3 _ _ _
            rw [h1]; refine congrArg (fun g ↦ MvPolynomial.eval g (topBSub P)) (funext fun x ↦ ?_)
            by_cases hx : x = wVar <;> simp [hx, update_of_ne]
          let D : Polynomial K := Polynomial.C (eval f (topBSub P)) * fp - Polynomial.C (eval f (topASub P)) * fq
          have hD_mul (t : K) : fA.eval t * D.eval t = 0 ∧ fB.eval t * D.eval t = 0 := by
            dsimp only [D]; rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_C, hev_p, hev_q, hev_A, hev_B]
            have hcomp : f ∘ pairCollapse4 (w1Sub 0) (w1Sub 1) = f := by
              funext x; dsimp only [Function.comp_apply, pairCollapse4]; split_ifs with hx
              · subst hx; exact hf01
              · rfl
            have hcomp_t : update f wVar t ∘ pairCollapse4 (w1Sub 0) (w1Sub 1) = update f wVar t := by
              funext x; dsimp only [Function.comp_apply, pairCollapse4]; split_ifs with hx
              · subst hx; rw [update_of_ne hw_ne0.symm, update_of_ne hw_ne1.symm, hf01]
              · rfl
            have hind := pair_indep_of_wronskianZeroOnPair h.multiAffine hw_ne0 hw_ne1 hW_w f t
            rw [hcomp, hcomp_t] at hind
            have hrel := hN_pq (update f wVar t) (by
              rw [update_of_ne hw_ne01.symm, update_of_ne hw_neO.symm]; exact hfO)
            rw [hpW_eq, hqW_eq, update_self] at hrel
            constructor
            · linear_combination eval f (topASub P) * hrel - eval (update g0 w12 t) p0 * hind
            · linear_combination eval f (topBSub P) * hrel - eval (update g0 w12 t) q0 * hind
          have hD0 : D = 0 := by
            rcases hAB_ne with hA_ne | hB_ne
            · have hfA_ne : fA ≠ 0 := fun h0 ↦ hA_ne (by
                have := congrArg (Polynomial.eval (f wVar)) h0
                rwa [Polynomial.eval_zero, hev_A, update_eq_self] at this)
              have hmul0 : fA * D = 0 := poly_eq_zero_of_eval_zero_on_infinite Set.infinite_univ fun t _ ↦ by
                rw [Polynomial.eval_mul]; exact (hD_mul t).1
              exact (mul_eq_zero.mp hmul0).resolve_left hfA_ne
            · have hfB_ne : fB ≠ 0 := fun h0 ↦ hB_ne (by
                have := congrArg (Polynomial.eval (f wVar)) h0
                rwa [Polynomial.eval_zero, hev_B, update_eq_self] at this)
              have hmul0 : fB * D = 0 := poly_eq_zero_of_eval_zero_on_infinite Set.infinite_univ fun t _ ↦ by
                rw [Polynomial.eval_mul]; exact (hD_mul t).2
              exact (mul_eq_zero.mp hmul0).resolve_left hfB_ne
          have hD1 := congrArg (Polynomial.eval t₁) hD0
          have hD2 := congrArg (Polynomial.eval t₂) hD0
          dsimp only [D] at hD1 hD2
          rw [Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_C, hev_p, hev_q] at hD1 hD2
          rcases hAB_ne with hA_ne | hB_ne
          · have hmul : eval f (topASub P) *
                (eval (update g0 w12 t₁) q0 * eval (update g0 w12 t₂) p0 -
                 eval (update g0 w12 t₂) q0 * eval (update g0 w12 t₁) p0) = 0 := by
              linear_combination eval (update g0 w12 t₁) p0 * hD2 - eval (update g0 w12 t₂) p0 * hD1
            exact ht_nc (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hA_ne))
          · have hmul : eval f (topBSub P) *
                (eval (update g0 w12 t₁) q0 * eval (update g0 w12 t₂) p0 -
                 eval (update g0 w12 t₂) q0 * eval (update g0 w12 t₁) p0) = 0 := by
              linear_combination eval (update g0 w12 t₁) q0 * hD2 - eval (update g0 w12 t₂) q0 * hD1
            exact ht_nc (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hB_ne))
        have hvan_N3 := hvan_inter w02 w12 p0 q0 (by decide) (by decide) (by decide) (by decide)
          hboth.1 hN3_p0
          (fun f ↦ by dsimp only [p0]; rw [eval_aeval_eq, eval_aeval_eq]; exact congrArg (fun g ↦ MvPolynomial.eval g A0) (funext fun x ↦ by by_cases hx : x = w12 <;> simp [hx]))
          (fun f ↦ by dsimp only [q0]; rw [eval_aeval_eq, eval_aeval_eq]; exact congrArg (fun g ↦ MvPolynomial.eval g B0) (funext fun x ↦ by by_cases hx : x = w12 <;> simp [hx]))
        have hvan_N2 := hvan_inter w03 w13 p0_13 q0_13 (by decide) (by decide) (by decide) (by decide)
          hboth.2 hN2_p0
          (fun f ↦ by dsimp only [p0_13, p0]; rw [eval_aeval_eq, eval_aeval_eq]; exact congrArg (fun g ↦ MvPolynomial.eval g A0) (funext fun x ↦ by by_cases hx : x = w12 <;> simp [hx]))
          (fun f ↦ by dsimp only [q0_13, q0]; rw [eval_aeval_eq, eval_aeval_eq]; exact congrArg (fun g ↦ MvPolynomial.eval g B0) (funext fun x ↦ by by_cases hx : x = w12 <;> simp [hx]))
        have hkill_u01 (R : MvPolynomial NonTop4 K) (hRdeg : R.degreeOf w01 ≤ 1)
            (h1 : ∀ f, f (w1Sub 0) = f (w1Sub 1) → f w01 = f w02 → eval f R = 0)
            (h2 : ∀ f, f (w1Sub 0) = f (w1Sub 1) → f w01 = f w03 → eval f R = 0) :
            rename (pairCollapse4 (w1Sub 0) (w1Sub 1)) R = 0 := by
          have hdeg_ren : (rename (pairCollapse4 (w1Sub 0) (w1Sub 1)) R).degreeOf w01 ≤ 1 := by
            rw [R.as_sum, map_sum]
            refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd ↦ ?_)
            rw [rename_monomial]
            have hmono : ∀ (s : NonTop4 →₀ ℕ) (a : K), (monomial s a).degreeOf w01 ≤ s w01 := fun s a ↦ by
              by_cases ha : a = 0
              · simp [ha]
              · exact (degreeOf_monomial_eq _ _ ha).le
            refine (hmono _ _).trans ?_
            have hsum : (Finsupp.mapDomain (pairCollapse4 (w1Sub 0) (w1Sub 1)) d) w01 = d w01 := by
              refine mapDomain_apply_of_preimage_b3 _ d w01 (fun x hx ↦ ?_) ?_
              · dsimp only [pairCollapse4] at hx; split_ifs at hx with hx1
                · exact absurd hx.symm (by decide)
                · exact hx
              · dsimp only [pairCollapse4]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
            rw [hsum]; exact (monomial_le_degreeOf _ hd).trans hRdeg
          refine eq_zero_of_deg_le_one_vanish_two_eqs hdeg_ren (v := w02) (w := w03)
            (by decide) (by decide) (by decide) (fun f hf ↦ ?_) (fun f hf ↦ ?_)
          · rw [eval_rename]; exact h1 _ (by simp [pairCollapse4]) (by simp [pairCollapse4, hf, show w01 ≠ w1Sub 1 by decide, show w02 ≠ w1Sub 1 by decide])
          · rw [eval_rename]; exact h2 _ (by simp [pairCollapse4]) (by simp [pairCollapse4, hf, show w01 ≠ w1Sub 1 by decide, show w03 ≠ w1Sub 1 by decide])
        rcases not_topABSub_both_zero_on_pair h (u₁ := w1Sub 0) (u₂ := w1Sub 1) (by decide) with hA_ne | hB_ne
        · exact hA_ne (hkill_u01 (topASub P) (hAdeg _) (fun f h1 h2 ↦ (hvan_N3 f h1 h2).1) (fun f h1 h2 ↦ (hvan_N2 f h1 h2).1))
        · exact hB_ne (hkill_u01 (topBSub P) (hBdeg _) (fun f h1 h2 ↦ (hvan_N3 f h1 h2).2) (fun f h1 h2 ↦ (hvan_N2 f h1 h2).2))
      -- Substep C4.2: Helper killing ANY `AllDegCandidate Q` with `A=B=0` on `{u_0=u_1, y_2=y_3}`, `topASub Q ≠ 0` on `{u_0=u_1}`,
      -- and `W_{w12}(Q) ≠ 0 ∨ W_{w13}(Q) ≠ 0` on `{u_0=u_1}` via `φ_34` (`w1Init 0 = w1Init 1, edgeY5 3 2 = edgeY5 3 4`)!
      have hkill_Q {Q : MvPolynomial (Vertex 4) K} (hQ : AllDegCandidate Q)
          (hvanQ : ∀ f : NonTop4 → K, f (w1Sub 0) = f (w1Sub 1) →
            f ⟨lagW3 2, lagW3_ne_top4V 2⟩ = f ⟨lagW3 3, lagW3_ne_top4V 3⟩ →
            eval f (topASub Q) = 0 ∧ eval f (topBSub Q) = 0)
          (hAQ_u01 : rename (pairCollapse4 (w1Sub 0) (w1Sub 1)) (topASub Q) ≠ 0)
          (hWQ : rename (pairCollapse4 (w1Sub 0) (w1Sub 1)) (wronskianSub Q w12) ≠ 0 ∨
                 rename (pairCollapse4 (w1Sub 0) (w1Sub 1)) (wronskianSub Q w13) ≠ 0) : False := by
        have hAQ_low (m : Fin 5) (hm3 : m ≠ 3) : rename φ34 (lowerA4 (polyFn Q) m) ≠ 0 := by
          rw [lowerA4_eq_rename_topASub hQ.multiAffine, rename_rename]
          fin_cases m
          · intro h0; change rename (φ34 ∘ lowerInitSub 0) (topASub Q) = 0 at h0
            exact (coprime_topABSub hQ.irreducible hQ.fullSupport hQ.multiAffine).1
              (rename_injective _ φ34_low0_inj (by rw [h0, map_zero]))
          · intro h0; change rename (φ34 ∘ lowerInitSub 1) (topASub Q) = 0 at h0
            exact (coprime_topABSub hQ.irreducible hQ.fullSupport hQ.multiAffine).1
              (rename_injective _ φ34_low1_inj (by rw [h0, map_zero]))
          · intro h0
            change rename (φ34 ∘ lowerInitSub 2) (topASub Q) = 0 at h0
            rw [show (φ34 ∘ lowerInitSub 2) = (lowerInitSub 2 ∘ pairCollapse4 (w1Sub 0) (w1Sub 1)) from funext φ34_low2,
              ← rename_rename] at h0
            exact hAQ_u01 (rename_injective _ (lowerInitSub_injective 2) (by rw [h0, map_zero]))
          · exact absurd rfl hm3
          · intro h0
            change rename (φ34 ∘ lowerInitSub 4) (topASub Q) = 0 at h0
            rw [show (φ34 ∘ lowerInitSub 4) = (emb34_4 ∘ pairCollapse4 (w1Sub 0) (w1Sub 1)) from funext φ34_low4,
              ← rename_rename] at h0
            exact hAQ_u01 (rename_injective _ emb34_4_inj (by rw [h0, map_zero]))
        have hA0_low3 (g : NonTop4 → K) : eval (fun u ↦ g (φLow3 u)) (topASub Q) = 0 :=
          (hvanQ (fun u ↦ g (φLow3 u)) (by simp [φLow3, pairCollapse4]) (by simp [φLow3, pairCollapse4, show (⟨lagW3 2, lagW3_ne_top4V 2⟩ : NonTop4) ≠ w1Sub 1 by decide, show (⟨lagW3 3, lagW3_ne_top4V 3⟩ : NonTop4) ≠ w1Sub 1 by decide, show (⟨lagW3 2, lagW3_ne_top4V 2⟩ : NonTop4) ≠ ⟨lagW3 3, lagW3_ne_top4V 3⟩ by decide])).1
        have hB0_low3 (g : NonTop4 → K) : eval (fun u ↦ g (φLow3 u)) (topBSub Q) = 0 :=
          (hvanQ (fun u ↦ g (φLow3 u)) (by simp [φLow3, pairCollapse4]) (by simp [φLow3, pairCollapse4, show (⟨lagW3 2, lagW3_ne_top4V 2⟩ : NonTop4) ≠ w1Sub 1 by decide, show (⟨lagW3 3, lagW3_ne_top4V 3⟩ : NonTop4) ≠ w1Sub 1 by decide, show (⟨lagW3 2, lagW3_ne_top4V 2⟩ : NonTop4) ≠ ⟨lagW3 3, lagW3_ne_top4V 3⟩ by decide])).2
        -- Unified killer for Branch 1 (`wVar = w12, rTarget = 4, mUp3 = 4, eUp3 = w2Init 1 2, mTgt = 2, eTgt = w2Init 1 3`)
        -- and Branch 2 (`wVar = w13, rTarget = 2, mUp3 = 2, eUp3 = w2Init 1 4, mTgt = 4, eTgt = w2Init 1 3`)!
        have hkill_branch (wVar : NonTop4) (rTarget mUp3 mTgt : Fin 5) (eUp3 eTgt : InitialVertex 4)
            (hrT_ne3 : rTarget ≠ 3) (hrT_ne0 : rTarget ≠ 0) (hrT_ne1 : rTarget ≠ 1)
            (hmUp3_ne3 : mUp3 ≠ 3) (hmUp3_ne0 : mUp3 ≠ 0) (hmUp3_ne1 : mUp3 ≠ 1)
            (hmTgt_ne3 : mTgt ≠ 3) (hmTgt_neR : mTgt ≠ rTarget) (hmTgt_ne0 : mTgt ≠ 0) (hmTgt_ne1 : mTgt ≠ 1)
            (hmUp3_eq : mUp3 = 2 ∨ mUp3 = 4) (hmTgt_eq : mTgt = 2 ∨ mTgt = 4)
            (hW_u01 : rename (pairCollapse4 (w1Sub 0) (w1Sub 1)) (wronskianSub Q wVar) ≠ 0)
            (hφ_up3_inj : Function.Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth 3 true u.1) < 4} ↦
              φ34 ⟨Fin.insertNth 3 true u.1.1, u.2⟩))
            (hφ_upT_inj : Function.Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth rTarget true u.1) < 4} ↦
              φ34 ⟨Fin.insertNth rTarget true u.1.1, u.2⟩))
            (heUp3_iff : ∀ u : NonTop4, φ34 (lowerInitSub mUp3 u) = eUp3 ↔ u = wVar)
            (heTgt_iff : ∀ u : NonTop4, φ34 (lowerInitSub mTgt u) = eTgt ↔ u = wVar)
            (heUp3_not_up3 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth 3 true u.1) < 4),
              φ34 ⟨Fin.insertNth 3 true u.1, hw⟩ ≠ eUp3)
            (heTgt_not_upT : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth rTarget true u.1) < 4),
              φ34 ⟨Fin.insertNth rTarget true u.1, hw⟩ ≠ eTgt)
            (heUp3_ne_30 : eUp3 ≠ edgeY5 3 0 (by decide)) (heUp3_ne_31 : eUp3 ≠ edgeY5 3 1 (by decide))
            (heTgt_ne_T0 : eTgt ≠ edgeY5 rTarget 0 hrT_ne0) (heTgt_ne_T1 : eTgt ≠ edgeY5 rTarget 1 hrT_ne1)
            (he30_not_mUp3 : ∀ u : NonTop4, φ34 (lowerInitSub mUp3 u) ≠ edgeY5 3 0 (by decide))
            (he31_not_mUp3 : ∀ u : NonTop4, φ34 (lowerInitSub mUp3 u) ≠ edgeY5 3 1 (by decide))
            (heT0_not_mTgt : ∀ u : NonTop4, φ34 (lowerInitSub mTgt u) ≠ edgeY5 rTarget 0 hrT_ne0)
            (heT1_not_mTgt : ∀ u : NonTop4, φ34 (lowerInitSub mTgt u) ≠ edgeY5 rTarget 1 hrT_ne1)
            (heT0_not_upT : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth rTarget true u.1) < 4),
              φ34 ⟨Fin.insertNth rTarget true u.1, hw⟩ ≠ edgeY5 rTarget 0 hrT_ne0)
            (heT1_not_upT : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth rTarget true u.1) < 4),
              φ34 ⟨Fin.insertNth rTarget true u.1, hw⟩ ≠ edgeY5 rTarget 1 hrT_ne1)
            (heT0_iff_0 : ∀ u : NonTop4, φ34 (lowerInitSub 0 u) = edgeY5 rTarget 0 hrT_ne0 ↔ u = ⟨lagW3 (dIdx 0 rTarget), lagW3_ne_top4V _⟩)
            (heT1_iff_1 : ∀ u : NonTop4, φ34 (lowerInitSub 1 u) = edgeY5 rTarget 1 hrT_ne1 ↔ u = ⟨lagW3 (dIdx 1 rTarget), lagW3_ne_top4V _⟩)
            (heT1_not_0 : ∀ u : NonTop4, φ34 (lowerInitSub 0 u) ≠ edgeY5 rTarget 1 hrT_ne1) : False := by
          have hAQ_deg : ∀ v : NonTop4, (topASub Q).degreeOf v ≤ 1 := fun v ↦
            degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u Q).trans (hQ.multiAffine u)) v
          have hBQ_deg : ∀ v : NonTop4, (topBSub Q).degreeOf v ≤ 1 := fun v ↦
            degreeOf_restrictNonTop_le hQ.multiAffine v
          have hW_mUp3_ne : rename (φ34 ∘ lowerInitSub mUp3) (wronskianSub Q wVar) ≠ 0 := by
            intro h0
            rcases hmUp3_eq with rfl | rfl
            · rw [show (φ34 ∘ lowerInitSub 2) = (lowerInitSub 2 ∘ pairCollapse4 (w1Sub 0) (w1Sub 1)) from funext φ34_low2,
                ← rename_rename] at h0
              exact hW_u01 (rename_injective _ (lowerInitSub_injective 2) (by rw [h0, map_zero]))
            · rw [show (φ34 ∘ lowerInitSub 4) = (emb34_4 ∘ pairCollapse4 (w1Sub 0) (w1Sub 1)) from funext φ34_low4,
                ← rename_rename] at h0
              exact hW_u01 (rename_injective _ emb34_4_inj (by rw [h0, map_zero]))
          have hW_mTgt_ne : rename (φ34 ∘ lowerInitSub mTgt) (wronskianSub Q wVar) ≠ 0 := by
            intro h0
            rcases hmTgt_eq with rfl | rfl
            · rw [show (φ34 ∘ lowerInitSub 2) = (lowerInitSub 2 ∘ pairCollapse4 (w1Sub 0) (w1Sub 1)) from funext φ34_low2,
                ← rename_rename] at h0
              exact hW_u01 (rename_injective _ (lowerInitSub_injective 2) (by rw [h0, map_zero]))
            · rw [show (φ34 ∘ lowerInitSub 4) = (emb34_4 ∘ pairCollapse4 (w1Sub 0) (w1Sub 1)) from funext φ34_low4,
                ← rename_rename] at h0
              exact hW_u01 (rename_injective _ emb34_4_inj (by rw [h0, map_zero]))
          -- Step 1: `(A(upper 3), B(upper 3)) ≠ (0, 0)` on `φ34` via `exists_upper_AB_ne_zero_of_sweep3_erase`!
          have hup3_ne : clearedCollapseUpper Q φ34 3 (topASub Q) ≠ 0 ∨ clearedCollapseUpper Q φ34 3 (topBSub Q) ≠ 0 := by
            let P3 : MvPolynomial (InitialVertex 4) K :=
              (∏ m ∈ Finset.univ.erase (3 : Fin 5), rename φ34 (lowerA4 (polyFn Q) m)) *
              rename (φ34 ∘ lowerInitSub mUp3) (wronskianSub Q wVar) *
              rename (φ34 ∘ lowerInitSub 0) (wronskianSub Q ⟨lagW3 (dIdx 0 3), lagW3_ne_top4V _⟩) *
              rename (φ34 ∘ lowerInitSub 1) (wronskianSub Q ⟨lagW3 (dIdx 1 3), lagW3_ne_top4V _⟩)
            have hP3_ne : P3 ≠ 0 := by
              refine mul_ne_zero (mul_ne_zero (mul_ne_zero
                (Finset.prod_ne_zero_iff.mpr fun m hm ↦ hAQ_low m (Finset.mem_erase.mp hm).1) hW_mUp3_ne) ?_) ?_
              · intro h0; exact wronskianSub_ne_zero hQ.irreducible hQ.fullSupport hQ.multiAffine _
                  (rename_injective _ φ34_low0_inj (by rw [h0, map_zero]))
              · intro h0; exact wronskianSub_ne_zero hQ.irreducible hQ.fullSupport hQ.multiAffine _
                  (rename_injective _ φ34_low1_inj (by rw [h0, map_zero]))
            obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP3_ne
            dsimp only [P3] at ha₀; rw [map_mul, map_mul, map_mul, map_prod] at ha₀
            have ha₀_low (m : Fin 5) (hm3 : m ≠ 3) : eval (a₀ ∘ φ34) (lowerA4 (polyFn Q) m) ≠ 0 := by
              have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
                (mul_ne_zero_iff.mp ha₀).1).1).1) m (Finset.mem_erase.mpr ⟨hm3, Finset.mem_univ _⟩)
              rwa [eval_rename] at h1
            have ha₀_Wm : eval (a₀ ∘ φ34 ∘ lowerInitSub mUp3) (wronskianSub Q wVar) ≠ 0 := by
              have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).1).2
              rwa [eval_rename] at h1
            have ha₀_W0 : eval (a₀ ∘ φ34 ∘ lowerInitSub 0) (wronskianSub Q ⟨lagW3 (dIdx 0 3), lagW3_ne_top4V _⟩) ≠ 0 := by
              have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).2; rwa [eval_rename] at h1
            have ha₀_W1 : eval (a₀ ∘ φ34 ∘ lowerInitSub 1) (wronskianSub Q ⟨lagW3 (dIdx 1 3), lagW3_ne_top4V _⟩) ≠ 0 := by
              have h1 := (mul_ne_zero_iff.mp ha₀).2; rwa [eval_rename] at h1
            let kskip : Fin 5 := if mUp3 = 2 then 4 else 2
            have hkskip_ne3 : kskip ≠ 3 := by dsimp only [kskip]; split_ifs <;> decide
            have hmUp3_ne_ks : mUp3 ≠ kskip := by dsimp only [kskip]; rcases hmUp3_eq with rfl | rfl <;> decide
            refine exists_upper_AB_ne_zero_of_sweep3_erase hQ φ34 3 kskip hkskip_ne3 ![mUp3, 0, 1]
              (vec3_inj_b3 hmUp3_ne0 hmUp3_ne1 (by decide))
              (fun i ↦ by fin_cases i <;> simp [hmUp3_ne3])
              (fun i ↦ by fin_cases i <;> simp [hmUp3_ne_ks, kskip] <;> split_ifs <;> decide)
              ![eUp3, edgeY5 3 0 (by decide), edgeY5 3 1 (by decide)]
              (vec3_inj_b3 heUp3_ne_30 heUp3_ne_31 (by decide))
              hφ_up3_inj
              (fun i u hw ↦ by
                fin_cases i
                · exact heUp3_not_up3 u hw
                · show φ34 ⟨Fin.insertNth 3 true u.1, hw⟩ ≠ edgeY5 3 0 (by decide)
                  revert u hw; decide
                · show φ34 ⟨Fin.insertNth 3 true u.1, hw⟩ ≠ edgeY5 3 1 (by decide)
                  revert u hw; decide)
              (fun i j hij u ↦ by
                fin_cases i <;> fin_cases j
                · exact absurd hij (by decide)
                · exact he30_not_mUp3 u
                · exact he31_not_mUp3 u
                · exact absurd hij (by decide)
                · exact absurd hij (by decide)
                · show φ34 (lowerInitSub 0 u) ≠ edgeY5 3 1 (by decide)
                  revert u; decide
                · exact absurd hij (by decide)
                · exact absurd hij (by decide)
                · exact absurd hij (by decide))
              a₀ ha₀_low (fun i ↦ by
                fin_cases i
                · exact exists_nc_of_wronskian_at_slot hQ.multiAffine φ34 mUp3 eUp3 wVar heUp3_iff a₀ ha₀_Wm
                · exact exists_nc_of_wronskian_at_slot hQ.multiAffine φ34 0 (edgeY5 3 0 (by decide))
                    ⟨lagW3 (dIdx 0 3), lagW3_ne_top4V _⟩ (by intro u; revert u; decide) a₀ ha₀_W0
                · exact exists_nc_of_wronskian_at_slot hQ.multiAffine φ34 1 (edgeY5 3 1 (by decide))
                    ⟨lagW3 (dIdx 1 3), lagW3_ne_top4V _⟩ (by intro u; revert u; decide) a₀ ha₀_W1)
          -- Step 2: Sweep `upper rTarget` with `k_skip = 3` (`IndetElim.wronskian_upperSubst_eq_zero_of_collapse`!) -> `W_{lagW3 (dIdx rTarget 3)}(Q) = 0`!
          let G3 : MvPolynomial (InitialVertex 4) K :=
            if clearedCollapseUpper Q φ34 3 (topASub Q) ≠ 0 then clearedCollapseUpper Q φ34 3 (topASub Q)
            else clearedCollapseUpper Q φ34 3 (topBSub Q)
          have hG3_ne : G3 ≠ 0 := by dsimp only [G3]; split_ifs with h1; exact h1; exact hup3_ne.resolve_left h1
          let Gopen : MvPolynomial (InitialVertex 4) K := G3 * rename φ34 (lowerA4 (polyFn Q) rTarget)
          have hGopen_ne : Gopen ≠ 0 := mul_ne_zero hG3_ne (hAQ_low rTarget hrT_ne3)
          let PT : MvPolynomial (InitialVertex 4) K :=
            Gopen * (∏ m ∈ (Finset.univ.erase rTarget).erase (3 : Fin 5), rename φ34 (lowerA4 (polyFn Q) m)) *
            rename (φ34 ∘ lowerInitSub mTgt) (wronskianSub Q wVar) *
            rename (φ34 ∘ lowerInitSub 0) (wronskianSub Q ⟨lagW3 (dIdx 0 rTarget), lagW3_ne_top4V _⟩) *
            rename (φ34 ∘ lowerInitSub 1) (wronskianSub Q ⟨lagW3 (dIdx 1 rTarget), lagW3_ne_top4V _⟩)
          have hPT_ne : PT ≠ 0 := by
            refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hGopen_ne
              (Finset.prod_ne_zero_iff.mpr fun m hm ↦ hAQ_low m (Finset.mem_erase.mp hm).1)) hW_mTgt_ne) ?_) ?_
            · intro h0; exact wronskianSub_ne_zero hQ.irreducible hQ.fullSupport hQ.multiAffine _
                (rename_injective _ φ34_low0_inj (by rw [h0, map_zero]))
            · intro h0; exact wronskianSub_ne_zero hQ.irreducible hQ.fullSupport hQ.multiAffine _
                (rename_injective _ φ34_low1_inj (by rw [h0, map_zero]))
          obtain ⟨a₁, ha₁⟩ := CubeType.exists_eval_ne_zero_iff.mpr hPT_ne
          dsimp only [PT] at ha₁; rw [map_mul, map_mul, map_mul, map_mul, map_prod] at ha₁
          have ha₁_G : eval a₁ Gopen ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₁).1).1).1).1
          have ha₁_low (m : Fin 5) (hmR : m ≠ rTarget) (hm3 : m ≠ 3) : eval (a₁ ∘ φ34) (lowerA4 (polyFn Q) m) ≠ 0 := by
            have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
              (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₁).1).1).1).2) m
              (Finset.mem_erase.mpr ⟨hm3, Finset.mem_erase.mpr ⟨hmR, Finset.mem_univ _⟩⟩)
            rwa [eval_rename] at h1
          have ha₁_Wm : eval (a₁ ∘ φ34 ∘ lowerInitSub mTgt) (wronskianSub Q wVar) ≠ 0 := by
            have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₁).1).1).2
            rwa [eval_rename] at h1
          have ha₁_W0 : eval (a₁ ∘ φ34 ∘ lowerInitSub 0) (wronskianSub Q ⟨lagW3 (dIdx 0 rTarget), lagW3_ne_top4V _⟩) ≠ 0 := by
            have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₁).1).2; rwa [eval_rename] at h1
          have ha₁_W1 : eval (a₁ ∘ φ34 ∘ lowerInitSub 1) (wronskianSub Q ⟨lagW3 (dIdx 1 rTarget), lagW3_ne_top4V _⟩) ≠ 0 := by
            have h1 := (mul_ne_zero_iff.mp ha₁).2; rwa [eval_rename] at h1
          have hW_all : wronskianSub Q ⟨lagW3 (dIdx rTarget 3), lagW3_ne_top4V _⟩ = 0 := by
            refine eval_zero_of_triangular_sweep_skip1 hQ.multiAffine φ34 rTarget 3 hrT_ne3.symm ![mTgt, 0, 1]
              (vec3_inj_b3 hmTgt_ne0 hmTgt_ne1 (by decide))
              (fun i ↦ by fin_cases i <;> simp [hmTgt_neR, hrT_ne0, hrT_ne0.symm, hrT_ne1, hrT_ne1.symm])
              (fun i ↦ by fin_cases i <;> simp [hmTgt_ne3])
              ![eTgt, edgeY5 rTarget 0 hrT_ne0, edgeY5 rTarget 1 hrT_ne1]
              (vec3_inj_b3 heTgt_ne_T0 heTgt_ne_T1 (fun hh ↦ by
                have h0 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) hh
                simp [edgeY5_val, hrT_ne0.symm] at h0))
              hφ_upT_inj
              (fun i u hw ↦ by
                fin_cases i
                · exact heTgt_not_upT u hw
                · exact heT0_not_upT u hw
                · exact heT1_not_upT u hw)
              (fun i j hij u ↦ by
                fin_cases i <;> fin_cases j
                · exact absurd hij (by decide)
                · exact heT0_not_mTgt u
                · exact heT1_not_mTgt u
                · exact absurd hij (by decide)
                · exact absurd hij (by decide)
                · exact heT1_not_0 u
                · exact absurd hij (by decide)
                · exact absurd hij (by decide)
                · exact absurd hij (by decide))
              Gopen a₁ ha₁_G ha₁_low (fun i ↦ by
                fin_cases i
                · exact exists_nc_of_wronskian_at_slot hQ.multiAffine φ34 mTgt eTgt wVar heTgt_iff a₁ ha₁_Wm
                · exact exists_nc_of_wronskian_at_slot hQ.multiAffine φ34 0 (edgeY5 rTarget 0 hrT_ne0)
                    ⟨lagW3 (dIdx 0 rTarget), lagW3_ne_top4V _⟩ heT0_iff_0 a₁ ha₁_W0
                · exact exists_nc_of_wronskian_at_slot hQ.multiAffine φ34 1 (edgeY5 rTarget 1 hrT_ne1)
                    ⟨lagW3 (dIdx 1 rTarget), lagW3_ne_top4V _⟩ heT1_iff_1 a₁ ha₁_W1)
              (wronskianSub Q ⟨lagW3 (dIdx rTarget 3), lagW3_ne_top4V _⟩)
              (eval_update_wronskianSub_self hQ.multiAffine _) fun a haG hlow_a ↦ ?_
            dsimp only [Gopen] at haG; rw [map_mul, eval_rename] at haG
            have hG3_a : eval a G3 ≠ 0 := (mul_ne_zero_iff.mp haG).1
            have hlow_rT : eval (a ∘ φ34) (lowerA4 (polyFn Q) rTarget) ≠ 0 := (mul_ne_zero_iff.mp haG).2
            have hlow_ne3 (m : Fin 5) (hm3 : m ≠ 3) : eval (a ∘ φ34) (lowerA4 (polyFn Q) m) ≠ 0 := by
              by_cases hmR : m = rTarget
              · subst hmR; exact hlow_rT
              · exact hlow_a m hmR hm3
            have hup3_a : eval (a ∘ φ34) (upperA4 (polyFn Q) 3) ≠ 0 ∨ eval (a ∘ φ34) (upperB4 (polyFn Q) 3) ≠ 0 := by
              have hprod_ne : (∏ m ∈ Finset.univ.erase (3 : Fin 5), eval (a ∘ φ34) (lowerA4 (polyFn Q) m)) ≠ 0 :=
                Finset.prod_ne_zero_iff.mpr fun m hm ↦ hlow_ne3 m (Finset.mem_erase.mp hm).1
              dsimp only [G3] at hG3_a; split_ifs at hG3_a with h1
              · rw [eval_clearedCollapseUpper_erase φ34 3 _ hAQ_deg a hlow_ne3] at hG3_a
                left; rw [eval_upperA4_of_lowerA4_ne_zero hQ.multiAffine (a ∘ φ34) 3 (fun m hm ↦ hlow_ne3 m hm)]
                exact mul_ne_zero hprod_ne (right_ne_zero_of_mul hG3_a)
              · rw [eval_clearedCollapseUpper_erase φ34 3 _ hBQ_deg a hlow_ne3] at hG3_a
                right; rw [eval_upperB4_of_lowerA4_ne_zero hQ.multiAffine (a ∘ φ34) 3 (fun m hm ↦ hlow_ne3 m hm)]
                exact mul_ne_zero hprod_ne (right_ne_zero_of_mul hG3_a)
            have hW_ind := wronskian_upperSubst_eq_zero_of_collapse hQ φLow3 hA0_low3 hB0_low3
              hrT_ne3.symm (a ∘ φ34) ⟨a ∘ lowerInitSub 3, fun v ↦ by
                have hlt := lower4_of_ne_top (3 : Fin 5) v.2
                simp only [lower4, ext0, hlt, ↓reduceDIte, Function.comp_apply]
                exact congrArg a (φ34_low3 v)⟩
              (fun j hj3 hjR ↦ hlow_a j hjR hj3) hup3_a
            rw [← eval_update_wronskianSub_self hQ.multiAffine ⟨lagW3 (dIdx rTarget 3), lagW3_ne_top4V _⟩
              (collapseUpperProf Q φ34 a rTarget) 0]
            refine (congrArg (fun g ↦ MvPolynomial.eval g _) ?_).trans hW_ind
            funext u
            by_cases hu : u = ⟨lagW3 (dIdx rTarget 3), lagW3_ne_top4V _⟩
            · subst hu; rw [update_self]
              have hnotlt : ¬ Cube.weight (Fin.insertNth rTarget true (lagW3 (dIdx rTarget 3))) < 4 := by
                have := weight_insertNth_true' rTarget (lagW3 (dIdx rTarget 3))
                have := weight_lagW3 (dIdx rTarget 3); omega
              have hmiss : missCoord (Fin.insertNth rTarget true (lagW3 (dIdx rTarget 3))) = 3 := by
                rw [missCoord_insertNth_true_wt3' rTarget _ (weight_lagW3 _), lagW3Idx_lagW3]
                exact succAbove_dIdx_b3 rTarget 3 hrT_ne3.symm
              rw [dite_eq_right hnotlt, ite_eq_left hmiss]
            · rw [update_of_ne hu]; dsimp only [collapseUpperProf]
              split_ifs with hw hmiss
              · rfl
              · exfalso
                have hw3 : Cube.weight u.1 = 3 := by
                  have := weight_insertNth_true' rTarget u.1; have := Cube.CountingCompletion.weight_le u.1
                  have h4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
                  omega
                have hm := missCoord_insertNth_true_wt3' rTarget u.1 hw3
                have hsr : rTarget.succAbove (dIdx rTarget 3) = 3 := succAbove_dIdx_b3 rTarget 3 hrT_ne3.symm
                have hidx := Fin.succAbove_right_injective ((hm.symm.trans hmiss).trans hsr.symm)
                exact hu (Subtype.ext (by rw [← lagW3_lagW3Idx' u.1 hw3, hidx]))
              · rfl
          exact wronskianSub_ne_zero hQ.irreducible hQ.fullSupport hQ.multiAffine _ hW_all
        rcases hWQ with hW12 | hW13
        · exact hkill_branch (w2Sub 1 2 (by decide)) 4 4 2 (w2Init 1 2 (by decide)) (w2Init 1 3 (by decide))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (Or.inl rfl) hW12
            (by intro u v heq; revert u v heq; decide) (by intro u v heq; revert u v heq; decide)
            (by intro u; revert u; decide) (by intro u; revert u; decide)
            (by intro u hw; revert u hw; decide) (by intro u hw; revert u hw; decide)
            (by decide) (by decide) (by decide) (by decide)
            (by intro u; revert u; decide) (by intro u; revert u; decide)
            (by intro u; revert u; decide) (by intro u; revert u; decide)
            (by intro u hw; revert u hw; decide) (by intro u hw; revert u hw; decide)
            (by intro u; revert u; decide) (by intro u; revert u; decide) (by intro u; revert u; decide)
        · exact hkill_branch (w2Sub 1 3 (by decide)) 2 2 4 (w2Init 1 4 (by decide)) (w2Init 1 3 (by decide))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (Or.inr rfl) hW13
            (by intro u v heq; revert u v heq; decide) (by intro u v heq; revert u v heq; decide)
            (by intro u; revert u; decide) (by intro u; revert u; decide)
            (by intro u hw; revert u hw; decide) (by intro u hw; revert u hw; decide)
            (by decide) (by decide) (by decide) (by decide)
            (by intro u; revert u; decide) (by intro u; revert u; decide)
            (by intro u; revert u; decide) (by intro u; revert u; decide)
            (by intro u hw; revert u hw; decide) (by intro u hw; revert u hw; decide)
            (by intro u; revert u; decide) (by intro u; revert u; decide) (by intro u; revert u; decide)
      -- Dispatch on `topASub P ≠ 0 ∨ topBSub P ≠ 0` on `{u_0 = u_1}` (switching to `invertPoly P` if needed)!
      rcases not_topABSub_both_zero_on_pair h (u₁ := w1Sub 0) (u₂ := w1Sub 1) (by decide) with hA_u01 | hB_u01
      · exact hkill_Q h hvan_u01_y23 hA_u01 hW_w12_or_w13
      · refine hkill_Q (allDegCandidate_invertPoly h) (fun f hf1 hf2 ↦ ?_)
          (rename_pairCollapse4_topASub_invertPoly_ne h.multiAffine hB_u01) ?_
        · have hvan_inv (R : MvPolynomial NonTop4 K)
              (hR : R = topASub (invertPoly P) ∨ R = topBSub (invertPoly P)) :
              rename φLow3 R = 0 := by
            have hprod_ne : (∏ v : NonTop4, (X v : MvPolynomial NonTop4 K)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun v _ ↦ X_ne_zero v
            refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun g hg ↦ ?_
            rw [map_prod, Finset.prod_ne_zero_iff] at hg
            have hgnz : ∀ v : NonTop4, (g ∘ φLow3) v ≠ 0 := fun v ↦ by simpa using hg (φLow3 v) (Finset.mem_univ _)
            rw [eval_rename]
            have hinv := eval_topABSub_invertPoly h.multiAffine (g ∘ φLow3) hgnz
            have h1 : (g ∘ φLow3) (w1Sub 0) = (g ∘ φLow3) (w1Sub 1) := by simp [φLow3, pairCollapse4]
            have h2 : (g ∘ φLow3) ⟨lagW3 2, lagW3_ne_top4V 2⟩ = (g ∘ φLow3) ⟨lagW3 3, lagW3_ne_top4V 3⟩ := by
              simp [φLow3, pairCollapse4, show (⟨lagW3 2, lagW3_ne_top4V 2⟩ : NonTop4) ≠ w1Sub 1 by decide, show (⟨lagW3 3, lagW3_ne_top4V 3⟩ : NonTop4) ≠ w1Sub 1 by decide, show (⟨lagW3 2, lagW3_ne_top4V 2⟩ : NonTop4) ≠ ⟨lagW3 3, lagW3_ne_top4V 3⟩ by decide]
            have hv := hvan_u01_y23 (fun v ↦ ((g ∘ φLow3) v)⁻¹) (congrArg Inv.inv h1) (congrArg Inv.inv h2)
            rcases hR with rfl | rfl
            · rw [hinv.1, hv.2, mul_zero]
            · rw [hinv.2, hv.1, mul_zero]
          have hcomp : f ∘ φLow3 = f := by
            funext x; dsimp only [Function.comp_apply, φLow3, pairCollapse4]
            by_cases h1 : x = w1Sub 1
            · subst h1; rw [if_pos rfl, if_neg (by decide), hf1]
            · rw [if_neg h1]; by_cases h2 : x = ⟨lagW3 3, lagW3_ne_top4V 3⟩
              · subst h2; rw [if_pos rfl, hf2]
              · rw [if_neg h2]
          constructor
          · have := congrArg (MvPolynomial.eval f) (hvan_inv _ (Or.inl rfl)); rwa [map_zero, eval_rename, hcomp] at this
          · have := congrArg (MvPolynomial.eval f) (hvan_inv _ (Or.inr rfl)); rwa [map_zero, eval_rename, hcomp] at this
        · rcases hW_w12_or_w13 with h12 | h13
          · left; exact fun h0 ↦ h12 ((wronskianZeroOnPair_invertPoly_iff h.multiAffine (u₁ := w1Sub 0) (u₂ := w1Sub 1) (v := w2Sub 1 2 (by decide)) (by decide) (by decide)).mp h0)
          · right; exact fun h0 ↦ h13 ((wronskianZeroOnPair_invertPoly_iff h.multiAffine (u₁ := w1Sub 0) (u₂ := w1Sub 1) (v := w2Sub 1 3 (by decide)) (by decide) (by decide)).mp h0)

/-- **Unconditional Nonvanishing of `W_{lagW3 3}(P)` on `N₃ = {w_{01} = w_{02}}`:**
Over ANY infinite field `K` and for ANY `AllDegCandidate P`, `wronskianSub P ⟨lagW3 3, _⟩`
does NOT vanish identically on `N₃ = {w_{01} = w_{02}}`! -/
theorem not_wronskianZeroOnPair_N3 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) :
    ¬ WronskianZeroOnPair P (w2Sub 0 1 (by decide)) (w2Sub 0 2 (by decide)) ⟨lagW3 3, lagW3_ne_top4V 3⟩ := by
  intro hW
  rcases not_topABSub_both_zero_on_pair h (u₁ := w2Sub 0 1 (by decide)) (u₂ := w2Sub 0 2 (by decide)) (by decide) with hA | hB
  · exact not_wronskianZeroOnPair_N3_of_topA_ne h hA hW
  · exact not_wronskianZeroOnPair_N3_of_topA_ne (allDegCandidate_invertPoly h)
      (rename_pairCollapse4_topASub_invertPoly_ne h.multiAffine hB)
      ((wronskianZeroOnPair_invertPoly_iff h.multiAffine (by decide) (by decide)).mpr hW)

end Block3Nonvanish

end

end IntegrableSystems.BHCC.GlobalO1LevelInf

