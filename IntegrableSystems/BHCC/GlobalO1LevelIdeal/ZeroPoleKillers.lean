module

public import IntegrableSystems.BHCC.GlobalO1LevelIdeal.ZeroPolePredKill

/-!
# Complete Unconditional Exclusion of Strata 3 & 4 (`(2, 1)` & `(1, 2)` Asymmetric Pole/Zero)

This module closes BOTH asymmetric strata of `layerPoly P = 0` across ALL degrees `d ≤ 16`:
1. **`pa_not_dvd_kill_L_vs_B2`**: finishes Branch 1 (`pa ∤ qb`) Case `Z3a` (pure weight-2 `L_A ≠ 0` vs `B₂`).
2. **`not_zero_regime`**: unconditionally proves `False` for ANY multiaffine `P : MvPolynomial (Vertex 4) K`
   over a characteristic-zero field `K` satisfying `∀ i j, crossPoly4 (polyFn P) i j = 0`, `layerPoly P = 0`,
   `diagTaylor1Vec(topB) ≡ 0`, `topB ≢ 0`, and `diagTaylor1Vec(topA) ≢ 0`:
   - **Branch 1 (`pa ∤ qb` at some generic point):** killed pointwise via `ZeroPolePaNotDvd` (`Z1`, `Z1_w2`,
     `Z2_deg2`, `Z2_deg3`, `L_vs_B2`, `Z3b_deg2`, `Z3b_deg3`).
   - **Branch 2 (`pa ∣ qb` on a nonempty Zariski open set):** integral-domain pin selects ONE uniform ordered
     pair `q₁ < q₂`, kills Case `Z2` via `ZeroPolePaDvd`, extracts `(μ, d ∈ {1, 2, 3})` with
     `¬(G₂(CB; k₀) ∣ G_d(CQ; k₀))`, runs `ZeroPolePaDvdB2.pa_dvd_B2_dichotomy_of_cross` (immediately killing
     all 4 middle pairs `(0,2),(0,3),(1,2),(1,3)` and pinning `(0,1)/(2,3)` to `IsPRedNorm ∨ IsPRedRemNorm`),
     and kills both surviving factorized backgrounds via `ZeroPolePredKill` (`pa_dvd_B2_no_P_red_{01,23}`,
     `pa_dvd_B2_no_P_red_rem_{01,23}`).
3. **`crossPoly4_invertPoly_eq_zero_all`** & **`not_pole_regime`**: transfers `not_zero_regime` through
   `invertPoly P` to unconditionally exclude Stratum 3 (`(2, 1)` Asymmetric Pole) for every `AllDegCandidate P`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelIdeal

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg

/-! ## Section 1: Branch 1 Killer for `Z3a` (`L_A ≠ 0` pure weight-2 vs `B₂`) -/

section Branch1LvsB2

variable {K : Type*} [Field K]

private theorem exists_t_omit0 [CharZero K] {a : Fin 4 → K} (ha_sum : ∑ m : Fin 4, a m = 0)
    (ha0 : a 0 ≠ 0) (h23 : a 2 ≠ 0 ∨ a 3 ≠ 0) (hnalt : ¬(a 0 + a 1 = 0 ∧ a 1 + a 2 = 0))
    {p₁ p₂ : K} (hact : ∀ q : Fin 4, IsActiveSlot a p₁ p₂ q)
    {extra : MvPolynomial (Fin 6) K} (hex : extra ≠ 0) :
    ∃ t : Fin 6 → K,
      eval (paramOmit0 a t 0) (paFace a 0) ≠ 0 ∧
      (∀ i : Fin 4, eval (paramOmit0 a t 0) (qbFace p₁ p₂ ((0 : Fin 5).succAbove i)) ≠ 0) ∧
      eval t extra ≠ 0 := by
  let F : Fin 6 → MvPolynomial (Fin 6) K := fun idx ↦
    match idx with
    | ⟨0, _⟩ => aeval (paramOmit0Poly a) (paFace a 0)
    | ⟨1, _⟩ => aeval (paramOmit0Poly a) (qbFace p₁ p₂ ((0 : Fin 5).succAbove 0))
    | ⟨2, _⟩ => aeval (paramOmit0Poly a) (qbFace p₁ p₂ ((0 : Fin 5).succAbove 1))
    | ⟨3, _⟩ => aeval (paramOmit0Poly a) (qbFace p₁ p₂ ((0 : Fin 5).succAbove 2))
    | ⟨4, _⟩ => aeval (paramOmit0Poly a) (qbFace p₁ p₂ ((0 : Fin 5).succAbove 3))
    | ⟨5, _⟩ => extra
  have hFne : ∀ idx ∈ (Finset.univ : Finset (Fin 6)), F idx ≠ 0 := fun idx _ ↦ by
    fin_cases idx
    · exact aeval_paramOmit0Poly_paFace_zero_ne_zero ha_sum ha0 h23 hnalt
    · exact aeval_paramOmit0Poly_qbFace_ne_zero ha_sum ha0 hact 0
    · exact aeval_paramOmit0Poly_qbFace_ne_zero ha_sum ha0 hact 1
    · exact aeval_paramOmit0Poly_qbFace_ne_zero ha_sum ha0 hact 2
    · exact aeval_paramOmit0Poly_qbFace_ne_zero ha_sum ha0 hact 3
    · exact hex
  obtain ⟨t, ht⟩ := exists_eval_forall_ne_zero Finset.univ F hFne
  refine ⟨t, ?_, fun i ↦ ?_, ht 5 (Finset.mem_univ _)⟩
  · simpa only [F, eval_aeval_paramOmit0Poly] using ht 0 (Finset.mem_univ _)
  · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · simpa only [F, eval_aeval_paramOmit0Poly] using ht 1 (Finset.mem_univ _)
    · simpa only [F, eval_aeval_paramOmit0Poly] using ht 2 (Finset.mem_univ _)
    · simpa only [F, eval_aeval_paramOmit0Poly] using ht 3 (Finset.mem_univ _)
    · simpa only [F, eval_aeval_paramOmit0Poly] using ht 4 (Finset.mem_univ _)

private theorem exists_t_alt [CharZero K] {a : Fin 4 → K} (ha0 : a 0 ≠ 0) (ha1 : a 1 = -a 0)
    (ha2 : a 2 = a 0) (ha3 : a 3 = -a 0)
    {p₁ p₂ : K} (hact : ∀ q : Fin 4, IsActiveSlot a p₁ p₂ q)
    {extra : MvPolynomial (Fin 6) K} (hex : extra ≠ 0) :
    ∃ t : Fin 6 → K,
      (∀ j : Fin 5, eval (paramOmit0 a t 0) (qbFace p₁ p₂ j) ≠ 0) ∧
      eval t extra ≠ 0 := by
  have ha_sum : ∑ m : Fin 4, a m = 0 := by rw [Fin.sum_univ_four, ha1, ha2, ha3]; ring
  have hqb0_ne : aeval (paramOmit0Poly a) (qbFace p₁ p₂ 0) ≠ 0 := by
    intro h0
    have hact0 : p₁ ≠ 0 ∨ p₂ ≠ 0 := by
      by_contra h; push Not at h
      exact hact 0 (by simp [qbPoly4, h.1, h.2])
    have hev (t : Fin 6 → K) : eval (paramOmit0 a t 0) (qbFace p₁ p₂ 0) = 0 := by
      have := congrArg (MvPolynomial.eval t) h0
      rwa [eval_aeval_paramOmit0Poly, map_zero] at this
    have e1 := hev ![1, 0, 0, 0, 0, 0]
    have e2 := hev ![0, 1, 0, 0, 0, 0]
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff,
      qbFace, b1Face, b2Face, edge5Of, paramOmit0, mkEdge5, ha1, ha2, ha3] at e1 e2
    field_simp [ha0] at e1 e2
    have hp2 : p₂ = 0 := by linear_combination e1
    have hp1 : p₁ = 0 := by linear_combination -e2
    rcases hact0 with h | h <;> exact h (by assumption)
  let F : Fin 6 → MvPolynomial (Fin 6) K := fun idx ↦
    match idx with
    | ⟨0, _⟩ => aeval (paramOmit0Poly a) (qbFace p₁ p₂ 0)
    | ⟨1, _⟩ => aeval (paramOmit0Poly a) (qbFace p₁ p₂ ((0 : Fin 5).succAbove 0))
    | ⟨2, _⟩ => aeval (paramOmit0Poly a) (qbFace p₁ p₂ ((0 : Fin 5).succAbove 1))
    | ⟨3, _⟩ => aeval (paramOmit0Poly a) (qbFace p₁ p₂ ((0 : Fin 5).succAbove 2))
    | ⟨4, _⟩ => aeval (paramOmit0Poly a) (qbFace p₁ p₂ ((0 : Fin 5).succAbove 3))
    | ⟨5, _⟩ => extra
  have hFne : ∀ idx ∈ (Finset.univ : Finset (Fin 6)), F idx ≠ 0 := fun idx _ ↦ by
    fin_cases idx
    · exact hqb0_ne
    · exact aeval_paramOmit0Poly_qbFace_ne_zero ha_sum ha0 hact 0
    · exact aeval_paramOmit0Poly_qbFace_ne_zero ha_sum ha0 hact 1
    · exact aeval_paramOmit0Poly_qbFace_ne_zero ha_sum ha0 hact 2
    · exact aeval_paramOmit0Poly_qbFace_ne_zero ha_sum ha0 hact 3
    · exact hex
  obtain ⟨t, ht⟩ := exists_eval_forall_ne_zero Finset.univ F hFne
  refine ⟨t, fun j ↦ ?_, ht 5 (Finset.mem_univ _)⟩
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
  · simpa only [F, eval_aeval_paramOmit0Poly] using ht 0 (Finset.mem_univ _)
  · simpa only [F, eval_aeval_paramOmit0Poly, show ((0 : Fin 5).succAbove 0) = 1 by decide] using ht 1 (Finset.mem_univ _)
  · simpa only [F, eval_aeval_paramOmit0Poly, show ((0 : Fin 5).succAbove 1) = 2 by decide] using ht 2 (Finset.mem_univ _)
  · simpa only [F, eval_aeval_paramOmit0Poly, show ((0 : Fin 5).succAbove 2) = 3 by decide] using ht 3 (Finset.mem_univ _)
  · simpa only [F, eval_aeval_paramOmit0Poly, show ((0 : Fin 5).succAbove 3) = 4 by decide] using ht 4 (Finset.mem_univ _)

private theorem exists_t_omit4 [CharZero K] {a : Fin 4 → K} (ha_sum : ∑ m : Fin 4, a m = 0)
    (ha0 : a 0 = 0) (ha1 : a 1 ≠ 0) (ha3 : a 3 ≠ 0)
    {p₁ p₂ : K} (hact : ∀ q : Fin 4, IsActiveSlot a p₁ p₂ q)
    {extra : MvPolynomial (Fin 6) K} (hex : extra ≠ 0) :
    ∃ t : Fin 6 → K,
      eval (paramOmit4 a t 0) (paFace a 4) ≠ 0 ∧
      (∀ i : Fin 4, eval (paramOmit4 a t 0) (qbFace p₁ p₂ ((4 : Fin 5).succAbove i)) ≠ 0) ∧
      eval t extra ≠ 0 := by
  let F : Fin 6 → MvPolynomial (Fin 6) K := fun idx ↦
    match idx with
    | ⟨0, _⟩ => aeval (paramOmit4Poly a) (paFace a 4)
    | ⟨1, _⟩ => aeval (paramOmit4Poly a) (qbFace p₁ p₂ ((4 : Fin 5).succAbove 0))
    | ⟨2, _⟩ => aeval (paramOmit4Poly a) (qbFace p₁ p₂ ((4 : Fin 5).succAbove 1))
    | ⟨3, _⟩ => aeval (paramOmit4Poly a) (qbFace p₁ p₂ ((4 : Fin 5).succAbove 2))
    | ⟨4, _⟩ => aeval (paramOmit4Poly a) (qbFace p₁ p₂ ((4 : Fin 5).succAbove 3))
    | ⟨5, _⟩ => extra
  have hFne : ∀ idx ∈ (Finset.univ : Finset (Fin 6)), F idx ≠ 0 := fun idx _ ↦ by
    fin_cases idx
    · exact aeval_paramOmit4Poly_paFace_four_ne_zero ha_sum ha0 ha1 ha3
    · exact aeval_paramOmit4Poly_qbFace_ne_zero ha3 hact 0
    · exact aeval_paramOmit4Poly_qbFace_ne_zero ha3 hact 1
    · exact aeval_paramOmit4Poly_qbFace_ne_zero ha3 hact 2
    · exact aeval_paramOmit4Poly_qbFace_ne_zero ha3 hact 3
    · exact hex
  obtain ⟨t, ht⟩ := exists_eval_forall_ne_zero Finset.univ F hFne
  refine ⟨t, ?_, fun i ↦ ?_, ht 5 (Finset.mem_univ _)⟩
  · simpa only [F, eval_aeval_paramOmit4Poly] using ht 0 (Finset.mem_univ _)
  · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · simpa only [F, eval_aeval_paramOmit4Poly] using ht 1 (Finset.mem_univ _)
    · simpa only [F, eval_aeval_paramOmit4Poly] using ht 2 (Finset.mem_univ _)
    · simpa only [F, eval_aeval_paramOmit4Poly] using ht 3 (Finset.mem_univ _)
    · simpa only [F, eval_aeval_paramOmit4Poly] using ht 4 (Finset.mem_univ _)

private theorem exists_t_R4 [CharZero K] (cfg : Fin 3) (c : K) {p₁ p₂ : K} (hp : R4Active cfg p₁ p₂)
    {extra : MvPolynomial (Fin 6) K} (hex : extra ≠ 0) :
    ∃ t : Fin 6 → K,
      (∀ j : Fin 5, eval (paramR4 cfg c t 0 0 0 0) (qbFace p₁ p₂ j) ≠ 0) ∧
      eval t extra ≠ 0 := by
  let F : Fin 6 → MvPolynomial (Fin 6) K := fun idx ↦
    match idx with
    | ⟨0, _⟩ => aeval (paramR4Poly (K := K) cfg) (qbFace p₁ p₂ 0)
    | ⟨1, _⟩ => aeval (paramR4Poly (K := K) cfg) (qbFace p₁ p₂ 1)
    | ⟨2, _⟩ => aeval (paramR4Poly (K := K) cfg) (qbFace p₁ p₂ 2)
    | ⟨3, _⟩ => aeval (paramR4Poly (K := K) cfg) (qbFace p₁ p₂ 3)
    | ⟨4, _⟩ => aeval (paramR4Poly (K := K) cfg) (qbFace p₁ p₂ 4)
    | ⟨5, _⟩ => extra
  have hFne : ∀ idx ∈ (Finset.univ : Finset (Fin 6)), F idx ≠ 0 := fun idx _ ↦ by
    fin_cases idx
    · exact aeval_paramR4Poly_qbFace_ne_zero cfg hp 0
    · exact aeval_paramR4Poly_qbFace_ne_zero cfg hp 1
    · exact aeval_paramR4Poly_qbFace_ne_zero cfg hp 2
    · exact aeval_paramR4Poly_qbFace_ne_zero cfg hp 3
    · exact aeval_paramR4Poly_qbFace_ne_zero cfg hp 4
    · exact hex
  obtain ⟨t, ht⟩ := exists_eval_forall_ne_zero Finset.univ F hFne
  refine ⟨t, fun j ↦ ?_, ht 5 (Finset.mem_univ _)⟩
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
  · simpa only [F, eval_aeval_paramR4Poly cfg c] using ht 0 (Finset.mem_univ _)
  · simpa only [F, eval_aeval_paramR4Poly cfg c] using ht 1 (Finset.mem_univ _)
  · simpa only [F, eval_aeval_paramR4Poly cfg c] using ht 2 (Finset.mem_univ _)
  · simpa only [F, eval_aeval_paramR4Poly cfg c] using ht 3 (Finset.mem_univ _)
  · simpa only [F, eval_aeval_paramR4Poly cfg c] using ht 4 (Finset.mem_univ _)

/-- **Branch 1 Killer for `Z3a` (`L_A ≠ 0` pure weight-2 vs `B₂`)**:
If `∀ q, IsActiveSlot a p₁ p₂ q`, `CA` is pure weight-2 (`∀ m, CA ∅ {m} = 0`, `∃ s, CA {s} ∅ ≠ 0`),
`CB` has `CB ∅ M = (C p₁' * b1Poly + C p₂' * b2Poly).coeff (sqExp4 M)` (`(p₁', p₂') ≠ (0, 0)`),
and `clearedFaceG 1 CA * clearedFaceG 2 CB` satisfies the cross-equation, then `False`! -/
theorem pa_not_dvd_kill_L_vs_B2 [CharZero K]
    {a : Fin 4 → K} (ha_sum : ∑ m : Fin 4, a m = 0) (ha_ne : ∃ m : Fin 4, a m ≠ 0)
    {p₁ p₂ p₁' p₂' : K} (hact : ∀ q : Fin 4, IsActiveSlot a p₁ p₂ q)
    (hp' : p₁' ≠ 0 ∨ p₂' ≠ 0)
    (hR4_trans : ∀ cfg : Fin 3, R4Active cfg p₁ p₂ → R4Active cfg p₁' p₂')
    {CA CB : Finset (Fin 6) → Finset (Fin 4) → K}
    (hCA1m : ∀ m : Fin 4, CA ∅ {m} = 0)
    (hCAw2 : ∃ s : Fin 6, CA {s} ∅ ≠ 0)
    (hCB33 : ∀ M : Finset (Fin 4), M.card = 2 →
      CB ∅ M = (MvPolynomial.C p₁' * b1Poly + MvPolynomial.C p₂' * b2Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 M))
    (hcross : ∀ k₁ k₂ : Fin 5,
      clearedFaceG 1 CA a p₁ p₂ k₁ * clearedFaceG 2 CB a p₁ p₂ k₂ =
      clearedFaceG 1 CA a p₁ p₂ k₂ * clearedFaceG 2 CB a p₁ p₂ k₁) :
    False := by
  have hvanA : ∀ W M, W.card + M.card = 1 → 0 < M.card → CA W M = 0 := fun W M hd hgt ↦ by
    have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp (by omega : M.card = 1)
    subst hW0; exact hCA1m m
  have hvanB : ∀ W M, W.card + M.card = 2 → 2 < M.card → CB W M = 0 := fun W M hd hgt ↦ by omega
  have hr4 := r4Active_of_all_active hact
  rcases zeroSum_four_way_cases ha_sum ha_ne with
    ⟨ha0, h23, hnalt⟩ | ⟨ha0, ha1, ha2, ha3⟩ | ⟨ha0, ha1, ha3⟩ |
    ⟨ha0, ha1, ha2, ha3⟩ | ⟨ha0, ha1, ha2, ha3⟩ | ⟨ha0, ha1, ha2, ha3⟩
  · -- Case 1: `omit = 0`
    have hL0_ne := aeval_paramOmit0Poly_w2Linear_zero_ne_zero a hCAw2
    obtain ⟨t, hpa0, hqb, hL0t⟩ := exists_t_omit0 ha_sum ha0 h23 hnalt hact hL0_ne
    have hL0 : ∑ s : Fin 6, CA {s} ∅ * paramOmit0 a t 0 (faceW2Edge 0 s) ≠ 0 := by
      simpa only [eval_aeval_paramOmit0Poly, map_sum, map_mul, eval_C, eval_X] using hL0t
    have he := extract_omit0_of_cleared 1 2 0 2 (by decide) (by decide) CA CB ha0 hvanA hvanB hcross t hpa0 hqb
    exact hL0 (kill_deg0_arbM_omit0 hp' (cM := fun j ↦ ∑ s : Fin 6, CA {s} ∅ * paramOmit0 a t 0 (faceW2Edge j s))
      fun r₁ r₂ r₃ r₄ j ↦ by
        have h := he r₁ r₂ r₃ r₄ 0 j
        simp only [evalF_eq_d1_m0, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h
        exact h)
  · -- Case 2: `alt` (`a = (a₀, -a₀, a₀, -a₀)`)
    have hL0_ne := aeval_paramOmit0Poly_w2Linear_zero_ne_zero a hCAw2
    obtain ⟨t, hqb, hL0t⟩ := exists_t_alt ha0 ha1 ha2 ha3 hact hL0_ne
    let u₀ := paramOmit0 a t 0
    have hL0 : ∑ s : Fin 6, CA {s} ∅ * u₀ (faceW2Edge 0 s) ≠ 0 := by
      simpa only [u₀, eval_aeval_paramOmit0Poly, map_sum, map_mul, eval_C, eval_X] using hL0t
    have he := extract_alt_of_cleared 1 2 0 2 (by decide) (by decide) CA CB ha0 ha1 ha2 ha3 hvanA hvanB hcross t
    let q : Fin 5 → K := fun j ↦ -eval u₀ (qbFace p₁ p₂ j)
    have hq : ∀ j : Fin 5, q j ≠ 0 := fun j ↦ neg_ne_zero.mpr (hqb j)
    -- Helper: given nonzero `c` with `w = ![q 1, q 2, q 3 / c, q 4]` (or `![q 1, q 2 / c, q 3, q 4]`),
    -- `b2Eval p₁' p₂' (r_0) = 0` while `b2Eval p₁' p₂' (r_1) ≠ 0`!
    rcases hp' with hp1' | hp2'
    · -- Pick `c ∈ K` avoiding `0, 1`, `q 1 - q 2 + q 3 / c - q 4 = 0`, and `q 0 / (q 1 - q 2 + q 3 / c - q 4) = 1`:
      let bad : Polynomial K := Polynomial.X * (Polynomial.X - 1) *
        (Polynomial.C (q 1 - q 2 - q 4) * Polynomial.X + Polynomial.C (q 3)) *
        (Polynomial.C (q 1 - q 2 - q 4 - q 0) * Polynomial.X + Polynomial.C (q 3))
      have hbad_ne : bad ≠ 0 := by
        have hlin (α : K) : Polynomial.C α * Polynomial.X + Polynomial.C (q 3) ≠ 0 := fun h0 ↦
          hq 3 (by have := congrArg (fun p : Polynomial K ↦ p.eval 0) h0; simpa using this)
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 1))
          (hlin _)) (hlin _)
      obtain ⟨c, hc_bad⟩ : ∃ c : K, bad.eval c ≠ 0 := by
        by_contra hall; push Not at hall
        exact hbad_ne (Polynomial.funext fun x ↦ by rw [Polynomial.eval_zero]; exact hall x)
      simp only [bad, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C] at hc_bad
      have hc0 : c ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hc_bad))
      have hc1 : c - 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hc_bad))
      have hden_lin : (q 1 - q 2 - q 4) * c + q 3 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hc_bad)
      have hnum_lin : (q 1 - q 2 - q 4 - q 0) * c + q 3 ≠ 0 := right_ne_zero_of_mul hc_bad
      let w : Fin 4 → K := ![q 1, q 2, q 3 / c, q 4]
      have hw : ∀ i : Fin 4, w i ≠ 0 := fun i ↦ by
        fin_cases i
        · exact hq 1
        · exact hq 2
        · exact div_ne_zero (hq 3) hc0
        · exact hq 4
      have hw_alt : w 0 - w 1 + w 2 - w 3 ≠ 0 := by
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        intro h0; apply hden_lin
        have h1 := congrArg (· * c) h0; field_simp [hc0] at h1; linear_combination h1
      have h := he w hw_alt hw 0 1
      simp only [evalF_eq_d1_m0, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h
      have hr0_ne1 : q 0 / (w 0 - w 1 + w 2 - w 3) - 1 ≠ 0 := by
        intro h0; apply hnum_lin
        have h1 : q 0 = w 0 - w 1 + w 2 - w 3 := by
          have := sub_eq_zero.mp h0; exact (div_eq_one_iff_eq hw_alt).mp this
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
        have h2 := congrArg (· * c) h1; field_simp [hc0] at h2; linear_combination -h2
      have hB0 : b2Eval p₁' p₂' (fun m ↦
          (fun j ↦ -eval u₀ (qbFace p₁ p₂ j) /
            (![w 0 - w 1 + w 2 - w 3, w 0, w 1, w 2, w 3] : Fin 5 → K) j) ((0 : Fin 5).succAbove m)) = 0 := by
        have h1 : -eval u₀ (qbFace p₁ p₂ 1) / w 0 = 1 := div_self (hq 1)
        have h2 : -eval u₀ (qbFace p₁ p₂ 2) / w 1 = 1 := div_self (hq 2)
        have h3 : -eval u₀ (qbFace p₁ p₂ 3) / w 2 = c := by
          change q 3 / (q 3 / c) = c; field_simp [hq 3, hc0]
        have h4 : -eval u₀ (qbFace p₁ p₂ 4) / w 3 = 1 := div_self (hq 4)
        simp only [b2Eval, show ((0 : Fin 5).succAbove 0) = 1 by decide,
          show ((0 : Fin 5).succAbove 1) = 2 by decide, show ((0 : Fin 5).succAbove 2) = 3 by decide,
          show ((0 : Fin 5).succAbove 3) = 4 by decide,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h1, h2, h3, h4]
        ring
      have hB1 : b2Eval p₁' p₂' (fun m ↦
          (fun j ↦ -eval u₀ (qbFace p₁ p₂ j) /
            (![w 0 - w 1 + w 2 - w 3, w 0, w 1, w 2, w 3] : Fin 5 → K) j) ((1 : Fin 5).succAbove m)) =
          p₁' * ((q 0 / (w 0 - w 1 + w 2 - w 3) - 1) * (c - 1)) := by
        have h2 : -eval u₀ (qbFace p₁ p₂ 2) / w 1 = 1 := div_self (hq 2)
        have h3 : -eval u₀ (qbFace p₁ p₂ 3) / w 2 = c := by
          change q 3 / (q 3 / c) = c; field_simp [hq 3, hc0]
        have h4 : -eval u₀ (qbFace p₁ p₂ 4) / w 3 = 1 := div_self (hq 4)
        simp only [b2Eval, show ((1 : Fin 5).succAbove 0) = 0 by decide,
          show ((1 : Fin 5).succAbove 1) = 2 by decide, show ((1 : Fin 5).succAbove 2) = 3 by decide,
          show ((1 : Fin 5).succAbove 3) = 4 by decide,
          Matrix.cons_val_zero, Matrix.cons_val, h2, h3, h4]
        dsimp only [q]; ring
      rw [hB0, hB1, mul_zero] at h
      exact hL0 ((mul_eq_zero.mp h).resolve_right (mul_ne_zero hp1' (mul_ne_zero hr0_ne1 hc1)))
    · -- Mirror for `p₂' ≠ 0`: `w = ![q 1, q 2 / c, q 3, q 4]`!
      let bad : Polynomial K := Polynomial.X * (Polynomial.X - 1) *
        (Polynomial.C (q 1 + q 3 - q 4) * Polynomial.X - Polynomial.C (q 2)) *
        (Polynomial.C (q 1 + q 3 - q 4 - q 0) * Polynomial.X - Polynomial.C (q 2))
      have hbad_ne : bad ≠ 0 := by
        have hlin (α : K) : Polynomial.C α * Polynomial.X - Polynomial.C (q 2) ≠ 0 := fun h0 ↦
          neg_ne_zero.mpr (hq 2) (by have := congrArg (fun p : Polynomial K ↦ p.eval 0) h0; simpa using this)
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 1))
          (hlin _)) (hlin _)
      obtain ⟨c, hc_bad⟩ : ∃ c : K, bad.eval c ≠ 0 := by
        by_contra hall; push Not at hall
        exact hbad_ne (Polynomial.funext fun x ↦ by rw [Polynomial.eval_zero]; exact hall x)
      simp only [bad, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C] at hc_bad
      have hc0 : c ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hc_bad))
      have hc1 : c - 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hc_bad))
      have hden_lin : (q 1 + q 3 - q 4) * c - q 2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hc_bad)
      have hnum_lin : (q 1 + q 3 - q 4 - q 0) * c - q 2 ≠ 0 := right_ne_zero_of_mul hc_bad
      let w : Fin 4 → K := ![q 1, q 2 / c, q 3, q 4]
      have hw : ∀ i : Fin 4, w i ≠ 0 := fun i ↦ by
        fin_cases i
        · exact hq 1
        · exact div_ne_zero (hq 2) hc0
        · exact hq 3
        · exact hq 4
      have hw_alt : w 0 - w 1 + w 2 - w 3 ≠ 0 := by
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        intro h0; apply hden_lin
        have h1 := congrArg (· * c) h0; field_simp [hc0] at h1; linear_combination h1
      have h := he w hw_alt hw 0 1
      simp only [evalF_eq_d1_m0, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h
      have hr0_ne1 : q 0 / (w 0 - w 1 + w 2 - w 3) - 1 ≠ 0 := by
        intro h0; apply hnum_lin
        have h1 : q 0 = w 0 - w 1 + w 2 - w 3 := (div_eq_one_iff_eq hw_alt).mp (sub_eq_zero.mp h0)
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
        have h2 := congrArg (· * c) h1; field_simp [hc0] at h2; linear_combination -h2
      have hB0 : b2Eval p₁' p₂' (fun m ↦
          (fun j ↦ -eval u₀ (qbFace p₁ p₂ j) /
            (![w 0 - w 1 + w 2 - w 3, w 0, w 1, w 2, w 3] : Fin 5 → K) j) ((0 : Fin 5).succAbove m)) = 0 := by
        have h1 : -eval u₀ (qbFace p₁ p₂ 1) / w 0 = 1 := div_self (hq 1)
        have h2 : -eval u₀ (qbFace p₁ p₂ 2) / w 1 = c := by
          change q 2 / (q 2 / c) = c; field_simp [hq 2, hc0]
        have h3 : -eval u₀ (qbFace p₁ p₂ 3) / w 2 = 1 := div_self (hq 3)
        have h4 : -eval u₀ (qbFace p₁ p₂ 4) / w 3 = 1 := div_self (hq 4)
        simp only [b2Eval, show ((0 : Fin 5).succAbove 0) = 1 by decide,
          show ((0 : Fin 5).succAbove 1) = 2 by decide, show ((0 : Fin 5).succAbove 2) = 3 by decide,
          show ((0 : Fin 5).succAbove 3) = 4 by decide,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h1, h2, h3, h4]
        ring
      have hB1 : b2Eval p₁' p₂' (fun m ↦
          (fun j ↦ -eval u₀ (qbFace p₁ p₂ j) /
            (![w 0 - w 1 + w 2 - w 3, w 0, w 1, w 2, w 3] : Fin 5 → K) j) ((1 : Fin 5).succAbove m)) =
          p₂' * ((q 0 / (w 0 - w 1 + w 2 - w 3) - 1) * (c - 1)) := by
        have h2 : -eval u₀ (qbFace p₁ p₂ 2) / w 1 = c := by
          change q 2 / (q 2 / c) = c; field_simp [hq 2, hc0]
        have h3 : -eval u₀ (qbFace p₁ p₂ 3) / w 2 = 1 := div_self (hq 3)
        have h4 : -eval u₀ (qbFace p₁ p₂ 4) / w 3 = 1 := div_self (hq 4)
        simp only [b2Eval, show ((1 : Fin 5).succAbove 0) = 0 by decide,
          show ((1 : Fin 5).succAbove 1) = 2 by decide, show ((1 : Fin 5).succAbove 2) = 3 by decide,
          show ((1 : Fin 5).succAbove 3) = 4 by decide,
          Matrix.cons_val_zero, Matrix.cons_val, h2, h3, h4]
        dsimp only [q]; ring
      rw [hB0, hB1, mul_zero] at h
      exact hL0 ((mul_eq_zero.mp h).resolve_right (mul_ne_zero hp2' (mul_ne_zero hr0_ne1 hc1)))
  · -- Case 3: `omit = 4`
    have hL4_ne : aeval (paramOmit4Poly a) (∑ s : Fin 6, MvPolynomial.C (CA {s} ∅) * X (faceW2Edge 4 s)) ≠ 0 := by
      -- Since `paramOmit4Poly a (faceW2Edge 4 s) = X s` directly!
      intro h0; obtain ⟨s₀, hs₀⟩ := hCAw2
      have hev := congrArg (MvPolynomial.eval (fun s : Fin 6 ↦ if s = s₀ then (1 : K) else 0)) h0
      simp only [map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X, eval_C, map_zero,
        paramOmit4Poly, faceW2Edge, edge5OfW3, lagW2] at hev
      -- Evaluate directly via `eval_aeval_paramOmit4Poly`!
      have hev' := congrArg (MvPolynomial.eval (fun s : Fin 6 ↦ if s = s₀ then (1 : K) else 0)) h0
      rw [eval_aeval_paramOmit4Poly, map_zero, map_sum] at hev'
      simp only [map_mul, eval_C, eval_X, paramOmit4_faceW2Edge_four, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev'
      exact hs₀ hev'
    obtain ⟨t, hpa4, hqb, hL4t⟩ := exists_t_omit4 ha_sum ha0 ha1 ha3 hact hL4_ne
    have hL4 : ∑ s : Fin 6, CA {s} ∅ * paramOmit4 a t 0 (faceW2Edge 4 s) ≠ 0 := by
      simpa only [eval_aeval_paramOmit4Poly, map_sum, map_mul, eval_C, eval_X] using hL4t
    have he := extract_omit4_of_cleared 1 2 0 2 (by decide) (by decide) CA CB ha3 hvanA hvanB hcross t hpa4 hqb
    exact hL4 (kill_deg0_arbM_omit4 hp' (cM := fun j ↦ ∑ s : Fin 6, CA {s} ∅ * paramOmit4 a t 0 (faceW2Edge j s))
      fun r₀ r₁ r₂ r₃ j ↦ by
        have h := he r₀ r₁ r₂ r₃ 4 j
        simp only [evalF_eq_d1_m0, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h
        exact h)
  · -- Cases 4, 5, 6: `R4 (cfg = 0, 1, 2)`
    have hpR : R4Active 0 p₁ p₂ := hr4.1 ⟨ha0, ha1, ha2, ha3⟩
    have hL_ne := aeval_paramR4Poly_w2Linear_ne_zero 0 hCAw2
    obtain ⟨t, hqb, hLt⟩ := exists_t_R4 0 (a 0) hpR hL_ne
    have hL0 : ∑ s : Fin 6, CA {s} ∅ * paramR4 0 (a 0) t 0 0 0 0 (faceW2Edge 0 s) ≠ 0 := by
      rw [eval_aeval_paramR4Poly 0 (a 0)] at hLt
      simpa only [map_sum, map_mul, eval_C, eval_X] using hLt
    obtain ⟨hq0, hq1, hq2, he⟩ := extract_R4_of_cleared 0 1 2 0 2 (by decide) (by decide) CA CB
      (Or.inl ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩) hvanA hvanB hcross t hqb
    exact hL0 (kill_deg0_arbM_R4 0 (hR4_trans 0 hpR) hq0 hq1 hq2
      (cM := fun j ↦ ∑ s : Fin 6, CA {s} ∅ * paramR4 0 (a 0) t 0 0 0 0 (faceW2Edge j s))
      fun al be y₃ y₄ hal hbe hab j ↦ by
        have h := he al be y₃ y₄ hal hbe hab 0 j
        simp only [evalF_eq_d1_m0, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h
        exact h)
  · have hpR : R4Active 1 p₁ p₂ := hr4.2.1 ⟨ha0, ha1, ha2, ha3⟩
    have hL_ne := aeval_paramR4Poly_w2Linear_ne_zero 1 hCAw2
    obtain ⟨t, hqb, hLt⟩ := exists_t_R4 1 (a 1) hpR hL_ne
    have hL2 : ∑ s : Fin 6, CA {s} ∅ * paramR4 1 (a 1) t 0 0 0 0 (faceW2Edge 2 s) ≠ 0 := by
      rw [eval_aeval_paramR4Poly 1 (a 1)] at hLt
      simpa only [map_sum, map_mul, eval_C, eval_X] using hLt
    obtain ⟨hq0, hq1, hq2, he⟩ := extract_R4_of_cleared 1 1 2 0 2 (by decide) (by decide) CA CB
      (Or.inr (Or.inl ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩)) hvanA hvanB hcross t hqb
    exact hL2 (kill_deg0_arbM_R4 1 (hR4_trans 1 hpR) hq0 hq1 hq2
      (cM := fun j ↦ ∑ s : Fin 6, CA {s} ∅ * paramR4 1 (a 1) t 0 0 0 0 (faceW2Edge j s))
      fun al be y₃ y₄ hal hbe hab j ↦ by
        have h := he al be y₃ y₄ hal hbe hab 2 j
        simp only [evalF_eq_d1_m0, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h
        exact h)
  · have hpR : R4Active 2 p₁ p₂ := hr4.2.2 ⟨ha0, ha1, ha2, ha3⟩
    have hL_ne := aeval_paramR4Poly_w2Linear_ne_zero 2 hCAw2
    obtain ⟨t, hqb, hLt⟩ := exists_t_R4 2 (a 2) hpR hL_ne
    have hL4 : ∑ s : Fin 6, CA {s} ∅ * paramR4 2 (a 2) t 0 0 0 0 (faceW2Edge 4 s) ≠ 0 := by
      rw [eval_aeval_paramR4Poly 2 (a 2)] at hLt
      simpa only [map_sum, map_mul, eval_C, eval_X] using hLt
    obtain ⟨hq0, hq1, hq2, he⟩ := extract_R4_of_cleared 2 1 2 0 2 (by decide) (by decide) CA CB
      (Or.inr (Or.inr ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩)) hvanA hvanB hcross t hqb
    exact hL4 (kill_deg0_arbM_R4 2 (hR4_trans 2 hpR) hq0 hq1 hq2
      (cM := fun j ↦ ∑ s : Fin 6, CA {s} ∅ * paramR4 2 (a 2) t 0 0 0 0 (faceW2Edge j s))
      fun al be y₃ y₄ hal hbe hab j ↦ by
        have h := he al be y₃ y₄ hal hbe hab 4 j
        simp only [evalF_eq_d1_m0, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h
        exact h)

end Branch1LvsB2

/-! ## Section 2: Parameter Polynomials on `K⁴` & `zeroTopCoeff`/`topB` Bridges -/

section ParamBridge

variable {K : Type*} [Field K]

/-- Lift of `topB P` into `MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K)` where the base ring
is the parameter polynomial ring `K[x₀, x₁, x₂, x₃]`. -/
noncomputable def topBPolyAlg (P : MvPolynomial (Vertex 4) K) :
    MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K) :=
  MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C)
    (fun v : Vertex 4 ↦
      if Cube.weight v = 0 then MvPolynomial.C (X 0)
      else if Cube.weight v = 1 then MvPolynomial.C (X 1)
      else if Cube.weight v = 2 then MvPolynomial.C (X 2)
      else if Cube.weight v = 3 then X (lagW3Idx v)
      else 0) P

/-- Polynomial in `MvPolynomial (Fin 4) K` whose evaluation at `x` is
`(topB P (x 0) (x 1) (x 2)).coeff (sqExp4 M)`. -/
noncomputable def topBCoeffPoly (P : MvPolynomial (Vertex 4) K) (M : Finset (Fin 4)) :
    MvPolynomial (Fin 4) K :=
  (topBPolyAlg P).coeff (sqExp4 M)

theorem eval_topBCoeffPoly {P : MvPolynomial (Vertex 4) K} (_hMA : IsMultiAffine P)
    (M : Finset (Fin 4)) (x : Fin 4 → K) :
    eval x (topBCoeffPoly P M) = (topB P (x 0) (x 1) (x 2)).coeff (sqExp4 M) := by
  have hmap : MvPolynomial.map (MvPolynomial.eval x) (topBPolyAlg P) = topB P (x 0) (x 1) (x 2) := by
    clear _hMA
    unfold topBPolyAlg topB
    induction P using MvPolynomial.induction_on with
    | C c => simp [MvPolynomial.map_C]
    | add p q ihp ihq => rw [eval₂_add, map_add, map_add, ihp, ihq]
    | mul_X p v ih =>
      rw [eval₂_mul, map_mul, map_mul, ih, eval₂_X, aeval_X]
      congr 1; unfold topSubstVec; split_ifs <;> simp [MvPolynomial.map_C, MvPolynomial.map_X]
  rw [← hmap, MvPolynomial.coeff_map]; rfl

/-- Polynomial in `MvPolynomial (Fin 4) K` whose evaluation at `x` is
`(topB P (x 1) (x 2) (x 3)).coeff (sqExp4 M)`. -/
noncomputable def topB'CoeffPoly (P : MvPolynomial (Vertex 4) K) (M : Finset (Fin 4)) :
    MvPolynomial (Fin 4) K :=
  MvPolynomial.rename (fun i : Fin 4 ↦ if i = 0 then 1 else if i = 1 then 2 else 3) (topBCoeffPoly P M)

theorem eval_topB'CoeffPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (M : Finset (Fin 4)) (x : Fin 4 → K) :
    eval x (topB'CoeffPoly P M) = (topB P (x 1) (x 2) (x 3)).coeff (sqExp4 M) := by
  unfold topB'CoeffPoly
  rw [MvPolynomial.eval_rename, eval_topBCoeffPoly hMA]
  rfl

/-- Shift injection: `topBCoeffPoly P M` only uses variables `0, 1, 2`, so any linear combination of
`topBCoeffPoly` vanishes identically iff the same linear combination of `topB'CoeffPoly` vanishes identically! -/
theorem topB'_lincomb_eq_zero_iff [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (α β : K) :
    MvPolynomial.C α * topBCoeffPoly P {0, 2} + MvPolynomial.C β * topBCoeffPoly P {0, 1} = 0 ↔
    MvPolynomial.C α * topB'CoeffPoly P {0, 2} + MvPolynomial.C β * topB'CoeffPoly P {0, 1} = 0 := by
  constructor
  · intro h0
    have h := congrArg (MvPolynomial.rename (fun i : Fin 4 ↦ if i = 0 then (1 : Fin 4) else if i = 1 then 2 else 3)) h0
    simpa [topB'CoeffPoly, map_add, map_mul, MvPolynomial.rename_C] using h
  · intro h0
    apply MvPolynomial.funext; intro x
    have h := congrArg (MvPolynomial.eval ![0, x 0, x 1, x 2]) h0
    simp only [map_add, map_mul, eval_C, eval_topB'CoeffPoly hMA, map_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    simp only [map_add, map_mul, eval_C, eval_topBCoeffPoly hMA, map_zero]
    exact h

/-- `aPoly P m : MvPolynomial (Fin 4) K` whose evaluation at `x` is
`diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) m`. -/
noncomputable def aPoly (P : MvPolynomial (Vertex 4) K) (m : Fin 4) : MvPolynomial (Fin 4) K :=
  derivLayerBPoly (pderiv top4V P) (lagW3 m)

theorem eval_aPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (m : Fin 4) (x : Fin 4 → K) :
    eval x (aPoly P m) = diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) m := by
  have hMA' : IsMultiAffine (pderiv top4V P) := fun v ↦ (degreeOf_pderiv_le' top4V v P).trans (hMA v)
  have h := eval_derivLayerBPoly_lagW3 hMA' m x
  simpa [aPoly, topA, topB] using h

/-- `zeroTopCoeff Q x₁ x₂ x₃ ∅ M = (topB Q x₁ x₂ x₃).coeff (sqExp4 M)` for any multiaffine `Q`. -/
theorem zeroTopCoeff_empty_eq_topB_coeff {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₁ x₂ x₃ : K) (M : Finset (Fin 4)) :
    zeroTopCoeff Q x₁ x₂ x₃ ∅ M = (topB Q x₁ x₂ x₃).coeff (sqExp4 M) :=
  zeroTopCoeff_empty_eq_topSubst hMA x₁ x₂ x₃ M

private theorem coeff_b1_b2_sqExp4_singleton (m : Fin 4) :
    (b1Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 {m}) = 0 ∧
    (b2Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 {m}) = 0 := by
  have hdeg : ∀ (p : MvPolynomial (Fin 4) K), p.IsHomogeneous 2 → p.coeff (sqExp4 {m}) = 0 := fun p hp ↦ by
    by_contra hne
    have hw := hp hne
    have h1 : Finsupp.weight (1 : Fin 4 → ℕ) (sqExp4 {m}) = 1 := by
      simp [Finsupp.weight_apply, Finsupp.sum, sqExp4]
    omega
  have hb1 : (b1Poly : MvPolynomial (Fin 4) K).IsHomogeneous 2 := by
    unfold b1Poly
    exact ((MvPolynomial.isHomogeneous_X K 0).sub (MvPolynomial.isHomogeneous_X K 1)).mul
      ((MvPolynomial.isHomogeneous_X K 2).sub (MvPolynomial.isHomogeneous_X K 3))
  have hb2 : (b2Poly : MvPolynomial (Fin 4) K).IsHomogeneous 2 := by
    unfold b2Poly
    exact ((MvPolynomial.isHomogeneous_X K 0).sub (MvPolynomial.isHomogeneous_X K 2)).mul
      ((MvPolynomial.isHomogeneous_X K 1).sub (MvPolynomial.isHomogeneous_X K 3))
  exact ⟨hdeg b1Poly hb1, hdeg b2Poly hb2⟩

private theorem coeff_X_mul_X_sqExp4 {i j a b : Fin 4} (hij : i ≠ j) :
    (X i * X j : MvPolynomial (Fin 4) K).coeff (sqExp4 {a, b}) =
      if ({i, j} : Finset (Fin 4)) = {a, b} then 1 else 0 := by
  have hX : (X i * X j : MvPolynomial (Fin 4) K) = monomial (sqExp4 {i, j}) 1 := by
    rw [X, X, monomial_mul_monomial, one_mul]
    refine congrArg (fun d ↦ monomial d (1 : K)) ?_; ext m
    simp only [Finsupp.add_apply, Finsupp.single_apply, sqExp4_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : m = i
    · subst h1; simp [hij.symm]
    · by_cases h2 : m = j
      · subst h2; simp [hij]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  rw [hX, coeff_monomial]
  have hiff : sqExp4 ({i, j} : Finset (Fin 4)) = sqExp4 ({a, b} : Finset (Fin 4)) ↔
      ({i, j} : Finset (Fin 4)) = {a, b} := by
    constructor
    · intro h; ext m; have hm := congrFun (congrArg DFunLike.coe h) m; simp only [sqExp4_apply] at hm
      by_cases h1 : m ∈ ({i, j} : Finset (Fin 4)) <;> by_cases h2 : m ∈ ({a, b} : Finset (Fin 4)) <;> simp [h1, h2] at hm ⊢
    · intro h; rw [h]
  by_cases heq : ({i, j} : Finset (Fin 4)) = {a, b}
  · simp [heq]
  · simp [heq, show sqExp4 ({i, j} : Finset (Fin 4)) ≠ sqExp4 {a, b} from fun h ↦ heq (hiff.mp h)]

private theorem finset_pair_eq_iff (a b c d : Fin 4) :
    ({a, b} : Finset (Fin 4)) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  revert a b c d; decide

private theorem coeff_b1_sqExp4_pair (a b : Fin 4) :
    (b1Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 {a, b}) =
      (if ({0, 2} : Finset (Fin 4)) = {a, b} then (1 : K) else 0) -
      (if ({0, 3} : Finset (Fin 4)) = {a, b} then 1 else 0) -
      (if ({1, 2} : Finset (Fin 4)) = {a, b} then 1 else 0) +
      (if ({1, 3} : Finset (Fin 4)) = {a, b} then 1 else 0) := by
  have heq : (b1Poly : MvPolynomial (Fin 4) K) = X 0 * X 2 - X 0 * X 3 - X 1 * X 2 + X 1 * X 3 := by
    unfold b1Poly; ring
  rw [heq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub,
    coeff_X_mul_X_sqExp4 (by decide), coeff_X_mul_X_sqExp4 (by decide),
    coeff_X_mul_X_sqExp4 (by decide), coeff_X_mul_X_sqExp4 (by decide)]

private theorem coeff_b2_sqExp4_pair (a b : Fin 4) :
    (b2Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 {a, b}) =
      (if ({0, 1} : Finset (Fin 4)) = {a, b} then (1 : K) else 0) -
      (if ({0, 3} : Finset (Fin 4)) = {a, b} then 1 else 0) -
      (if ({2, 1} : Finset (Fin 4)) = {a, b} then 1 else 0) +
      (if ({2, 3} : Finset (Fin 4)) = {a, b} then 1 else 0) := by
  have heq : (b2Poly : MvPolynomial (Fin 4) K) = X 0 * X 1 - X 0 * X 3 - X 2 * X 1 + X 2 * X 3 := by
    unfold b2Poly; ring
  rw [heq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub,
    coeff_X_mul_X_sqExp4 (by decide), coeff_X_mul_X_sqExp4 (by decide),
    coeff_X_mul_X_sqExp4 (by decide), coeff_X_mul_X_sqExp4 (by decide)]

/-- A multiaffine 4-variable polynomial vanishing on the diagonal `(t, t, t, t)` and on all subsets
of cardinality `≤ 3` is identically `0`. -/
theorem eq_zero_of_multiaffine_diag_and_le3 {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1)
    (hdiag : ∀ t : K, eval (fun _ ↦ t) F = 0)
    (hle3 : ∀ M : Finset (Fin 4), M.card ≤ 3 → F.coeff (sqExp4 M) = 0) :
    F = 0 := by
  have hF := eq_sum_sqExp4_of_multiaffine hMA
  have h1 : F = MvPolynomial.C (F.coeff (sqExp4 Finset.univ)) * ∏ m : Fin 4, X m := by
    conv_lhs => rw [hF]
    rw [Finset.sum_eq_single (Finset.univ : Finset (Fin 4))]
    · intro M _ hM
      have hcard : M.card ≤ 3 := by
        have hlt : M.card < (Finset.univ : Finset (Fin 4)).card :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hM)
        simp only [Finset.card_univ, Fintype.card_fin] at hlt; omega
      rw [hle3 M hcard, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htop : F.coeff (sqExp4 Finset.univ) = 0 := by
    have h := hdiag 1
    rw [h1, map_mul, eval_C, map_prod] at h
    simpa using h
  rw [h1, htop, map_zero, zero_mul]

/-- If `topA P x₁ x₂ x₃` has nonzero `diagTaylor1Vec` somewhere while `topB P x₁ x₂ x₃` has zero
`diagTaylor1Vec` everywhere, then `topB (pderiv top4V P - C μ * P) x₁ x₂ x₃ ≠ 0` for EVERY `μ : K`! -/
theorem topB_sub_ne_zero_of_diagTaylor1 {P : MvPolynomial (Vertex 4) K}
    (x₁ x₂ x₃ : K)
    (hA_ne : ∃ x₄ m, diagTaylor1Vec x₄ (topA P x₁ x₂ x₃) m ≠ 0)
    (hB_0 : ∀ x₄ m, diagTaylor1Vec x₄ (topB P x₁ x₂ x₃) m = 0)
    (μ : K) :
    topB (pderiv top4V P - MvPolynomial.C μ * P) x₁ x₂ x₃ ≠ 0 := by
  obtain ⟨x₄, m, hm⟩ := hA_ne
  intro h0
  have heq : topB (pderiv top4V P - MvPolynomial.C μ * P) x₁ x₂ x₃ =
      topA P x₁ x₂ x₃ - MvPolynomial.C μ * topB P x₁ x₂ x₃ := by
    unfold topA topB; simp [map_sub, map_mul]
  rw [heq] at h0
  have hdt := congrArg (fun F ↦ diagTaylor1Vec x₄ F m) h0
  simp only [diagTaylor1Vec, map_sub, pderiv_C_mul, map_mul, eval_C, map_zero] at hdt
  have hb := hB_0 x₄ m; unfold diagTaylor1Vec at hb
  rw [hb, mul_zero, sub_zero] at hdt
  exact hm hdt

/-- Quadratic Taylor term `qA1Face j : MvPolynomial Edge5 K` of `topA P x₀ x₁ x₂` at `x₃` along `edge5Of j`,
together with its `starVec` degree bound (`≤ 2` at `j = k₀`, `≤ 1` at `j ≠ k₀`) and exact `qA.coeff 1` match! -/
noncomputable def qA1Face (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (j : Fin 5) :
    MvPolynomial Edge5 K :=
  let F := topA P x₀ x₁ x₂
  ∑ M ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (fun M ↦ M.card = 2),
    MvPolynomial.C (eval (fun _ ↦ x₃)
      (∑ S : Finset (Fin 4), if M ⊆ S then MvPolynomial.C (F.coeff (sqExp4 S)) * ∏ m ∈ S \ M, X m else 0)) *
      ∏ m ∈ M, X (edge5Of j m)

theorem qA1Face_linePoly_natDegree_le (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K)
    (k₀ j : Fin 5) (u₀ : Edge5 → K) (v : Fin 4 → K) :
    (linePoly u₀ (starVec k₀ v) (qA1Face P x₀ x₁ x₂ x₃ j)).natDegree ≤ if j = k₀ then 2 else 1 := by
  unfold qA1Face; rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun M hM ↦ ?_
  have hM2 : M.card = 2 := (Finset.mem_filter.mp hM).2
  rw [map_mul]
  have hC : linePoly u₀ (starVec k₀ v) (MvPolynomial.C (eval (fun _ ↦ x₃)
      (∑ S : Finset (Fin 4), if M ⊆ S then MvPolynomial.C ((topA P x₀ x₁ x₂).coeff (sqExp4 S)) * ∏ m ∈ S \ M, X m else 0))) =
      Polynomial.C (eval (fun _ ↦ x₃)
      (∑ S : Finset (Fin 4), if M ⊆ S then MvPolynomial.C ((topA P x₀ x₁ x₂).coeff (sqExp4 S)) * ∏ m ∈ S \ M, X m else 0)) := by
    simp [linePoly]
  rw [hC]
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  rw [map_prod]
  have hterm (m : Fin 4) : (linePoly u₀ (starVec k₀ v) (X (edge5Of j m))).natDegree ≤
      if j = k₀ ∨ j.succAbove m = k₀ then 1 else 0 := by
    have heq : linePoly u₀ (starVec k₀ v) (X (edge5Of j m)) =
        Polynomial.C (u₀ (edge5Of j m)) + Polynomial.C (starVec k₀ v (edge5Of j m)) * Polynomial.X := by
      simp [linePoly]
    rw [heq]
    by_cases hhit : j = k₀ ∨ j.succAbove m = k₀
    · simp only [hhit, ↓reduceIte]
      exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp)
        (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)))
    · simp only [hhit, ↓reduceIte]
      have hst0 : starVec k₀ v (edge5Of j m) = 0 := by
        unfold starVec
        have hne : ∀ m' : Fin 4, edge5Of j m ≠ edge5Of k₀ m' := fun m' ↦
          (show ∀ (k₀' j' : Fin 5) (m1 m2 : Fin 4), ¬(j' = k₀' ∨ j'.succAbove m1 = k₀') → edge5Of j' m1 ≠ edge5Of k₀' m2 by decide)
            k₀ j m m' hhit
        simp [hne]
      rw [hst0, map_zero, zero_mul, add_zero, Polynomial.natDegree_C]
  refine le_trans (Polynomial.natDegree_prod_le M _) ?_
  refine le_trans (Finset.sum_le_sum fun m _ ↦ hterm m) ?_
  by_cases hjk : j = k₀
  · simp only [hjk, true_or, ↓reduceIte, Finset.sum_const, smul_eq_mul, mul_one, hM2, le_refl]
  · simp only [hjk, false_or, ↓reduceIte]
    have hcard_le1 : (M.filter fun m : Fin 4 ↦ j.succAbove m = k₀).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      exact Fin.succAbove_right_injective ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    simpa [Finset.sum_boole] using hcard_le1

/-- Exact `coeff 1` match: for `qA j` satisfying `∀ ε, eval (x₃ + ε u_j) (topA P x₀ x₁ x₂) = ε * (qA j).eval ε`,
we have `(qA j).coeff 1 = eval u (qA1Face P x₀ x₁ x₂ x₃ j)`! -/
theorem qA_coeff_one_eq_eval_qA1Face [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x₀ x₁ x₂ x₃ : K) (u : Edge5 → K) (j : Fin 5) (q : Polynomial K)
    (hε : ∀ ε : K, eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topA P x₀ x₁ x₂) = ε * q.eval ε) :
    q.coeff 1 = eval u (qA1Face P x₀ x₁ x₂ x₃ j) := by
  let F := topA P x₀ x₁ x₂
  have hFMA : ∀ m : Fin 4, F.degreeOf m ≤ 1 := isMultiAffine_topA hMA x₀ x₁ x₂
  -- Expand `eval (fun m ↦ x₃ + ε * u_m) F` as a polynomial in `Polynomial K`!
  let Fpoly : Polynomial K :=
    aeval (fun m : Fin 4 ↦ Polynomial.C x₃ + Polynomial.C (u (edge5Of j m)) * Polynomial.X) F
  have hFp_eq : Fpoly = Polynomial.X * q := by
    apply Polynomial.funext; intro ε
    rw [Polynomial.eval_mul, Polynomial.eval_X, ← hε ε]
    have hev : ∀ p : MvPolynomial (Fin 4) K,
        (aeval (fun m : Fin 4 ↦ Polynomial.C x₃ + Polynomial.C (u (edge5Of j m)) * Polynomial.X) p).eval ε =
          eval (fun m ↦ x₃ + ε * u (edge5Of j m)) p := fun p ↦ by
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | mul_X p m ih =>
        simp only [map_mul, aeval_X, eval_X, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, ih]; ring
    exact hev F
  have hc2 : Fpoly.coeff 2 = q.coeff 1 := by
    rw [hFp_eq, Polynomial.coeff_X_mul]
  rw [← hc2]
  -- Compute `Fpoly.coeff 2` directly from `eq_sum_sqExp4_of_multiaffine hFMA`!
  have hFexp : Fpoly = ∑ S : Finset (Fin 4),
      Polynomial.C (F.coeff (sqExp4 S)) * ∏ m ∈ S, (Polynomial.C x₃ + Polynomial.C (u (edge5Of j m)) * Polynomial.X) := by
    dsimp only [Fpoly]; conv_lhs => rw [eq_sum_sqExp4_of_multiaffine hFMA]
    simp only [map_sum, map_mul, aeval_C, Polynomial.algebraMap_eq, map_prod, aeval_X]
  have hprod_exp (S : Finset (Fin 4)) :
      (∏ m ∈ S, (Polynomial.C x₃ + Polynomial.C (u (edge5Of j m)) * Polynomial.X)) =
      ∑ M ∈ S.powerset, Polynomial.C (x₃ ^ (S \ M).card * ∏ m ∈ M, u (edge5Of j m)) * Polynomial.X ^ M.card := by
    have hcomm : (∏ m ∈ S, (Polynomial.C x₃ + Polynomial.C (u (edge5Of j m)) * Polynomial.X)) =
        ∏ m ∈ S, (Polynomial.C (u (edge5Of j m)) * Polynomial.X + Polynomial.C x₃) :=
      Finset.prod_congr rfl fun m _ ↦ add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, ← map_pow, ← map_prod, map_mul]
    ring
  rw [hFexp, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, hprod_exp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  -- Swap sum over `S` and `M` (`M.card = 2`):
  have hswap : (∑ S : Finset (Fin 4), F.coeff (sqExp4 S) *
      ∑ M ∈ S.powerset, (x₃ ^ (S \ M).card * ∏ m ∈ M, u (edge5Of j m)) * (if 2 = M.card then 1 else 0)) =
      ∑ M ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (fun M ↦ M.card = 2),
        (∑ S : Finset (Fin 4), if M ⊆ S then F.coeff (sqExp4 S) * x₃ ^ (S \ M).card else 0) *
          ∏ m ∈ M, u (edge5Of j m) := by
    simp_rw [Finset.mul_sum]
    have hpow (S : Finset (Fin 4)) :
        (∑ M ∈ S.powerset, F.coeff (sqExp4 S) * ((x₃ ^ (S \ M).card * ∏ m ∈ M, u (edge5Of j m)) *
          if 2 = M.card then 1 else 0)) =
        ∑ M ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (fun M ↦ M.card = 2),
          if M ⊆ S then F.coeff (sqExp4 S) * x₃ ^ (S \ M).card * ∏ m ∈ M, u (edge5Of j m) else 0 := by
      have h1 : (∑ M ∈ S.powerset, F.coeff (sqExp4 S) * ((x₃ ^ (S \ M).card * ∏ m ∈ M, u (edge5Of j m)) *
            if 2 = M.card then 1 else 0)) =
          ∑ M ∈ S.powerset, if M ⊆ S then F.coeff (sqExp4 S) * ((x₃ ^ (S \ M).card * ∏ m ∈ M, u (edge5Of j m)) *
            if 2 = M.card then 1 else 0) else 0 :=
        Finset.sum_congr rfl fun M hM ↦ by rw [ite_eq_left (Finset.mem_powerset.mp hM)]
      rw [h1, Finset.sum_subset (Finset.subset_univ S.powerset)
        (fun M _ hnot ↦ ite_eq_right (fun h ↦ hnot (Finset.mem_powerset.mpr h))), Finset.sum_filter]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      by_cases hMS : M ⊆ S
      · by_cases hM2 : M.card = 2
        · simp [hMS, hM2, mul_assoc]
        · have : 2 ≠ M.card := Ne.symm hM2
          simp [hMS, hM2, this]
      · simp [hMS]
    simp_rw [hpow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
  rw [hswap]
  unfold qA1Face; dsimp only [F]
  simp only [map_sum, map_mul, eval_C, map_prod, eval_X]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  refine congrArg (· * ∏ m ∈ M, u (edge5Of j m)) ?_
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs <;> simp [Finset.prod_const]

end ParamBridge

/-! ## Section 3: Branch 1 & Branch 2 Unconditional Exclusion (`not_zero_regime`) -/

section ZeroRegimeExclusion

variable {K : Type*} [Field K]

/-- Pointwise Branch 1 exclusion: at ANY `x = (x₀, x₁, x₂, x₃)` where `∀ q, IsActiveSlot a p₁ p₂ q`
and the generic upper-face nondegeneracy holds, `False`! -/
theorem branch1_zero_regime_false [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hL : layerPoly P = 0)
    (hB1 : ∀ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m = 0)
    {x₀ x₁ x₂ x₃ : K}
    (ha_ne : ∃ m : Fin 4, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m ≠ 0)
    (hact : ∀ q : Fin 4, IsActiveSlot (diagTaylor1Vec x₃ (topA P x₀ x₁ x₂))
      ((topB P x₀ x₁ x₂).coeff (sqExp4 {0, 2})) ((topB P x₀ x₁ x₂).coeff (sqExp4 {0, 1})) q)
    (hp' : (topB P x₁ x₂ x₃).coeff (sqExp4 {0, 2}) ≠ 0 ∨ (topB P x₁ x₂ x₃).coeff (sqExp4 {0, 1}) ≠ 0)
    (hR4_trans : ∀ cfg : Fin 3,
      R4Active cfg ((topB P x₀ x₁ x₂).coeff (sqExp4 {0, 2})) ((topB P x₀ x₁ x₂).coeff (sqExp4 {0, 1})) →
      R4Active cfg ((topB P x₁ x₂ x₃).coeff (sqExp4 {0, 2})) ((topB P x₁ x₂ x₃).coeff (sqExp4 {0, 1})))
    (hA_up_ne : ∃ x₄ m, diagTaylor1Vec x₄ (topA P x₁ x₂ x₃) m ≠ 0) :
    False := by
  set a := diagTaylor1Vec x₃ (topA P x₀ x₁ x₂)
  set p₁ := (topB P x₀ x₁ x₂).coeff (sqExp4 {0, 2})
  set p₂ := (topB P x₀ x₁ x₂).coeff (sqExp4 {0, 1})
  set p₁' := (topB P x₁ x₂ x₃).coeff (sqExp4 {0, 2})
  set p₂' := (topB P x₁ x₂ x₃).coeff (sqExp4 {0, 1})
  have ha_sum : ∑ m : Fin 4, a m = 0 :=
    diagTaylor1Vec_sum_eq_zero (isMultiAffine_topA hMA x₀ x₁ x₂) (eval_diag_topA_eq_zero hMA hL x₀ x₁ x₂) x₃
  have hB_span (y₀ y₁ y₂ : K) : topB P y₀ y₁ y₂ =
      MvPolynomial.C ((topB P y₀ y₁ y₂).coeff (sqExp4 {0, 2})) * b1Poly +
      MvPolynomial.C ((topB P y₀ y₁ y₂).coeff (sqExp4 {0, 1})) * b2Poly :=
    eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topB hMA y₀ y₁ y₂)
      (eval_diag_topB_eq_zero hMA hL y₀ y₁ y₂) (fun t m ↦ hB1 y₀ y₁ y₂ t m)
  set CB := zeroTopCoeff P x₁ x₂ x₃
  set CA := zeroTopCoeff (pderiv top4V P) x₁ x₂ x₃
  have hCB0 : CB ∅ ∅ = 0 := by
    dsimp only [CB]; rw [zeroTopCoeff_empty_eq_topB_coeff hMA, hB_span x₁ x₂ x₃]
    have h0 : sqExp4 (∅ : Finset (Fin 4)) = 0 := by ext m; simp [sqExp4]
    rw [h0, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      mv_coeff_zero_eq_eval_zero, mv_coeff_zero_eq_eval_zero, eval_b1Poly, eval_b2Poly]
    simp only [Pi.zero_apply]; ring
  have hCB1m (m : Fin 4) : CB ∅ {m} = 0 := by
    dsimp only [CB]; rw [zeroTopCoeff_empty_eq_topB_coeff hMA, hB_span x₁ x₂ x₃]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      (coeff_b1_b2_sqExp4_singleton m).1, (coeff_b1_b2_sqExp4_singleton m).2]; ring
  have hCB33 (M : Finset (Fin 4)) (hM : M.card = 2) :
      CB ∅ M = (MvPolynomial.C p₁' * b1Poly + MvPolynomial.C p₂' * b2Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 M) := by
    dsimp only [CB]; rw [zeroTopCoeff_empty_eq_topB_coeff hMA, hB_span x₁ x₂ x₃]
  have hCA0 : CA ∅ ∅ = 0 := by
    have hMA' : IsMultiAffine (pderiv top4V P) := fun v ↦ (degreeOf_pderiv_le' top4V v P).trans (hMA v)
    dsimp only [CA]; rw [zeroTopCoeff_empty_eq_topB_coeff hMA']
    have h0 : sqExp4 (∅ : Finset (Fin 4)) = 0 := by ext m; simp [sqExp4]
    rw [h0, mv_coeff_zero_eq_eval_zero]
    exact eval_diag_topA_eq_zero hMA hL x₁ x₂ x₃ 0
  -- Universal shifted polynomial cross-equation for `Q = pderiv top4V P - C μ * P` vs `P`:
  have hpoly_shift (μ : K) (u : Edge5 → K) (hα : ∀ j : Fin 5, eval u (paFace a j) ≠ 0) :
      ∃ qA : Fin 5 → Polynomial K,
        (∀ j : Fin 5, (qA j).eval 0 = eval u (paFace a j)) ∧
        ∀ k₁ k₂ : Fin 5,
          let qB : Fin 5 → Polynomial K := fun j ↦ Polynomial.C (eval u (qbFace p₁ p₂ j)) * Polynomial.X
          let Q := pderiv top4V P - MvPolynomial.C μ * P
          zeroFacePoly Q x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₁ s)) (fun m ↦ qA (k₁.succAbove m)) (fun m ↦ qB (k₁.succAbove m)) *
          zeroFacePoly P x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₂ s)) (fun m ↦ qA (k₂.succAbove m)) (fun m ↦ qB (k₂.succAbove m)) =
          zeroFacePoly Q x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₂ s)) (fun m ↦ qA (k₂.succAbove m)) (fun m ↦ qB (k₂.succAbove m)) *
          zeroFacePoly P x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₁ s)) (fun m ↦ qA (k₁.succAbove m)) (fun m ↦ qB (k₁.succAbove m)) := by
    obtain ⟨qA, hqA0, _, hcr⟩ := crossPoly4_zero_regime_poly hMA hcross hL x₀ x₁ x₂ x₃ (hB_span x₀ x₁ x₂) u hα
    refine ⟨qA, hqA0, fun k₁ k₂ ↦ ?_⟩
    simp only [zeroFacePoly_sub_smul]
    linear_combination -(hcr k₁ k₂)
  -- Helper: from vanishing orders `dQ, dB`, extract `clearedFaceG` cross-equation for `Q` vs `P`!
  have hcleared_of_van (μ : K) (dQ dB : ℕ)
      (hQv : ∀ W M, W.card + M.card < dQ → zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) x₁ x₂ x₃ W M = 0)
      (hBv : ∀ W M, W.card + M.card < dB → CB W M = 0) :
      ∀ k₁ k₂ : Fin 5,
        clearedFaceG dQ (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) x₁ x₂ x₃) a p₁ p₂ k₁ *
          clearedFaceG dB CB a p₁ p₂ k₂ =
        clearedFaceG dQ (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) x₁ x₂ x₃) a p₁ p₂ k₂ *
          clearedFaceG dB CB a p₁ p₂ k₁ := by
    intro k₁ k₂
    refine clearedFaceG_cross_of_faceG dQ dB _ CB ha_ne p₁ p₂ k₁ k₂ fun u hα ↦ ?_
    obtain ⟨qA, hqA0, hcr⟩ := hpoly_shift μ u hα
    let qB : Fin 5 → Polynomial K := fun j ↦ Polynomial.C (eval u (qbFace p₁ p₂ j)) * Polynomial.X
    have hQ1 := zeroFacePoly_coeff_le (Q := pderiv top4V P - MvPolynomial.C μ * P) x₁ x₂ x₃
      (fun s ↦ u (faceW2Edge k₁ s)) (fun m ↦ qA (k₁.succAbove m)) (fun m ↦ qB (k₁.succAbove m))
      (fun m ↦ eval u (paFace a (k₁.succAbove m))) (fun m ↦ eval u (qbFace p₁ p₂ (k₁.succAbove m)))
      (fun m ↦ hα _) (fun m ↦ hqA0 _) (fun m ↦ by simp [qB]) (fun m ↦ by simp [qB]) dQ hQv
    have hB2 := zeroFacePoly_coeff_le (Q := P) x₁ x₂ x₃
      (fun s ↦ u (faceW2Edge k₂ s)) (fun m ↦ qA (k₂.succAbove m)) (fun m ↦ qB (k₂.succAbove m))
      (fun m ↦ eval u (paFace a (k₂.succAbove m))) (fun m ↦ eval u (qbFace p₁ p₂ (k₂.succAbove m)))
      (fun m ↦ hα _) (fun m ↦ hqA0 _) (fun m ↦ by simp [qB]) (fun m ↦ by simp [qB]) dB hBv
    have hQ2 := zeroFacePoly_coeff_le (Q := pderiv top4V P - MvPolynomial.C μ * P) x₁ x₂ x₃
      (fun s ↦ u (faceW2Edge k₂ s)) (fun m ↦ qA (k₂.succAbove m)) (fun m ↦ qB (k₂.succAbove m))
      (fun m ↦ eval u (paFace a (k₂.succAbove m))) (fun m ↦ eval u (qbFace p₁ p₂ (k₂.succAbove m)))
      (fun m ↦ hα _) (fun m ↦ hqA0 _) (fun m ↦ by simp [qB]) (fun m ↦ by simp [qB]) dQ hQv
    have hB1 := zeroFacePoly_coeff_le (Q := P) x₁ x₂ x₃
      (fun s ↦ u (faceW2Edge k₁ s)) (fun m ↦ qA (k₁.succAbove m)) (fun m ↦ qB (k₁.succAbove m))
      (fun m ↦ eval u (paFace a (k₁.succAbove m))) (fun m ↦ eval u (qbFace p₁ p₂ (k₁.succAbove m)))
      (fun m ↦ hα _) (fun m ↦ hqA0 _) (fun m ↦ by simp [qB]) (fun m ↦ by simp [qB]) dB hBv
    have h := coeff_cross_of_vanish dQ dB hQ1.1 hQ2.1 hB1.1 hB2.1 (hcr k₁ k₂)
    rw [hQ1.2, hB2.2, hQ2.2, hB1.2] at h
    have hprod_ne : ((∏ m : Fin 4, eval u (paFace a (k₁.succAbove m))) *
        (∏ m : Fin 4, eval u (paFace a (k₂.succAbove m)))) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hα _) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hα _)
    have hfac' : ((∏ m : Fin 4, eval u (paFace a (k₁.succAbove m))) *
        (∏ m : Fin 4, eval u (paFace a (k₂.succAbove m)))) *
        (faceG dQ (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) x₁ x₂ x₃)
            (fun s ↦ u (faceW2Edge k₁ s)) (fun m ↦ -eval u (qbFace p₁ p₂ (k₁.succAbove m)) / eval u (paFace a (k₁.succAbove m))) *
         faceG dB CB (fun s ↦ u (faceW2Edge k₂ s))
            (fun m ↦ -eval u (qbFace p₁ p₂ (k₂.succAbove m)) / eval u (paFace a (k₂.succAbove m))) -
         faceG dQ (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) x₁ x₂ x₃)
            (fun s ↦ u (faceW2Edge k₂ s)) (fun m ↦ -eval u (qbFace p₁ p₂ (k₂.succAbove m)) / eval u (paFace a (k₂.succAbove m))) *
         faceG dB CB (fun s ↦ u (faceW2Edge k₁ s))
            (fun m ↦ -eval u (qbFace p₁ p₂ (k₁.succAbove m)) / eval u (paFace a (k₁.succAbove m)))) = 0 := by
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac').resolve_left hprod_ne)
  -- Final contradiction helper: if `Q = pderiv top4V P - C μ * P` has `CQ ∅ M = 0` for all `|M| ≤ 3`, contradiction!
  have hkill_Q (μ : K)
      (h1 : ∀ m : Fin 4, zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) x₁ x₂ x₃ ∅ {m} = 0)
      (h2 : ∀ M : Finset (Fin 4), M.card = 2 → zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) x₁ x₂ x₃ ∅ M = 0)
      (h3 : ∀ M : Finset (Fin 4), M.card = 3 → zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) x₁ x₂ x₃ ∅ M = 0) :
      False := by
    let Q := pderiv top4V P - MvPolynomial.C μ * P
    have hMAQ : IsMultiAffine Q := fun v ↦
      le_trans (degreeOf_sub_le _ _ _) (max_le ((degreeOf_pderiv_le' top4V v P).trans (hMA v))
        (le_trans (degreeOf_C_mul_le _ _ _) (hMA v)))
    have hQ_ne := topB_sub_ne_zero_of_diagTaylor1 x₁ x₂ x₃ hA_up_ne (fun x₄ m ↦ hB1 x₁ x₂ x₃ x₄ m) μ
    apply hQ_ne
    refine eq_zero_of_multiaffine_diag_and_le3 (isMultiAffine_topB hMAQ x₁ x₂ x₃) (fun t ↦ ?_) fun M hM ↦ ?_
    · have heq : topB Q x₁ x₂ x₃ = topA P x₁ x₂ x₃ - MvPolynomial.C μ * topB P x₁ x₂ x₃ := by
        unfold Q topA topB; simp [map_sub, map_mul]
      rw [heq, map_sub, map_mul, eval_C, eval_diag_topA_eq_zero hMA hL x₁ x₂ x₃ t,
        eval_diag_topB_eq_zero hMA hL x₁ x₂ x₃ t]; ring
    · rw [← zeroTopCoeff_empty_eq_topB_coeff hMAQ]
      have hcases : M.card = 0 ∨ M.card = 1 ∨ M.card = 2 ∨ M.card = 3 := by omega
      rcases hcases with h0 | h1' | h2' | h3'
      · obtain rfl := Finset.card_eq_zero.mp h0
        rw [zeroTopCoeff_empty_eq_topB_coeff hMAQ]
        have heq : topB Q x₁ x₂ x₃ = topA P x₁ x₂ x₃ - MvPolynomial.C μ * topB P x₁ x₂ x₃ := by
          unfold Q topA topB; simp [map_sub, map_mul]
        rw [heq, show sqExp4 (∅ : Finset (Fin 4)) = 0 by ext m; simp [sqExp4], mv_coeff_zero_eq_eval_zero,
          map_sub, map_mul, eval_C]
        change eval (fun _ ↦ 0) (topA P x₁ x₂ x₃) - μ * eval (fun _ ↦ 0) (topB P x₁ x₂ x₃) = 0
        rw [eval_diag_topA_eq_zero hMA hL x₁ x₂ x₃ 0, eval_diag_topB_eq_zero hMA hL x₁ x₂ x₃ 0]; ring
      · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp h1'; exact h1 m
      · exact h2 M h2'
      · exact h3 M h3'
  -- Split on `∃ s, CB {s} ∅ ≠ 0` (`Z2` vs `Z3`):
  by_cases hBw2 : ∃ s : Fin 6, CB {s} ∅ ≠ 0
  · -- **Case `Z2`**: `B` starts at order `1` (pure weight-2 `L_B ≠ 0`)!
    have hBv1 : ∀ W M, W.card + M.card < 1 → CB W M = 0 := fun W M hlt ↦ by
      obtain rfl := Finset.card_eq_zero.mp (by omega : W.card = 0)
      obtain rfl := Finset.card_eq_zero.mp (by omega : M.card = 0); exact hCB0
    have hAv1 : ∀ W M, W.card + M.card < 1 → zeroTopCoeff (pderiv top4V P - MvPolynomial.C 0 * P) x₁ x₂ x₃ W M = 0 := by
      intro W M hlt
      obtain rfl := Finset.card_eq_zero.mp (by omega : W.card = 0)
      obtain rfl := Finset.card_eq_zero.mp (by omega : M.card = 0)
      simpa using hCA0
    have hcr11 := hcleared_of_van 0 1 1 hAv1 hBv1
    simp only [map_zero, zero_mul, sub_zero] at hcr11
    have hCA1m : ∀ m : Fin 4, CA ∅ {m} = 0 :=
      pa_not_dvd_kill_Z1_w2 ha_sum ha_ne hact hCB1m hBw2 hcr11
    -- Shift `μ` so `CQ {s} ∅ = 0` for all `s : Fin 6`!
    have hex_μ : ∃ μ : K, ∀ s : Fin 6, zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) x₁ x₂ x₃ {s} ∅ = 0 := by
      have hcross_w2 : ∀ k₁ k₂ : Fin 5,
          (∑ s : Fin 6, MvPolynomial.C (CA {s} ∅) * X (faceW2Edge k₁ s)) *
            (∑ s : Fin 6, MvPolynomial.C (CB {s} ∅) * X (faceW2Edge k₂ s)) =
          (∑ s : Fin 6, MvPolynomial.C (CA {s} ∅) * X (faceW2Edge k₂ s)) *
            (∑ s : Fin 6, MvPolynomial.C (CB {s} ∅) * X (faceW2Edge k₁ s)) := by
        intro k₁ k₂
        have hcr := hcr11 k₁ k₂
        have hcle (C : Finset (Fin 6) → Finset (Fin 4) → K) (h1m : ∀ m, C ∅ {m} = 0) (k : Fin 5) :
            clearedFaceG 1 C a p₁ p₂ k =
              (∏ m : Fin 4, paFace a (k.succAbove m)) * ∑ s : Fin 6, MvPolynomial.C (C {s} ∅) * X (faceW2Edge k s) := by
          apply MvPolynomial.funext; intro u
          unfold clearedFaceG
          simp only [map_sum, map_mul, map_prod, eval_C, eval_X, map_neg, apply_ite (MvPolynomial.eval u), map_zero]
          have hsplit : (∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
              if W.card + M.card = 1 then
                C W M * (∏ s ∈ W, u (faceW2Edge k s)) *
                  (∏ m : Fin 4, if m ∈ M then -eval u (qbFace p₁ p₂ (k.succAbove m)) else eval u (paFace a (k.succAbove m)))
              else 0) =
              (∏ m : Fin 4, eval u (paFace a (k.succAbove m))) * ∑ s : Fin 6, C {s} ∅ * u (faceW2Edge k s) := by
            rw [Finset.mul_sum]
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun s : Fin 6 ↦ ({s} : Finset (Fin 6))))]
            · rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.sum_eq_single (∅ : Finset (Fin 4))]
              · simp [mul_comm]
              · intro M _ hM; rw [ite_eq_right]; intro hc
                simp only [Finset.card_singleton] at hc; exact hM (Finset.card_eq_zero.mp (by omega))
              · intro h; exact absurd (Finset.mem_univ ∅) h
            · intro W _ hnot; refine Finset.sum_eq_zero fun M _ ↦ ?_
              split_ifs with h1
              · have hW0 : W = ∅ := by
                  by_contra hne
                  have hW1 : W.card = 1 := by
                    have : 0 < W.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne); omega
                  obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hW1
                  exact hnot (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)
                subst hW0; simp only [Finset.card_empty, zero_add] at h1
                obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp h1
                rw [h1m m, zero_mul, zero_mul]
              · rfl
          simpa only [apply_ite (MvPolynomial.eval u), map_neg] using hsplit
        rw [hcle CA hCA1m k₁, hcle CB hCB1m k₂, hcle CA hCA1m k₂, hcle CB hCB1m k₁] at hcr
        have hpa_ne : ((∏ m : Fin 4, paFace a (k₁.succAbove m)) * ∏ m : Fin 4, paFace a (k₂.succAbove m)) ≠ 0 :=
          mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ paFace_ne_zero ha_ne _)
            (Finset.prod_ne_zero_iff.mpr fun m _ ↦ paFace_ne_zero ha_ne _)
        have hfac' : ((∏ m : Fin 4, paFace a (k₁.succAbove m)) * ∏ m : Fin 4, paFace a (k₂.succAbove m)) *
            ((∑ s : Fin 6, MvPolynomial.C (CA {s} ∅) * X (faceW2Edge k₁ s)) *
              (∑ s : Fin 6, MvPolynomial.C (CB {s} ∅) * X (faceW2Edge k₂ s)) -
             (∑ s : Fin 6, MvPolynomial.C (CA {s} ∅) * X (faceW2Edge k₂ s)) *
              (∑ s : Fin 6, MvPolynomial.C (CB {s} ∅) * X (faceW2Edge k₁ s))) = 0 := by linear_combination hcr
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac').resolve_left hpa_ne)
      obtain ⟨μ, hμ⟩ := w2Linear_proportional_of_cross hBw2 (hcross_w2 0 4)
      refine ⟨μ, fun s ↦ ?_⟩
      rw [zeroTopCoeff_sub_smul]; change CA {s} ∅ - μ * CB {s} ∅ = 0; rw [hμ s, sub_self]
    obtain ⟨μ, hμ⟩ := hex_μ
    have hCQ_le1 : ∀ W M, W.card + M.card ≤ 1 →
        zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) x₁ x₂ x₃ W M = 0 := by
      intro W M hle
      have hcases : (W.card = 0 ∧ M.card = 0) ∨ (W.card = 1 ∧ M.card = 0) ∨ (W.card = 0 ∧ M.card = 1) := by omega
      rcases hcases with ⟨hW, hM⟩ | ⟨hW, hM⟩ | ⟨hW, hM⟩
      · obtain rfl := Finset.card_eq_zero.mp hW; obtain rfl := Finset.card_eq_zero.mp hM
        rw [zeroTopCoeff_sub_smul]; change CA ∅ ∅ - μ * CB ∅ ∅ = 0; rw [hCA0, hCB0]; ring
      · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hW; obtain rfl := Finset.card_eq_zero.mp hM
        exact hμ s
      · obtain rfl := Finset.card_eq_zero.mp hW; obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM
        rw [zeroTopCoeff_sub_smul]; change CA ∅ {m} - μ * CB ∅ {m} = 0; rw [hCA1m m, hCB1m m]; ring
    have hcr21 := hcleared_of_van μ 2 1 (fun W M hlt ↦ hCQ_le1 W M (by omega)) hBv1
    obtain ⟨hQ33, hQ23⟩ := pa_not_dvd_kill_Z2_deg2 ha_sum ha_ne hact hCB1m hBw2 hcr21
    have hQ3 := pa_not_dvd_kill_Z2_deg3 ha_sum ha_ne hact x₁ x₂ x₃ hCQ_le1 hQ33 hQ23 hCB0 hCB1m hBw2 (hpoly_shift μ)
    exact hkill_Q μ (fun m ↦ hCQ_le1 ∅ {m} (by simp)) hQ33 hQ3
  · -- **Case `Z3`**: `∀ s, CB {s} ∅ = 0`, so `B` starts at order `2` (`B₂`)!
    push Not at hBw2
    have hBv2 : ∀ W M, W.card + M.card < 2 → CB W M = 0 := fun W M hlt ↦ by
      have hcases : (W.card = 0 ∧ M.card = 0) ∨ (W.card = 1 ∧ M.card = 0) ∨ (W.card = 0 ∧ M.card = 1) := by omega
      rcases hcases with ⟨hW, hM⟩ | ⟨hW, hM⟩ | ⟨hW, hM⟩
      · obtain rfl := Finset.card_eq_zero.mp hW; obtain rfl := Finset.card_eq_zero.mp hM; exact hCB0
      · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hW; obtain rfl := Finset.card_eq_zero.mp hM; exact hBw2 s
      · obtain rfl := Finset.card_eq_zero.mp hW; obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM; exact hCB1m m
    have hAv1 : ∀ W M, W.card + M.card < 1 → zeroTopCoeff (pderiv top4V P - MvPolynomial.C 0 * P) x₁ x₂ x₃ W M = 0 := by
      intro W M hlt
      obtain rfl := Finset.card_eq_zero.mp (by omega : W.card = 0)
      obtain rfl := Finset.card_eq_zero.mp (by omega : M.card = 0)
      simpa using hCA0
    have hcr12 := hcleared_of_van 0 1 2 hAv1 hBv2
    simp only [map_zero, zero_mul, sub_zero] at hcr12
    have hCA1m : ∀ m : Fin 4, CA ∅ {m} = 0 :=
      pa_not_dvd_kill_Z1 ha_sum ha_ne hact hp' hR4_trans hCB33 hcr12
    by_cases hAw2 : ∃ s : Fin 6, CA {s} ∅ ≠ 0
    · exact pa_not_dvd_kill_L_vs_B2 ha_sum ha_ne hact hp' hR4_trans hCA1m hAw2 hCB33 hcr12
    · push Not at hAw2
      have hAv2 : ∀ W M, W.card + M.card < 2 → zeroTopCoeff (pderiv top4V P - MvPolynomial.C 0 * P) x₁ x₂ x₃ W M = 0 := by
        intro W M hlt; simp only [map_zero, zero_mul, sub_zero]
        have hcases : (W.card = 0 ∧ M.card = 0) ∨ (W.card = 1 ∧ M.card = 0) ∨ (W.card = 0 ∧ M.card = 1) := by omega
        rcases hcases with ⟨hW, hM⟩ | ⟨hW, hM⟩ | ⟨hW, hM⟩
        · obtain rfl := Finset.card_eq_zero.mp hW; obtain rfl := Finset.card_eq_zero.mp hM; exact hCA0
        · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hW; obtain rfl := Finset.card_eq_zero.mp hM; exact hAw2 s
        · obtain rfl := Finset.card_eq_zero.mp hW; obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM; exact hCA1m m
      have hcr22 := hcleared_of_van 0 2 2 hAv2 hBv2
      simp only [map_zero, zero_mul, sub_zero] at hcr22
      obtain ⟨lam, hlam⟩ := pa_not_dvd_kill_Z3b_deg2 ha_sum ha_ne hact hp' hR4_trans hCB33 hcr22
      have hQv3 : ∀ W M, W.card + M.card < 3 →
          zeroTopCoeff (pderiv top4V P - MvPolynomial.C lam * P) x₁ x₂ x₃ W M = 0 := by
        intro W M hlt
        rw [zeroTopCoeff_sub_smul]
        by_cases h2 : W.card + M.card = 2
        · rw [hlam W M h2, sub_self]
        · have hlt2 : W.card + M.card < 2 := by omega
          have hA0 : CA W M = 0 := by have h := hAv2 W M hlt2; simpa using h
          change CA W M - lam * CB W M = 0; rw [hA0, hBv2 W M hlt2]; ring
      have hcr32 := hcleared_of_van lam 3 2 hQv3 hBv2
      have hQ3 := pa_not_dvd_kill_Z3b_deg3 ha_sum ha_ne hact hp' hR4_trans hCB33 hcr32
      exact hkill_Q lam (fun m ↦ hQv3 ∅ {m} (by simp)) (fun M hM ↦ hQv3 ∅ M (by rw [Finset.card_empty, zero_add]; omega)) hQ3

/-- Helper: extract `(q₁ < q₂, c ≠ 0)` linear cancellation from `qbPoly4 p₁ p₂ = C (-c) * (X q₁ - X q₂) * paPoly4 a`
and identify the exact matching linear relation on `(p₁, p₂)` and `pairB33 q₁ q₂`! -/
theorem qb_linear_rel_of_fac {q₁ q₂ : Fin 4} (hlt : q₁ < q₂) {p₁ p₂ c : K} {a : Fin 4 → K}
    (hc : c ≠ 0) (ha_ne : ∃ m : Fin 4, a m ≠ 0)
    (hfac : qbPoly4 p₁ p₂ = MvPolynomial.C (-c) * (X q₁ - X q₂) * paPoly4 a) :
    ((q₁ = 0 ∧ q₂ = 1 ∨ q₁ = 2 ∧ q₂ = 3) → p₂ = 0) ∧
    ((q₁ = 0 ∧ q₂ = 2 ∨ q₁ = 1 ∧ q₂ = 3) → p₁ = 0) ∧
    ((q₁ = 0 ∧ q₂ = 3 ∨ q₁ = 1 ∧ q₂ = 2) → p₁ + p₂ = 0) := by
  have _ := And.intro hc ha_ne
  have hev (v : Fin 4 → K) :
      p₁ * ((v 0 - v 1) * (v 2 - v 3)) + p₂ * ((v 0 - v 2) * (v 1 - v 3)) =
        (-c) * (v q₁ - v q₂) * (a 0 * v 0 + a 1 * v 1 + a 2 * v 2 + a 3 * v 3) := by
    have h := congrArg (MvPolynomial.eval v) hfac
    simp only [qbPoly4, b1Poly, b2Poly, paPoly4, Fin.sum_univ_four, map_add, map_sub,
      map_mul, eval_C, eval_X] at h
    linear_combination h
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have h := hev ![0, 0, 1, 1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linear_combination h
    · have h := hev ![1, 1, 0, 0]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linear_combination h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have h := hev ![0, 1, 0, 1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linear_combination h
    · have h := hev ![1, 0, 1, 0]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linear_combination h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have h := hev ![0, 1, 1, 0]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linear_combination -h
    · have h := hev ![1, 0, 0, 1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linear_combination -h

/-- **Branch 2 Exclusion (`branch2_zero_regime_false`)**:
If on a nonempty Zariski open set `{eval x G ≠ 0} ⊆ K⁴` we have `¬ ∀ q, IsActiveSlot a p₁ p₂ q`
everywhere (together with the generic Stratum `(1, 2)` nondegeneracy), then `False`! -/
theorem branch2_zero_regime_false [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hL : layerPoly P = 0)
    (hB1 : ∀ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m = 0)
    (G : MvPolynomial (Fin 4) K) (hG : G ≠ 0)
    (hopen : ∀ x : Fin 4 → K, eval x G ≠ 0 →
      (∃ m : Fin 4, diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) m ≠ 0) ∧
      ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2}) ≠ 0 ∨ (topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1}) ≠ 0) ∧
      ((topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2}) ≠ 0 ∨ (topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 1}) ≠ 0) ∧
      (∃ x₄ m, diagTaylor1Vec x₄ (topA P (x 1) (x 2) (x 3)) m ≠ 0) ∧
      ¬ ∀ q : Fin 4, IsActiveSlot (diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)))
        ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2})) ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1})) q) :
    False := by
  have hB_span (y₀ y₁ y₂ : K) : topB P y₀ y₁ y₂ =
      MvPolynomial.C ((topB P y₀ y₁ y₂).coeff (sqExp4 {0, 2})) * b1Poly +
      MvPolynomial.C ((topB P y₀ y₁ y₂).coeff (sqExp4 {0, 1})) * b2Poly :=
    eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topB hMA y₀ y₁ y₂)
      (eval_diag_topB_eq_zero hMA hL y₀ y₁ y₂) (fun t m ↦ hB1 y₀ y₁ y₂ t m)
  -- Step 1: Integral-domain pin to ONE uniform ordered pair `q₁ < q₂` with `aPoly P q₁ = 0 ∧ aPoly P q₂ = 0`!
  have hpin_pair : ∃ q₁ q₂ : Fin 4, q₁ < q₂ ∧ aPoly P q₁ = 0 ∧ aPoly P q₂ = 0 := by
    by_contra hall; push Not at hall
    have hex_f (q₁ q₂ : Fin 4) (hlt : q₁ < q₂) : ∃ f : MvPolynomial (Fin 4) K,
        f ≠ 0 ∧ (f = aPoly P q₁ ∨ f = aPoly P q₂) := by
      by_cases h1 : aPoly P q₁ = 0
      · exact ⟨aPoly P q₂, hall q₁ q₂ hlt h1, Or.inr rfl⟩
      · exact ⟨aPoly P q₁, h1, Or.inl rfl⟩
    obtain ⟨f01, hf01, h01⟩ := hex_f 0 1 (by decide)
    obtain ⟨f02, hf02, h02⟩ := hex_f 0 2 (by decide)
    obtain ⟨f03, hf03, h03⟩ := hex_f 0 3 (by decide)
    obtain ⟨f12, hf12, h12⟩ := hex_f 1 2 (by decide)
    obtain ⟨f13, hf13, h13⟩ := hex_f 1 3 (by decide)
    obtain ⟨f23, hf23, h23⟩ := hex_f 2 3 (by decide)
    let G' : MvPolynomial (Fin 4) K := G * f01 * f02 * f03 * f12 * f13 * f23
    have hG' : G' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hG hf01) hf02) hf03) hf12) hf13) hf23
    obtain ⟨x, hx⟩ : ∃ x : Fin 4 → K, eval x G' ≠ 0 := by
      by_contra h0; push Not at h0
      exact hG' (MvPolynomial.funext fun x ↦ by rw [map_zero]; exact h0 x)
    simp only [G', map_mul] at hx
    have hxG : eval x G ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)))))
    have hx01 : eval x f01 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)))))
    have hx02 : eval x f02 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx))))
    have hx03 : eval x f03 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)))
    have hx12 : eval x f12 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
    have hx13 : eval x f13 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hx23 : eval x f23 ≠ 0 := right_ne_zero_of_mul hx
    obtain ⟨ha_ne, hp, _, _, hnact⟩ := hopen x hxG
    have ha_sum := diagTaylor1Vec_sum_eq_zero (isMultiAffine_topA hMA (x 0) (x 1) (x 2))
      (eval_diag_topA_eq_zero hMA hL (x 0) (x 1) (x 2)) (x 3)
    obtain ⟨q₁, q₂, c, hne, _, _, ha1, ha2⟩ := (activeSlot_or_linear_factor ha_sum ha_ne hp).resolve_left hnact
    have hnot_both (p q : Fin 4) (f : MvPolynomial (Fin 4) K) (hf : f = aPoly P p ∨ f = aPoly P q)
        (hfx : eval x f ≠ 0) (h1 : diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) p = 0)
        (h2 : diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) q = 0) : False := by
      rcases hf with rfl | rfl
      · exact hfx (by rw [eval_aPoly hMA]; exact h1)
      · exact hfx (by rw [eval_aPoly hMA]; exact h2)
    fin_cases q₁ <;> fin_cases q₂ <;> simp at hne
    · exact hnot_both 0 1 f01 h01 hx01 ha1 ha2
    · exact hnot_both 0 2 f02 h02 hx02 ha1 ha2
    · exact hnot_both 0 3 f03 h03 hx03 ha1 ha2
    · exact hnot_both 0 1 f01 h01 hx01 ha2 ha1
    · exact hnot_both 1 2 f12 h12 hx12 ha1 ha2
    · exact hnot_both 1 3 f13 h13 hx13 ha1 ha2
    · exact hnot_both 0 2 f02 h02 hx02 ha2 ha1
    · exact hnot_both 1 2 f12 h12 hx12 ha2 ha1
    · exact hnot_both 2 3 f23 h23 hx23 ha1 ha2
    · exact hnot_both 0 3 f03 h03 hx03 ha2 ha1
    · exact hnot_both 1 3 f13 h13 hx13 ha2 ha1
    · exact hnot_both 2 3 f23 h23 hx23 ha2 ha1
  obtain ⟨q₁, q₂, hlt, haq1_poly, haq2_poly⟩ := hpin_pair
  have haq1 (x : Fin 4 → K) : diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) q₁ = 0 := by
    rw [← eval_aPoly hMA, haq1_poly, map_zero]
  have haq2 (x : Fin 4 → K) : diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) q₂ = 0 := by
    rw [← eval_aPoly hMA, haq2_poly, map_zero]
  -- For EVERY `x` with `eval x G ≠ 0`, `a` has ONLY `(ma, mb) = remPair q₁ q₂` nonzero (with `a mb = -a ma ≠ 0`),
  -- so `(q₁, q₂)` is the UNIQUE linear factor of `qbPoly4 p₁ p₂` at `x`!
  have hfac_at (x : Fin 4 → K) (hxG : eval x G ≠ 0) :
      ∃ c : K, c ≠ 0 ∧
        qbPoly4 ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2}))
                ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1})) =
          MvPolynomial.C (-c) * (X q₁ - X q₂) * paPoly4 (diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2))) := by
    obtain ⟨ha_ne, hp, _, _, hnact⟩ := hopen x hxG
    have ha_sum := diagTaylor1Vec_sum_eq_zero (isMultiAffine_topA hMA (x 0) (x 1) (x 2))
      (eval_diag_topA_eq_zero hMA hL (x 0) (x 1) (x 2)) (x 3)
    obtain ⟨r₁, r₂, c, hrne, hc, hfac, hr1, hr2⟩ := (activeSlot_or_linear_factor ha_sum ha_ne hp).resolve_left hnact
    -- Since `a q₁ = 0, a q₂ = 0, a r₁ = 0, a r₂ = 0`, `∑ a = 0`, and `∃ m, a m ≠ 0`, `{r₁, r₂} = {q₁, q₂}`!
    have hset : ({r₁, r₂} : Finset (Fin 4)) = {q₁, q₂} := by
      by_contra hne_s
      have hcard_u : (({r₁, r₂} : Finset (Fin 4)) ∪ {q₁, q₂}).card ≥ 3 := by
        have h1 : ({r₁, r₂} : Finset (Fin 4)).card = 2 := Finset.card_pair hrne
        have h2 : ({q₁, q₂} : Finset (Fin 4)).card = 2 := Finset.card_pair (ne_of_lt hlt)
        by_contra hlt3
        have hle2 : (({r₁, r₂} : Finset (Fin 4)) ∪ {q₁, q₂}).card ≤ 2 := by omega
        have heq1 : ({r₁, r₂} : Finset (Fin 4)) = {r₁, r₂} ∪ {q₁, q₂} :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
        have heq2 : ({q₁, q₂} : Finset (Fin 4)) = {r₁, r₂} ∪ {q₁, q₂} :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
        exact hne_s (heq1.trans heq2.symm)
      have hall0 (m : Fin 4) (hm : m ∈ ({r₁, r₂} : Finset (Fin 4)) ∪ {q₁, q₂}) :
          diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) m = 0 := by
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with (rfl | rfl) | (rfl | rfl)
        · exact hr1
        · exact hr2
        · exact haq1 x
        · exact haq2 x
      have hcomp_card : (Finset.univ \ (({r₁, r₂} : Finset (Fin 4)) ∪ {q₁, q₂})).card ≤ 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨m₀, hm₀⟩ := ha_ne
      have hm0_in : m₀ ∈ Finset.univ \ (({r₁, r₂} : Finset (Fin 4)) ∪ {q₁, q₂}) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ m₀, fun hm ↦ hm₀ (hall0 m₀ hm)⟩
      have huniq : ∀ m : Fin 4, m ≠ m₀ → diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) m = 0 := fun m hm ↦ by
        by_contra hne0
        have hm_in : m ∈ Finset.univ \ (({r₁, r₂} : Finset (Fin 4)) ∪ {q₁, q₂}) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, fun hmem ↦ hne0 (hall0 m hmem)⟩
        exact hm (Finset.card_le_one.mp hcomp_card m hm_in m₀ hm0_in)
      rw [Finset.sum_eq_single m₀ (fun m _ hm ↦ huniq m hm) (fun h ↦ absurd (Finset.mem_univ m₀) h)] at ha_sum
      exact hm₀ ha_sum
    have hcases : (r₁ = q₁ ∧ r₂ = q₂) ∨ (r₁ = q₂ ∧ r₂ = q₁) := by
      have h1 : r₁ ∈ ({q₁, q₂} : Finset (Fin 4)) := hset ▸ Finset.mem_insert_self r₁ {r₂}
      have h2 : r₂ ∈ ({q₁, q₂} : Finset (Fin 4)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hrne
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hrne
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨c, hc, hfac⟩
    · refine ⟨-c, neg_ne_zero.mpr hc, ?_⟩
      rw [hfac]; simp only [map_neg]; ring
  -- Deduce the EXACT uniform `pairB33 q₁ q₂` formula for `CB ∅ M` on ALL of `K⁴`!
  have hCB33_all (x : Fin 4 → K) :
      ∃ lam : K,
        (eval x G ≠ 0 → lam ≠ 0) ∧
        ∀ M : Finset (Fin 4), M.card = 2 → zeroTopCoeff P (x 1) (x 2) (x 3) ∅ M = lam * pairB33 q₁ q₂ M := by
    have hpair_cases : (q₁ = 0 ∧ q₂ = 1) ∨ (q₁ = 0 ∧ q₂ = 2) ∨ (q₁ = 0 ∧ q₂ = 3) ∨
        (q₁ = 1 ∧ q₂ = 2) ∨ (q₁ = 1 ∧ q₂ = 3) ∨ (q₁ = 2 ∧ q₂ = 3) := by
      fin_cases q₁ <;> fin_cases q₂ <;> simp at hlt ⊢
    rcases hpair_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- `(0, 1)`: `p₂ = 0` identically ⇒ `p₂' = 0` identically, `lam = p₁'`!
      have hp2_0 : topBCoeffPoly P {0, 1} = 0 := eq_zero_of_eval_zero_on_open hG fun y hy ↦ by
        obtain ⟨c, hc, hfac⟩ := hfac_at y hy
        rw [eval_topBCoeffPoly hMA]
        exact (qb_linear_rel_of_fac (by decide : (0 : Fin 4) < 1) hc (hopen y hy).1 hfac).1 (Or.inl ⟨rfl, rfl⟩)
      have hp2'_0 : topB'CoeffPoly P {0, 1} = 0 := by
        have h := (topB'_lincomb_eq_zero_iff hMA (0 : K) 1).mp (by simpa using hp2_0)
        simpa using h
      have hp2'_val : (topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 1}) = 0 := by
        rw [← eval_topB'CoeffPoly hMA, hp2'_0, map_zero]
      refine ⟨(topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2}), fun hxG ↦ (hopen x hxG).2.2.1.resolve_right (by simp [hp2'_val]), fun M hM ↦ ?_⟩
      conv_lhs => rw [zeroTopCoeff_empty_eq_topB_coeff hMA, hB_span (x 1) (x 2) (x 3), hp2'_val, map_zero, zero_mul, add_zero, MvPolynomial.coeff_C_mul]
      refine congrArg ((topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2}) * ·) ?_
      have hMcases : M = {0, 1} ∨ M = {0, 2} ∨ M = {0, 3} ∨ M = {1, 2} ∨ M = {1, 3} ∨ M = {2, 3} := by revert M hM; decide
      rcases hMcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · rw [coeff_b1_sqExp4_pair]; unfold pairB33 remPair; simp [finset_pair_eq_iff]
    · -- `(0, 2)`: `p₁ = 0` identically ⇒ `p₁' = 0` identically, `lam = p₂'`!
      have hp1_0 : topBCoeffPoly P {0, 2} = 0 := eq_zero_of_eval_zero_on_open hG fun y hy ↦ by
        obtain ⟨c, hc, hfac⟩ := hfac_at y hy
        rw [eval_topBCoeffPoly hMA]
        exact (qb_linear_rel_of_fac (by decide : (0 : Fin 4) < 2) hc (hopen y hy).1 hfac).2.1 (Or.inl ⟨rfl, rfl⟩)
      have hp1'_0 : topB'CoeffPoly P {0, 2} = 0 := by
        have h := (topB'_lincomb_eq_zero_iff hMA (1 : K) 0).mp (by simpa using hp1_0)
        simpa using h
      have hp1'_val : (topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2}) = 0 := by
        rw [← eval_topB'CoeffPoly hMA, hp1'_0, map_zero]
      refine ⟨(topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 1}), fun hxG ↦ (hopen x hxG).2.2.1.resolve_left (by simp [hp1'_val]), fun M hM ↦ ?_⟩
      conv_lhs => rw [zeroTopCoeff_empty_eq_topB_coeff hMA, hB_span (x 1) (x 2) (x 3), hp1'_val, map_zero, zero_mul, zero_add, MvPolynomial.coeff_C_mul]
      refine congrArg ((topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 1}) * ·) ?_
      have hMcases : M = {0, 1} ∨ M = {0, 2} ∨ M = {0, 3} ∨ M = {1, 2} ∨ M = {1, 3} ∨ M = {2, 3} := by revert M hM; decide
      rcases hMcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · rw [coeff_b2_sqExp4_pair]; unfold pairB33 remPair; simp [finset_pair_eq_iff]
    · -- `(0, 3)`: `p₁ + p₂ = 0` identically ⇒ `p₁' + p₂' = 0` identically, `lam = -p₁'`!
      have hsum_0 : MvPolynomial.C (1 : K) * topBCoeffPoly P {0, 2} + MvPolynomial.C (1 : K) * topBCoeffPoly P {0, 1} = 0 :=
        eq_zero_of_eval_zero_on_open hG fun y hy ↦ by
          obtain ⟨c, hc, hfac⟩ := hfac_at y hy
          simp only [map_add, map_mul, eval_C, one_mul, eval_topBCoeffPoly hMA]
          exact (qb_linear_rel_of_fac (by decide : (0 : Fin 4) < 3) hc (hopen y hy).1 hfac).2.2 (Or.inl ⟨rfl, rfl⟩)
      have hsum'_0 := (topB'_lincomb_eq_zero_iff hMA (1 : K) 1).mp hsum_0
      have hp2'_val : (topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 1}) =
          -(topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2}) := by
        have h := congrArg (MvPolynomial.eval x) hsum'_0
        simp only [map_add, map_mul, eval_C, one_mul, eval_topB'CoeffPoly hMA, map_zero] at h
        linear_combination h
      refine ⟨-(topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2}), fun hxG ↦ neg_ne_zero.mpr (by
        rcases (hopen x hxG).2.2.1 with h1 | h2
        · exact h1
        · rw [hp2'_val] at h2; exact neg_ne_zero.mp h2), fun M hM ↦ ?_⟩
      have hcomb : MvPolynomial.C ((topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2})) * b1Poly +
          MvPolynomial.C (-((topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2}))) * b2Poly =
          MvPolynomial.C (-((topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2}))) * (b2Poly - b1Poly) := by
        simp only [map_neg]; ring
      conv_lhs => rw [zeroTopCoeff_empty_eq_topB_coeff hMA, hB_span (x 1) (x 2) (x 3), hp2'_val, hcomb, MvPolynomial.coeff_C_mul]
      refine congrArg (-(topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2}) * ·) ?_
      have hMcases : M = {0, 1} ∨ M = {0, 2} ∨ M = {0, 3} ∨ M = {1, 2} ∨ M = {1, 3} ∨ M = {2, 3} := by revert M hM; decide
      rcases hMcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · rw [MvPolynomial.coeff_sub, coeff_b2_sqExp4_pair, coeff_b1_sqExp4_pair]; unfold pairB33 remPair; simp [finset_pair_eq_iff]
    · -- `(1, 2)`: `p₁ + p₂ = 0` identically ⇒ `lam = p₁'`!
      have hsum_0 : MvPolynomial.C (1 : K) * topBCoeffPoly P {0, 2} + MvPolynomial.C (1 : K) * topBCoeffPoly P {0, 1} = 0 :=
        eq_zero_of_eval_zero_on_open hG fun y hy ↦ by
          obtain ⟨c, hc, hfac⟩ := hfac_at y hy
          simp only [map_add, map_mul, eval_C, one_mul, eval_topBCoeffPoly hMA]
          exact (qb_linear_rel_of_fac (by decide : (1 : Fin 4) < 2) hc (hopen y hy).1 hfac).2.2 (Or.inr ⟨rfl, rfl⟩)
      have hsum'_0 := (topB'_lincomb_eq_zero_iff hMA (1 : K) 1).mp hsum_0
      have hp2'_val : (topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 1}) =
          -(topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2}) := by
        have h := congrArg (MvPolynomial.eval x) hsum'_0
        simp only [map_add, map_mul, eval_C, one_mul, eval_topB'CoeffPoly hMA, map_zero] at h
        linear_combination h
      refine ⟨-(topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2}), fun hxG ↦ neg_ne_zero.mpr (by
        rcases (hopen x hxG).2.2.1 with h1 | h2
        · exact h1
        · rw [hp2'_val] at h2; exact neg_ne_zero.mp h2), fun M hM ↦ ?_⟩
      have hcomb : MvPolynomial.C ((topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2})) * b1Poly +
          MvPolynomial.C (-((topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2}))) * b2Poly =
          MvPolynomial.C (-((topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2}))) * (b2Poly - b1Poly) := by
        simp only [map_neg]; ring
      conv_lhs => rw [zeroTopCoeff_empty_eq_topB_coeff hMA, hB_span (x 1) (x 2) (x 3), hp2'_val, hcomb, MvPolynomial.coeff_C_mul]
      refine congrArg (-(topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2}) * ·) ?_
      have hMcases : M = {0, 1} ∨ M = {0, 2} ∨ M = {0, 3} ∨ M = {1, 2} ∨ M = {1, 3} ∨ M = {2, 3} := by revert M hM; decide
      rcases hMcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · rw [MvPolynomial.coeff_sub, coeff_b2_sqExp4_pair, coeff_b1_sqExp4_pair]; unfold pairB33 remPair; simp [finset_pair_eq_iff]
    · -- `(1, 3)`: `p₁ = 0` identically ⇒ `lam = p₂'`!
      have hp1_0 : topBCoeffPoly P {0, 2} = 0 := eq_zero_of_eval_zero_on_open hG fun y hy ↦ by
        obtain ⟨c, hc, hfac⟩ := hfac_at y hy
        rw [eval_topBCoeffPoly hMA]
        exact (qb_linear_rel_of_fac (by decide : (1 : Fin 4) < 3) hc (hopen y hy).1 hfac).2.1 (Or.inr ⟨rfl, rfl⟩)
      have hp1'_0 : topB'CoeffPoly P {0, 2} = 0 := by
        have h := (topB'_lincomb_eq_zero_iff hMA (1 : K) 0).mp (by simpa using hp1_0)
        simpa using h
      have hp1'_val : (topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2}) = 0 := by
        rw [← eval_topB'CoeffPoly hMA, hp1'_0, map_zero]
      refine ⟨(topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 1}), fun hxG ↦ (hopen x hxG).2.2.1.resolve_left (by simp [hp1'_val]), fun M hM ↦ ?_⟩
      conv_lhs => rw [zeroTopCoeff_empty_eq_topB_coeff hMA, hB_span (x 1) (x 2) (x 3), hp1'_val, map_zero, zero_mul, zero_add, MvPolynomial.coeff_C_mul]
      refine congrArg ((topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 1}) * ·) ?_
      have hMcases : M = {0, 1} ∨ M = {0, 2} ∨ M = {0, 3} ∨ M = {1, 2} ∨ M = {1, 3} ∨ M = {2, 3} := by revert M hM; decide
      rcases hMcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · rw [coeff_b2_sqExp4_pair]; unfold pairB33 remPair; simp [finset_pair_eq_iff]
    · -- `(2, 3)`: `p₂ = 0` identically ⇒ `lam = p₁'`!
      have hp2_0 : topBCoeffPoly P {0, 1} = 0 := eq_zero_of_eval_zero_on_open hG fun y hy ↦ by
        obtain ⟨c, hc, hfac⟩ := hfac_at y hy
        rw [eval_topBCoeffPoly hMA]
        exact (qb_linear_rel_of_fac (by decide : (2 : Fin 4) < 3) hc (hopen y hy).1 hfac).1 (Or.inr ⟨rfl, rfl⟩)
      have hp2'_0 : topB'CoeffPoly P {0, 1} = 0 := by
        have h := (topB'_lincomb_eq_zero_iff hMA (0 : K) 1).mp (by simpa using hp2_0)
        simpa using h
      have hp2'_val : (topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 1}) = 0 := by
        rw [← eval_topB'CoeffPoly hMA, hp2'_0, map_zero]
      refine ⟨(topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2}), fun hxG ↦ (hopen x hxG).2.2.1.resolve_right (by simp [hp2'_val]), fun M hM ↦ ?_⟩
      conv_lhs => rw [zeroTopCoeff_empty_eq_topB_coeff hMA, hB_span (x 1) (x 2) (x 3), hp2'_val, map_zero, zero_mul, add_zero, MvPolynomial.coeff_C_mul]
      refine congrArg ((topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2}) * ·) ?_
      have hMcases : M = {0, 1} ∨ M = {0, 2} ∨ M = {0, 3} ∨ M = {1, 2} ∨ M = {1, 3} ∨ M = {2, 3} := by revert M hM; decide
      rcases hMcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · rw [coeff_b1_sqExp4_pair]; unfold pairB33 remPair; simp [finset_pair_eq_iff]
  -- Step 2: At EVERY `x` with `eval x G ≠ 0`, kill Case `Z2` and extract the Case `Z3` dichotomy!
  have hpoint (x : Fin 4 → K) (hxG : eval x G ≠ 0) :
      ∃ (c lam μ : K) (d : ℕ), c ≠ 0 ∧ lam ≠ 0 ∧ 1 ≤ d ∧
        (qbPoly4 ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2}))
                 ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1})) =
          MvPolynomial.C (-c) * (X q₁ - X q₂) * paPoly4 (diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)))) ∧
        (∀ W M, W.card + M.card < 2 → zeroTopCoeff P (x 1) (x 2) (x 3) W M = 0) ∧
        (∀ M : Finset (Fin 4), M.card = 2 → zeroTopCoeff P (x 1) (x 2) (x 3) ∅ M = lam * pairB33 q₁ q₂ M) ∧
        (IsPRedNorm q₁ q₂ (normCB (zeroTopCoeff P (x 1) (x 2) (x 3)) lam c) ∨
         IsPRedRemNorm q₁ q₂ (normCB (zeroTopCoeff P (x 1) (x 2) (x 3)) lam c)) ∧
        (∀ W M, W.card + M.card < d →
          zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) W M = 0) ∧
        (∀ k₁ k₂ : Fin 5,
          paDvdFaceG d (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)) q₁ q₂ c k₁ *
            paDvdFaceG 2 (zeroTopCoeff P (x 1) (x 2) (x 3)) q₁ q₂ c k₂ =
          paDvdFaceG d (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)) q₁ q₂ c k₂ *
            paDvdFaceG 2 (zeroTopCoeff P (x 1) (x 2) (x 3)) q₁ q₂ c k₁) ∧
        ¬ (paDvdFaceG 2 (zeroTopCoeff P (x 1) (x 2) (x 3)) q₁ q₂ c (goodK0 q₁ q₂) ∣
           paDvdFaceG d (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)) q₁ q₂ c (goodK0 q₁ q₂)) := by
    obtain ⟨ha_ne, _, hp', hA_up_ne, _⟩ := hopen x hxG
    obtain ⟨c, hc, hfac⟩ := hfac_at x hxG
    obtain ⟨lam, hlam_of, hCB33_pair⟩ := hCB33_all x
    have hlam : lam ≠ 0 := hlam_of hxG
    set a := diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2))
    set p₁ := (topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2})
    set p₂ := (topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1})
    set p₁' := (topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2})
    set p₂' := (topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 1})
    set CB := zeroTopCoeff P (x 1) (x 2) (x 3)
    set CA := zeroTopCoeff (pderiv top4V P) (x 1) (x 2) (x 3)
    have hCB0 : CB ∅ ∅ = 0 := by
      dsimp only [CB]; rw [zeroTopCoeff_empty_eq_topB_coeff hMA, hB_span (x 1) (x 2) (x 3)]
      rw [show sqExp4 (∅ : Finset (Fin 4)) = 0 by ext m; simp [sqExp4],
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        mv_coeff_zero_eq_eval_zero, mv_coeff_zero_eq_eval_zero, eval_b1Poly, eval_b2Poly]
      simp only [Pi.zero_apply]; ring
    have hCB1m (m : Fin 4) : CB ∅ {m} = 0 := by
      dsimp only [CB]; rw [zeroTopCoeff_empty_eq_topB_coeff hMA, hB_span (x 1) (x 2) (x 3)]
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        (coeff_b1_b2_sqExp4_singleton m).1, (coeff_b1_b2_sqExp4_singleton m).2]; ring
    have hCB33 (M : Finset (Fin 4)) (hM : M.card = 2) :
        CB ∅ M = (MvPolynomial.C p₁' * b1Poly + MvPolynomial.C p₂' * b2Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 M) := by
      dsimp only [CB]; rw [zeroTopCoeff_empty_eq_topB_coeff hMA, hB_span (x 1) (x 2) (x 3)]
    have hCA0 : CA ∅ ∅ = 0 := by
      have hMA' : IsMultiAffine (pderiv top4V P) := fun v ↦ (degreeOf_pderiv_le' top4V v P).trans (hMA v)
      dsimp only [CA]; rw [zeroTopCoeff_empty_eq_topB_coeff hMA', show sqExp4 (∅ : Finset (Fin 4)) = 0 by ext m; simp [sqExp4],
        mv_coeff_zero_eq_eval_zero]
      exact eval_diag_topA_eq_zero hMA hL (x 1) (x 2) (x 3) 0
    have hpoly_shift (μ : K) (u : Edge5 → K) (hα : ∀ j : Fin 5, eval u (paFace a j) ≠ 0) :
        ∃ qA : Fin 5 → Polynomial K,
          (∀ j : Fin 5, (qA j).eval 0 = eval u (paFace a j)) ∧
          (∀ j : Fin 5, (qA j).coeff 1 = eval u (qA1Face P (x 0) (x 1) (x 2) (x 3) j)) ∧
          ∀ k₁ k₂ : Fin 5,
            let qB : Fin 5 → Polynomial K := fun j ↦ Polynomial.C (eval u (qbFace p₁ p₂ j)) * Polynomial.X
            let Q := pderiv top4V P - MvPolynomial.C μ * P
            zeroFacePoly Q (x 1) (x 2) (x 3) (fun s ↦ u (faceW2Edge k₁ s)) (fun m ↦ qA (k₁.succAbove m)) (fun m ↦ qB (k₁.succAbove m)) *
            zeroFacePoly P (x 1) (x 2) (x 3) (fun s ↦ u (faceW2Edge k₂ s)) (fun m ↦ qA (k₂.succAbove m)) (fun m ↦ qB (k₂.succAbove m)) =
            zeroFacePoly Q (x 1) (x 2) (x 3) (fun s ↦ u (faceW2Edge k₂ s)) (fun m ↦ qA (k₂.succAbove m)) (fun m ↦ qB (k₂.succAbove m)) *
            zeroFacePoly P (x 1) (x 2) (x 3) (fun s ↦ u (faceW2Edge k₁ s)) (fun m ↦ qA (k₁.succAbove m)) (fun m ↦ qB (k₁.succAbove m)) := by
      obtain ⟨qA, hqA0, hqA_ev, hcr⟩ := crossPoly4_zero_regime_poly hMA hcross hL (x 0) (x 1) (x 2) (x 3) (hB_span (x 0) (x 1) (x 2)) u hα
      refine ⟨qA, hqA0, fun j ↦ qA_coeff_one_eq_eval_qA1Face hMA (x 0) (x 1) (x 2) (x 3) u j (qA j) (hqA_ev j),
        fun k₁ k₂ ↦ by simp only [zeroFacePoly_sub_smul]; linear_combination -(hcr k₁ k₂)⟩
    have hpaDvd_of_van (μ : K) (dQ dB : ℕ)
        (hQv : ∀ W M, W.card + M.card < dQ → zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) W M = 0)
        (hBv : ∀ W M, W.card + M.card < dB → CB W M = 0) :
        ∀ k₁ k₂ : Fin 5,
          paDvdFaceG dQ (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)) q₁ q₂ c k₁ *
            paDvdFaceG dB CB q₁ q₂ c k₂ =
          paDvdFaceG dQ (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)) q₁ q₂ c k₂ *
            paDvdFaceG dB CB q₁ q₂ c k₁ := by
      intro k₁ k₂
      refine paDvdFaceG_cross_of_faceG dQ dB _ CB ha_ne hfac k₁ k₂ fun u hα ↦ ?_
      obtain ⟨qA, hqA0, _, hcr⟩ := hpoly_shift μ u hα
      let qB : Fin 5 → Polynomial K := fun j ↦ Polynomial.C (eval u (qbFace p₁ p₂ j)) * Polynomial.X
      have hQ1 := zeroFacePoly_coeff_le (Q := pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)
        (fun s ↦ u (faceW2Edge k₁ s)) (fun m ↦ qA (k₁.succAbove m)) (fun m ↦ qB (k₁.succAbove m))
        (fun m ↦ eval u (paFace a (k₁.succAbove m))) (fun m ↦ eval u (qbFace p₁ p₂ (k₁.succAbove m)))
        (fun m ↦ hα _) (fun m ↦ hqA0 _) (fun m ↦ by simp [qB]) (fun m ↦ by simp [qB]) dQ hQv
      have hB2 := zeroFacePoly_coeff_le (Q := P) (x 1) (x 2) (x 3)
        (fun s ↦ u (faceW2Edge k₂ s)) (fun m ↦ qA (k₂.succAbove m)) (fun m ↦ qB (k₂.succAbove m))
        (fun m ↦ eval u (paFace a (k₂.succAbove m))) (fun m ↦ eval u (qbFace p₁ p₂ (k₂.succAbove m)))
        (fun m ↦ hα _) (fun m ↦ hqA0 _) (fun m ↦ by simp [qB]) (fun m ↦ by simp [qB]) dB hBv
      have hQ2 := zeroFacePoly_coeff_le (Q := pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)
        (fun s ↦ u (faceW2Edge k₂ s)) (fun m ↦ qA (k₂.succAbove m)) (fun m ↦ qB (k₂.succAbove m))
        (fun m ↦ eval u (paFace a (k₂.succAbove m))) (fun m ↦ eval u (qbFace p₁ p₂ (k₂.succAbove m)))
        (fun m ↦ hα _) (fun m ↦ hqA0 _) (fun m ↦ by simp [qB]) (fun m ↦ by simp [qB]) dQ hQv
      have hB1 := zeroFacePoly_coeff_le (Q := P) (x 1) (x 2) (x 3)
        (fun s ↦ u (faceW2Edge k₁ s)) (fun m ↦ qA (k₁.succAbove m)) (fun m ↦ qB (k₁.succAbove m))
        (fun m ↦ eval u (paFace a (k₁.succAbove m))) (fun m ↦ eval u (qbFace p₁ p₂ (k₁.succAbove m)))
        (fun m ↦ hα _) (fun m ↦ hqA0 _) (fun m ↦ by simp [qB]) (fun m ↦ by simp [qB]) dB hBv
      have h := coeff_cross_of_vanish dQ dB hQ1.1 hQ2.1 hB1.1 hB2.1 (hcr k₁ k₂)
      rw [hQ1.2, hB2.2, hQ2.2, hB1.2] at h
      have hprod_ne : ((∏ m : Fin 4, eval u (paFace a (k₁.succAbove m))) *
          (∏ m : Fin 4, eval u (paFace a (k₂.succAbove m)))) ≠ 0 :=
        mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hα _) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hα _)
      have hfac' : ((∏ m : Fin 4, eval u (paFace a (k₁.succAbove m))) *
          (∏ m : Fin 4, eval u (paFace a (k₂.succAbove m)))) *
          (faceG dQ (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3))
              (fun s ↦ u (faceW2Edge k₁ s)) (fun m ↦ -eval u (qbFace p₁ p₂ (k₁.succAbove m)) / eval u (paFace a (k₁.succAbove m))) *
           faceG dB CB (fun s ↦ u (faceW2Edge k₂ s))
              (fun m ↦ -eval u (qbFace p₁ p₂ (k₂.succAbove m)) / eval u (paFace a (k₂.succAbove m))) -
           faceG dQ (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3))
              (fun s ↦ u (faceW2Edge k₂ s)) (fun m ↦ -eval u (qbFace p₁ p₂ (k₂.succAbove m)) / eval u (paFace a (k₂.succAbove m))) *
           faceG dB CB (fun s ↦ u (faceW2Edge k₁ s))
              (fun m ↦ -eval u (qbFace p₁ p₂ (k₁.succAbove m)) / eval u (paFace a (k₁.succAbove m)))) = 0 := by
        linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac').resolve_left hprod_ne)
    have hkill_Q (μ : K)
        (h1 : ∀ m : Fin 4, zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) ∅ {m} = 0)
        (h2 : ∀ M : Finset (Fin 4), M.card = 2 → zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) ∅ M = 0)
        (h3 : ∀ M : Finset (Fin 4), M.card = 3 → zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) ∅ M = 0) :
        False := by
      let Q := pderiv top4V P - MvPolynomial.C μ * P
      have hMAQ : IsMultiAffine Q := fun v ↦
        le_trans (degreeOf_sub_le _ _ _) (max_le ((degreeOf_pderiv_le' top4V v P).trans (hMA v))
          (le_trans (degreeOf_C_mul_le _ _ _) (hMA v)))
      apply topB_sub_ne_zero_of_diagTaylor1 (x 1) (x 2) (x 3) hA_up_ne (fun x₄ m ↦ hB1 (x 1) (x 2) (x 3) x₄ m) μ
      refine eq_zero_of_multiaffine_diag_and_le3 (isMultiAffine_topB hMAQ (x 1) (x 2) (x 3)) (fun t ↦ ?_) fun M hM ↦ ?_
      · have heq : topB Q (x 1) (x 2) (x 3) = topA P (x 1) (x 2) (x 3) - MvPolynomial.C μ * topB P (x 1) (x 2) (x 3) := by
          unfold Q topA topB; simp [map_sub, map_mul]
        rw [heq, map_sub, map_mul, eval_C, eval_diag_topA_eq_zero hMA hL (x 1) (x 2) (x 3) t,
          eval_diag_topB_eq_zero hMA hL (x 1) (x 2) (x 3) t]; ring
      · rw [← zeroTopCoeff_empty_eq_topB_coeff hMAQ]
        have hcases : M.card = 0 ∨ M.card = 1 ∨ M.card = 2 ∨ M.card = 3 := by omega
        rcases hcases with h0 | h1' | h2' | h3'
        · obtain rfl := Finset.card_eq_zero.mp h0
          rw [zeroTopCoeff_empty_eq_topB_coeff hMAQ]
          have heq : topB Q (x 1) (x 2) (x 3) = topA P (x 1) (x 2) (x 3) - MvPolynomial.C μ * topB P (x 1) (x 2) (x 3) := by
            unfold Q topA topB; simp [map_sub, map_mul]
          rw [heq, show sqExp4 (∅ : Finset (Fin 4)) = 0 by ext m; simp [sqExp4], mv_coeff_zero_eq_eval_zero,
            map_sub, map_mul, eval_C]
          change eval (fun _ ↦ 0) (topA P (x 1) (x 2) (x 3)) - μ * eval (fun _ ↦ 0) (topB P (x 1) (x 2) (x 3)) = 0
          rw [eval_diag_topA_eq_zero hMA hL (x 1) (x 2) (x 3) 0, eval_diag_topB_eq_zero hMA hL (x 1) (x 2) (x 3) 0]; ring
        · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp h1'; exact h1 m
        · exact h2 M h2'
        · exact h3 M h3'
    -- First kill Case `Z2` (`∃ s, CB {s} ∅ ≠ 0`)!
    by_cases hBw2 : ∃ s : Fin 6, CB {s} ∅ ≠ 0
    · exfalso
      have hBv1 : ∀ W M, W.card + M.card < 1 → CB W M = 0 := fun W M hlt ↦ by
        obtain rfl := Finset.card_eq_zero.mp (by omega : W.card = 0)
        obtain rfl := Finset.card_eq_zero.mp (by omega : M.card = 0); exact hCB0
      have hAv1 : ∀ W M, W.card + M.card < 1 → zeroTopCoeff (pderiv top4V P - MvPolynomial.C 0 * P) (x 1) (x 2) (x 3) W M = 0 := by
        intro W M hlt
        obtain rfl := Finset.card_eq_zero.mp (by omega : W.card = 0)
        obtain rfl := Finset.card_eq_zero.mp (by omega : M.card = 0)
        simpa using hCA0
      have hcr11 := hpaDvd_of_van 0 1 1 hAv1 hBv1
      simp only [map_zero, zero_mul, sub_zero] at hcr11
      have hCA1m : ∀ m : Fin 4, CA ∅ {m} = 0 := fun m ↦ by
        by_contra hne; exact pa_dvd_kill_Z1_vs_L hlt hc ⟨m, hne⟩ hCB1m hBw2 hcr11
      obtain ⟨μ, hμ⟩ : ∃ μ : K, ∀ s : Fin 6, zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) {s} ∅ = 0 := by
        have hcr04 := hcr11 0 4
        rw [paDvdFaceG_one_pure_w2 CA hCA1m, paDvdFaceG_one_pure_w2 CB hCB1m,
            paDvdFaceG_one_pure_w2 CA hCA1m, paDvdFaceG_one_pure_w2 CB hCB1m] at hcr04
        obtain ⟨μ, hμ⟩ := w2Linear_proportional_of_cross hBw2 hcr04
        refine ⟨μ, fun s ↦ ?_⟩
        rw [zeroTopCoeff_sub_smul]; change CA {s} ∅ - μ * CB {s} ∅ = 0; rw [hμ s, sub_self]
      have hCQ_le1 : ∀ W M, W.card + M.card ≤ 1 →
          zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) W M = 0 := by
        intro W M hle
        have hcases : (W.card = 0 ∧ M.card = 0) ∨ (W.card = 1 ∧ M.card = 0) ∨ (W.card = 0 ∧ M.card = 1) := by omega
        rcases hcases with ⟨hW, hM⟩ | ⟨hW, hM⟩ | ⟨hW, hM⟩
        · obtain rfl := Finset.card_eq_zero.mp hW; obtain rfl := Finset.card_eq_zero.mp hM
          rw [zeroTopCoeff_sub_smul]; change CA ∅ ∅ - μ * CB ∅ ∅ = 0; rw [hCA0, hCB0]; ring
        · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hW; obtain rfl := Finset.card_eq_zero.mp hM; exact hμ s
        · obtain rfl := Finset.card_eq_zero.mp hW; obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM
          rw [zeroTopCoeff_sub_smul]; change CA ∅ {m} - μ * CB ∅ {m} = 0; rw [hCA1m m, hCB1m m]; ring
      have hcr21 := hpaDvd_of_van μ 2 1 (fun W M hlt ↦ hCQ_le1 W M (by omega)) hBv1
      have hQ33 := (pa_dvd_Z2_deg2_structure hlt hc hCB1m hBw2 hcr21).1
      have hQ3 := pa_dvd_kill_Z2_deg3 ha_ne hlt (haq1 x) (haq2 x) hc hp' hfac (x 1) (x 2) (x 3)
        hCQ_le1 hCB0 hCB1m hBw2 hCB33 (qA1Face P (x 0) (x 1) (x 2) (x 3))
        (fun j u₀ v ↦ qA1Face_linePoly_natDegree_le P (x 0) (x 1) (x 2) (x 3) (goodK0 q₁ q₂) j u₀ v)
        (hpoly_shift μ)
      exact hkill_Q μ (fun m ↦ hCQ_le1 ∅ {m} (by simp)) hQ33 hQ3
    · -- **Case `Z3`**: `∀ s, CB {s} ∅ = 0`! Extract `(μ, d ∈ {1, 2, 3})` with `¬(G₂(CB; k₀) ∣ G_d(CQ; k₀))`!
      push Not at hBw2
      have hBv2 : ∀ W M, W.card + M.card < 2 → CB W M = 0 := fun W M hlt ↦ by
        have hcases : (W.card = 0 ∧ M.card = 0) ∨ (W.card = 1 ∧ M.card = 0) ∨ (W.card = 0 ∧ M.card = 1) := by omega
        rcases hcases with ⟨hW, hM⟩ | ⟨hW, hM⟩ | ⟨hW, hM⟩
        · obtain rfl := Finset.card_eq_zero.mp hW; obtain rfl := Finset.card_eq_zero.mp hM; exact hCB0
        · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hW; obtain rfl := Finset.card_eq_zero.mp hM; exact hBw2 s
        · obtain rfl := Finset.card_eq_zero.mp hW; obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM; exact hCB1m m
      have hCB_lsum : ∀ m : Fin 4, ∑ s : Fin 6, CB {s} {m} = 0 := fun m ↦
        zeroTopCoeff_sum_w2_eq_zero hMA (x 1) (x 2) (x 3) m fun t ↦ by
          change (topB P (x 1) (x 2) t).coeff (sqExp4 {m}) = 0
          rw [hB_span (x 1) (x 2) t, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
            (coeff_b1_b2_sqExp4_singleton m).1, (coeff_b1_b2_sqExp4_singleton m).2]; ring
      have hG2_ne : paDvdFaceG 2 CB q₁ q₂ c (goodK0 q₁ q₂) ≠ 0 := paDvdFaceG_B_k0_ne_zero hlt hc hp' hCB33
      have hpack (μ : K) (d : ℕ) (hd1 : 1 ≤ d)
          (hQv : ∀ W M, W.card + M.card < d → zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) W M = 0)
          (hndvd : ¬ (paDvdFaceG 2 CB q₁ q₂ c (goodK0 q₁ q₂) ∣
            paDvdFaceG d (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)) q₁ q₂ c (goodK0 q₁ q₂))) :
          ∃ (c' lam' μ' : K) (d' : ℕ), c' ≠ 0 ∧ lam' ≠ 0 ∧ 1 ≤ d' ∧
            (qbPoly4 p₁ p₂ = MvPolynomial.C (-c') * (X q₁ - X q₂) * paPoly4 a) ∧
            (∀ W M, W.card + M.card < 2 → CB W M = 0) ∧
            (∀ M : Finset (Fin 4), M.card = 2 → CB ∅ M = lam' * pairB33 q₁ q₂ M) ∧
            (IsPRedNorm q₁ q₂ (normCB CB lam' c') ∨ IsPRedRemNorm q₁ q₂ (normCB CB lam' c')) ∧
            (∀ W M, W.card + M.card < d' → zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ' * P) (x 1) (x 2) (x 3) W M = 0) ∧
            (∀ k₁ k₂ : Fin 5,
              paDvdFaceG d' (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ' * P) (x 1) (x 2) (x 3)) q₁ q₂ c' k₁ *
                paDvdFaceG 2 CB q₁ q₂ c' k₂ =
              paDvdFaceG d' (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ' * P) (x 1) (x 2) (x 3)) q₁ q₂ c' k₂ *
                paDvdFaceG 2 CB q₁ q₂ c' k₁) ∧
            ¬ (paDvdFaceG 2 CB q₁ q₂ c' (goodK0 q₁ q₂) ∣
               paDvdFaceG d' (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ' * P) (x 1) (x 2) (x 3)) q₁ q₂ c' (goodK0 q₁ q₂)) := by
        have hcr := hpaDvd_of_van μ d 2 hQv hBv2
        have hdich := pa_dvd_B2_dichotomy_of_cross hlt hlam hc hCB33_pair hCB_lsum _ hcr hndvd
        exact ⟨c, lam, μ, d, hc, hlam, hd1, hfac, hBv2, hCB33_pair, hdich, hQv, hcr, hndvd⟩
      have hAv1 : ∀ W M, W.card + M.card < 1 → zeroTopCoeff (pderiv top4V P - MvPolynomial.C 0 * P) (x 1) (x 2) (x 3) W M = 0 := by
        intro W M hlt
        obtain rfl := Finset.card_eq_zero.mp (by omega : W.card = 0)
        obtain rfl := Finset.card_eq_zero.mp (by omega : M.card = 0)
        simpa using hCA0
      by_cases hCA1m : ∃ m : Fin 4, CA ∅ {m} ≠ 0
      · -- Subcase `d = 1`, `μ = 0`!
        refine hpack 0 1 (le_refl 1) hAv1 ?_
        rintro ⟨R, hR⟩
        simp only [map_zero, zero_mul, sub_zero] at hR
        -- `aeval (starSub k₀)` sends `G₂(CB; k₀)` to deg-2 nonzero, and `G₁(CA; k₀)` to deg-1 nonzero!
        have hG1_ne : paDvdFaceG 1 CA q₁ q₂ c (goodK0 q₁ q₂) ≠ 0 := by
          obtain ⟨m₀, hm₀⟩ := hCA1m; intro h0
          have hev := congrArg (MvPolynomial.eval (starVec (goodK0 q₁ q₂) (fun m ↦ if m = m₀ then (1 : K) else 0))) h0
          rw [map_zero, eval_paDvdFaceG_direct] at hev
          have hsum : faceG 1 CA (fun s ↦ starVec (goodK0 q₁ q₂) (fun m ↦ if m = m₀ then (1 : K) else 0) (faceW2Edge (goodK0 q₁ q₂) s))
              (fun m ↦ eval (starVec (goodK0 q₁ q₂) (fun m ↦ if m = m₀ then (1 : K) else 0)) (rLin q₁ q₂ c ((goodK0 q₁ q₂).succAbove m))) =
              CA ∅ {m₀} * (c * starSign q₁ q₂ m₀) := by
            unfold faceG
            rw [Finset.sum_eq_single (∅ : Finset (Fin 6))]
            · rw [Finset.sum_eq_single ({m₀} : Finset (Fin 4))]
              · simp [eval_starVec_rLin hlt c]
              · intro M _ hM; split_ifs with h1
                · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp (by simpa using h1)
                  have hne : m ≠ m₀ := fun heq ↦ hM (heq ▸ rfl)
                  simp [eval_starVec_rLin hlt c, hne]
                · rfl
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro W _ hW; refine Finset.sum_eq_zero fun M _ ↦ ?_
              split_ifs with h1
              · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hW
                rw [Finset.prod_eq_zero hs (by simp [starVec_faceW2Edge]), mul_zero, zero_mul]
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum] at hev
          exact mul_ne_zero hm₀ (mul_ne_zero hc (starSign_ne_zero q₁ q₂ m₀)) hev
        have hR0 : R ≠ 0 := fun h0 ↦ hG1_ne (by rw [hR, h0, mul_zero])
        have hhom2 := paDvdFaceG_isHomogeneous 2 CB q₁ q₂ c (goodK0 q₁ q₂)
        have hhom1 := paDvdFaceG_isHomogeneous 1 CA q₁ q₂ c (goodK0 q₁ q₂)
        -- Compare total degrees: `deg(G₂ * R) ≥ 2 > 1 = deg(G₁)`!
        have hdeg1 : (paDvdFaceG 1 CA q₁ q₂ c (goodK0 q₁ q₂)).totalDegree = 1 := hhom1.totalDegree hG1_ne
        have hdeg2 : (paDvdFaceG 2 CB q₁ q₂ c (goodK0 q₁ q₂)).totalDegree = 2 := hhom2.totalDegree hG2_ne
        -- Top homogeneous component of `R` times `G₂` has homogeneous degree `2 + R.totalDegree ≥ 2`!
        have htop_ne : MvPolynomial.homogeneousComponent R.totalDegree R ≠ 0 := by
          obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hR0)
            (fun e : Edge5 →₀ ℕ ↦ e.sum fun _ n ↦ n)
          have hds : e.sum (fun _ n ↦ n) = R.totalDegree :=
            le_antisymm (MvPolynomial.le_totalDegree he)
              (Finset.sup_le fun f hf ↦ by rw [← hmax]; exact Finset.le_sup' (fun x : Edge5 →₀ ℕ ↦ x.sum fun _ n ↦ n) hf)
          intro h0; have hc' := congrArg (fun q : MvPolynomial Edge5 K ↦ q.coeff e) h0
          rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero,
            ite_eq_left (by change ∑ i ∈ e.support, e i = R.totalDegree; simpa [Finsupp.sum] using hds)] at hc'
          exact MvPolynomial.mem_support_iff.mp he hc'
        have hpr := mul_ne_zero hG2_ne htop_ne
        obtain ⟨e, he⟩ : ∃ e, (paDvdFaceG 2 CB q₁ q₂ c (goodK0 q₁ q₂) * MvPolynomial.homogeneousComponent R.totalDegree R).coeff e ≠ 0 := by
          by_contra hall; push Not at hall
          exact hpr (by ext e; rw [AddMonoidAlgebra.coeff_zero]; exact hall e)
        have hed := (hhom2.mul (MvPolynomial.homogeneousComponent_isHomogeneous R.totalDegree R)) he
        have heq_e : (paDvdFaceG 2 CB q₁ q₂ c (goodK0 q₁ q₂) * MvPolynomial.homogeneousComponent R.totalDegree R).coeff e =
            (paDvdFaceG 2 CB q₁ q₂ c (goodK0 q₁ q₂) * R).coeff e := by
          rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
          refine Finset.sum_congr rfl fun xy hxy ↦ ?_
          by_cases h1 : (paDvdFaceG 2 CB q₁ q₂ c (goodK0 q₁ q₂)).coeff xy.1 = 0
          · simp [h1]
          · by_cases h2 : R.coeff xy.2 = 0
            · simp [MvPolynomial.coeff_homogeneousComponent, h2]
            · have hwt1 := hhom2 h1
              have hle2 : Finsupp.weight (1 : Edge5 → ℕ) xy.2 ≤ R.totalDegree := by
                simpa [Finsupp.weight_apply, Finsupp.sum] using
                  MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h2)
              have hadd : Finsupp.weight (1 : Edge5 → ℕ) xy.1 + Finsupp.weight (1 : Edge5 → ℕ) xy.2 = 2 + R.totalDegree := by
                rw [← map_add, Finset.mem_antidiagonal.mp hxy, hed]
              have hd2 : xy.2.degree = R.totalDegree := by
                have : Finsupp.weight (1 : Edge5 → ℕ) xy.2 = R.totalDegree := by omega
                rw [← this]; simp [Finsupp.degree, Finsupp.weight_apply, Finsupp.sum]; rfl
              simp [MvPolynomial.coeff_homogeneousComponent, hd2]
        rw [heq_e, ← hR] at he
        have hhh : (paDvdFaceG 1 (zeroTopCoeff (pderiv top4V P) (x 1) (x 2) (x 3)) q₁ q₂ c (goodK0 q₁ q₂)).IsHomogeneous 1 :=
          paDvdFaceG_isHomogeneous 1 _ q₁ q₂ c (goodK0 q₁ q₂)
        have he1 : Finsupp.weight (1 : Edge5 → ℕ) e = 1 := hhh he
        have h21 : 2 + R.totalDegree = 1 := hed.symm.trans he1
        omega
      · push Not at hCA1m
        by_cases hCAw2 : ∃ s : Fin 6, CA {s} ∅ ≠ 0
        · exfalso
          have hcr12 := hpaDvd_of_van 0 1 2 hAv1 hBv2
          simp only [map_zero, zero_mul, sub_zero] at hcr12
          exact pa_dvd_kill_Z1_w2 hlt hc hp' hCA1m hCAw2 hCB33 hcr12
        · push Not at hCAw2
          have hAv2 : ∀ W M, W.card + M.card < 2 → zeroTopCoeff (pderiv top4V P - MvPolynomial.C 0 * P) (x 1) (x 2) (x 3) W M = 0 := by
            intro W M hlt; simp only [map_zero, zero_mul, sub_zero]
            have hcases : (W.card = 0 ∧ M.card = 0) ∨ (W.card = 1 ∧ M.card = 0) ∨ (W.card = 0 ∧ M.card = 1) := by omega
            rcases hcases with ⟨hW, hM⟩ | ⟨hW, hM⟩ | ⟨hW, hM⟩
            · obtain rfl := Finset.card_eq_zero.mp hW; obtain rfl := Finset.card_eq_zero.mp hM; exact hCA0
            · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hW; obtain rfl := Finset.card_eq_zero.mp hM; exact hCAw2 s
            · obtain rfl := Finset.card_eq_zero.mp hW; obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM; exact hCA1m m
          by_cases hdvd2 : paDvdFaceG 2 CB q₁ q₂ c (goodK0 q₁ q₂) ∣ paDvdFaceG 2 CA q₁ q₂ c (goodK0 q₁ q₂)
          · -- `G₂(CB; k₀) ∣ G₂(CA; k₀)` ⇒ quotient is a constant `μ : K` ⇒ `CQ = CA - μ CB` vanishes at `deg ≤ 2` ⇒ `d = 3`!
            obtain ⟨R, hR⟩ := hdvd2
            have hR0 : R.IsHomogeneous 0 := by
              rw [mul_comm] at hR
              have hhom2A := paDvdFaceG_isHomogeneous 2 CA q₁ q₂ c (goodK0 q₁ q₂)
              have hhom2B := paDvdFaceG_isHomogeneous 2 CB q₁ q₂ c (goodK0 q₁ q₂)
              exact isHomogeneous_left_of_mul (k := 0) (m := 2) hG2_ne hhom2B (by simpa [hR] using hhom2A)
            let μ : K := R.coeff 0
            have hR_eq : R = MvPolynomial.C μ := by
              ext e; by_cases he : e = 0
              · subst he; simp [μ]
              · have hc0 : R.coeff e = 0 := by
                  by_contra hne; have hw := hR0 hne
                  have hsum0 : ∑ i ∈ e.support, e i = 0 := by simpa [Finsupp.weight_apply, Finsupp.sum] using hw
                  apply he; ext i
                  have hle : e i ≤ ∑ j ∈ e.support, e j := by
                    by_cases hi : i ∈ e.support
                    · exact Finset.single_le_sum (f := fun j ↦ e j) (fun _ _ ↦ Nat.zero_le _) hi
                    · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
                  simp; omega
                rw [hc0, coeff_C, ite_eq_right (Ne.symm he)]
            have hCQ2_0 : paDvdFaceG 2 (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)) q₁ q₂ c (goodK0 q₁ q₂) = 0 := by
              have hsub : paDvdFaceG 2 (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)) q₁ q₂ c (goodK0 q₁ q₂) =
                  paDvdFaceG 2 CA q₁ q₂ c (goodK0 q₁ q₂) - MvPolynomial.C μ * paDvdFaceG 2 CB q₁ q₂ c (goodK0 q₁ q₂) := by
                apply MvPolynomial.funext; intro u
                simp only [map_sub, map_mul, eval_C, eval_paDvdFaceG_direct, faceG]
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun W _ ↦ ?_
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun M _ ↦ ?_
                split_ifs
                · rw [zeroTopCoeff_sub_smul]; dsimp only [CA, CB]; ring
                · ring
              rw [hsub, hR, hR_eq]; ring
            have hCQ_deg2 := paDvd_G2_eq_zero_imp hlt hc hCQ2_0
            have hQv3 : ∀ W M, W.card + M.card < 3 →
                zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) W M = 0 := by
              intro W M hlt3
              by_cases h2 : W.card + M.card = 2
              · exact hCQ_deg2 W M h2
              · have hlt2 : W.card + M.card < 2 := by omega
                have hA0 : CA W M = 0 := by have h := hAv2 W M hlt2; simpa using h
                rw [zeroTopCoeff_sub_smul]; change CA W M - μ * CB W M = 0
                rw [hA0, hBv2 W M hlt2]; ring
            refine hpack μ 3 (by decide) hQv3 ?_
            rintro ⟨S, hS⟩
            -- `aeval (starSub k₀)` gives `q3Eval = γ * b2Eval` ⇒ all `CQ ∅ M = 0` (`|M| = 3`) by `paDvd_multiaffine_Q333_kill`!
            have hS1 : S.IsHomogeneous 1 := by
              rw [mul_comm (paDvdFaceG 2 CB q₁ q₂ c (goodK0 q₁ q₂)) S] at hS
              have hhom3 := paDvdFaceG_isHomogeneous 3
                (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)) q₁ q₂ c (goodK0 q₁ q₂)
              rw [hS] at hhom3
              exact isHomogeneous_left_of_mul (k := 1) (m := 2) hG2_ne
                (paDvdFaceG_isHomogeneous 2 CB q₁ q₂ c (goodK0 q₁ q₂)) hhom3
            let S4 : MvPolynomial (Fin 4) K := aeval (starSub (goodK0 q₁ q₂)) S
            have hS4_h : S4.IsHomogeneous 1 := by
              have hst_h : ∀ e : Edge5, (starSub (K := K) (goodK0 q₁ q₂) e).IsHomogeneous 1 := fun e ↦ by
                unfold starSub; split_ifs <;>
                  first | exact MvPolynomial.isHomogeneous_X K _ | exact MvPolynomial.isHomogeneous_zero _ _ _
              -- Direct check via `S = ∑ e, C (S.coeff (single e 1)) * X e`:
              have hS_lin : S = ∑ e : Edge5, MvPolynomial.C (S.coeff (Finsupp.single e 1)) * X e := by
                ext e; rw [coeff_sum]
                by_cases h1 : ∑ i ∈ e.support, e i = 1
                · obtain ⟨e₀, rfl⟩ : ∃ e₀ : Edge5, e = Finsupp.single e₀ 1 := by
                    have hne : e.support.Nonempty := by by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; simp [he] at h1
                    obtain ⟨e₀, he₀⟩ := hne
                    have hde1 : e e₀ = 1 := by
                      have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he₀)
                      have := Finset.add_sum_erase e.support e he₀; omega
                    have hrest0 : ∑ i ∈ e.support.erase e₀, e i = 0 := by have := Finset.add_sum_erase e.support e he₀; omega
                    refine ⟨e₀, ?_⟩; ext i; by_cases hi : i = e₀
                    · subst hi; simp [hde1]
                    · rw [Finsupp.single_eq_of_ne hi]; by_contra hdi
                      have := Finset.single_le_sum (f := fun j ↦ e j) (fun _ _ ↦ Nat.zero_le _)
                        (Finset.mem_erase.mpr ⟨hi, Finsupp.mem_support_iff.mpr hdi⟩)
                      omega
                  rw [Finset.sum_eq_single e₀]
                  · simp [coeff_C_mul, coeff_X]
                  · intro e' _ hne
                    have hns : Finsupp.single e' 1 ≠ Finsupp.single e₀ 1 := fun h ↦ hne (by
                      have := congrArg (fun f : Edge5 →₀ ℕ ↦ f e') h; simp [hne] at this)
                    simp [coeff_C_mul, coeff_X, hns]
                  · intro h; exact absurd (Finset.mem_univ e₀) h
                · have h0 : S.coeff e = 0 := by
                    by_contra hc0; apply h1; simpa [Finsupp.weight_apply, Finsupp.sum] using hS1 hc0
                  rw [h0]; symm; refine Finset.sum_eq_zero fun e' _ ↦ ?_
                  rw [coeff_C_mul, coeff_X, ite_eq_right (fun heq ↦ h1 (by rw [← heq]; simp)), mul_zero]
              dsimp only [S4]; rw [hS_lin, map_sum]
              exact MvPolynomial.IsHomogeneous.sum _ _ _ fun e _ ↦ by
                rw [map_mul, aeval_C, algebraMap_eq, aeval_X]
                simpa using (MvPolynomial.isHomogeneous_C (Fin 4) _).mul (hst_h e)
            have hQ3_eq : ∀ v : Fin 4 → K,
                q3Eval (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) ∅ {0, 1, 2})
                       (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) ∅ {0, 1, 3})
                       (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) ∅ {0, 2, 3})
                       (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) ∅ {1, 2, 3})
                  (fun m ↦ c * starSign q₁ q₂ m * v m) =
                (∑ m : Fin 4, S4.coeff (Finsupp.single m 1) * v m) *
                  b2Eval p₁' p₂' (fun m ↦ c * starSign q₁ q₂ m * v m) := by
              intro v
              have hev := congrArg (MvPolynomial.eval (starVec (goodK0 q₁ q₂) v)) hS
              rw [map_mul, eval_paDvdFaceG_direct, eval_paDvdFaceG_direct] at hev
              have hS_ev : eval (starVec (goodK0 q₁ q₂) v) S = ∑ m : Fin 4, S4.coeff (Finsupp.single m 1) * v m := by
                have h1 : eval (starVec (goodK0 q₁ q₂) v) S = eval v S4 := by
                  dsimp only [S4]; rw [eval_aeval_eq]; congr 2; funext e; unfold starSub starVec; split_ifs <;> simp
                rw [h1]
                have hS4_lin : S4 = ∑ m : Fin 4, MvPolynomial.C (S4.coeff (Finsupp.single m 1)) * X m := by
                  ext e; rw [coeff_sum]
                  by_cases h1 : ∑ i ∈ e.support, e i = 1
                  · obtain ⟨m₀, rfl⟩ : ∃ m₀ : Fin 4, e = Finsupp.single m₀ 1 := by
                      have hne : e.support.Nonempty := by by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; simp [he] at h1
                      obtain ⟨m₀, hm₀⟩ := hne
                      have hde1 : e m₀ = 1 := by
                        have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm₀)
                        have := Finset.add_sum_erase e.support e hm₀; omega
                      have hrest0 : ∑ i ∈ e.support.erase m₀, e i = 0 := by have := Finset.add_sum_erase e.support e hm₀; omega
                      refine ⟨m₀, ?_⟩; ext i; by_cases hi : i = m₀
                      · subst hi; simp [hde1]
                      · rw [Finsupp.single_eq_of_ne hi]; by_contra hdi
                        have := Finset.single_le_sum (f := fun j ↦ e j) (fun _ _ ↦ Nat.zero_le _)
                          (Finset.mem_erase.mpr ⟨hi, Finsupp.mem_support_iff.mpr hdi⟩)
                        omega
                    rw [Finset.sum_eq_single m₀]
                    · simp [coeff_C_mul, coeff_X]
                    · intro m' _ hne
                      have hns : Finsupp.single m' 1 ≠ Finsupp.single m₀ 1 := fun h ↦ hne (by
                        have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f m') h; simp [hne] at this)
                      simp [coeff_C_mul, coeff_X, hns]
                    · intro h; exact absurd (Finset.mem_univ m₀) h
                  · have h0 : S4.coeff e = 0 := by
                      by_contra hc0; apply h1; simpa [Finsupp.weight_apply, Finsupp.sum] using hS4_h hc0
                    rw [h0]; symm; refine Finset.sum_eq_zero fun m' _ ↦ ?_
                    rw [coeff_C_mul, coeff_X, ite_eq_right (fun heq ↦ h1 (by rw [← heq]; simp)), mul_zero]
                conv_lhs => rw [hS4_lin]
                simp [map_sum]
              have hface_star (d : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K) :
                  faceG d C (fun s ↦ starVec (goodK0 q₁ q₂) v (faceW2Edge (goodK0 q₁ q₂) s))
                    (fun m ↦ eval (starVec (goodK0 q₁ q₂) v) (rLin q₁ q₂ c ((goodK0 q₁ q₂).succAbove m))) =
                  ∑ M : Finset (Fin 4), if M.card = d then C ∅ M * ∏ m ∈ M, (c * starSign q₁ q₂ m * v m) else 0 := by
                unfold faceG
                rw [Finset.sum_eq_single (∅ : Finset (Fin 6))]
                · refine Finset.sum_congr rfl fun M _ ↦ by
                    simp [eval_starVec_rLin hlt c]
                · intro W _ hW; refine Finset.sum_eq_zero fun M _ ↦ ?_
                  split_ifs
                  · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hW
                    rw [Finset.prod_eq_zero hs (by simp [starVec_faceW2Edge]), mul_zero, zero_mul]
                  · rfl
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hface_star, hface_star, hS_ev] at hev
              have hB_ev : (∑ M : Finset (Fin 4), if M.card = 2 then CB ∅ M * ∏ m ∈ M, (c * starSign q₁ q₂ m * v m) else 0) =
                  b2Eval p₁' p₂' (fun m ↦ c * starSign q₁ q₂ m * v m) := by
                rw [← q2Eval_of_topB_span hCB33]
                have hM2 : (Finset.univ : Finset (Finset (Fin 4))).filter (fun M ↦ M.card = 2) =
                    ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) := by decide
                rw [← Finset.sum_filter, hM2]
                let LM : List (Finset (Fin 4)) := [{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}]
                have hnd : LM.Nodup := by decide
                have hto : ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) =
                    LM.toFinset := by decide
                rw [hto, List.sum_toFinset _ hnd]
                simp [LM, q2Eval, mul_assoc]; ring
              have hQ_ev : (∑ M : Finset (Fin 4), if M.card = 3 then
                  zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) ∅ M *
                    ∏ m ∈ M, (c * starSign q₁ q₂ m * v m) else 0) =
                  q3Eval (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) ∅ {0, 1, 2})
                         (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) ∅ {0, 1, 3})
                         (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) ∅ {0, 2, 3})
                         (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) ∅ {1, 2, 3})
                    (fun m ↦ c * starSign q₁ q₂ m * v m) := by
                have hM3 : (Finset.univ : Finset (Finset (Fin 4))).filter (fun M ↦ M.card = 3) =
                    ({({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Finset (Finset (Fin 4))) := by decide
                rw [← Finset.sum_filter, hM3]
                let LM : List (Finset (Fin 4)) := [{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}]
                have hnd : LM.Nodup := by decide
                have hto : ({({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Finset (Finset (Fin 4))) =
                    LM.toFinset := by decide
                rw [hto, List.sum_toFinset _ hnd]
                simp [LM, q3Eval, mul_assoc]; ring
              rw [hB_ev, hQ_ev] at hev; linear_combination hev
            obtain ⟨ht0, ht1, ht2, ht3⟩ := paDvd_multiaffine_Q333_kill hp'
              (sgn := fun m ↦ c * starSign q₁ q₂ m) (fun m ↦ mul_ne_zero hc (starSign_ne_zero q₁ q₂ m))
              (γ := fun m ↦ S4.coeff (Finsupp.single m 1)) hQ3_eq
            exact hkill_Q μ (fun m ↦ hQv3 ∅ {m} (by simp)) (fun M hM ↦ hQv3 ∅ M (by rw [Finset.card_empty, zero_add]; omega)) fun M hM ↦ by
              have hMc : M = {0, 1, 2} ∨ M = {0, 1, 3} ∨ M = {0, 2, 3} ∨ M = {1, 2, 3} := by revert M hM; decide
              rcases hMc with rfl | rfl | rfl | rfl <;> assumption
          · -- `¬(G₂(CB; k₀) ∣ G₂(CA; k₀))`: direct `d = 2, μ = 0`!
            refine hpack 0 2 (by decide) hAv2 ?_
            simpa only [map_zero, zero_mul, sub_zero] using hdvd2
  -- Step 3: Pick any `x₀` with `eval x₀ G ≠ 0` to kill all 4 middle pairs IMMEDIATELY,
  -- and on `(0, 1)` or `(2, 3)` split `{G ≠ 0}` by `cb02Poly` into `IsPRedNorm` vs `IsPRedRemNorm`!
  have hex0 : ∃ x₀ : Fin 4 → K, eval x₀ G ≠ 0 := by
    by_contra hall; push Not at hall
    exact hG (MvPolynomial.funext fun x ↦ by rw [map_zero]; exact hall x)
  obtain ⟨x₀, hx₀⟩ := hex0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hdich0, _, _, _⟩ := hpoint x₀ hx₀
  have hpair01_23 : (q₁ = 0 ∧ q₂ = 1) ∨ (q₁ = 2 ∧ q₂ = 3) := by
    rcases hdich0 with (⟨h01, _⟩ | ⟨h23, _⟩) | (⟨h01, _⟩ | ⟨h23, _⟩)
    · exact Or.inl h01
    · exact Or.inr h23
    · exact Or.inl h01
    · exact Or.inr h23
  -- Polynomial representing `CB {0} {2}` (on `(0, 1)`) or `CB {0} {0}` (on `(2, 3)`):
  -- distinguishes `IsPRedNorm` (`≠ 0`) from `IsPRedRemNorm` (`= 0`)!
  rcases hpair01_23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let cb02 : MvPolynomial (Fin 4) K :=
      MvPolynomial.rename (fun i : Fin 4 ↦ if i = 0 then 1 else if i = 1 then 2 else 3)
        (MvPolynomial.aeval (fun i : Fin 4 ↦ if i = 3 then (0 : MvPolynomial (Fin 4) K) else X i)
          (derivTaylor1BPoly P (lagW2 0) 2))
    have hcb02_ev (x : Fin 4 → K) : eval x cb02 = zeroTopCoeff P (x 1) (x 2) (x 3) {0} {2} := by
      dsimp only [cb02]
      rw [MvPolynomial.eval_rename, eval_aeval_eq, ← eval_derivTaylor1BPoly_w2_zero hMA 0 2 (x 1) (x 2) (x 3)]
      exact congrArg (fun f ↦ eval f (derivTaylor1BPoly P (lagW2 0) 2)) (by funext i; fin_cases i <;> simp)
    by_cases hcb0 : cb02 = 0
    · -- Everywhere on `{G ≠ 0}`, `CB {0} {2} = 0` ⇒ MUST be `IsPRedRemNorm 0 1`!
      refine pa_dvd_B2_no_P_red_rem_01 hMA hcross hL G hG fun x hxG ↦ ?_
      obtain ⟨c, lam, μ, d, hc, hlam, hd1, hfac, hCB_van, hCB33, hdich, hCQ_van, hQ_cross, hndvd⟩ := hpoint x hxG
      have hRem : IsPRedRemNorm 0 1 (normCB (zeroTopCoeff P (x 1) (x 2) (x 3)) lam c) := by
        rcases hdich with hPR | hRem
        · exfalso
          rcases hPR with ⟨_, hN2, _⟩ | ⟨⟨h02, _⟩, _⟩
          · have h0 : zeroTopCoeff P (x 1) (x 2) (x 3) {0} {2} = 0 := by rw [← hcb02_ev, hcb0, map_zero]
            have h1 := hN2 0
            simp only [normCB, Finset.card_singleton, show (2 : ℕ) - 1 = 1 by decide, pow_one, h0, zero_div, ↓reduceIte] at h1
            exact zero_ne_one h1
          · exact absurd h02 (by decide)
        · exact hRem
      exact ⟨c, lam, μ, d, hc, hlam, hd1, hB_span (x 0) (x 1) (x 2), (hopen x hxG).1, hfac, hCB_van, hCB33, hRem,
        hCQ_van, hQ_cross, hndvd⟩
    · -- On `{G * cb02 ≠ 0}`, `CB {0} {2} ≠ 0` ⇒ MUST be `IsPRedNorm 0 1`!
      refine pa_dvd_B2_no_P_red_01 hMA hcross hL (G * cb02) (mul_ne_zero hG hcb0) fun x hx ↦ ?_
      rw [map_mul] at hx
      have hxG := left_ne_zero_of_mul hx
      have hxc := right_ne_zero_of_mul hx
      obtain ⟨c, lam, μ, d, hc, hlam, hd1, hfac, hCB_van, hCB33, hdich, hCQ_van, hQ_cross, hndvd⟩ := hpoint x hxG
      have hPR : IsPRedNorm 0 1 (normCB (zeroTopCoeff P (x 1) (x 2) (x 3)) lam c) := by
        rcases hdich with hPR | hRem
        · exact hPR
        · exfalso
          rcases hRem with ⟨_, hN2, _⟩ | ⟨⟨h02, _⟩, _⟩
          · have h1 := hN2 0
            simp only [normCB, Finset.card_singleton, show (2 : ℕ) - 1 = 1 by decide, pow_one,
              show (0 : Fin 6) ≠ 1 by decide, show (0 : Fin 6) ≠ 3 by decide, ↓reduceIte] at h1
            have h0 : zeroTopCoeff P (x 1) (x 2) (x 3) {0} {2} = 0 :=
              (div_eq_zero_iff.mp h1).resolve_right (mul_ne_zero hlam hc)
            exact hxc (by rw [hcb02_ev]; exact h0)
          · exact absurd h02 (by decide)
      exact ⟨c, lam, μ, d, hc, hlam, hd1, hB_span (x 0) (x 1) (x 2), (hopen x hxG).1, hfac, hCB_van, hCB33, hPR,
        hCQ_van, hQ_cross, hndvd⟩
  · -- `(2, 3)`: use `CB {0} {0}` (`= -lam * c` on `IsPRedNorm 2 3`, `= 0` on `IsPRedRemNorm 2 3`)!
    let cb00 : MvPolynomial (Fin 4) K :=
      MvPolynomial.rename (fun i : Fin 4 ↦ if i = 0 then 1 else if i = 1 then 2 else 3)
        (MvPolynomial.aeval (fun i : Fin 4 ↦ if i = 3 then (0 : MvPolynomial (Fin 4) K) else X i)
          (derivTaylor1BPoly P (lagW2 0) 0))
    have hcb00_ev (x : Fin 4 → K) : eval x cb00 = zeroTopCoeff P (x 1) (x 2) (x 3) {0} {0} := by
      dsimp only [cb00]
      rw [MvPolynomial.eval_rename, eval_aeval_eq, ← eval_derivTaylor1BPoly_w2_zero hMA 0 0 (x 1) (x 2) (x 3)]
      exact congrArg (fun f ↦ eval f (derivTaylor1BPoly P (lagW2 0) 0)) (by funext i; fin_cases i <;> simp)
    by_cases hcb0 : cb00 = 0
    · refine pa_dvd_B2_no_P_red_rem_23 hMA hcross hL G hG fun x hxG ↦ ?_
      obtain ⟨c, lam, μ, d, hc, hlam, hd1, hfac, hCB_van, hCB33, hdich, hCQ_van, hQ_cross, hndvd⟩ := hpoint x hxG
      have hRem : IsPRedRemNorm 2 3 (normCB (zeroTopCoeff P (x 1) (x 2) (x 3)) lam c) := by
        rcases hdich with hPR | hRem
        · exfalso
          rcases hPR with ⟨⟨h20, _⟩, _⟩ | ⟨_, hN0, _⟩
          · exact absurd h20 (by decide)
          · have h0 : zeroTopCoeff P (x 1) (x 2) (x 3) {0} {0} = 0 := by rw [← hcb00_ev, hcb0, map_zero]
            have h1 := hN0 0
            simp only [normCB, Finset.card_singleton, show (2 : ℕ) - 1 = 1 by decide, pow_one, h0, zero_div, ↓reduceIte] at h1
            exact one_ne_zero (neg_eq_zero.mp h1.symm)
        · exact hRem
      exact ⟨c, lam, μ, d, hc, hlam, hd1, hB_span (x 0) (x 1) (x 2), (hopen x hxG).1, hfac, hCB_van, hCB33, hRem,
        hCQ_van, hQ_cross, hndvd⟩
    · refine pa_dvd_B2_no_P_red_23 hMA hcross hL (G * cb00) (mul_ne_zero hG hcb0) fun x hx ↦ ?_
      rw [map_mul] at hx
      have hxG := left_ne_zero_of_mul hx
      have hxc := right_ne_zero_of_mul hx
      obtain ⟨c, lam, μ, d, hc, hlam, hd1, hfac, hCB_van, hCB33, hdich, hCQ_van, hQ_cross, hndvd⟩ := hpoint x hxG
      have hPR : IsPRedNorm 2 3 (normCB (zeroTopCoeff P (x 1) (x 2) (x 3)) lam c) := by
        rcases hdich with hPR | hRem
        · exact hPR
        · exfalso
          rcases hRem with ⟨⟨h20, _⟩, _⟩ | ⟨_, hN0, _⟩
          · exact absurd h20 (by decide)
          · have h1 := hN0 0
            simp only [normCB, Finset.card_singleton, show (2 : ℕ) - 1 = 1 by decide, pow_one,
              show (0 : Fin 6) ≠ 3 by decide, show (0 : Fin 6) ≠ 4 by decide, ↓reduceIte] at h1
            have h0 : zeroTopCoeff P (x 1) (x 2) (x 3) {0} {0} = 0 :=
              (div_eq_zero_iff.mp h1).resolve_right (mul_ne_zero hlam hc)
            exact hxc (by rw [hcb00_ev]; exact h0)
      exact ⟨c, lam, μ, d, hc, hlam, hd1, hB_span (x 0) (x 1) (x 2), (hopen x hxG).1, hfac, hCB_van, hCB33, hPR,
        hCQ_van, hQ_cross, hndvd⟩

/-- **Unconditional Stratum 4 (`(1, 2)` Asymmetric Zero) Exclusion (`not_zero_regime`)**:
NO multiaffine polynomial `P : MvPolynomial (Vertex 4) K` of arbitrary degree `d ≤ 16` over a
characteristic-zero field `K` satisfying `∀ i j, crossPoly4 (polyFn P) i j = 0` and `layerPoly P = 0`
can lie in Stratum `(1, 2)` (`diagTaylor1Vec(topB) ≡ 0`, `topB ≢ 0`, `diagTaylor1Vec(topA) ≢ 0`)! -/
theorem not_zero_regime [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hL : layerPoly P = 0)
    (hB1 : ∀ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m = 0)
    (hB0 : ∃ x₀ x₁ x₂ : K, topB P x₀ x₁ x₂ ≠ 0)
    (hA1 : ∃ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m ≠ 0) :
    False := by
  classical
  have hB_span (y₀ y₁ y₂ : K) : topB P y₀ y₁ y₂ =
      MvPolynomial.C ((topB P y₀ y₁ y₂).coeff (sqExp4 {0, 2})) * b1Poly +
      MvPolynomial.C ((topB P y₀ y₁ y₂).coeff (sqExp4 {0, 1})) * b2Poly :=
    eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topB hMA y₀ y₁ y₂)
      (eval_diag_topB_eq_zero hMA hL y₀ y₁ y₂) (fun t m ↦ hB1 y₀ y₁ y₂ t m)
  -- Build a single nonzero polynomial `G : MvPolynomial (Fin 4) K` encoding ALL generic nondegeneracies!
  -- 1. `aPoly P m₀ ≠ 0` for some `m₀ : Fin 4` (from `hA1`):
  obtain ⟨x₀A, x₁A, x₂A, x₃A, m₀, hm₀⟩ := hA1
  have ha_poly_ne : aPoly P m₀ ≠ 0 := fun h0 ↦ by
    have hev := eval_aPoly hMA m₀ ![x₀A, x₁A, x₂A, x₃A]
    rw [h0, map_zero] at hev
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hev
    exact hm₀ hev.symm
  -- 2. `aUpPoly ≠ 0`: fix `x₄ = x₃A` so `eval x aUpPoly = diagTaylor1Vec x₃A (topA P (x 1) (x 2) (x 3)) m₀`!
  let aUpPoly : MvPolynomial (Fin 4) K :=
    MvPolynomial.rename (fun i : Fin 4 ↦ if i = 0 then 1 else if i = 1 then 2 else 3)
      (MvPolynomial.aeval (fun i : Fin 4 ↦ if i = 3 then MvPolynomial.C x₃A else X i) (aPoly P m₀))
  have haUp_ev (x : Fin 4 → K) : eval x aUpPoly = diagTaylor1Vec x₃A (topA P (x 1) (x 2) (x 3)) m₀ := by
    dsimp only [aUpPoly]
    rw [MvPolynomial.eval_rename, eval_aeval_eq, eval_aPoly hMA]
    simp [Function.comp_apply]
  have haUp_ne : aUpPoly ≠ 0 := fun h0 ↦ by
    have h := congrArg (MvPolynomial.eval ![0, x₀A, x₁A, x₂A]) h0
    rw [haUp_ev, map_zero] at h; exact hm₀ h
  -- 3. `pBase ≠ 0` and `pBase' ≠ 0` (from `hB0`):
  obtain ⟨x₀B, x₁B, x₂B, hBne⟩ := hB0
  have hp_poly_ne : topBCoeffPoly P {0, 2} ≠ 0 ∨ topBCoeffPoly P {0, 1} ≠ 0 := by
    by_contra hall; push Not at hall
    apply hBne; rw [hB_span x₀B x₁B x₂B]
    have h1 : (topB P x₀B x₁B x₂B).coeff (sqExp4 {0, 2}) = 0 := by
      have hev := eval_topBCoeffPoly hMA {0, 2} ![x₀B, x₁B, x₂B, 0]
      rw [hall.1, map_zero] at hev
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hev.symm
    have h2 : (topB P x₀B x₁B x₂B).coeff (sqExp4 {0, 1}) = 0 := by
      have hev := eval_topBCoeffPoly hMA {0, 1} ![x₀B, x₁B, x₂B, 0]
      rw [hall.2, map_zero] at hev
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hev.symm
    rw [h1, h2, map_zero, zero_mul, zero_mul, add_zero]
  let pBase : MvPolynomial (Fin 4) K :=
    if topBCoeffPoly P {0, 2} ≠ 0 then topBCoeffPoly P {0, 2} else topBCoeffPoly P {0, 1}
  let pBase' : MvPolynomial (Fin 4) K :=
    if topBCoeffPoly P {0, 2} ≠ 0 then topB'CoeffPoly P {0, 2} else topB'CoeffPoly P {0, 1}
  have hpBase_ne : pBase ≠ 0 := by
    dsimp only [pBase]; split_ifs with h1
    · exact h1
    · exact hp_poly_ne.resolve_left h1
  have hpBase'_ne : pBase' ≠ 0 := by
    dsimp only [pBase']; split_ifs with h1
    · intro h0; exact h1 ((topB'_lincomb_eq_zero_iff hMA (1 : K) 0).mpr (by simpa using h0) |> fun h ↦ by simpa using h)
    · have h2 := hp_poly_ne.resolve_left h1
      intro h0; exact h2 ((topB'_lincomb_eq_zero_iff hMA (0 : K) 1).mpr (by simpa using h0) |> fun h ↦ by simpa using h)
  -- 4. `R4_trans` guard factors: include `topB'CoeffPoly P {0, 1}` if `topBCoeffPoly P {0, 1} ≠ 0`,
  --    and `topB'CoeffPoly P {0, 2} + topB'CoeffPoly P {0, 1}` if `topBCoeffPoly P {0, 2} + topBCoeffPoly P {0, 1} ≠ 0`!
  let gR2 : MvPolynomial (Fin 4) K := if topBCoeffPoly P {0, 1} = 0 then 1 else topB'CoeffPoly P {0, 1}
  let gR12 : MvPolynomial (Fin 4) K :=
    if topBCoeffPoly P {0, 2} + topBCoeffPoly P {0, 1} = 0 then 1 else topB'CoeffPoly P {0, 2} + topB'CoeffPoly P {0, 1}
  have hgR2_ne : gR2 ≠ 0 := by
    dsimp only [gR2]; split_ifs with h0
    · exact one_ne_zero
    · intro h'; exact h0 (by simpa using (topB'_lincomb_eq_zero_iff hMA (0 : K) 1).mpr (by simpa using h'))
  have hgR12_ne : gR12 ≠ 0 := by
    dsimp only [gR12]; split_ifs with h0
    · exact one_ne_zero
    · intro h'; exact h0 (by simpa using (topB'_lincomb_eq_zero_iff hMA (1 : K) 1).mpr (by simpa using h'))
  let G : MvPolynomial (Fin 4) K := aPoly P m₀ * aUpPoly * pBase * pBase' * gR2 * gR12
  have hG : G ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha_poly_ne haUp_ne) hpBase_ne) hpBase'_ne) hgR2_ne) hgR12_ne
  -- Helper: unpack `eval x G ≠ 0`:
  have hunpack (x : Fin 4 → K) (hxG : eval x G ≠ 0) :
      (∃ m : Fin 4, diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) m ≠ 0) ∧
      ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2}) ≠ 0 ∨ (topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1}) ≠ 0) ∧
      ((topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2}) ≠ 0 ∨ (topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 1}) ≠ 0) ∧
      (∃ x₄ m, diagTaylor1Vec x₄ (topA P (x 1) (x 2) (x 3)) m ≠ 0) ∧
      (∀ cfg : Fin 3,
        R4Active cfg ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2})) ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1})) →
        R4Active cfg ((topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2})) ((topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 1}))) := by
    simp only [G, map_mul] at hxG
    have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hxG))))
    have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hxG))))
    have h3 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hxG)))
    have h4 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hxG))
    have h5 := right_ne_zero_of_mul (left_ne_zero_of_mul hxG)
    have h6 := right_ne_zero_of_mul hxG
    refine ⟨⟨m₀, by rw [← eval_aPoly hMA]; exact h1⟩, ?_, ?_, ⟨x₃A, m₀, by rw [← haUp_ev]; exact h2⟩, ?_⟩
    · dsimp only [pBase] at h3; split_ifs at h3
      · left; rwa [← eval_topBCoeffPoly hMA]
      · right; rwa [← eval_topBCoeffPoly hMA]
    · dsimp only [pBase'] at h4; split_ifs at h4
      · left; rwa [← eval_topB'CoeffPoly hMA]
      · right; rwa [← eval_topB'CoeffPoly hMA]
    · intro cfg hcfg
      fin_cases cfg
      · change (topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1}) ≠ 0 at hcfg
        change (topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 1}) ≠ 0
        have hne : topBCoeffPoly P {0, 1} ≠ 0 := fun h0 ↦ hcfg (by rw [← eval_topBCoeffPoly hMA, h0, map_zero])
        dsimp only [gR2] at h5; rw [ite_eq_right hne, eval_topB'CoeffPoly hMA] at h5; exact h5
      · change (topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2}) + (topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1}) ≠ 0 at hcfg
        change (topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 2}) + (topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 1}) ≠ 0
        have hne : topBCoeffPoly P {0, 2} + topBCoeffPoly P {0, 1} ≠ 0 := fun h0 ↦
          hcfg (by have := congrArg (MvPolynomial.eval x) h0; simpa [eval_topBCoeffPoly hMA] using this)
        dsimp only [gR12] at h6; rw [ite_eq_right hne, map_add, eval_topB'CoeffPoly hMA, eval_topB'CoeffPoly hMA] at h6; exact h6
      · change (topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1}) ≠ 0 at hcfg
        change (topB P (x 1) (x 2) (x 3)).coeff (sqExp4 {0, 1}) ≠ 0
        have hne : topBCoeffPoly P {0, 1} ≠ 0 := fun h0 ↦ hcfg (by rw [← eval_topBCoeffPoly hMA, h0, map_zero])
        dsimp only [gR2] at h5; rw [ite_eq_right hne, eval_topB'CoeffPoly hMA] at h5; exact h5
  -- Split into Branch 1 (`∃ x ∈ {G ≠ 0}` with `pa ∤ qb`) vs Branch 2 (`∀ x ∈ {G ≠ 0}`, `pa ∣ qb`)!
  by_cases hB1_pt : ∃ x : Fin 4 → K, eval x G ≠ 0 ∧
      ∀ q : Fin 4, IsActiveSlot (diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)))
        ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2})) ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1})) q
  · obtain ⟨x, hxG, hact⟩ := hB1_pt
    obtain ⟨ha_ne, _, hp', hA_up_ne, hR4_tr⟩ := hunpack x hxG
    exact branch1_zero_regime_false hMA hcross hL hB1 ha_ne hact hp' hR4_tr hA_up_ne
  · push Not at hB1_pt
    exact branch2_zero_regime_false hMA hcross hL hB1 G hG fun x hxG ↦ by
      obtain ⟨ha_ne, hp, hp', hA_up_ne, _⟩ := hunpack x hxG
      exact ⟨ha_ne, hp, hp', hA_up_ne, fun hall ↦ let ⟨q, hq⟩ := hB1_pt x hxG; hq (hall q)⟩

end ZeroRegimeExclusion

/-! ## Section 4: Inversion-Dual Exclusion of Stratum 3 (`not_pole_regime`) -/

section PoleRegimeExclusion

variable {K : Type*} [Field K]

private theorem homog4_slope4_of_scaled {Q : (Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    (n d f : Vertex 4 → K) (hnT : n top4V = 1) (hdT : d top4V = 0)
    (hnd : ∀ v : Vertex 4, v ≠ top4V → n v = d v * f v) :
    homog4 Q n d = (∏ v ∈ Finset.univ.erase top4V, d v) * slope4 Q (Function.update f top4V 0) := by
  have hsplit : homog4 Q n d =
      homog4 Q (Function.update n top4V 1) (Function.update d top4V 1) -
      homog4 Q (Function.update n top4V 0) (Function.update d top4V 1) := by
    unfold homog4
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← mul_sub]; congr 1
    by_cases hT : top4V ∈ S
    · have hTc : top4V ∉ Sᶜ := by simp [hT]
      have h1 : (∏ v ∈ S, Function.update n top4V 0 v) = 0 := Finset.prod_eq_zero hT (by simp)
      rw [h1, zero_mul, sub_zero]
      have hp1 : (∏ v ∈ S, n v) = ∏ v ∈ S, Function.update n top4V 1 v :=
        Finset.prod_congr rfl fun v _ ↦ by
          by_cases hv : v = top4V
          · subst hv; simp [hnT]
          · simp [hv]
      have hp2 : (∏ v ∈ Sᶜ, (d v - n v)) = ∏ v ∈ Sᶜ, (Function.update d top4V 1 v - Function.update n top4V 1 v) :=
        Finset.prod_congr rfl fun v hv ↦ by
          have hvt : v ≠ top4V := fun h ↦ hTc (h ▸ hv); simp [hvt]
      rw [hp1, hp2]
    · have hTc : top4V ∈ Sᶜ := by simp [hT]
      have h2 : (∏ v ∈ Sᶜ, (Function.update d top4V 1 v - Function.update n top4V 1 v)) = 0 :=
        Finset.prod_eq_zero hTc (by simp)
      rw [h2, mul_zero, zero_sub]
      rw [← Finset.mul_prod_erase Sᶜ (fun v ↦ d v - n v) hTc,
          ← Finset.mul_prod_erase Sᶜ (fun v ↦ Function.update d top4V 1 v - Function.update n top4V 0 v) hTc]
      simp only [hdT, hnT, Function.update_self, zero_sub, sub_zero]
      have hp1 : (∏ v ∈ S, n v) = ∏ v ∈ S, Function.update n top4V 0 v :=
        Finset.prod_congr rfl fun v hv ↦ by
          have hvt : v ≠ top4V := fun h ↦ hT (h ▸ hv); simp [hvt]
      have hp2 : (∏ v ∈ Sᶜ.erase top4V, (d v - n v)) =
          ∏ v ∈ Sᶜ.erase top4V, (Function.update d top4V 1 v - Function.update n top4V 0 v) :=
        Finset.prod_congr rfl fun v hv ↦ by
          have hvt : v ≠ top4V := (Finset.mem_erase.mp hv).1; simp [hvt]
      rw [hp1, hp2]; ring
  rw [hsplit]
  have hsc1 := homog4_scaled hQ (n := Function.update n top4V 1) (d := Function.update d top4V 1)
    (f := Function.update f top4V 1) (fun v ↦ by
      by_cases hv : v = top4V
      · subst hv; simp
      · simp [hv, hnd v hv])
  have hsc0 := homog4_scaled hQ (n := Function.update n top4V 0) (d := Function.update d top4V 1)
    (f := Function.update f top4V 0) (fun v ↦ by
      by_cases hv : v = top4V
      · subst hv; simp
      · simp [hv, hnd v hv])
  rw [hsc1, hsc0]
  have hpd : (∏ v : Vertex 4, Function.update d top4V 1 v) = ∏ v ∈ Finset.univ.erase top4V, d v := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ top4V), Function.update_self, one_mul]
    exact Finset.prod_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1]
  rw [hpd, ← mul_sub]
  unfold slope4; simp only [Function.update_idem]

/-- General `(i, j)` version of `crossPoly4_invertPoly_eq_zero`: if `∀ i j, crossPoly4 (polyFn P) i j = 0`,
`∀ j, lowerA4 (polyFn P) j ≠ 0`, and `∀ j, lowerB4 (polyFn P) j ≠ 0`, then
`∀ i j, crossPoly4 (polyFn (invertPoly P)) i j = 0`! -/
theorem crossPoly4_invertPoly_eq_zero_all [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P)
    (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hA_ne : ∀ j : Fin 5, lowerA4 (polyFn P) j ≠ 0)
    (hB_ne : ∀ j : Fin 5, lowerB4 (polyFn P) j ≠ 0)
    (i j : Fin 5) :
    crossPoly4 (polyFn (invertPoly P)) i j = 0 := by
  classical
  set Q := polyFn P
  set Qi := polyFn (invertPoly P)
  have hQ := multiAffine4_polyFn hMA
  have hQi := multiAffine4_polyFn (isMultiAffine_invertPoly P)
  have hAi_ne : ∀ k : Fin 5, lowerA4 Qi k ≠ 0 := by
    intro k h0; apply hB_ne k
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := ∏ w : InitialVertex 4, (X w : MvPolynomial (InitialVertex 4) K))
      (Finset.prod_ne_zero_iff.mpr fun w _ ↦ X_ne_zero w) fun b hb ↦ ?_
    rw [map_prod, Finset.prod_ne_zero_iff] at hb
    have hbne : ∀ w, b w ≠ 0 := fun w ↦ by simpa using hb w (Finset.mem_univ w)
    let a : InitialData 4 K := fun w ↦ (b w)⁻¹
    have hane : ∀ w, a w ≠ 0 := fun w ↦ inv_ne_zero (hbne w)
    have hinv_a : (fun w ↦ (a w)⁻¹) = b := funext fun w ↦ inv_inv (b w)
    have hev := eval_lowerA4_invertPoly hMA a hane k
    rw [h0, map_zero, hinv_a] at hev
    have hprod_ne : (∏ v ∈ Finset.univ.erase top4V, lower4 a k v) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v hv ↦ by
        have hlt := lower4_of_ne_top k (Finset.mem_erase.mp hv).1
        simp only [lower4, ext0, hlt, dite_true]; exact hane _
    exact (mul_eq_zero.mp hev.symm).resolve_left hprod_ne
  have hBi_ne : ∀ k : Fin 5, lowerB4 Qi k ≠ 0 := by
    intro k h0; apply hA_ne k
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := ∏ w : InitialVertex 4, (X w : MvPolynomial (InitialVertex 4) K))
      (Finset.prod_ne_zero_iff.mpr fun w _ ↦ X_ne_zero w) fun b hb ↦ ?_
    rw [map_prod, Finset.prod_ne_zero_iff] at hb
    have hbne : ∀ w, b w ≠ 0 := fun w ↦ by simpa using hb w (Finset.mem_univ w)
    let a : InitialData 4 K := fun w ↦ (b w)⁻¹
    have hane : ∀ w, a w ≠ 0 := fun w ↦ inv_ne_zero (hbne w)
    have hinv_a : (fun w ↦ (a w)⁻¹) = b := funext fun w ↦ inv_inv (b w)
    have hev := eval_lowerB4_invertPoly hMA a hane k
    rw [h0, map_zero, hinv_a] at hev
    have hprod_ne : (∏ v ∈ Finset.univ.erase top4V, lower4 a k v) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v hv ↦ by
        have hlt := lower4_of_ne_top k (Finset.mem_erase.mp hv).1
        simp only [lower4, ext0, hlt, dite_true]; exact hane _
    exact (mul_eq_zero.mp hev.symm).resolve_left hprod_ne
  let guard : MvPolynomial (InitialVertex 4) K :=
    (∏ w : InitialVertex 4, X w) * (∏ k : Fin 5, lowerA4 Qi k) * (∏ k : Fin 5, lowerB4 Qi k)
  have hguard_ne : guard ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun w _ ↦ X_ne_zero w)
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hAi_ne k))
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hBi_ne k)
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hguard_ne fun a ha ↦ ?_
  simp only [guard, map_mul, map_prod, eval_X] at ha
  have ha_w : ∀ w, a w ≠ 0 := fun w ↦
    Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul ha)) w (Finset.mem_univ w)
  have ha_Ai : ∀ k, eval a (lowerA4 Qi k) ≠ 0 := fun k ↦
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul ha)) k (Finset.mem_univ k)
  have ha_Bi : ∀ k, eval a (lowerB4 Qi k) ≠ 0 := fun k ↦
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha) k (Finset.mem_univ k)
  let ainv : InitialData 4 K := fun w ↦ (a w)⁻¹
  have ha_A : ∀ k, eval ainv (lowerA4 Q k) ≠ 0 := fun k h0 ↦
    ha_Bi k (by rw [eval_lowerB4_invertPoly hMA a ha_w k]; exact mul_eq_zero_of_right _ h0)
  have ha_B : ∀ k, eval ainv (lowerB4 Q k) ≠ 0 := fun k h0 ↦
    ha_Ai k (by rw [eval_lowerA4_invertPoly hMA a ha_w k]; exact mul_eq_zero_of_right _ h0)
  let zi : Fin 5 → K := fun k ↦ -eval a (lowerB4 Qi k) / eval a (lowerA4 Qi k)
  let zo : Fin 5 → K := fun k ↦ -eval ainv (lowerB4 Q k) / eval ainv (lowerA4 Q k)
  have hzi_eq_inv (k : Fin 5) : zi k = (zo k)⁻¹ := by
    dsimp only [zi, zo]
    rw [eval_lowerB4_invertPoly hMA a ha_w k, eval_lowerA4_invertPoly hMA a ha_w k]
    have hPk : (∏ v ∈ Finset.univ.erase top4V, lower4 a k v) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v hv ↦ by
        have hlt := lower4_of_ne_top k (Finset.mem_erase.mp hv).1
        simp only [lower4, ext0, hlt, dite_true]; exact ha_w _
    change -((∏ v ∈ Finset.univ.erase top4V, lower4 a k v) * eval ainv (lowerA4 Q k)) /
        ((∏ v ∈ Finset.univ.erase top4V, lower4 a k v) * eval ainv (lowerB4 Q k)) =
      (-eval ainv (lowerB4 Q k) / eval ainv (lowerA4 Q k))⁻¹
    field_simp [hPk, ha_A k, ha_B k]
  have hzi_ne (k : Fin 5) : zi k ≠ 0 := div_ne_zero (neg_ne_zero.mpr (ha_Bi k)) (ha_Ai k)
  let gi (k : Fin 5) (v : Vertex 4) : K :=
    if hw : Cube.weight (Fin.insertNth k true v) < 4 then a ⟨Fin.insertNth k true v, hw⟩
    else if Cube.weight (Fin.insertNth k true v) = 4 then zi (missCoord (Fin.insertNth k true v))
    else 0
  let go (k : Fin 5) (v : Vertex 4) : K :=
    if hw : Cube.weight (Fin.insertNth k true v) < 4 then ainv ⟨Fin.insertNth k true v, hw⟩
    else if Cube.weight (Fin.insertNth k true v) = 4 then zo (missCoord (Fin.insertNth k true v))
    else 0
  have hgi_ne (k : Fin 5) (v : Vertex 4) (hv : v ≠ top4V) : gi k v ≠ 0 := by
    dsimp only [gi]; rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
    · simp only [hw3, ↓reduceDIte]; exact ha_w _
    · simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte]; exact hzi_ne _
    · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv
  have hgo_0 (k : Fin 5) : Function.update (go k) top4V 0 = go k := by
    funext v; by_cases hv : v = top4V
    · subst hv; have h5 : Cube.weight (Fin.insertNth k true top4V) = 5 := by revert k; decide
      simp [go, h5]
    · exact Function.update_of_ne hv _ _
  have hgi_0 (k : Fin 5) : Function.update (gi k) top4V 0 = gi k := by
    funext v; by_cases hv : v = top4V
    · subst hv; have h5 : Cube.weight (Fin.insertNth k true top4V) = 5 := by revert k; decide
      simp [gi, h5]
    · exact Function.update_of_ne hv _ _
  have hgi_inv (k : Fin 5) : (fun v ↦ if v = top4V then (0 : K) else (gi k v)⁻¹) = go k := by
    funext v; by_cases hv : v = top4V
    · subst hv; have h5 : Cube.weight (Fin.insertNth k true top4V) = 5 := by revert k; decide
      simp [go, h5]
    · simp only [hv, ↓reduceIte, gi, go]
      rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
      · simp only [hw3, ↓reduceDIte, ainv]
      · simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, hzi_eq_inv, inv_inv]
      · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv
  let di (k : Fin 5) (v : Vertex 4) : K := eval a (upperD4 Qi 1 k v)
  let do_ (k : Fin 5) (v : Vertex 4) : K := eval ainv (upperD4 Q 1 k v)
  have hdo_ne (k : Fin 5) : (∏ v ∈ Finset.univ.erase top4V, do_ k v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv ↦ by
      dsimp only [do_, upperD4]
      rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
      · simp only [hw3, ↓reduceIte, map_one, ne_eq, one_ne_zero, not_false_eq_true]
      · simp only [hw4, lt_irrefl, ↓reduceIte]; exact ha_A _
      · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 (Finset.mem_erase.mp hv).1
  have htop5 (k : Fin 5) : Cube.weight (Fin.insertNth k true top4V) = 5 := by revert k; decide
  have hubi (k : Fin 5) : eval a (upperB4 Qi k) = (∏ v ∈ Finset.univ.erase top4V, di k v) * Qi (gi k) := by
    rw [upperB4, eval_homog4]
    have hsc := homog4_scaled hQi (n := fun v ↦ eval a (upperN4 Qi 0 k v)) (d := di k) (f := gi k) (fun v ↦ by
      by_cases hv : v = top4V
      · subst hv; simp [di, upperN4, upperD4, gi, htop5 k]
      · dsimp only [di, upperN4, upperD4, gi]
        rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
        · simp only [hw3, ↓reduceDIte, ↓reduceIte, eval_X, map_one, one_mul]
        · simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, map_neg]; exact (mul_div_cancel₀ _ (ha_Ai _)).symm
        · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv)
    rw [hsc, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ top4V)]
    have hdt : di k top4V = 1 := by simp [di, upperD4, htop5 k]
    rw [hdt, one_mul]
  have huai (k : Fin 5) : eval a (upperA4 Qi k) = (∏ v ∈ Finset.univ.erase top4V, di k v) * slope4 Qi (gi k) := by
    rw [upperA4, eval_homog4]
    have hsc := homog4_slope4_of_scaled hQi (n := fun v ↦ eval a (upperN4 Qi 1 k v))
      (d := fun v ↦ eval a (upperD4 Qi 0 k v)) (f := gi k)
      (by simp [upperN4, htop5 k]) (by simp [upperD4, htop5 k]) (fun v hv ↦ by
        dsimp only [upperN4, upperD4, gi]
        rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
        · simp only [hw3, ↓reduceDIte, ↓reduceIte, eval_X, map_one, one_mul]
        · simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, map_neg]; exact (mul_div_cancel₀ _ (ha_Ai _)).symm
        · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv)
    rw [hsc, hgi_0 k]
    congr 1; refine Finset.prod_congr rfl fun v hv ↦ by
      have hv' := (Finset.mem_erase.mp hv).1
      dsimp only [di, upperD4]
      rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
      · simp [hw3]
      · simp [hw4]
      · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv'
  have hubo (k : Fin 5) : eval ainv (upperB4 Q k) = (∏ v ∈ Finset.univ.erase top4V, do_ k v) * Q (go k) := by
    rw [upperB4, eval_homog4]
    have hsc := homog4_scaled hQ (n := fun v ↦ eval ainv (upperN4 Q 0 k v)) (d := do_ k) (f := go k) (fun v ↦ by
      by_cases hv : v = top4V
      · subst hv; simp [do_, upperN4, upperD4, go, htop5 k]
      · dsimp only [do_, upperN4, upperD4, go]
        rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
        · simp only [hw3, ↓reduceDIte, ↓reduceIte, eval_X, map_one, one_mul]
        · simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, map_neg]; exact (mul_div_cancel₀ _ (ha_A _)).symm
        · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv)
    rw [hsc, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ top4V)]
    have hdt : do_ k top4V = 1 := by simp [do_, upperD4, htop5 k]
    rw [hdt, one_mul]
  have huao (k : Fin 5) : eval ainv (upperA4 Q k) = (∏ v ∈ Finset.univ.erase top4V, do_ k v) * slope4 Q (go k) := by
    rw [upperA4, eval_homog4]
    have hsc := homog4_slope4_of_scaled hQ (n := fun v ↦ eval ainv (upperN4 Q 1 k v))
      (d := fun v ↦ eval ainv (upperD4 Q 0 k v)) (f := go k)
      (by simp [upperN4, htop5 k]) (by simp [upperD4, htop5 k]) (fun v hv ↦ by
        dsimp only [upperN4, upperD4, go]
        rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
        · simp only [hw3, ↓reduceDIte, ↓reduceIte, eval_X, map_one, one_mul]
        · simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, map_neg]; exact (mul_div_cancel₀ _ (ha_A _)).symm
        · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv)
    rw [hsc, hgo_0 k]
    congr 1; refine Finset.prod_congr rfl fun v hv ↦ by
      have hv' := (Finset.mem_erase.mp hv).1
      dsimp only [do_, upperD4]
      rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
      · simp [hw3]
      · simp [hw4]
      · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv'
  have hQcross : Q (go i) * slope4 Q (go j) = Q (go j) * slope4 Q (go i) := by
    have hcij : eval ainv (crossPoly4 Q i j) = 0 := by rw [hcross i j, map_zero]
    rw [crossPoly4, map_sub, map_mul, map_mul, hubo i, huao j, hubo j, huao i] at hcij
    have hfac' : ((∏ v ∈ Finset.univ.erase top4V, do_ i v) * (∏ v ∈ Finset.univ.erase top4V, do_ j v)) *
        (Q (go i) * slope4 Q (go j) - Q (go j) * slope4 Q (go i)) = 0 := by linear_combination hcij
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac').resolve_left (mul_ne_zero (hdo_ne i) (hdo_ne j)))
  have hQi_eq (k : Fin 5) : Qi (gi k) = (∏ v ∈ Finset.univ.erase top4V, gi k v) * slope4 Q (go k) := by
    have h := eval_invertPoly_update_top4V_zero hMA (gi k) (hgi_ne k)
    rw [hgi_0 k, hgi_inv k] at h; exact h
  have hslope_Qi_eq (k : Fin 5) : slope4 Qi (gi k) = (∏ v ∈ Finset.univ.erase top4V, gi k v) * Q (go k) := by
    have h := slope4_invertPoly_update_top4V_zero hMA (gi k) (hgi_ne k)
    rw [hgi_0 k, hgi_inv k] at h; exact h
  rw [crossPoly4, map_sub, map_mul, map_mul, hubi i, huai j, hubi j, huai i,
    hQi_eq i, hslope_Qi_eq j, hQi_eq j, hslope_Qi_eq i]
  linear_combination -((∏ v ∈ Finset.univ.erase top4V, di i v) * (∏ v ∈ Finset.univ.erase top4V, di j v) *
    (∏ v ∈ Finset.univ.erase top4V, gi i v) * (∏ v ∈ Finset.univ.erase top4V, gi j v) * hQcross)

/-- **Unconditional Stratum 3 (`(2, 1)` Asymmetric Pole) Exclusion (`not_pole_regime`)**:
NO `AllDegCandidate P` of arbitrary degree `d ≤ 16` over a characteristic-zero field `K`
satisfying `layerPoly P = 0` can lie in Stratum `(2, 1)` (`diagTaylor1Vec(topA) ≡ 0`, `topA ≢ 0`,
`diagTaylor1Vec(topB) ≢ 0`)! -/
theorem not_pole_regime [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hL : layerPoly P = 0)
    (hA1 : ∀ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m = 0)
    (hA0 : ∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0)
    (hB1 : ∃ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m ≠ 0) :
    False := by
  have hcrossP : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0 := fun i j ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent i j
  have hcrossINV : ∀ i j : Fin 5, crossPoly4 (polyFn (invertPoly P)) i j = 0 :=
    crossPoly4_invertPoly_eq_zero_all h.multiAffine hcrossP
      (lowerA4_ne_zero_of_fullSupport h.multiAffine h.fullSupport)
      (lowerB4_ne_zero_of_irreducible_fullSupport h.irreducible h.multiAffine h.fullSupport)
  have hBi_zero : ∀ (x₀ x₁ x₂ x₃ : K) (m : Fin 4),
      diagTaylor1Vec x₃ (topB (invertPoly P) x₀ x₁ x₂) m = 0 :=
    diagTaylor1_topB_invertPoly_of_topA h.multiAffine hL hA1
  have hBi_ne : ∃ x₀ x₁ x₂ : K, topB (invertPoly P) x₀ x₁ x₂ ≠ 0 := by
    by_contra hall; push Not at hall
    have hA0' := (topB_invertPoly_eq_zero_iff h.multiAffine).mp hall
    obtain ⟨x₀, x₁, x₂, hne⟩ := hA0; exact hne (hA0' x₀ x₁ x₂)
  have hAi_ne : ∃ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topA (invertPoly P) x₀ x₁ x₂) m ≠ 0 := by
    by_contra hall; push Not at hall
    have hB_inv := diagTaylor1_topB_invertPoly_of_topA (isMultiAffine_invertPoly P)
      (layerPoly_invertPoly_eq_zero h.multiAffine hL) hall
    rw [invertPoly_involutive h.multiAffine] at hB_inv
    obtain ⟨x₀, x₁, x₂, x₃, m, hm⟩ := hB1
    exact hm (hB_inv x₀ x₁ x₂ x₃ m)
  exact not_zero_regime (isMultiAffine_invertPoly P) hcrossINV
    (layerPoly_invertPoly_eq_zero h.multiAffine hL) hBi_zero hBi_ne hAi_ne

end PoleRegimeExclusion

end IntegrableSystems.BHCC.GlobalO1LevelIdeal
