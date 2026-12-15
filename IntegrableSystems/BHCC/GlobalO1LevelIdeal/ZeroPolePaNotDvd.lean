module

public import IntegrableSystems.BHCC.GlobalO1LevelIdeal.ZeroPoleScaling

/-!
# Branch 1 (`pa ∤ qb`) Killers for Stratum `(1, 2)` (Zero Regime)

Using the universal `clearedFaceG` polynomial identity on `MvPolynomial Edge5 K` and the
one-line `linePoly_clearedFaceG_coeff` scaling extraction lemma, this file unconditionally
excludes ALL subcases of Stratum `(1, 2)` whenever `∀ q : Fin 4, IsActiveSlot a p₁ p₂ q`
(`pa ∤ qb`):
- `pa_not_dvd_kill_Z1`: degree 1 (`a' ≠ 0`) vs degree 2 (`B₃₃ ≠ 0`).
- `pa_not_dvd_kill_Z1_w2`: degree 1 (`a' ≠ 0`) vs degree 1 pure weight-2 (`L ≠ 0`).
- `pa_not_dvd_kill_Z3b_deg2` + `pa_not_dvd_kill_Z3b_deg3`: degree 2 (`A`) vs degree 2 (`B`),
  shifting `A' = A - λ B`, killing ALL `A'₃₃ = A'₂₃ = A'₂₂ = 0`, then killing ALL `A'₃₃₃ = 0`.
- `pa_not_dvd_kill_Z2_deg2` + `pa_not_dvd_kill_Z2_deg3`: degree 2 (`Q`) vs degree 1 pure
  weight-2 (`L ≠ 0`), killing `Q₃₃ = Q₂₃ = 0`, then killing ALL `Q₃₃₃ = 0` via the
  next-order (`coeff 3`) equation!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelIdeal

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg

/-! ## Section 1: `clearedFaceG` & Universal `linePoly` Scaling Extraction -/

section ClearedFaceG

variable {K : Type*} [Field K]

/-- Denominator-cleared `faceG d C` on face `k` as a polynomial in `MvPolynomial Edge5 K`. -/
noncomputable def clearedFaceG (d : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K)
    (a : Fin 4 → K) (p₁ p₂ : K) (k : Fin 5) : MvPolynomial Edge5 K :=
  ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
    if W.card + M.card = d then
      MvPolynomial.C (C W M) * (∏ s ∈ W, X (faceW2Edge k s)) *
        ∏ m : Fin 4, if m ∈ M then -qbFace p₁ p₂ (k.succAbove m) else paFace a (k.succAbove m)
    else 0

/-- At any `u : Edge5 → K` with `∀ m, eval u (paFace a (k.succAbove m)) ≠ 0`,
`eval u (clearedFaceG d C a p₁ p₂ k) = (∏ m, α_m) * faceG d C u_k r_k`. -/
theorem eval_clearedFaceG (d : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K)
    (a : Fin 4 → K) (p₁ p₂ : K) (k : Fin 5) (u : Edge5 → K)
    (hα : ∀ m : Fin 4, eval u (paFace a (k.succAbove m)) ≠ 0) :
    eval u (clearedFaceG d C a p₁ p₂ k) =
      (∏ m : Fin 4, eval u (paFace a (k.succAbove m))) *
        faceG d C (fun s ↦ u (faceW2Edge k s))
          (fun m ↦ -eval u (qbFace p₁ p₂ (k.succAbove m)) / eval u (paFace a (k.succAbove m))) := by
  unfold clearedFaceG faceG
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hd : W.card + M.card = d
  · rw [ite_eq_left hd, ite_eq_left hd]
    simp only [map_mul, eval_C, map_prod, eval_X]
    have hM : (∏ m : Fin 4, eval u (if m ∈ M then -qbFace p₁ p₂ (k.succAbove m) else paFace a (k.succAbove m))) =
        (∏ m : Fin 4, eval u (paFace a (k.succAbove m))) *
          ∏ m ∈ M, (-eval u (qbFace p₁ p₂ (k.succAbove m)) / eval u (paFace a (k.succAbove m))) := by
      have hite : (∏ m ∈ M, (-eval u (qbFace p₁ p₂ (k.succAbove m)) / eval u (paFace a (k.succAbove m)))) =
          ∏ m : Fin 4, if m ∈ M then -eval u (qbFace p₁ p₂ (k.succAbove m)) / eval u (paFace a (k.succAbove m)) else 1 := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hite, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      by_cases hm : m ∈ M
      · simp only [hm, ↓reduceIte, map_neg]
        exact (mul_div_cancel₀ _ (hα m)).symm
      · simp only [hm, ↓reduceIte, mul_one]
    rw [hM]; ring
  · rw [ite_eq_right hd, ite_eq_right hd, map_zero, mul_zero]

/-- Zariski lift: any `faceG` cross-equation holding on `{∀ j, eval u (paFace a j) ≠ 0}`
lifts to an exact polynomial identity in `MvPolynomial Edge5 K` for `clearedFaceG`! -/
theorem clearedFaceG_cross_of_faceG [Infinite K]
    (d₁ d₂ : ℕ) (C₁ C₂ : Finset (Fin 6) → Finset (Fin 4) → K)
    {a : Fin 4 → K} (ha_ne : ∃ m : Fin 4, a m ≠ 0) (p₁ p₂ : K) (k₁ k₂ : Fin 5)
    (hcross : ∀ u : Edge5 → K, (∀ j : Fin 5, eval u (paFace a j) ≠ 0) →
      faceG d₁ C₁ (fun s ↦ u (faceW2Edge k₁ s))
          (fun m ↦ -eval u (qbFace p₁ p₂ (k₁.succAbove m)) / eval u (paFace a (k₁.succAbove m))) *
        faceG d₂ C₂ (fun s ↦ u (faceW2Edge k₂ s))
          (fun m ↦ -eval u (qbFace p₁ p₂ (k₂.succAbove m)) / eval u (paFace a (k₂.succAbove m))) =
      faceG d₁ C₁ (fun s ↦ u (faceW2Edge k₂ s))
          (fun m ↦ -eval u (qbFace p₁ p₂ (k₂.succAbove m)) / eval u (paFace a (k₂.succAbove m))) *
        faceG d₂ C₂ (fun s ↦ u (faceW2Edge k₁ s))
          (fun m ↦ -eval u (qbFace p₁ p₂ (k₁.succAbove m)) / eval u (paFace a (k₁.succAbove m)))) :
    clearedFaceG d₁ C₁ a p₁ p₂ k₁ * clearedFaceG d₂ C₂ a p₁ p₂ k₂ =
    clearedFaceG d₁ C₁ a p₁ p₂ k₂ * clearedFaceG d₂ C₂ a p₁ p₂ k₁ := by
  let D : MvPolynomial Edge5 K :=
    clearedFaceG d₁ C₁ a p₁ p₂ k₁ * clearedFaceG d₂ C₂ a p₁ p₂ k₂ -
    clearedFaceG d₁ C₁ a p₁ p₂ k₂ * clearedFaceG d₂ C₂ a p₁ p₂ k₁
  suffices hD : D = 0 from sub_eq_zero.mp hD
  let P_pa : MvPolynomial Edge5 K := ∏ j : Fin 5, paFace a j
  have hP_ne : P_pa ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ paFace_ne_zero ha_ne j
  have hmul0 : D * P_pa = 0 := by
    apply MvPolynomial.funext
    intro u
    rw [map_mul, map_zero]
    by_cases hα : ∀ j : Fin 5, eval u (paFace a j) ≠ 0
    · have hD0 : eval u D = 0 := by
        simp only [D, map_sub, map_mul, eval_clearedFaceG _ _ _ _ _ _ u (fun m ↦ hα _)]
        have hc := hcross u hα
        set P1 := ∏ m : Fin 4, eval u (paFace a (k₁.succAbove m))
        set P2 := ∏ m : Fin 4, eval u (paFace a (k₂.succAbove m))
        linear_combination (P1 * P2) * hc
      rw [hD0, zero_mul]
    · push Not at hα
      obtain ⟨j, hj⟩ := hα
      have hP0 : eval u P_pa = 0 := by
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) hj
      rw [hP0, mul_zero]
  exact (mul_eq_zero.mp hmul0).resolve_right hP_ne

/-- Polynomial restriction of `F : MvPolynomial Edge5 K` along the line `ε ↦ u₀ + ε • v`. -/
noncomputable def linePoly (u₀ v : Edge5 → K) : MvPolynomial Edge5 K →ₐ[K] Polynomial K :=
  aeval (fun e : Edge5 ↦ Polynomial.C (u₀ e) + Polynomial.C (v e) * Polynomial.X)

theorem eval_linePoly (u₀ v : Edge5 → K) (F : MvPolynomial Edge5 K) (ε : K) :
    (linePoly u₀ v F).eval ε = eval (fun e ↦ u₀ e + ε * v e) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [linePoly]
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p e hp =>
      simp only [linePoly, map_mul, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, aeval_X, eval_X]
      rw [← linePoly, hp]; ring

theorem eval_zero_linePoly (u₀ v : Edge5 → K) (F : MvPolynomial Edge5 K) :
    (linePoly u₀ v F).eval 0 = eval u₀ F := by
  rw [eval_linePoly]
  have heq : (fun e ↦ u₀ e + 0 * v e) = u₀ := funext fun e ↦ by ring
  rw [heq]

theorem linePoly_paFace (a : Fin 4 → K) (j : Fin 5) (u₀ v : Edge5 → K) :
    linePoly u₀ v (paFace a j) =
      Polynomial.C (eval u₀ (paFace a j)) + Polynomial.C (eval v (paFace a j)) * Polynomial.X := by
  unfold paFace linePoly
  simp only [map_sum, map_mul, aeval_C, aeval_X, eval_C, eval_X,
    mul_add, Finset.sum_add_distrib, Polynomial.algebraMap_eq, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ by ring

theorem linePoly_paFace_of_zero {a : Fin 4 → K} {j : Fin 5} {u₀ v : Edge5 → K}
    (h0 : eval u₀ (paFace a j) = 0) :
    linePoly u₀ v (paFace a j) = Polynomial.C (eval v (paFace a j)) * Polynomial.X := by
  rw [linePoly_paFace, h0, map_zero, zero_add]

/-- **Universal `linePoly` Leading-Order Extraction for `clearedFaceG`**:
If `S : Finset (Fin 4)` satisfies `∀ m ∈ S, eval u₀ (paFace a (k.succAbove m)) = 0` and
`C W M = 0` for all `|W| + |M| = d` with `|M| > mMax` (`mMax ≤ S.card`), then
`linePoly u₀ v (clearedFaceG d C a p₁ p₂ k)` vanishes below order `S.card - mMax`, and its
coefficient at order `S.card - mMax` keeps ONLY the terms `W.card + M.card = d ∧ M.card = mMax ∧ M ⊆ S`! -/
theorem linePoly_clearedFaceG_coeff
    (d : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K)
    (a : Fin 4 → K) (p₁ p₂ : K) (k : Fin 5)
    (u₀ v : Edge5 → K) (S : Finset (Fin 4))
    (hS0 : ∀ m ∈ S, eval u₀ (paFace a (k.succAbove m)) = 0)
    (mMax : ℕ) (hmMax : mMax ≤ S.card)
    (hvan : ∀ W M, W.card + M.card = d → mMax < M.card → C W M = 0) :
    (∀ j < S.card - mMax, (linePoly u₀ v (clearedFaceG d C a p₁ p₂ k)).coeff j = 0) ∧
    (linePoly u₀ v (clearedFaceG d C a p₁ p₂ k)).coeff (S.card - mMax) =
      ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
        if W.card + M.card = d ∧ M.card = mMax ∧ M ⊆ S then
          C W M * (∏ s ∈ W, u₀ (faceW2Edge k s)) *
            (∏ m ∈ M, -eval u₀ (qbFace p₁ p₂ (k.succAbove m))) *
            (∏ m ∈ S \ M, eval v (paFace a (k.succAbove m))) *
            (∏ m ∈ Finset.univ \ S, eval u₀ (paFace a (k.succAbove m)))
        else 0 := by
  classical
  have hterm (W : Finset (Fin 6)) (M : Finset (Fin 4)) :
      ∃ R : Polynomial K,
        linePoly u₀ v (MvPolynomial.C (C W M) * (∏ s ∈ W, X (faceW2Edge k s)) *
          ∏ m : Fin 4, if m ∈ M then -qbFace p₁ p₂ (k.succAbove m) else paFace a (k.succAbove m)) =
          Polynomial.X ^ (S \ M).card * R ∧
        R.eval 0 = C W M * (∏ s ∈ W, u₀ (faceW2Edge k s)) *
          (∏ m ∈ M, -eval u₀ (qbFace p₁ p₂ (k.succAbove m))) *
          (∏ m ∈ S \ M, eval v (paFace a (k.succAbove m))) *
          (∏ m ∈ Finset.univ \ S, if m ∈ M then (1 : K) else eval u₀ (paFace a (k.succAbove m))) := by
    let p_m (m : Fin 4) : Polynomial K :=
      if m ∈ S \ M then Polynomial.C (eval v (paFace a (k.succAbove m)))
      else linePoly u₀ v (if m ∈ M then -qbFace p₁ p₂ (k.succAbove m) else paFace a (k.succAbove m))
    let R : Polynomial K :=
      Polynomial.C (C W M) * (∏ s ∈ W, linePoly u₀ v (X (faceW2Edge k s))) * ∏ m : Fin 4, p_m m
    refine ⟨R, ?_, ?_⟩
    · simp only [map_mul, map_prod,
        show linePoly u₀ v (MvPolynomial.C (C W M)) = Polynomial.C (C W M) by simp [linePoly]]
      have hprod : (∏ m : Fin 4, linePoly u₀ v
          (if m ∈ M then -qbFace p₁ p₂ (k.succAbove m) else paFace a (k.succAbove m))) =
          Polynomial.X ^ (S \ M).card * ∏ m : Fin 4, p_m m := by
        have hstep : (∏ m : Fin 4, linePoly u₀ v
            (if m ∈ M then -qbFace p₁ p₂ (k.succAbove m) else paFace a (k.succAbove m))) =
            ∏ m : Fin 4, (if m ∈ S \ M then Polynomial.X else 1) * p_m m := by
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          by_cases hm : m ∈ S \ M
          · have hmS : m ∈ S := (Finset.mem_sdiff.mp hm).1
            have hmM : m ∉ M := (Finset.mem_sdiff.mp hm).2
            simp only [hm, hmM, ↓reduceIte, p_m, linePoly_paFace_of_zero (hS0 m hmS)]
            ring
          · simp only [hm, ↓reduceIte, one_mul, p_m]
        rw [hstep, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
          Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]
      rw [hprod]
      set t1 := Polynomial.C (C W M)
      set t2 := ∏ s ∈ W, linePoly u₀ v (X (faceW2Edge k s))
      set t3 := ∏ m : Fin 4, p_m m
      change t1 * t2 * (Polynomial.X ^ (S \ M).card * t3) = Polynomial.X ^ (S \ M).card * (t1 * t2 * t3)
      ring
    · simp only [R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        eval_zero_linePoly, eval_X]
      have hsplit : (∏ m : Fin 4, (p_m m).eval 0) =
          (∏ m ∈ S \ M, eval v (paFace a (k.succAbove m))) *
          (∏ m ∈ M, -eval u₀ (qbFace p₁ p₂ (k.succAbove m))) *
          (∏ m ∈ Finset.univ \ S, if m ∈ M then (1 : K) else eval u₀ (paFace a (k.succAbove m))) := by
        have hdisj : Disjoint (S \ M) (Finset.univ \ (S \ M)) := disjoint_sdiff_self_right
        have hunion : (S \ M) ∪ (Finset.univ \ (S \ M)) = Finset.univ :=
          Finset.union_sdiff_of_subset (Finset.subset_univ _)
        conv_lhs => rw [← hunion]
        rw [Finset.prod_union hdisj]
        have hpart1 : (∏ m ∈ S \ M, (p_m m).eval 0) =
            ∏ m ∈ S \ M, eval v (paFace a (k.succAbove m)) :=
          Finset.prod_congr rfl fun m hm ↦ by simp only [p_m, hm, ↓reduceIte, Polynomial.eval_C]
        have hpart2 : (∏ m ∈ Finset.univ \ (S \ M), (p_m m).eval 0) =
            (∏ m ∈ M, -eval u₀ (qbFace p₁ p₂ (k.succAbove m))) *
            (∏ m ∈ Finset.univ \ S, if m ∈ M then (1 : K) else eval u₀ (paFace a (k.succAbove m))) := by
          have hdisj2 : Disjoint M ((Finset.univ \ S) \ M) := disjoint_sdiff_self_right
          have hunion2 : M ∪ ((Finset.univ \ S) \ M) = Finset.univ \ (S \ M) := by
            ext m; simp; tauto
          conv_lhs => rw [← hunion2]
          rw [Finset.prod_union hdisj2]
          congr 1
          · refine Finset.prod_congr rfl fun m hm ↦ ?_
            have hnot : m ∉ S \ M := fun h ↦ (Finset.mem_sdiff.mp h).2 hm
            simp only [p_m, hnot, hm, ↓reduceIte, map_neg, Polynomial.eval_neg, eval_zero_linePoly]
          · have hsub : (Finset.univ \ S) \ M ⊆ Finset.univ \ S := Finset.sdiff_subset
            rw [← Finset.prod_subset hsub]
            · refine Finset.prod_congr rfl fun m hm ↦ ?_
              have hmS : m ∉ S := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hm).1).2
              have hmM : m ∉ M := (Finset.mem_sdiff.mp hm).2
              have hnot : m ∉ S \ M := fun h ↦ hmS (Finset.mem_sdiff.mp h).1
              simp only [p_m, hnot, hmM, ↓reduceIte, eval_zero_linePoly]
            · intro m hm hnot
              have hmM : m ∈ M := by
                by_contra hnm; exact hnot (Finset.mem_sdiff.mpr ⟨hm, hnm⟩)
              simp [hmM]
        rw [hpart1, hpart2]; ring
      rw [hsplit]; ring
  have hge (W : Finset (Fin 6)) (M : Finset (Fin 4)) (hM : M.card ≤ mMax) :
      S.card - mMax ≤ (S \ M).card := by
    have h1 := Finset.card_sdiff_add_card_inter S M
    have h2 : (S ∩ M).card ≤ M.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have heq_iff (M : Finset (Fin 4)) (hM : M.card ≤ mMax) :
      (S \ M).card = S.card - mMax ↔ M.card = mMax ∧ M ⊆ S := by
    have h1 := Finset.card_sdiff_add_card_inter S M
    have h2 : (S ∩ M).card ≤ M.card := Finset.card_le_card Finset.inter_subset_right
    constructor
    · intro h
      have hi : (S ∩ M).card = mMax := by omega
      have hMc : M.card = mMax := by omega
      have hsub : M ⊆ S := by
        have heq_set : S ∩ M = M := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        intro m hm
        exact (Finset.mem_inter.mp (heq_set ▸ hm)).1
      exact ⟨hMc, hsub⟩
    · rintro ⟨hMc, hsub⟩
      have heq_set : S ∩ M = M := Finset.inter_eq_right.mpr hsub
      rw [heq_set, hMc] at h1; omega
  constructor
  · intro j hj
    unfold clearedFaceG
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun W _ ↦ ?_
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun M _ ↦ ?_
    by_cases hd : W.card + M.card = d
    · rw [ite_eq_left hd]
      by_cases hM : M.card ≤ mMax
      · obtain ⟨R, hR, _⟩ := hterm W M
        rw [hR, Polynomial.coeff_X_pow_mul']
        have hlt : j < (S \ M).card := lt_of_lt_of_le hj (hge W M hM)
        rw [ite_eq_right (by omega)]
      · have hgt : mMax < M.card := by omega
        rw [hvan W M hd hgt, map_zero, zero_mul, zero_mul, map_zero, Polynomial.coeff_zero]
    · rw [ite_eq_right hd, map_zero, Polynomial.coeff_zero]
  · unfold clearedFaceG
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    by_cases hd : W.card + M.card = d
    · rw [ite_eq_left hd]
      by_cases hM : M.card ≤ mMax
      · obtain ⟨R, hR, hR0⟩ := hterm W M
        rw [hR, Polynomial.coeff_X_pow_mul']
        by_cases hsub : M.card = mMax ∧ M ⊆ S
        · have hcard : (S \ M).card = S.card - mMax := (heq_iff M hM).mpr hsub
          rw [ite_eq_left (by omega), hcard, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, hR0,
            ite_eq_left ⟨hd, hsub⟩]
          congr 1
          refine Finset.prod_congr rfl fun m hm ↦ ?_
          have hmM : m ∉ M := fun h ↦ (Finset.mem_sdiff.mp hm).2 (hsub.2 h)
          simp [hmM]
        · have hgt : S.card - mMax < (S \ M).card := by
            have hle := hge W M hM
            have hne : (S \ M).card ≠ S.card - mMax := fun h ↦ hsub ((heq_iff M hM).mp h)
            omega
          rw [ite_eq_right (by omega), ite_eq_right (fun h ↦ hsub h.2)]
      · have hgt : mMax < M.card := by omega
        rw [hvan W M hd hgt, map_zero, zero_mul, zero_mul, map_zero, Polynomial.coeff_zero,
          ite_eq_right (fun h ↦ by omega)]
    · rw [ite_eq_right hd, map_zero, Polynomial.coeff_zero, ite_eq_right (fun h ↦ hd h.1)]

/-- Specializations of the `linePoly_clearedFaceG_coeff` sum to `mMax = 1, d = 1` (`q1Eval`),
`mMax = 2, d = 2` (`q2Eval`), `mMax = 3, d = 3` (`q3Eval`), `mMax = 1, d = 2` (`linear in r`),
and `mMax = 0, d = 2` (`pure w2`). -/
theorem coeff_sum_d1_m1 (C : Finset (Fin 6) → Finset (Fin 4) → K)
    (q w : Fin 4 → K) (hw : ∀ m, w m ≠ 0) (S : Finset (Fin 4)) (P_out : K) :
    (∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
      if W.card + M.card = 1 ∧ M.card = 1 ∧ M ⊆ S then
        C W M * (∏ _s ∈ W, (1 : K)) * (∏ m ∈ M, -q m) * (∏ m ∈ S \ M, w m) * P_out
      else 0) =
    P_out * (∏ m ∈ S, w m) *
      q1Eval (fun m ↦ C ∅ {m}) (fun m ↦ if m ∈ S then -q m / w m else 0) := by
  classical
  have hWsub : ({∅} : Finset (Finset (Fin 6))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hWsub]
  · rw [Finset.sum_singleton]
    have hMsub : (Finset.univ.image (fun m : Fin 4 ↦ ({m} : Finset (Fin 4)))) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hMsub]
    · rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
      have hq1_sum : q1Eval (fun m ↦ C ∅ {m}) (fun m ↦ if m ∈ S then -q m / w m else 0) =
          ∑ m : Fin 4, C ∅ {m} * (if m ∈ S then -q m / w m else 0) := by
        simp only [q1Eval, Fin.sum_univ_four]
      rw [hq1_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m ∈ S
      · have hcond : (∅ : Finset (Fin 6)).card + ({m} : Finset (Fin 4)).card = 1 ∧
            ({m} : Finset (Fin 4)).card = 1 ∧ ({m} : Finset (Fin 4)) ⊆ S := by
          simp [hm]
        rw [ite_eq_left hcond, ite_eq_left hm, Finset.prod_empty, mul_one, Finset.prod_singleton]
        have hpr : (∏ m' ∈ S, w m') = w m * ∏ m' ∈ S \ {m}, w m' := by
          rw [Finset.sdiff_singleton_eq_erase]
          exact (Finset.mul_prod_erase S w hm).symm
        rw [hpr]; field_simp [hw m]
      · have hnot : ¬((∅ : Finset (Fin 6)).card + ({m} : Finset (Fin 4)).card = 1 ∧
            ({m} : Finset (Fin 4)).card = 1 ∧ ({m} : Finset (Fin 4)) ⊆ S) := by
          simp [hm]
        rw [ite_eq_right hnot, ite_eq_right hm, mul_zero, mul_zero]
    · intro M _ hnot
      by_cases hM1 : M.card = 1
      · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM1
        exact absurd (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩) hnot
      · rw [ite_eq_right (fun h ↦ hM1 h.2.1)]
  · intro W _ hW
    refine Finset.sum_eq_zero fun M _ ↦ ?_
    have hWne : W ≠ ∅ := Finset.notMem_singleton.mp hW
    have hWpos : 0 < W.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hWne)
    rw [ite_eq_right (fun h ↦ by omega)]

theorem coeff_sum_d2_m2 (C : Finset (Fin 6) → Finset (Fin 4) → K)
    (q w : Fin 4 → K) (hw : ∀ m, w m ≠ 0) (S : Finset (Fin 4)) (P_out : K) :
    (∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
      if W.card + M.card = 2 ∧ M.card = 2 ∧ M ⊆ S then
        C W M * (∏ _s ∈ W, (1 : K)) * (∏ m ∈ M, -q m) * (∏ m ∈ S \ M, w m) * P_out
      else 0) =
    P_out * (∏ m ∈ S, w m) *
      q2Eval (C ∅ {0, 1}) (C ∅ {0, 2}) (C ∅ {0, 3}) (C ∅ {1, 2}) (C ∅ {1, 3}) (C ∅ {2, 3})
        (fun m ↦ if m ∈ S then -q m / w m else 0) := by
  classical
  have hWsub : ({∅} : Finset (Finset (Fin 6))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hWsub]
  · rw [Finset.sum_singleton]
    let pairs : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}
    have hMsub : pairs ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hMsub]
    · have hpair_term (i j : Fin 4) (hij : i ≠ j) :
          (if (∅ : Finset (Fin 6)).card + ({i, j} : Finset (Fin 4)).card = 2 ∧
              ({i, j} : Finset (Fin 4)).card = 2 ∧ ({i, j} : Finset (Fin 4)) ⊆ S then
            C ∅ {i, j} * (∏ s ∈ (∅ : Finset (Fin 6)), (1 : K)) *
              (∏ m ∈ ({i, j} : Finset (Fin 4)), -q m) *
              (∏ m ∈ S \ {i, j}, w m) * P_out
          else 0) =
          P_out * (∏ m ∈ S, w m) *
            (C ∅ {i, j} * (if i ∈ S then -q i / w i else 0) * (if j ∈ S then -q j / w j else 0)) := by
        have hcard : ({i, j} : Finset (Fin 4)).card = 2 := Finset.card_pair hij
        by_cases hsub : ({i, j} : Finset (Fin 4)) ⊆ S
        · have hi : i ∈ S := hsub (by simp)
          have hj : j ∈ S := hsub (by simp)
          rw [ite_eq_left ⟨by simp [hcard], hcard, hsub⟩, ite_eq_left hi, ite_eq_left hj,
            Finset.prod_empty, mul_one, Finset.prod_pair hij]
          have hpr : (∏ m ∈ S, w m) = w i * w j * ∏ m ∈ S \ {i, j}, w m := by
            have hd : Disjoint ({i, j} : Finset (Fin 4)) (S \ {i, j}) := disjoint_sdiff_self_right
            have hu : ({i, j} : Finset (Fin 4)) ∪ (S \ {i, j}) = S := Finset.union_sdiff_of_subset hsub
            conv_lhs => rw [← hu]
            rw [Finset.prod_union hd, Finset.prod_pair hij]
          rw [hpr]; field_simp [hw i, hw j]
        · rw [ite_eq_right (fun h ↦ hsub h.2.2)]
          have hnot : i ∉ S ∨ j ∉ S := by
            by_contra hall; push Not at hall
            apply hsub; intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl <;> [exact hall.1; exact hall.2]
          rcases hnot with hni | hnj
          · simp [hni]
          · simp [hnj]
      simp only [pairs, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, show ({0, 1} : Finset (Fin 4)) ≠ {0, 2} by decide,
        show ({0, 1} : Finset (Fin 4)) ≠ {0, 3} by decide,
        show ({0, 1} : Finset (Fin 4)) ≠ {1, 2} by decide,
        show ({0, 1} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show ({0, 1} : Finset (Fin 4)) ≠ {2, 3} by decide,
        show ({0, 2} : Finset (Fin 4)) ≠ {0, 3} by decide,
        show ({0, 2} : Finset (Fin 4)) ≠ {1, 2} by decide,
        show ({0, 2} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show ({0, 2} : Finset (Fin 4)) ≠ {2, 3} by decide,
        show ({0, 3} : Finset (Fin 4)) ≠ {1, 2} by decide,
        show ({0, 3} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show ({0, 3} : Finset (Fin 4)) ≠ {2, 3} by decide,
        show ({1, 2} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show ({1, 2} : Finset (Fin 4)) ≠ {2, 3} by decide,
        show ({1, 3} : Finset (Fin 4)) ≠ {2, 3} by decide, or_self, not_false_eq_true]
      rw [hpair_term 0 1 (by decide), hpair_term 0 2 (by decide), hpair_term 0 3 (by decide),
        hpair_term 1 2 (by decide), hpair_term 1 3 (by decide), hpair_term 2 3 (by decide)]
      unfold q2Eval; ring
    · intro M _ hnot
      have hne2 : M.card ≠ 2 := by
        intro hc2; apply hnot
        revert M hc2; decide
      rw [ite_eq_right (fun h ↦ hne2 h.2.1)]
  · intro W _ hW
    refine Finset.sum_eq_zero fun M _ ↦ ?_
    have hWpos : 0 < W.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.notMem_singleton.mp hW))
    rw [ite_eq_right (fun h ↦ by omega)]

theorem coeff_sum_d3_m3 (C : Finset (Fin 6) → Finset (Fin 4) → K)
    (q w : Fin 4 → K) (hw : ∀ m, w m ≠ 0) (S : Finset (Fin 4)) (P_out : K) :
    (∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
      if W.card + M.card = 3 ∧ M.card = 3 ∧ M ⊆ S then
        C W M * (∏ _s ∈ W, (1 : K)) * (∏ m ∈ M, -q m) * (∏ m ∈ S \ M, w m) * P_out
      else 0) =
    P_out * (∏ m ∈ S, w m) *
      q3Eval (C ∅ {0, 1, 2}) (C ∅ {0, 1, 3}) (C ∅ {0, 2, 3}) (C ∅ {1, 2, 3})
        (fun m ↦ if m ∈ S then -q m / w m else 0) := by
  classical
  have hWsub : ({∅} : Finset (Finset (Fin 6))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hWsub]
  · rw [Finset.sum_singleton]
    let triples : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}
    have hMsub : triples ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hMsub]
    · have htrip_term (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
          (if (∅ : Finset (Fin 6)).card + ({a, b, c} : Finset (Fin 4)).card = 3 ∧
              ({a, b, c} : Finset (Fin 4)).card = 3 ∧ ({a, b, c} : Finset (Fin 4)) ⊆ S then
            C ∅ {a, b, c} * (∏ s ∈ (∅ : Finset (Fin 6)), (1 : K)) *
              (∏ m ∈ ({a, b, c} : Finset (Fin 4)), -q m) *
              (∏ m ∈ S \ {a, b, c}, w m) * P_out
          else 0) =
          P_out * (∏ m ∈ S, w m) *
            (C ∅ {a, b, c} * (if a ∈ S then -q a / w a else 0) *
              (if b ∈ S then -q b / w b else 0) * (if c ∈ S then -q c / w c else 0)) := by
        have hnot1 : a ∉ ({b, c} : Finset (Fin 4)) := by simp [hab, hac]
        have hcard : ({a, b, c} : Finset (Fin 4)).card = 3 := by
          rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair hbc]
        by_cases hsub : ({a, b, c} : Finset (Fin 4)) ⊆ S
        · have ha : a ∈ S := hsub (by simp)
          have hb : b ∈ S := hsub (by simp)
          have hc : c ∈ S := hsub (by simp)
          rw [ite_eq_left ⟨by simp [hcard], hcard, hsub⟩, ite_eq_left ha, ite_eq_left hb,
            ite_eq_left hc, Finset.prod_empty, mul_one, Finset.prod_insert hnot1, Finset.prod_pair hbc]
          have hpr : (∏ m ∈ S, w m) = w a * w b * w c * ∏ m ∈ S \ {a, b, c}, w m := by
            have hd : Disjoint ({a, b, c} : Finset (Fin 4)) (S \ {a, b, c}) := disjoint_sdiff_self_right
            have hu : ({a, b, c} : Finset (Fin 4)) ∪ (S \ {a, b, c}) = S := Finset.union_sdiff_of_subset hsub
            conv_lhs => rw [← hu]
            rw [Finset.prod_union hd, Finset.prod_insert hnot1, Finset.prod_pair hbc]; ring
          rw [hpr]; field_simp [hw a, hw b, hw c]
        · rw [ite_eq_right (fun h ↦ hsub h.2.2)]
          have hnot : a ∉ S ∨ b ∉ S ∨ c ∉ S := by
            by_contra hall; push Not at hall
            apply hsub; intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> [exact hall.1; exact hall.2.1; exact hall.2.2]
          rcases hnot with hna | hnb | hnc
          · simp [hna]
          · simp [hnb]
          · simp [hnc]
      simp only [triples, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, show ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 1, 3} by decide,
        show ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 2, 3} by decide,
        show ({0, 1, 2} : Finset (Fin 4)) ≠ {1, 2, 3} by decide,
        show ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 2, 3} by decide,
        show ({0, 1, 3} : Finset (Fin 4)) ≠ {1, 2, 3} by decide,
        show ({0, 2, 3} : Finset (Fin 4)) ≠ {1, 2, 3} by decide, or_self, not_false_eq_true]
      rw [htrip_term 0 1 2 (by decide) (by decide) (by decide),
        htrip_term 0 1 3 (by decide) (by decide) (by decide),
        htrip_term 0 2 3 (by decide) (by decide) (by decide),
        htrip_term 1 2 3 (by decide) (by decide) (by decide)]
      unfold q3Eval; ring
    · intro M _ hnot
      have hne3 : M.card ≠ 3 := by
        intro hc3; apply hnot
        revert M hc3; decide
      rw [ite_eq_right (fun h ↦ hne3 h.2.1)]
  · intro W _ hW
    refine Finset.sum_eq_zero fun M _ ↦ ?_
    have hWpos : 0 < W.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.notMem_singleton.mp hW))
    rw [ite_eq_right (fun h ↦ by omega)]

theorem coeff_sum_d2_m1 (C : Finset (Fin 6) → Finset (Fin 4) → K)
    (u6 : Fin 6 → K) (q w : Fin 4 → K) (hw : ∀ m, w m ≠ 0) (S : Finset (Fin 4)) (P_out : K) :
    (∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
      if W.card + M.card = 2 ∧ M.card = 1 ∧ M ⊆ S then
        C W M * (∏ s ∈ W, u6 s) * (∏ m ∈ M, -q m) * (∏ m ∈ S \ M, w m) * P_out
      else 0) =
    P_out * (∏ m ∈ S, w m) *
      q1Eval (fun m ↦ ∑ s : Fin 6, C {s} {m} * u6 s) (fun m ↦ if m ∈ S then -q m / w m else 0) := by
  classical
  have hWsub : (Finset.univ.image (fun s : Fin 6 ↦ ({s} : Finset (Fin 6)))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hWsub]
  · rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
    have hMsub : (Finset.univ.image (fun m : Fin 4 ↦ ({m} : Finset (Fin 4)))) ⊆ Finset.univ := Finset.subset_univ _
    trans (∑ s : Fin 6, ∑ m : Fin 4,
      if ({m} : Finset (Fin 4)) ⊆ S then
        C {s} {m} * u6 s * (-q m) * (∏ m' ∈ S \ {m}, w m') * P_out
      else 0)
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_subset hMsub]
      · rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hsub : ({m} : Finset (Fin 4)) ⊆ S
        · rw [ite_eq_left ⟨by simp, by simp, hsub⟩, ite_eq_left hsub,
            Finset.prod_singleton, Finset.prod_singleton]
        · rw [ite_eq_right (fun h ↦ hsub h.2.2), ite_eq_right hsub]
      · intro M _ hnot
        by_cases hM1 : M.card = 1
        · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM1
          exact absurd (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩) hnot
        · rw [ite_eq_right (fun h ↦ hM1 h.2.1)]
    · rw [Finset.sum_comm]
      have hq1_sum : q1Eval (fun m ↦ ∑ s : Fin 6, C {s} {m} * u6 s) (fun m ↦ if m ∈ S then -q m / w m else 0) =
          ∑ m : Fin 4, (∑ s : Fin 6, C {s} {m} * u6 s) * (if m ∈ S then -q m / w m else 0) := by
        simp only [q1Eval, Fin.sum_univ_four]
      rw [hq1_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m ∈ S
      · have hsub : ({m} : Finset (Fin 4)) ⊆ S := by simp [hm]
        simp only [hsub, hm, ↓reduceIte]
        have hpr : (∏ m' ∈ S, w m') = w m * ∏ m' ∈ S \ {m}, w m' := by
          rw [Finset.sdiff_singleton_eq_erase]
          exact (Finset.mul_prod_erase S w hm).symm
        rw [hpr, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        field_simp [hw m]
      · have hnsub : ¬({m} : Finset (Fin 4)) ⊆ S := by simp [hm]
        simp [hnsub, hm]
  · intro W _ hnot
    refine Finset.sum_eq_zero fun M _ ↦ ?_
    by_cases hW1 : W.card = 1
    · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hW1
      exact absurd (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩) hnot
    · rw [ite_eq_right (fun h ↦ by omega)]

theorem coeff_sum_d2_m0 (C : Finset (Fin 6) → Finset (Fin 4) → K)
    (u6 : Fin 6 → K) (w : Fin 4 → K) (S : Finset (Fin 4)) (P_out : K) :
    (∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
      if W.card + M.card = 2 ∧ M.card = 0 ∧ M ⊆ S then
        C W M * (∏ s ∈ W, u6 s) * (∏ _m ∈ M, (1 : K)) * (∏ m ∈ S \ M, w m) * P_out
      else 0) =
    P_out * (∏ m ∈ S, w m) *
      (∑ W : Finset (Fin 6), if W.card = 2 then C W ∅ * ∏ s ∈ W, u6 s else 0) := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [Finset.sum_eq_single (∅ : Finset (Fin 4))]
  · by_cases hW2 : W.card = 2
    · rw [ite_eq_left ⟨by simp [hW2], by simp, Finset.empty_subset S⟩, ite_eq_left hW2,
        Finset.prod_empty, mul_one, Finset.sdiff_empty]; ring
    · rw [ite_eq_right (fun h ↦ by simp at h; omega), ite_eq_right hW2, mul_zero]
  · intro M _ hM
    have hMpos : 0 < M.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hM)
    rw [ite_eq_right (fun h ↦ by omega)]
  · intro h; exact absurd (Finset.mem_univ ∅) h

theorem coeff_sum_d1_m0 (C : Finset (Fin 6) → Finset (Fin 4) → K)
    (u6 : Fin 6 → K) (w : Fin 4 → K) (S : Finset (Fin 4)) (P_out : K) :
    (∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
      if W.card + M.card = 1 ∧ M.card = 0 ∧ M ⊆ S then
        C W M * (∏ s ∈ W, u6 s) * (∏ _m ∈ M, (1 : K)) * (∏ m ∈ S \ M, w m) * P_out
      else 0) =
    P_out * (∏ m ∈ S, w m) * (∑ s : Fin 6, C {s} ∅ * u6 s) := by
  classical
  have hWsub : (Finset.univ.image (fun s : Fin 6 ↦ ({s} : Finset (Fin 6)))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hWsub]
  · rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single (∅ : Finset (Fin 4))]
    · simp only [Finset.card_singleton, Finset.card_empty, add_zero, Finset.empty_subset,
        and_self, ↓reduceIte, Finset.prod_singleton, Finset.prod_empty, mul_one, Finset.sdiff_empty]
      ring
    · intro M _ hM
      have hMpos : 0 < M.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hM)
      rw [ite_eq_right (fun h ↦ by omega)]
    · intro h; exact absurd (Finset.mem_univ ∅) h
  · intro W _ hnot
    refine Finset.sum_eq_zero fun M _ ↦ ?_
    by_cases hW1 : W.card = 1
    · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hW1
      exact absurd (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩) hnot
    · rw [ite_eq_right (fun h ↦ by omega)]

/-- Helper: `q2Eval` of `b2Poly` coefficients equals `b2Eval p₁ p₂`! -/
theorem q2Eval_of_topB_span {C : Finset (Fin 6) → Finset (Fin 4) → K} {p₁ p₂ : K}
    (hC : ∀ M : Finset (Fin 4), M.card = 2 →
      C ∅ M = (MvPolynomial.C p₁ * b1Poly + MvPolynomial.C p₂ * b2Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 M))
    (y : Fin 4 → K) :
    q2Eval (C ∅ {0, 1}) (C ∅ {0, 2}) (C ∅ {0, 3}) (C ∅ {1, 2}) (C ∅ {1, 3}) (C ∅ {2, 3}) y =
      b2Eval p₁ p₂ y := by
  have hc (M : Finset (Fin 4)) (hM : M.card = 2) :
      C ∅ M = (MvPolynomial.C p₁ * b1Poly + MvPolynomial.C p₂ * b2Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 M) :=
    hC M hM
  have hexp : (MvPolynomial.C p₁ * b1Poly + MvPolynomial.C p₂ * b2Poly : MvPolynomial (Fin 4) K) =
      monomial (sqExp4 {0, 1}) p₂ + monomial (sqExp4 {0, 2}) p₁ +
      monomial (sqExp4 {0, 3}) (-(p₁ + p₂)) + monomial (sqExp4 {1, 2}) (-(p₁ + p₂)) +
      monomial (sqExp4 {1, 3}) p₁ + monomial (sqExp4 {2, 3}) p₂ := by
    have hmon (i j : Fin 4) (hij : i ≠ j) (c : K) :
        (MvPolynomial.C c * (X i * X j) : MvPolynomial (Fin 4) K) = monomial (sqExp4 {i, j}) c := by
      rw [monomial_eq]; congr 1; symm
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), ← Finset.prod_subset (Finset.subset_univ {i, j})]
      · rw [Finset.prod_pair hij]; simp [sqExp4_apply]
      · intro m _ hm; simp [sqExp4_apply, hm]
    rw [← hmon 0 1 (by decide), ← hmon 0 2 (by decide), ← hmon 0 3 (by decide),
      ← hmon 1 2 (by decide), ← hmon 1 3 (by decide), ← hmon 2 3 (by decide)]
    simp only [b1Poly, b2Poly, map_neg, map_add]; ring
  have hne (A B : Finset (Fin 4)) (hAB : A ≠ B) : sqExp4 A ≠ sqExp4 B := fun h ↦ by
    apply hAB; ext m
    have := congrFun (congrArg DFunLike.coe h) m
    simp only [sqExp4_apply] at this
    by_cases h1 : m ∈ A <;> by_cases h2 : m ∈ B <;> simp [h1, h2] at this ⊢
  have c01 : C ∅ {0, 1} = p₂ := by
    rw [hc {0, 1} (by decide), hexp]
    simp [coeff_monomial, hne _ _ (show ({0, 2} : Finset (Fin 4)) ≠ {0, 1} by decide),
      hne _ _ (show ({0, 3} : Finset (Fin 4)) ≠ {0, 1} by decide),
      hne _ _ (show ({1, 2} : Finset (Fin 4)) ≠ {0, 1} by decide),
      hne _ _ (show ({1, 3} : Finset (Fin 4)) ≠ {0, 1} by decide),
      hne _ _ (show ({2, 3} : Finset (Fin 4)) ≠ {0, 1} by decide)]
  have c02 : C ∅ {0, 2} = p₁ := by
    rw [hc {0, 2} (by decide), hexp]
    simp [coeff_monomial, hne _ _ (show ({0, 1} : Finset (Fin 4)) ≠ {0, 2} by decide),
      hne _ _ (show ({0, 3} : Finset (Fin 4)) ≠ {0, 2} by decide),
      hne _ _ (show ({1, 2} : Finset (Fin 4)) ≠ {0, 2} by decide),
      hne _ _ (show ({1, 3} : Finset (Fin 4)) ≠ {0, 2} by decide),
      hne _ _ (show ({2, 3} : Finset (Fin 4)) ≠ {0, 2} by decide)]
  have c03 : C ∅ {0, 3} = -(p₁ + p₂) := by
    rw [hc {0, 3} (by decide), hexp]
    simp [coeff_monomial, hne _ _ (show ({0, 1} : Finset (Fin 4)) ≠ {0, 3} by decide),
      hne _ _ (show ({0, 2} : Finset (Fin 4)) ≠ {0, 3} by decide),
      hne _ _ (show ({1, 2} : Finset (Fin 4)) ≠ {0, 3} by decide),
      hne _ _ (show ({1, 3} : Finset (Fin 4)) ≠ {0, 3} by decide),
      hne _ _ (show ({2, 3} : Finset (Fin 4)) ≠ {0, 3} by decide)]
  have c12 : C ∅ {1, 2} = -(p₁ + p₂) := by
    rw [hc {1, 2} (by decide), hexp]
    simp [coeff_monomial, hne _ _ (show ({0, 1} : Finset (Fin 4)) ≠ {1, 2} by decide),
      hne _ _ (show ({0, 2} : Finset (Fin 4)) ≠ {1, 2} by decide),
      hne _ _ (show ({0, 3} : Finset (Fin 4)) ≠ {1, 2} by decide),
      hne _ _ (show ({1, 3} : Finset (Fin 4)) ≠ {1, 2} by decide),
      hne _ _ (show ({2, 3} : Finset (Fin 4)) ≠ {1, 2} by decide)]
  have c13 : C ∅ {1, 3} = p₁ := by
    rw [hc {1, 3} (by decide), hexp]
    simp [coeff_monomial, hne _ _ (show ({0, 1} : Finset (Fin 4)) ≠ {1, 3} by decide),
      hne _ _ (show ({0, 2} : Finset (Fin 4)) ≠ {1, 3} by decide),
      hne _ _ (show ({0, 3} : Finset (Fin 4)) ≠ {1, 3} by decide),
      hne _ _ (show ({1, 2} : Finset (Fin 4)) ≠ {1, 3} by decide),
      hne _ _ (show ({2, 3} : Finset (Fin 4)) ≠ {1, 3} by decide)]
  have c23 : C ∅ {2, 3} = p₂ := by
    rw [hc {2, 3} (by decide), hexp]
    simp [coeff_monomial, hne _ _ (show ({0, 1} : Finset (Fin 4)) ≠ {2, 3} by decide),
      hne _ _ (show ({0, 2} : Finset (Fin 4)) ≠ {2, 3} by decide),
      hne _ _ (show ({0, 3} : Finset (Fin 4)) ≠ {2, 3} by decide),
      hne _ _ (show ({1, 2} : Finset (Fin 4)) ≠ {2, 3} by decide),
      hne _ _ (show ({1, 3} : Finset (Fin 4)) ≠ {2, 3} by decide)]
  rw [c01, c02, c03, c12, c13, c23, ← b2Eval_eq_q2Eval]

end ClearedFaceG

/-! ## Section 2: Arbitrary-`M` Degree-1 and Degree-0 Killers (for `A'₂₃ = 0` and `A'₂₂ = 0`) -/

section ArbMKillers

variable {K : Type*} [Field K]

/-- **Arbitrary-`M` Degree-1 Killer (`omit = 0`)**:
If `L(r₁,r₂,r₃,r₄) * B₂(drop ![0, r₁, r₂, r₃, r₄] j) = M_j(drop ![0, r₁, r₂, r₃, r₄] j) * B₂(r₁,r₂,r₃,r₄)`
for all `r₁, r₂, r₃, r₄ : K` and all `j ∈ {1,2,3,4}` (for ANY `M : Fin 5 → Fin 4 → K`!),
with `(p₁, p₂) ≠ (0, 0)`, then `L = 0`! -/
theorem kill_deg1_arbM_omit0 [CharZero K] {p₁ p₂ : K} (hp : p₁ ≠ 0 ∨ p₂ ≠ 0)
    {L : Fin 4 → K} {M : Fin 5 → Fin 4 → K}
    (h : ∀ r₁ r₂ r₃ r₄ : K, ∀ j : Fin 5,
      q1Eval L (fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) ((0 : Fin 5).succAbove m)) *
        b2Eval p₁ p₂ (fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) (j.succAbove m)) =
      q1Eval (M j) (fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) (j.succAbove m)) *
        b2Eval p₁ p₂ (fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) ((0 : Fin 5).succAbove m))) :
    ∀ m : Fin 4, L m = 0 := by
  have e0 := h 0 1 1 1 2
  have e1a := h 1 0 1 1 1
  have e1b := h 1 0 1 1 3
  have e2a := h 1 1 0 1 1
  have e2b := h 1 1 0 1 4
  have e3 := h 1 1 1 0 1
  simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff,
    q1Eval, b2Eval] at e0 e1a e1b e2a e2b e3
  have s1 : L 0 + L 2 + L 3 = 0 := by
    rcases hp with hp1 | hp2
    · exact (mul_eq_zero.mp (by linear_combination e1b : (L 0 + L 2 + L 3) * p₁ = 0)).resolve_right hp1
    · exact (mul_eq_zero.mp (by linear_combination e1a : (L 0 + L 2 + L 3) * p₂ = 0)).resolve_right hp2
  by_cases hp2 : p₂ = 0
  · have hp1 : p₁ ≠ 0 := hp.resolve_right (not_not.mpr hp2)
    have s2 : L 0 + L 1 + L 3 = 0 :=
      (mul_eq_zero.mp (by linear_combination e2a : (L 0 + L 1 + L 3) * p₁ = 0)).resolve_right hp1
    have s3 : L 0 + L 1 + L 2 = 0 :=
      (mul_eq_zero.mp (by rw [hp2] at e3; linear_combination -e3 : (L 0 + L 1 + L 2) * p₁ = 0)).resolve_right hp1
    have e1100 := h 1 1 0 0 3
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff,
      q1Eval, b2Eval, hp2] at e1100
    have s01 : L 0 + L 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination e1100 : (L 0 + L 1) * p₁ = 0)).resolve_right hp1
    have hL2 : L 2 = 0 := by linear_combination s3 - s01
    have hL3 : L 3 = 0 := by linear_combination s2 - s01
    have hL0 : L 0 = 0 := by linear_combination s1 - hL2 - hL3
    have hL1 : L 1 = 0 := by linear_combination s01 - hL0
    intro m; fin_cases m <;> assumption
  · have s0 : L 1 + L 2 + L 3 = 0 :=
      (mul_eq_zero.mp (by linear_combination e0 : (L 1 + L 2 + L 3) * p₂ = 0)).resolve_right hp2
    by_cases hsum : p₁ + p₂ = 0
    · have hp1 : p₁ ≠ 0 := fun h0 ↦ hp2 (by linear_combination hsum - h0)
      have s2 : L 0 + L 1 + L 3 = 0 :=
        (mul_eq_zero.mp (by linear_combination e2a : (L 0 + L 1 + L 3) * p₁ = 0)).resolve_right hp1
      have e1001 := h 1 0 0 1 2
      have hp2' : p₂ = -p₁ := by linear_combination hsum
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff,
        q1Eval, b2Eval, hp2'] at e1001
      have s03 : L 0 + L 3 = 0 :=
        (mul_eq_zero.mp (by linear_combination e1001 : (L 0 + L 3) * p₁ = 0)).resolve_right hp1
      have hL1 : L 1 = 0 := by linear_combination s2 - s03
      have hL2 : L 2 = 0 := by linear_combination s1 - s03
      have hL3 : L 3 = 0 := by linear_combination s0 - hL1 - hL2
      have hL0 : L 0 = 0 := by linear_combination s03 - hL3
      intro m; fin_cases m <;> assumption
    · have s2 : L 0 + L 1 + L 3 = 0 :=
        (mul_eq_zero.mp (by linear_combination -e2b : (L 0 + L 1 + L 3) * (p₁ + p₂) = 0)).resolve_right hsum
      have s3 : L 0 + L 1 + L 2 = 0 :=
        (mul_eq_zero.mp (by linear_combination -e3 : (L 0 + L 1 + L 2) * (p₁ + p₂) = 0)).resolve_right hsum
      have hL0 : L 0 = 0 := by linear_combination (s1 + s2 + s3 - 2 * s0) / 3
      have hL1 : L 1 = 0 := by linear_combination s0 - s1 + hL0
      have hL2 : L 2 = 0 := by linear_combination s0 - s2 + hL0
      have hL3 : L 3 = 0 := by linear_combination s0 - s3 + hL0
      intro m; fin_cases m <;> assumption

/-- **Arbitrary-`M` Degree-1 Killer (`omit = 4`)**: exact mirror on `![r₀, r₁, r₂, r₃, 0]`. -/
theorem kill_deg1_arbM_omit4 [CharZero K] {p₁ p₂ : K} (hp : p₁ ≠ 0 ∨ p₂ ≠ 0)
    {L : Fin 4 → K} {M : Fin 5 → Fin 4 → K}
    (h : ∀ r₀ r₁ r₂ r₃ : K, ∀ j : Fin 5,
      q1Eval L (fun m ↦ (![r₀, r₁, r₂, r₃, 0] : Fin 5 → K) ((4 : Fin 5).succAbove m)) *
        b2Eval p₁ p₂ (fun m ↦ (![r₀, r₁, r₂, r₃, 0] : Fin 5 → K) (j.succAbove m)) =
      q1Eval (M j) (fun m ↦ (![r₀, r₁, r₂, r₃, 0] : Fin 5 → K) (j.succAbove m)) *
        b2Eval p₁ p₂ (fun m ↦ (![r₀, r₁, r₂, r₃, 0] : Fin 5 → K) ((4 : Fin 5).succAbove m))) :
    ∀ m : Fin 4, L m = 0 := by
  -- Reverse coordinates `r' = ![0, r₃, r₂, r₁, r₀]`! Notice `b2Eval p₁ p₂ ![d, c, b, a] = b2Eval p₁ p₂ ![a, b, c, d]`!
  have hrev : ∀ r₁ r₂ r₃ r₄ : K, ∀ j : Fin 5,
      q1Eval (fun m ↦ L (Fin.rev m)) (fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) ((0 : Fin 5).succAbove m)) *
        b2Eval p₁ p₂ (fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) (j.succAbove m)) =
      q1Eval (fun m ↦ M (Fin.rev j) (Fin.rev m)) (fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) (j.succAbove m)) *
        b2Eval p₁ p₂ (fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) ((0 : Fin 5).succAbove m)) := by
    intro r₁ r₂ r₃ r₄ j
    have hj := h r₄ r₃ r₂ r₁ (Fin.rev j)
    have hr5 : Fin.rev (0 : Fin 5) = 4 ∧ Fin.rev (1 : Fin 5) = 3 ∧ Fin.rev (2 : Fin 5) = 2 ∧
        Fin.rev (3 : Fin 5) = 1 ∧ Fin.rev (4 : Fin 5) = 0 := by decide
    have hr4 : Fin.rev (0 : Fin 4) = 3 ∧ Fin.rev (1 : Fin 4) = 2 ∧ Fin.rev (2 : Fin 4) = 1 ∧
        Fin.rev (3 : Fin 4) = 0 := by decide
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
      · simp only [q1Eval, b2Eval, hr5.1, hr5.2.1, hr5.2.2.1, hr5.2.2.2.1, hr5.2.2.2.2,
          hr4.1, hr4.2.1, hr4.2.2.1, hr4.2.2.2,
          fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03,
          fin5_sa_10, fin5_sa_11, fin5_sa_12, fin5_sa_13,
          fin5_sa_20, fin5_sa_21, fin5_sa_22, fin5_sa_23,
          fin5_sa_30, fin5_sa_31, fin5_sa_32, fin5_sa_33,
          fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj ⊢
        linear_combination hj
  have h0 := kill_deg1_arbM_omit0 hp hrev
  intro m
  have hm := h0 (Fin.rev m)
  simpa [Fin.rev_rev] using hm

/-- General 3-limit extractor for any homogeneous polynomial `F : (Fin 5 → K) → K` on `r4Vec cfg`! -/
theorem r4_three_limits_any [Infinite K] (cfg : Fin 3) {q₀ q₁ q₂ : K}
    (hq0 : q₀ ≠ 0) (hq1 : q₁ ≠ 0) (hq2 : q₂ ≠ 0)
    (F : (Fin 5 → K) → K) (d : ℕ)
    (hF_hom : ∀ (s : K) (v : Fin 5 → K), F (fun j ↦ s * v j) = s ^ d * F v)
    (hF_poly : ∀ (f : Fin 5 → Polynomial K), ∃ P : Polynomial K,
      ∀ t : K, P.eval t = F (fun j ↦ (f j).eval t))
    (h : ∀ al be y₃ y₄ : K, al ≠ 0 → be ≠ 0 → be ≠ al →
      F (r4Vec cfg (q₀ / al) (q₁ / be) (q₂ / (be - al)) y₃ y₄) = 0) :
    (∀ z₃ z₄ : K, F (r4Vec cfg 1 0 0 z₃ z₄) = 0) ∧
    (∀ z₃ z₄ : K, F (r4Vec cfg 0 1 0 z₃ z₄) = 0) ∧
    (∀ z₃ z₄ : K, F (r4Vec cfg 0 0 1 z₃ z₄) = 0) := by
  classical
  have extract_lim (v : Fin 5 → Polynomial K) (S : Finset K)
      (hv : ∀ t : K, t ∉ S → F (fun j ↦ (v j).eval t) = 0) :
      F (fun j ↦ (v j).eval 0) = 0 := by
    obtain ⟨P, hP⟩ := hF_poly v
    have h0 := poly_eval_zero_of_cofinite S fun t ht ↦ by rw [hP t]; exact hv t ht
    rwa [hP 0] at h0
  refine ⟨?_, ?_, ?_⟩
  · intro z₃ z₄
    let p0 : Polynomial K := Polynomial.C 1 - Polynomial.X
    let p1 : Polynomial K := Polynomial.C (q₁ / q₀) * Polynomial.X * (Polynomial.C 1 - Polynomial.X)
    let p2 : Polynomial K := Polynomial.C (q₂ / q₀) * Polynomial.X
    let p3 : Polynomial K := Polynomial.C z₃ * (Polynomial.C 1 - Polynomial.X)
    let p4 : Polynomial K := Polynomial.C z₄ * (Polynomial.C 1 - Polynomial.X)
    let v : Fin 5 → Polynomial K := fun j ↦ match cfg with
      | ⟨0, _⟩ => ![p0, p1, p2, p3, p4] j
      | ⟨1, _⟩ => ![p3, p0, p1, p2, p4] j
      | ⟨2, _⟩ => ![p3, p4, p0, p1, p2] j
    have hv0 : (fun j ↦ (v j).eval 0) = r4Vec cfg 1 0 0 z₃ z₄ := by
      funext j
      rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;>
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp [v, r4Vec, p0, p1, p2, p3, p4]
    rw [← hv0]
    refine extract_lim v {0, 1} fun t ht ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    have h1t : (1 : K) - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht.2)
    have hsc : (fun j ↦ (v j).eval t) = fun j ↦ (t * (1 - t) / q₀) *
        r4Vec cfg (q₀ / t) (q₁ / 1) (q₂ / (1 - t)) (z₃ * q₀ / t) (z₄ * q₀ / t) j := by
      funext j
      rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;>
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp only [v, r4Vec, p0, p1, p2, p3, p4, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        field_simp [hq0, ht.1, h1t]
    rw [hsc, hF_hom, h t 1 (z₃ * q₀ / t) (z₄ * q₀ / t) ht.1 one_ne_zero (Ne.symm ht.2), mul_zero]
  · intro z₃ z₄
    let p0 : Polynomial K := Polynomial.C (q₀ / q₁) * Polynomial.X * (Polynomial.X - Polynomial.C 1)
    let p1 : Polynomial K := Polynomial.X - Polynomial.C 1
    let p2 : Polynomial K := Polynomial.C (q₂ / q₁) * Polynomial.X
    let p3 : Polynomial K := Polynomial.C z₃ * (Polynomial.X - Polynomial.C 1)
    let p4 : Polynomial K := Polynomial.C z₄ * (Polynomial.X - Polynomial.C 1)
    let v : Fin 5 → Polynomial K := fun j ↦ match cfg with
      | ⟨0, _⟩ => ![p0, p1, p2, p3, p4] j
      | ⟨1, _⟩ => ![p3, p0, p1, p2, p4] j
      | ⟨2, _⟩ => ![p3, p4, p0, p1, p2] j
    have hv0 : (fun j ↦ (v j).eval 0) = fun j ↦ (-1 : K) * r4Vec cfg 0 1 0 z₃ z₄ j := by
      funext j
      rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;>
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp [v, r4Vec, p0, p1, p2, p3, p4]
    have hres : F (fun j ↦ (v j).eval 0) = 0 := by
      refine extract_lim v {0, 1} fun t ht ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht.2
      have hsc : (fun j ↦ (v j).eval t) = fun j ↦ (t * (t - 1) / q₁) *
          r4Vec cfg (q₀ / 1) (q₁ / t) (q₂ / (t - 1)) (z₃ * q₁ / t) (z₄ * q₁ / t) j := by
        funext j
        rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;>
          rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
          simp only [v, r4Vec, p0, p1, p2, p3, p4, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
          field_simp [hq1, ht.1, ht1]
      rw [hsc, hF_hom, h 1 t (z₃ * q₁ / t) (z₄ * q₁ / t) one_ne_zero ht.1 ht.2, mul_zero]
    rw [hv0, hF_hom] at hres
    exact (mul_eq_zero.mp hres).resolve_left (pow_ne_zero d (neg_ne_zero.mpr one_ne_zero))
  · intro z₃ z₄
    let p0 : Polynomial K := Polynomial.C (q₀ / q₂) * Polynomial.X * (Polynomial.C 1 + Polynomial.X)
    let p1 : Polynomial K := Polynomial.C (q₁ / q₂) * Polynomial.X
    let p2 : Polynomial K := Polynomial.C 1 + Polynomial.X
    let p3 : Polynomial K := Polynomial.C z₃ * (Polynomial.C 1 + Polynomial.X)
    let p4 : Polynomial K := Polynomial.C z₄ * (Polynomial.C 1 + Polynomial.X)
    let v : Fin 5 → Polynomial K := fun j ↦ match cfg with
      | ⟨0, _⟩ => ![p0, p1, p2, p3, p4] j
      | ⟨1, _⟩ => ![p3, p0, p1, p2, p4] j
      | ⟨2, _⟩ => ![p3, p4, p0, p1, p2] j
    have hv0 : (fun j ↦ (v j).eval 0) = r4Vec cfg 0 0 1 z₃ z₄ := by
      funext j
      rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;>
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp [v, r4Vec, p0, p1, p2, p3, p4]
    rw [← hv0]
    refine extract_lim v {0, -1} fun t ht ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    have h1t : (1 : K) + t ≠ 0 := fun h0 ↦ ht.2 (by linear_combination h0)
    have hne : (1 + t) ≠ 1 := fun h0 ↦ ht.1 (by linear_combination h0)
    have hsc : (fun j ↦ (v j).eval t) = fun j ↦ (t * (1 + t) / q₂) *
        r4Vec cfg (q₀ / 1) (q₁ / (1 + t)) (q₂ / ((1 + t) - 1)) (z₃ * q₂ / t) (z₄ * q₂ / t) j := by
      funext j
      have hsub : (1 : K) + t - 1 = t := by ring
      rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;>
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp only [v, r4Vec, p0, p1, p2, p3, p4, hsub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        field_simp [hq2, ht.1, h1t]
    rw [hsc, hF_hom, h 1 (1 + t) (z₃ * q₂ / t) (z₄ * q₂ / t) one_ne_zero h1t hne, mul_zero]

private noncomputable def q1EvalPoly (L : Fin 4 → K) (f : Fin 4 → Polynomial K) : Polynomial K :=
  Polynomial.C (L 0) * f 0 + Polynomial.C (L 1) * f 1 + Polynomial.C (L 2) * f 2 + Polynomial.C (L 3) * f 3

private noncomputable def b2EvalPoly (p₁ p₂ : K) (f : Fin 4 → Polynomial K) : Polynomial K :=
  Polynomial.C p₁ * ((f 0 - f 1) * (f 2 - f 3)) + Polynomial.C p₂ * ((f 0 - f 2) * (f 1 - f 3))

private theorem eval_q1EvalPoly (L : Fin 4 → K) (f : Fin 4 → Polynomial K) (t : K) :
    (q1EvalPoly L f).eval t = q1Eval L (fun m ↦ (f m).eval t) := by
  simp [q1EvalPoly, q1Eval]

private theorem eval_b2EvalPoly (p₁ p₂ : K) (f : Fin 4 → Polynomial K) (t : K) :
    (b2EvalPoly p₁ p₂ f).eval t = b2Eval p₁ p₂ (fun m ↦ (f m).eval t) := by
  simp [b2EvalPoly, b2Eval]; ring

private noncomputable def q3EvalMv {σ : Type*} (t0 t1 t2 t3 : K) (f : Fin 4 → MvPolynomial σ K) :
    MvPolynomial σ K :=
  MvPolynomial.C t0 * f 0 * f 1 * f 2 + MvPolynomial.C t1 * f 0 * f 1 * f 3 +
  MvPolynomial.C t2 * f 0 * f 2 * f 3 + MvPolynomial.C t3 * f 1 * f 2 * f 3

private theorem eval_q3EvalMv {σ : Type*} (t0 t1 t2 t3 : K) (f : Fin 4 → MvPolynomial σ K) (y : σ → K) :
    MvPolynomial.eval y (q3EvalMv t0 t1 t2 t3 f) = q3Eval t0 t1 t2 t3 (fun m ↦ MvPolynomial.eval y (f m)) := by
  simp [q3EvalMv, q3Eval]

/-- **Arbitrary-`M` Degree-1 Killer (`R4`)**: uses ONLY the 3 limits `L1, L2, L3`! -/
theorem kill_deg1_arbM_R4 [CharZero K] (cfg : Fin 3) {p₁ p₂ q₀ q₁ q₂ : K}
    (hp : R4Active cfg p₁ p₂) (hq0 : q₀ ≠ 0) (hq1 : q₁ ≠ 0) (hq2 : q₂ ≠ 0)
    {L : Fin 4 → K} {M : Fin 5 → Fin 4 → K}
    (h : ∀ al be y₃ y₄ : K, al ≠ 0 → be ≠ 0 → be ≠ al → ∀ j : Fin 5,
      let kr : Fin 5 := match cfg with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4
      let r := r4Vec cfg (q₀ / al) (q₁ / be) (q₂ / (be - al)) y₃ y₄
      q1Eval L (fun m ↦ r (kr.succAbove m)) * b2Eval p₁ p₂ (fun m ↦ r (j.succAbove m)) =
      q1Eval (M j) (fun m ↦ r (j.succAbove m)) * b2Eval p₁ p₂ (fun m ↦ r (kr.succAbove m))) :
    ∀ m : Fin 4, L m = 0 := by
  let kr : Fin 5 := match cfg with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4
  have hlim (j : Fin 5) := r4_three_limits_any cfg hq0 hq1 hq2
    (fun v ↦ q1Eval L (fun m ↦ v (kr.succAbove m)) * b2Eval p₁ p₂ (fun m ↦ v (j.succAbove m)) -
      q1Eval (M j) (fun m ↦ v (j.succAbove m)) * b2Eval p₁ p₂ (fun m ↦ v (kr.succAbove m)))
    3
    (fun s v ↦ by simp only [q1Eval_smul, b2Eval_smul]; ring)
    (fun f ↦ ⟨q1EvalPoly L (fun m ↦ f (kr.succAbove m)) * b2EvalPoly p₁ p₂ (fun m ↦ f (j.succAbove m)) -
      q1EvalPoly (M j) (fun m ↦ f (j.succAbove m)) * b2EvalPoly p₁ p₂ (fun m ↦ f (kr.succAbove m)), fun t ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, eval_q1EvalPoly, eval_b2EvalPoly]⟩)
    (fun al be y₃ y₄ ha hb hab ↦ by
      have h' := h al be y₃ y₄ ha hb hab j
      rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;>
        exact sub_eq_zero.mpr h')
  have L1 (z₃ z₄ : K) (j : Fin 5) := sub_eq_zero.mp ((hlim j).1 z₃ z₄)
  have L2 (z₃ z₄ : K) (j : Fin 5) := sub_eq_zero.mp ((hlim j).2.1 z₃ z₄)
  have L3 (z₃ z₄ : K) (j : Fin 5) := sub_eq_zero.mp ((hlim j).2.2 z₃ z₄)
  rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl
  · change p₂ ≠ 0 at hp
    have e1 := L1 1 0 1
    have e2 := L1 1 0 4
    have e4 := L2 1 1 1
    have e5 := L3 1 1 2
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff,
      kr, r4Vec, q1Eval, b2Eval] at e1 e2 e4 e5
    have hL2 : L 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination -e2 - e1 : L 2 * p₂ = 0)).resolve_right hp
    have s03 : L 0 + L 3 = 0 :=
      (mul_eq_zero.mp (by rw [hL2] at e4; linear_combination e4 : (L 0 + L 3) * p₂ = 0)).resolve_right hp
    have s13 : L 1 + L 3 = 0 :=
      (mul_eq_zero.mp (by rw [hL2] at e5; linear_combination e5 : (L 1 + L 3) * p₂ = 0)).resolve_right hp
    by_cases hsum : p₁ + p₂ = 0
    · have hp1 : p₁ = -p₂ := by linear_combination hsum
      have e6 := L2 0 (-1) 2
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff,
        kr, r4Vec, q1Eval, b2Eval, hp1] at e6
      have d03 : L 0 - L 3 = 0 :=
        (mul_eq_zero.mp (by linear_combination e6 : (L 0 - L 3) * p₂ = 0)).resolve_right hp
      have hL0 : L 0 = 0 := by
        have h2 : (2 : K) * L 0 = 0 := by linear_combination s03 + d03
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      have hL3 : L 3 = 0 := by linear_combination s03 - hL0
      have hL1 : L 1 = 0 := by linear_combination s13 - hL3
      intro m; fin_cases m <;> assumption
    · have e6 := L1 0 1 1
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff,
        kr, r4Vec, q1Eval, b2Eval] at e6
      have hL3 : L 3 = 0 :=
        (mul_eq_zero.mp (by linear_combination -e6 : L 3 * (p₁ + p₂) = 0)).resolve_right hsum
      have hL0 : L 0 = 0 := by linear_combination s03 - hL3
      have hL1 : L 1 = 0 := by linear_combination s13 - hL3
      intro m; fin_cases m <;> assumption
  · change p₁ + p₂ ≠ 0 at hp
    have e1 := L2 1 0 1
    have e2 := L2 1 0 3
    have e3 := L2 0 1 0
    have e4 := L2 0 1 3
    have e5 := L1 1 1 0
    have e6 := L3 1 1 3
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff,
      kr, r4Vec, q1Eval, b2Eval] at e1 e2 e3 e4 e5 e6
    have hL0 : L 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination e1 + e2 : L 0 * (p₁ + p₂) = 0)).resolve_right hp
    have hL3 : L 3 = 0 :=
      (mul_eq_zero.mp (by linear_combination e3 + e4 : L 3 * (p₁ + p₂) = 0)).resolve_right hp
    have hL1 : L 1 = 0 :=
      (mul_eq_zero.mp (by rw [hL0, hL3] at e5; linear_combination -e5 : L 1 * (p₁ + p₂) = 0)).resolve_right hp
    have hL2 : L 2 = 0 :=
      (mul_eq_zero.mp (by rw [hL0, hL3] at e6; linear_combination -e6 : L 2 * (p₁ + p₂) = 0)).resolve_right hp
    intro m; fin_cases m <;> assumption
  · change p₂ ≠ 0 at hp
    have e1 := L3 0 1 0
    have e2 := L3 0 1 2
    have e3 := L1 1 1 0
    have e4 := L2 1 1 3
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff,
      kr, r4Vec, q1Eval, b2Eval] at e1 e2 e3 e4
    have hL1 : L 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination -e1 - e2 : L 1 * p₂ = 0)).resolve_right hp
    have s02 : L 0 + L 2 = 0 :=
      (mul_eq_zero.mp (by rw [hL1] at e3; linear_combination e3 : (L 0 + L 2) * p₂ = 0)).resolve_right hp
    have s03 : L 0 + L 3 = 0 :=
      (mul_eq_zero.mp (by rw [hL1] at e4; linear_combination e4 : (L 0 + L 3) * p₂ = 0)).resolve_right hp
    by_cases hsum : p₁ + p₂ = 0
    · have hp1 : p₁ = -p₂ := by linear_combination hsum
      have e5 := L1 0 1 0
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff,
        kr, r4Vec, q1Eval, b2Eval, hp1] at e5
      have hL2 : L 2 = 0 :=
        (mul_eq_zero.mp (by rw [hL1] at e5; linear_combination e5 : L 2 * p₂ = 0)).resolve_right hp
      have hL0 : L 0 = 0 := by linear_combination s02 - hL2
      have hL3 : L 3 = 0 := by linear_combination s03 - hL0
      intro m; fin_cases m <;> assumption
    · have e5 := L3 1 0 1
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff,
        kr, r4Vec, q1Eval, b2Eval] at e5
      have hL0 : L 0 = 0 :=
        (mul_eq_zero.mp (by linear_combination -e5 : L 0 * (p₁ + p₂) = 0)).resolve_right hsum
      have hL2 : L 2 = 0 := by linear_combination s02 - hL0
      have hL3 : L 3 = 0 := by linear_combination s03 - hL0
      intro m; fin_cases m <;> assumption

/-- **Arbitrary-`C` Degree-0 Killer (`omit = 0`)**: kills `C₀ = 0` in 2 evaluations! -/
theorem kill_deg0_arbM_omit0 {p₁ p₂ c₀ : K} (hp : p₁ ≠ 0 ∨ p₂ ≠ 0) {cM : Fin 5 → K}
    (h : ∀ r₁ r₂ r₃ r₄ : K, ∀ j : Fin 5,
      c₀ * b2Eval p₁ p₂ (fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) (j.succAbove m)) =
      cM j * b2Eval p₁ p₂ (fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) ((0 : Fin 5).succAbove m))) :
    c₀ = 0 := by
  have e1 := h 1 0 1 1 3
  have e2 := h 1 0 1 1 1
  simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, b2Eval] at e1 e2
  rcases hp with hp1 | hp2
  · exact (mul_eq_zero.mp (by linear_combination e1 : c₀ * p₁ = 0)).resolve_right hp1
  · exact (mul_eq_zero.mp (by linear_combination e2 : c₀ * p₂ = 0)).resolve_right hp2

/-- **Arbitrary-`C` Degree-0 Killer (`omit = 4`)**: kills `C₀ = 0` in 2 evaluations! -/
theorem kill_deg0_arbM_omit4 {p₁ p₂ c₀ : K} (hp : p₁ ≠ 0 ∨ p₂ ≠ 0) {cM : Fin 5 → K}
    (h : ∀ r₀ r₁ r₂ r₃ : K, ∀ j : Fin 5,
      c₀ * b2Eval p₁ p₂ (fun m ↦ (![r₀, r₁, r₂, r₃, 0] : Fin 5 → K) (j.succAbove m)) =
      cM j * b2Eval p₁ p₂ (fun m ↦ (![r₀, r₁, r₂, r₃, 0] : Fin 5 → K) ((4 : Fin 5).succAbove m))) :
    c₀ = 0 := by
  have e1 := h 1 1 0 1 1
  have e2 := h 1 1 0 1 3
  simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, b2Eval] at e1 e2
  rcases hp with hp1 | hp2
  · exact (mul_eq_zero.mp (by linear_combination e1 : c₀ * p₁ = 0)).resolve_right hp1
  · exact (mul_eq_zero.mp (by linear_combination e2 : c₀ * p₂ = 0)).resolve_right hp2

/-- **Arbitrary-`C` Degree-0 Killer (`R4`)**: kills `C₀ = 0` in 1 limit evaluation! -/
theorem kill_deg0_arbM_R4 [Infinite K] (cfg : Fin 3) {p₁ p₂ q₀ q₁ q₂ c₀ : K}
    (hp : R4Active cfg p₁ p₂) (hq0 : q₀ ≠ 0) (hq1 : q₁ ≠ 0) (hq2 : q₂ ≠ 0) {cM : Fin 5 → K}
    (h : ∀ al be y₃ y₄ : K, al ≠ 0 → be ≠ 0 → be ≠ al → ∀ j : Fin 5,
      let kr : Fin 5 := match cfg with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4
      let r := r4Vec cfg (q₀ / al) (q₁ / be) (q₂ / (be - al)) y₃ y₄
      c₀ * b2Eval p₁ p₂ (fun m ↦ r (j.succAbove m)) =
      cM j * b2Eval p₁ p₂ (fun m ↦ r (kr.succAbove m))) :
    c₀ = 0 := by
  let kr : Fin 5 := match cfg with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4
  have hlim (j : Fin 5) := r4_three_limits_any cfg hq0 hq1 hq2
    (fun v ↦ c₀ * b2Eval p₁ p₂ (fun m ↦ v (j.succAbove m)) -
      cM j * b2Eval p₁ p₂ (fun m ↦ v (kr.succAbove m)))
    2
    (fun s v ↦ by simp only [b2Eval_smul]; ring)
    (fun f ↦ ⟨Polynomial.C c₀ * b2EvalPoly p₁ p₂ (fun m ↦ f (j.succAbove m)) -
      Polynomial.C (cM j) * b2EvalPoly p₁ p₂ (fun m ↦ f (kr.succAbove m)), fun t ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_b2EvalPoly]⟩)
    (fun al be y₃ y₄ ha hb hab ↦ by
      have h' := h al be y₃ y₄ ha hb hab j
      rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;>
        exact sub_eq_zero.mpr h')
  rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl
  · change p₂ ≠ 0 at hp
    have e := sub_eq_zero.mp ((hlim 1).2.1 1 1)
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, kr, r4Vec, b2Eval] at e
    exact (mul_eq_zero.mp (by linear_combination e : c₀ * p₂ = 0)).resolve_right hp
  · change p₁ + p₂ ≠ 0 at hp
    have e := sub_eq_zero.mp ((hlim 0).1 1 1)
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, kr, r4Vec, b2Eval] at e
    exact (mul_eq_zero.mp (by linear_combination -e : c₀ * (p₁ + p₂) = 0)).resolve_right hp
  · change p₂ ≠ 0 at hp
    have e := sub_eq_zero.mp ((hlim 0).1 1 1)
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, kr, r4Vec, b2Eval] at e
    exact (mul_eq_zero.mp (by linear_combination e : c₀ * p₂ = 0)).resolve_right hp

end ArbMKillers

/-! ## Section 3: Scaling Extraction Bridges (`omit=0`, `alt`, `omit=4`, `R4`) -/

section ScalingBridges

variable {K : Type*} [Field K]

/-- For `omit = 0` (`a 0 ≠ 0`, non-alternating, non-`01`), given a `clearedFaceG` cross-equation
between `(d₁, C₁)` (vanishing for `|M| > m₁`) and `(d₂, C₂)` (vanishing for `|M| > m₂`),
at any `t : Fin 6 → K` with `pa(0)(u₀) ≠ 0` and `∀ j ∈ {1,2,3,4}, qb(j)(u₀) ≠ 0`,
extracts the exact `omit = 0` `![0, r₁, r₂, r₃, r₄]` leading-order equation for ALL `r₁, r₂, r₃, r₄ : K`! -/
theorem extract_omit0_of_cleared [Infinite K]
    (d₁ d₂ m₁ m₂ : ℕ) (hm₁ : m₁ ≤ 3) (hm₂ : m₂ ≤ 3)
    (C₁ C₂ : Finset (Fin 6) → Finset (Fin 4) → K)
    {a : Fin 4 → K} (ha0 : a 0 ≠ 0) {p₁ p₂ : K}
    (hvan₁ : ∀ W M, W.card + M.card = d₁ → m₁ < M.card → C₁ W M = 0)
    (hvan₂ : ∀ W M, W.card + M.card = d₂ → m₂ < M.card → C₂ W M = 0)
    (hcross : ∀ k₁ k₂ : Fin 5,
      clearedFaceG d₁ C₁ a p₁ p₂ k₁ * clearedFaceG d₂ C₂ a p₁ p₂ k₂ =
      clearedFaceG d₁ C₁ a p₁ p₂ k₂ * clearedFaceG d₂ C₂ a p₁ p₂ k₁)
    (t : Fin 6 → K)
    (hpa0 : eval (paramOmit0 a t 0) (paFace a 0) ≠ 0)
    (hqb : ∀ i : Fin 4, eval (paramOmit0 a t 0) (qbFace p₁ p₂ ((0 : Fin 5).succAbove i)) ≠ 0) :
    let u₀ := paramOmit0 a t 0
    ∀ (r₁ r₂ r₃ r₄ : K) (k₁ k₂ : Fin 5),
      let r : Fin 5 → K := ![0, r₁, r₂, r₃, r₄]
      let evalF (d mMax : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K) (k : Fin 5) : K :=
        ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
          if W.card + M.card = d ∧ M.card = mMax then
            C W M * (∏ s ∈ W, u₀ (faceW2Edge k s)) * (∏ m ∈ M, r (k.succAbove m))
          else 0
      evalF d₁ m₁ C₁ k₁ * evalF d₂ m₂ C₂ k₂ = evalF d₁ m₁ C₁ k₂ * evalF d₂ m₂ C₂ k₁ := by
  intro u₀ r₁ r₂ r₃ r₄ k₁ k₂ r evalF
  -- First prove for ALL `r₁, r₂, r₃, r₄ ≠ 0` by choosing `w i = -qb(i+1) / r_{i+1}`,
  -- then extend to all `K⁴` by Zariski continuity (polynomial identity in `r₁, r₂, r₃, r₄`)!
  have hnz : ∀ y₁ y₂ y₃ y₄ : K, y₁ ≠ 0 → y₂ ≠ 0 → y₃ ≠ 0 → y₄ ≠ 0 →
      let ry : Fin 5 → K := ![0, y₁, y₂, y₃, y₄]
      let evY (d mMax : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K) (k : Fin 5) : K :=
        ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
          if W.card + M.card = d ∧ M.card = mMax then
            C W M * (∏ s ∈ W, u₀ (faceW2Edge k s)) * (∏ m ∈ M, ry (k.succAbove m))
          else 0
      evY d₁ m₁ C₁ k₁ * evY d₂ m₂ C₂ k₂ = evY d₁ m₁ C₁ k₂ * evY d₂ m₂ C₂ k₁ := by
    intro y₁ y₂ y₃ y₄ hy1 hy2 hy3 hy4 ry evY
    let qv : Fin 4 → K := fun i ↦ eval u₀ (qbFace p₁ p₂ ((0 : Fin 5).succAbove i))
    let w : Fin 4 → K := ![(-qv 0) / y₁, (-qv 1) / y₂, (-qv 2) / y₃, (-qv 3) / y₄]
    have hw_ne : ∀ i : Fin 4, w i ≠ 0 := by
      intro i
      fin_cases i
      · exact div_ne_zero (neg_ne_zero.mpr (hqb 0)) hy1
      · exact div_ne_zero (neg_ne_zero.mpr (hqb 1)) hy2
      · exact div_ne_zero (neg_ne_zero.mpr (hqb 2)) hy3
      · exact div_ne_zero (neg_ne_zero.mpr (hqb 3)) hy4
    let v : Edge5 → K := paramOmit0 a 0 w
    have hpa_u0 (i : Fin 4) : eval u₀ (paFace a ((0 : Fin 5).succAbove i)) = 0 := by
      simpa [u₀] using paramOmit0_paFace ha0 t 0 i
    have hpa_v (i : Fin 4) : eval v (paFace a ((0 : Fin 5).succAbove i)) = w i := by
      simpa [v] using paramOmit0_paFace ha0 0 w i
    have hdiv (x y : K) (hx : x ≠ 0) : -x / (-x / y) = y := by
      rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ y (neg_ne_zero.mpr hx)]
    have hrat (i : Fin 4) : -qv i / w i = ry ((0 : Fin 5).succAbove i) := by
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact hdiv (qv 0) y₁ (hqb 0)
      · exact hdiv (qv 1) y₂ (hqb 1)
      · exact hdiv (qv 2) y₃ (hqb 2)
      · exact hdiv (qv 3) y₄ (hqb 3)
    let Sk (k : Fin 5) : Finset (Fin 4) := if k = 0 then Finset.univ else Finset.univ.erase 0
    have hSk_card (k : Fin 5) : (Sk k).card = if k = 0 then 4 else 3 := by
      by_cases hk : k = 0 <;> simp [Sk, hk]
    have hSk_ne0 (k : Fin 5) (m : Fin 4) (hm : m ∈ Sk k) : k.succAbove m ≠ 0 := by
      have hdec : ∀ (k : Fin 5) (m : Fin 4), (k = 0 ∨ m ≠ 0) → k.succAbove m ≠ 0 := by decide
      apply hdec k m
      by_cases hk : k = 0
      · exact Or.inl hk
      · exact Or.inr (by simpa [Sk, hk] using hm)
    have hex_sa0 (j : Fin 5) (hj : j ≠ 0) : ∃ i : Fin 4, j = (0 : Fin 5).succAbove i := by
      revert j hj; decide
    have hSk0 (k : Fin 5) (m : Fin 4) (hm : m ∈ Sk k) : eval u₀ (paFace a (k.succAbove m)) = 0 := by
      obtain ⟨i, hi⟩ := hex_sa0 (k.succAbove m) (hSk_ne0 k m hm)
      rw [hi]; exact hpa_u0 i
    have hcoeff_ev (d mMax : ℕ) (hmMax : mMax ≤ 3) (C : Finset (Fin 6) → Finset (Fin 4) → K)
        (hvan : ∀ W M, W.card + M.card = d → mMax < M.card → C W M = 0) (k : Fin 5) :
        (∀ j < (Sk k).card - mMax, (linePoly u₀ v (clearedFaceG d C a p₁ p₂ k)).coeff j = 0) ∧
        (linePoly u₀ v (clearedFaceG d C a p₁ p₂ k)).coeff ((Sk k).card - mMax) =
          (∏ m ∈ Finset.univ \ Sk k, eval u₀ (paFace a (k.succAbove m))) *
          (∏ m ∈ Sk k, eval v (paFace a (k.succAbove m))) * evY d mMax C k := by
      have hle : mMax ≤ (Sk k).card := by rw [hSk_card]; split_ifs <;> omega
      have hlc := linePoly_clearedFaceG_coeff d C a p₁ p₂ k u₀ v (Sk k) (hSk0 k) mMax hle hvan
      refine ⟨hlc.1, ?_⟩
      rw [hlc.2]
      dsimp only [evY]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      by_cases hdm : W.card + M.card = d ∧ M.card = mMax
      · by_cases hsub : M ⊆ Sk k
        · rw [ite_eq_left ⟨hdm.1, hdm.2, hsub⟩, ite_eq_left hdm]
          have hP : (∏ m ∈ Sk k, eval v (paFace a (k.succAbove m))) * (∏ m ∈ M, ry (k.succAbove m)) =
              (∏ m ∈ M, -eval u₀ (qbFace p₁ p₂ (k.succAbove m))) *
              (∏ m ∈ Sk k \ M, eval v (paFace a (k.succAbove m))) := by
            have hd : Disjoint M (Sk k \ M) := disjoint_sdiff_self_right
            have hu : M ∪ (Sk k \ M) = Sk k := Finset.union_sdiff_of_subset hsub
            conv_lhs => rw [← hu]
            rw [Finset.prod_union hd, mul_comm (∏ m ∈ M, _), mul_assoc,
              ← Finset.prod_mul_distrib, mul_comm]
            congr 1
            refine Finset.prod_congr rfl fun m hm ↦ ?_
            obtain ⟨i, hi⟩ := hex_sa0 (k.succAbove m) (hSk_ne0 k m (hsub hm))
            rw [hi, hpa_v i, ← hrat i]
            dsimp only [qv]
            exact mul_div_cancel₀ _ (hw_ne i)
          calc C W M * (∏ s ∈ W, u₀ (faceW2Edge k s)) *
                (∏ m ∈ M, -eval u₀ (qbFace p₁ p₂ (k.succAbove m))) *
                (∏ m ∈ Sk k \ M, eval v (paFace a (k.succAbove m))) *
                (∏ m ∈ Finset.univ \ Sk k, eval u₀ (paFace a (k.succAbove m)))
              = (∏ m ∈ Finset.univ \ Sk k, eval u₀ (paFace a (k.succAbove m))) *
                  ((∏ m ∈ M, -eval u₀ (qbFace p₁ p₂ (k.succAbove m))) *
                    (∏ m ∈ Sk k \ M, eval v (paFace a (k.succAbove m)))) *
                  (C W M * ∏ s ∈ W, u₀ (faceW2Edge k s)) := by ring
            _ = (∏ m ∈ Finset.univ \ Sk k, eval u₀ (paFace a (k.succAbove m))) *
                  ((∏ m ∈ Sk k, eval v (paFace a (k.succAbove m))) * (∏ m ∈ M, ry (k.succAbove m))) *
                  (C W M * ∏ s ∈ W, u₀ (faceW2Edge k s)) := by rw [← hP]
            _ = _ := by ring
        · rw [ite_eq_right (fun h ↦ hsub h.2.2), ite_eq_left hdm]
          have hex : ∃ m ∈ M, m ∉ Sk k := by
            by_contra hall; push Not at hall; exact hsub hall
          obtain ⟨m₀, hm₀M, hm₀S⟩ := hex
          have hk0 : k ≠ 0 := by intro h; simp [Sk, h] at hm₀S
          have hm₀0 : m₀ = 0 := by
            simp only [Sk, hk0, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hm₀S
            exact hm₀S
          have hkm : k.succAbove m₀ = 0 := by
            subst hm₀0; fin_cases k <;> simp_all
          have hprod0 : (∏ m ∈ M, ry (k.succAbove m)) = 0 :=
            Finset.prod_eq_zero hm₀M (by rw [hkm]; simp [ry])
          rw [hprod0, mul_zero, mul_zero]
      · rw [ite_eq_right (fun h ↦ hdm ⟨h.1, h.2.1⟩), ite_eq_right hdm, mul_zero]
    have hpoly_eq : linePoly u₀ v (clearedFaceG d₁ C₁ a p₁ p₂ k₁) * linePoly u₀ v (clearedFaceG d₂ C₂ a p₁ p₂ k₂) =
        linePoly u₀ v (clearedFaceG d₁ C₁ a p₁ p₂ k₂) * linePoly u₀ v (clearedFaceG d₂ C₂ a p₁ p₂ k₁) := by
      rw [← map_mul, ← map_mul, hcross k₁ k₂]
    have hc1 := hcoeff_ev d₁ m₁ hm₁ C₁ hvan₁ k₁
    have hc2 := hcoeff_ev d₂ m₂ hm₂ C₂ hvan₂ k₂
    have hc3 := hcoeff_ev d₁ m₁ hm₁ C₁ hvan₁ k₂
    have hc4 := hcoeff_ev d₂ m₂ hm₂ C₂ hvan₂ k₁
    have hdeg_eq : ((Sk k₁).card - m₁) + ((Sk k₂).card - m₂) = ((Sk k₂).card - m₁) + ((Sk k₁).card - m₂) := by
      have h1 : m₁ ≤ (Sk k₁).card := by rw [hSk_card]; split_ifs <;> omega
      have h2 : m₂ ≤ (Sk k₂).card := by rw [hSk_card]; split_ifs <;> omega
      have h3 : m₁ ≤ (Sk k₂).card := by rw [hSk_card]; split_ifs <;> omega
      have h4 : m₂ ≤ (Sk k₁).card := by rw [hSk_card]; split_ifs <;> omega
      omega
    have hmul_coeff (F H : Polynomial K) (a₁ a₂ : ℕ)
        (hF : ∀ j < a₁, F.coeff j = 0) (hH : ∀ j < a₂, H.coeff j = 0) :
        (F * H).coeff (a₁ + a₂) = F.coeff a₁ * H.coeff a₂ := by
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (a₁, a₂)]
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        by_cases hlt : x.1 < a₁
        · rw [hF x.1 hlt, zero_mul]
        · rw [hH x.2 (by by_contra hge; apply hne; ext <;> omega), mul_zero]
      · intro h; exact absurd (by simp : (a₁, a₂) ∈ Finset.antidiagonal (a₁ + a₂)) h
    have hextr := congrArg (fun p : Polynomial K ↦ p.coeff (((Sk k₁).card - m₁) + ((Sk k₂).card - m₂))) hpoly_eq
    rw [hmul_coeff _ _ _ _ hc1.1 hc2.1, hdeg_eq, hmul_coeff _ _ _ _ hc3.1 hc4.1,
      hc1.2, hc2.2, hc3.2, hc4.2] at hextr
    have hscale_ne (k : Fin 5) :
        (∏ m ∈ Finset.univ \ Sk k, eval u₀ (paFace a (k.succAbove m))) *
        (∏ m ∈ Sk k, eval v (paFace a (k.succAbove m))) ≠ 0 := by
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_) (Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_)
      · have hk0 : k ≠ 0 := by intro h; simp [Sk, h] at hm
        have hm0 : m = 0 := by simp [Sk, hk0] at hm; exact hm
        have hkm : k.succAbove m = 0 := by subst hm0; fin_cases k <;> simp_all
        rw [hkm]; exact hpa0
      · obtain ⟨i, hi⟩ := hex_sa0 (k.succAbove m) (hSk_ne0 k m hm)
        rw [hi, hpa_v i]; exact hw_ne i
    have hfac :
        ((∏ m ∈ Finset.univ \ Sk k₁, eval u₀ (paFace a (k₁.succAbove m))) *
          (∏ m ∈ Sk k₁, eval v (paFace a (k₁.succAbove m))) *
         ((∏ m ∈ Finset.univ \ Sk k₂, eval u₀ (paFace a (k₂.succAbove m))) *
          (∏ m ∈ Sk k₂, eval v (paFace a (k₂.succAbove m))))) *
        (evY d₁ m₁ C₁ k₁ * evY d₂ m₂ C₂ k₂ - evY d₁ m₁ C₁ k₂ * evY d₂ m₂ C₂ k₁) = 0 := by
      linear_combination hextr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (hscale_ne k₁) (hscale_ne k₂)))
  -- Lift from `(K×)⁴` to all `K⁴` via `MvPolynomial (Fin 4) K`!
  let Rpoly (j : Fin 5) : MvPolynomial (Fin 4) K :=
    match j with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => X 0 | ⟨2, _⟩ => X 1 | ⟨3, _⟩ => X 2 | ⟨4, _⟩ => X 3
  let Fpoly (d mMax : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K) (k : Fin 5) : MvPolynomial (Fin 4) K :=
    ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
      if W.card + M.card = d ∧ M.card = mMax then
        MvPolynomial.C (C W M * ∏ s ∈ W, u₀ (faceW2Edge k s)) * ∏ m ∈ M, Rpoly (k.succAbove m)
      else 0
  let D : MvPolynomial (Fin 4) K :=
    Fpoly d₁ m₁ C₁ k₁ * Fpoly d₂ m₂ C₂ k₂ - Fpoly d₁ m₁ C₁ k₂ * Fpoly d₂ m₂ C₂ k₁
  have hev_F (d mMax : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K) (k : Fin 5) (y : Fin 4 → K) :
      eval y (Fpoly d mMax C k) =
        ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
          if W.card + M.card = d ∧ M.card = mMax then
            C W M * (∏ s ∈ W, u₀ (faceW2Edge k s)) *
              ∏ m ∈ M, (![0, y 0, y 1, y 2, y 3] : Fin 5 → K) (k.succAbove m)
          else 0 := by
    simp only [Fpoly, map_sum]
    refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
    split_ifs
    · simp only [map_mul, eval_C, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      generalize k.succAbove m = j
      fin_cases j <;> simp [Rpoly]
    · simp
  have hD_mul0 : D * (X 0 * X 1 * X 2 * X 3) = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [map_mul, map_zero]
    by_cases hy : y 0 ≠ 0 ∧ y 1 ≠ 0 ∧ y 2 ≠ 0 ∧ y 3 ≠ 0
    · have hD0 : eval y D = 0 := by
        simp only [D, map_sub, map_mul, hev_F]
        exact sub_eq_zero.mpr (hnz (y 0) (y 1) (y 2) (y 3) hy.1 hy.2.1 hy.2.2.1 hy.2.2.2)
      rw [hD0, zero_mul]
    · have hprod0 : eval y (X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) K) = 0 := by
        simp only [map_mul, eval_X]
        by_contra hne
        exact hy ⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne)),
          right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne)),
          right_ne_zero_of_mul (left_ne_zero_of_mul hne), right_ne_zero_of_mul hne⟩
      rw [hprod0, mul_zero]
  have hXne : (X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (X_ne_zero 2)) (X_ne_zero 3)
  have hD0 : D = 0 := (mul_eq_zero.mp hD_mul0).resolve_right hXne
  have hev := congrArg (MvPolynomial.eval ![r₁, r₂, r₃, r₄]) hD0
  simp only [D, map_sub, map_mul, map_zero, hev_F, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hev
  exact sub_eq_zero.mp hev

/-- Exact mirror of `extract_omit0_of_cleared` for `omit = 4` (`a 3 ≠ 0`, `pa(4)(u₀) ≠ 0`)! -/
theorem extract_omit4_of_cleared [Infinite K]
    (d₁ d₂ m₁ m₂ : ℕ) (hm₁ : m₁ ≤ 3) (hm₂ : m₂ ≤ 3)
    (C₁ C₂ : Finset (Fin 6) → Finset (Fin 4) → K)
    {a : Fin 4 → K} (ha3 : a 3 ≠ 0) {p₁ p₂ : K}
    (hvan₁ : ∀ W M, W.card + M.card = d₁ → m₁ < M.card → C₁ W M = 0)
    (hvan₂ : ∀ W M, W.card + M.card = d₂ → m₂ < M.card → C₂ W M = 0)
    (hcross : ∀ k₁ k₂ : Fin 5,
      clearedFaceG d₁ C₁ a p₁ p₂ k₁ * clearedFaceG d₂ C₂ a p₁ p₂ k₂ =
      clearedFaceG d₁ C₁ a p₁ p₂ k₂ * clearedFaceG d₂ C₂ a p₁ p₂ k₁)
    (t : Fin 6 → K)
    (hpa4 : eval (paramOmit4 a t 0) (paFace a 4) ≠ 0)
    (hqb : ∀ i : Fin 4, eval (paramOmit4 a t 0) (qbFace p₁ p₂ ((4 : Fin 5).succAbove i)) ≠ 0) :
    let u₀ := paramOmit4 a t 0
    ∀ (r₀ r₁ r₂ r₃ : K) (k₁ k₂ : Fin 5),
      let r : Fin 5 → K := ![r₀, r₁, r₂, r₃, 0]
      let evalF (d mMax : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K) (k : Fin 5) : K :=
        ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
          if W.card + M.card = d ∧ M.card = mMax then
            C W M * (∏ s ∈ W, u₀ (faceW2Edge k s)) * (∏ m ∈ M, r (k.succAbove m))
          else 0
      evalF d₁ m₁ C₁ k₁ * evalF d₂ m₂ C₂ k₂ = evalF d₁ m₁ C₁ k₂ * evalF d₂ m₂ C₂ k₁ := by
  intro u₀ r₀ r₁ r₂ r₃ k₁ k₂ r evalF
  have hnz : ∀ y₀ y₁ y₂ y₃ : K, y₀ ≠ 0 → y₁ ≠ 0 → y₂ ≠ 0 → y₃ ≠ 0 →
      let ry : Fin 5 → K := ![y₀, y₁, y₂, y₃, 0]
      let evY (d mMax : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K) (k : Fin 5) : K :=
        ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
          if W.card + M.card = d ∧ M.card = mMax then
            C W M * (∏ s ∈ W, u₀ (faceW2Edge k s)) * (∏ m ∈ M, ry (k.succAbove m))
          else 0
      evY d₁ m₁ C₁ k₁ * evY d₂ m₂ C₂ k₂ = evY d₁ m₁ C₁ k₂ * evY d₂ m₂ C₂ k₁ := by
    intro y₀ y₁ y₂ y₃ hy0 hy1 hy2 hy3 ry evY
    let qv : Fin 4 → K := fun i ↦ eval u₀ (qbFace p₁ p₂ ((4 : Fin 5).succAbove i))
    let w : Fin 4 → K := ![(-qv 0) / y₀, (-qv 1) / y₁, (-qv 2) / y₂, (-qv 3) / y₃]
    have hw_ne : ∀ i : Fin 4, w i ≠ 0 := by
      intro i; fin_cases i
      · exact div_ne_zero (neg_ne_zero.mpr (hqb 0)) hy0
      · exact div_ne_zero (neg_ne_zero.mpr (hqb 1)) hy1
      · exact div_ne_zero (neg_ne_zero.mpr (hqb 2)) hy2
      · exact div_ne_zero (neg_ne_zero.mpr (hqb 3)) hy3
    let v : Edge5 → K := paramOmit4 a 0 w
    have hpa_u0 (i : Fin 4) : eval u₀ (paFace a ((4 : Fin 5).succAbove i)) = 0 := by
      simpa [u₀] using paramOmit4_paFace ha3 t 0 i
    have hpa_v (i : Fin 4) : eval v (paFace a ((4 : Fin 5).succAbove i)) = w i := by
      simpa [v] using paramOmit4_paFace ha3 0 w i
    have hdiv (x y : K) (hx : x ≠ 0) : -x / (-x / y) = y := by
      rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ y (neg_ne_zero.mpr hx)]
    have hrat (i : Fin 4) : -qv i / w i = ry ((4 : Fin 5).succAbove i) := by
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact hdiv (qv 0) y₀ (hqb 0)
      · exact hdiv (qv 1) y₁ (hqb 1)
      · exact hdiv (qv 2) y₂ (hqb 2)
      · exact hdiv (qv 3) y₃ (hqb 3)
    let Sk (k : Fin 5) : Finset (Fin 4) := if k = 4 then Finset.univ else Finset.univ.erase 3
    have hSk_card (k : Fin 5) : (Sk k).card = if k = 4 then 4 else 3 := by
      by_cases hk : k = 4 <;> simp [Sk, hk]
    have hSk_ne4 (k : Fin 5) (m : Fin 4) (hm : m ∈ Sk k) : k.succAbove m ≠ 4 := by
      have hdec : ∀ (k : Fin 5) (m : Fin 4), (k = 4 ∨ m ≠ 3) → k.succAbove m ≠ 4 := by decide
      apply hdec k m
      by_cases hk : k = 4
      · exact Or.inl hk
      · exact Or.inr (by simpa [Sk, hk] using hm)
    have hex_sa4 (j : Fin 5) (hj : j ≠ 4) : ∃ i : Fin 4, j = (4 : Fin 5).succAbove i := by
      revert j hj; decide
    have hSk0 (k : Fin 5) (m : Fin 4) (hm : m ∈ Sk k) : eval u₀ (paFace a (k.succAbove m)) = 0 := by
      obtain ⟨i, hi⟩ := hex_sa4 (k.succAbove m) (hSk_ne4 k m hm)
      rw [hi]; exact hpa_u0 i
    have hcoeff_ev (d mMax : ℕ) (hmMax : mMax ≤ 3) (C : Finset (Fin 6) → Finset (Fin 4) → K)
        (hvan : ∀ W M, W.card + M.card = d → mMax < M.card → C W M = 0) (k : Fin 5) :
        (∀ j < (Sk k).card - mMax, (linePoly u₀ v (clearedFaceG d C a p₁ p₂ k)).coeff j = 0) ∧
        (linePoly u₀ v (clearedFaceG d C a p₁ p₂ k)).coeff ((Sk k).card - mMax) =
          (∏ m ∈ Finset.univ \ Sk k, eval u₀ (paFace a (k.succAbove m))) *
          (∏ m ∈ Sk k, eval v (paFace a (k.succAbove m))) * evY d mMax C k := by
      have hle : mMax ≤ (Sk k).card := by rw [hSk_card]; split_ifs <;> omega
      have hlc := linePoly_clearedFaceG_coeff d C a p₁ p₂ k u₀ v (Sk k) (hSk0 k) mMax hle hvan
      refine ⟨hlc.1, ?_⟩
      rw [hlc.2]; dsimp only [evY]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      by_cases hdm : W.card + M.card = d ∧ M.card = mMax
      · by_cases hsub : M ⊆ Sk k
        · rw [ite_eq_left ⟨hdm.1, hdm.2, hsub⟩, ite_eq_left hdm]
          have hP : (∏ m ∈ Sk k, eval v (paFace a (k.succAbove m))) * (∏ m ∈ M, ry (k.succAbove m)) =
              (∏ m ∈ M, -eval u₀ (qbFace p₁ p₂ (k.succAbove m))) *
              (∏ m ∈ Sk k \ M, eval v (paFace a (k.succAbove m))) := by
            have hd : Disjoint M (Sk k \ M) := disjoint_sdiff_self_right
            have hu : M ∪ (Sk k \ M) = Sk k := Finset.union_sdiff_of_subset hsub
            conv_lhs => rw [← hu]
            rw [Finset.prod_union hd, mul_comm (∏ m ∈ M, _), mul_assoc,
              ← Finset.prod_mul_distrib, mul_comm]
            congr 1
            refine Finset.prod_congr rfl fun m hm ↦ ?_
            obtain ⟨i, hi⟩ := hex_sa4 (k.succAbove m) (hSk_ne4 k m (hsub hm))
            rw [hi, hpa_v i, ← hrat i]; dsimp only [qv]
            exact mul_div_cancel₀ _ (hw_ne i)
          calc C W M * (∏ s ∈ W, u₀ (faceW2Edge k s)) *
                (∏ m ∈ M, -eval u₀ (qbFace p₁ p₂ (k.succAbove m))) *
                (∏ m ∈ Sk k \ M, eval v (paFace a (k.succAbove m))) *
                (∏ m ∈ Finset.univ \ Sk k, eval u₀ (paFace a (k.succAbove m)))
              = (∏ m ∈ Finset.univ \ Sk k, eval u₀ (paFace a (k.succAbove m))) *
                  ((∏ m ∈ M, -eval u₀ (qbFace p₁ p₂ (k.succAbove m))) *
                    (∏ m ∈ Sk k \ M, eval v (paFace a (k.succAbove m)))) *
                  (C W M * ∏ s ∈ W, u₀ (faceW2Edge k s)) := by ring
            _ = (∏ m ∈ Finset.univ \ Sk k, eval u₀ (paFace a (k.succAbove m))) *
                  ((∏ m ∈ Sk k, eval v (paFace a (k.succAbove m))) * (∏ m ∈ M, ry (k.succAbove m))) *
                  (C W M * ∏ s ∈ W, u₀ (faceW2Edge k s)) := by rw [← hP]
            _ = _ := by ring
        · rw [ite_eq_right (fun h ↦ hsub h.2.2), ite_eq_left hdm]
          have hex : ∃ m ∈ M, m ∉ Sk k := by by_contra hall; push Not at hall; exact hsub hall
          obtain ⟨m₀, hm₀M, hm₀S⟩ := hex
          have hk4 : k ≠ 4 := by intro h; simp [Sk, h] at hm₀S
          have hm₀3 : m₀ = 3 := by
            simp only [Sk, hk4, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hm₀S
            exact hm₀S
          have hkm : k.succAbove m₀ = 4 := by subst hm₀3; fin_cases k <;> simp_all
          have hprod0 : (∏ m ∈ M, ry (k.succAbove m)) = 0 :=
            Finset.prod_eq_zero hm₀M (by rw [hkm]; simp [ry])
          rw [hprod0, mul_zero, mul_zero]
      · rw [ite_eq_right (fun h ↦ hdm ⟨h.1, h.2.1⟩), ite_eq_right hdm, mul_zero]
    have hpoly_eq : linePoly u₀ v (clearedFaceG d₁ C₁ a p₁ p₂ k₁) * linePoly u₀ v (clearedFaceG d₂ C₂ a p₁ p₂ k₂) =
        linePoly u₀ v (clearedFaceG d₁ C₁ a p₁ p₂ k₂) * linePoly u₀ v (clearedFaceG d₂ C₂ a p₁ p₂ k₁) := by
      rw [← map_mul, ← map_mul, hcross k₁ k₂]
    have hc1 := hcoeff_ev d₁ m₁ hm₁ C₁ hvan₁ k₁
    have hc2 := hcoeff_ev d₂ m₂ hm₂ C₂ hvan₂ k₂
    have hc3 := hcoeff_ev d₁ m₁ hm₁ C₁ hvan₁ k₂
    have hc4 := hcoeff_ev d₂ m₂ hm₂ C₂ hvan₂ k₁
    have hdeg_eq : ((Sk k₁).card - m₁) + ((Sk k₂).card - m₂) = ((Sk k₂).card - m₁) + ((Sk k₁).card - m₂) := by
      have h1 : m₁ ≤ (Sk k₁).card := by rw [hSk_card]; split_ifs <;> omega
      have h2 : m₂ ≤ (Sk k₂).card := by rw [hSk_card]; split_ifs <;> omega
      have h3 : m₁ ≤ (Sk k₂).card := by rw [hSk_card]; split_ifs <;> omega
      have h4 : m₂ ≤ (Sk k₁).card := by rw [hSk_card]; split_ifs <;> omega
      omega
    have hmul_coeff (F H : Polynomial K) (a₁ a₂ : ℕ)
        (hF : ∀ j < a₁, F.coeff j = 0) (hH : ∀ j < a₂, H.coeff j = 0) :
        (F * H).coeff (a₁ + a₂) = F.coeff a₁ * H.coeff a₂ := by
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (a₁, a₂)]
      · intro x hx hne; rw [Finset.mem_antidiagonal] at hx
        by_cases hlt : x.1 < a₁
        · rw [hF x.1 hlt, zero_mul]
        · rw [hH x.2 (by by_contra hge; apply hne; ext <;> omega), mul_zero]
      · intro h; exact absurd (by simp : (a₁, a₂) ∈ Finset.antidiagonal (a₁ + a₂)) h
    have hextr := congrArg (fun p : Polynomial K ↦ p.coeff (((Sk k₁).card - m₁) + ((Sk k₂).card - m₂))) hpoly_eq
    rw [hmul_coeff _ _ _ _ hc1.1 hc2.1, hdeg_eq, hmul_coeff _ _ _ _ hc3.1 hc4.1,
      hc1.2, hc2.2, hc3.2, hc4.2] at hextr
    have hscale_ne (k : Fin 5) :
        (∏ m ∈ Finset.univ \ Sk k, eval u₀ (paFace a (k.succAbove m))) *
        (∏ m ∈ Sk k, eval v (paFace a (k.succAbove m))) ≠ 0 := by
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_) (Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_)
      · have hk4 : k ≠ 4 := by intro h; simp [Sk, h] at hm
        have hm3 : m = 3 := by simp [Sk, hk4] at hm; exact hm
        have hkm : k.succAbove m = 4 := by subst hm3; fin_cases k <;> simp_all
        rw [hkm]; exact hpa4
      · obtain ⟨i, hi⟩ := hex_sa4 (k.succAbove m) (hSk_ne4 k m hm)
        rw [hi, hpa_v i]; exact hw_ne i
    have hfac :
        ((∏ m ∈ Finset.univ \ Sk k₁, eval u₀ (paFace a (k₁.succAbove m))) *
          (∏ m ∈ Sk k₁, eval v (paFace a (k₁.succAbove m))) *
         ((∏ m ∈ Finset.univ \ Sk k₂, eval u₀ (paFace a (k₂.succAbove m))) *
          (∏ m ∈ Sk k₂, eval v (paFace a (k₂.succAbove m))))) *
        (evY d₁ m₁ C₁ k₁ * evY d₂ m₂ C₂ k₂ - evY d₁ m₁ C₁ k₂ * evY d₂ m₂ C₂ k₁) = 0 := by
      linear_combination hextr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (hscale_ne k₁) (hscale_ne k₂)))
  let Rpoly (j : Fin 5) : MvPolynomial (Fin 4) K :=
    match j with | ⟨0, _⟩ => X 0 | ⟨1, _⟩ => X 1 | ⟨2, _⟩ => X 2 | ⟨3, _⟩ => X 3 | ⟨4, _⟩ => 0
  let Fpoly (d mMax : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K) (k : Fin 5) : MvPolynomial (Fin 4) K :=
    ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
      if W.card + M.card = d ∧ M.card = mMax then
        MvPolynomial.C (C W M * ∏ s ∈ W, u₀ (faceW2Edge k s)) * ∏ m ∈ M, Rpoly (k.succAbove m)
      else 0
  let D : MvPolynomial (Fin 4) K :=
    Fpoly d₁ m₁ C₁ k₁ * Fpoly d₂ m₂ C₂ k₂ - Fpoly d₁ m₁ C₁ k₂ * Fpoly d₂ m₂ C₂ k₁
  have hev_F (d mMax : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K) (k : Fin 5) (y : Fin 4 → K) :
      eval y (Fpoly d mMax C k) =
        ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
          if W.card + M.card = d ∧ M.card = mMax then
            C W M * (∏ s ∈ W, u₀ (faceW2Edge k s)) *
              ∏ m ∈ M, (![y 0, y 1, y 2, y 3, 0] : Fin 5 → K) (k.succAbove m)
          else 0 := by
    simp only [Fpoly, map_sum]
    refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
    split_ifs
    · simp only [map_mul, eval_C, map_prod]
      congr 1; refine Finset.prod_congr rfl fun m _ ↦ ?_
      generalize k.succAbove m = j; fin_cases j <;> simp [Rpoly]
    · simp
  have hD_mul0 : D * (X 0 * X 1 * X 2 * X 3) = 0 := by
    apply MvPolynomial.funext; intro y; rw [map_mul, map_zero]
    by_cases hy : y 0 ≠ 0 ∧ y 1 ≠ 0 ∧ y 2 ≠ 0 ∧ y 3 ≠ 0
    · have hD0 : eval y D = 0 := by
        simp only [D, map_sub, map_mul, hev_F]
        exact sub_eq_zero.mpr (hnz (y 0) (y 1) (y 2) (y 3) hy.1 hy.2.1 hy.2.2.1 hy.2.2.2)
      rw [hD0, zero_mul]
    · have hprod0 : eval y (X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) K) = 0 := by
        simp only [map_mul, eval_X]
        by_contra hne
        exact hy ⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne)),
          right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne)),
          right_ne_zero_of_mul (left_ne_zero_of_mul hne), right_ne_zero_of_mul hne⟩
      rw [hprod0, mul_zero]
  have hXne : (X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (X_ne_zero 2)) (X_ne_zero 3)
  have hD0 : D = 0 := (mul_eq_zero.mp hD_mul0).resolve_right hXne
  have hev := congrArg (MvPolynomial.eval ![r₀, r₁, r₂, r₃]) hD0
  simp only [D, map_sub, map_mul, map_zero, hev_F, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hev
  exact sub_eq_zero.mp hev

/-- For **alternating** `a = (t₀, -t₀, t₀, -t₀)` (`a 0 ≠ 0, a 1 = -a 0, a 2 = a 0, a 3 = -a 0`):
under `paramOmit0 a t (ε • w)`, ALL FIVE `paFace a j` vanish at `ε = 0`, and `eval v (paFace a j)`
equals `![w 0 - w 1 + w 2 - w 3, w 0, w 1, w 2, w 3] j`!
Thus for ANY `w : Fin 4 → K` with `w 0 - w 1 + w 2 - w 3 ≠ 0` and `∀ i, w i ≠ 0`,
we obtain the EXACT leading-order equation for `r = ![-q₀ / (w₀-w₁+w₂-w₃), -q₁/w₀, -q₂/w₁, -q₃/w₂, -q₄/w₃]`! -/
theorem extract_alt_of_cleared
    (d₁ d₂ m₁ m₂ : ℕ) (hm₁ : m₁ ≤ 4) (hm₂ : m₂ ≤ 4)
    (C₁ C₂ : Finset (Fin 6) → Finset (Fin 4) → K)
    {a : Fin 4 → K} (ha0 : a 0 ≠ 0) (ha1 : a 1 = -a 0) (ha2 : a 2 = a 0) (ha3 : a 3 = -a 0)
    {p₁ p₂ : K}
    (hvan₁ : ∀ W M, W.card + M.card = d₁ → m₁ < M.card → C₁ W M = 0)
    (hvan₂ : ∀ W M, W.card + M.card = d₂ → m₂ < M.card → C₂ W M = 0)
    (hcross : ∀ k₁ k₂ : Fin 5,
      clearedFaceG d₁ C₁ a p₁ p₂ k₁ * clearedFaceG d₂ C₂ a p₁ p₂ k₂ =
      clearedFaceG d₁ C₁ a p₁ p₂ k₂ * clearedFaceG d₂ C₂ a p₁ p₂ k₁)
    (t : Fin 6 → K) :
    let u₀ := paramOmit0 a t 0
    ∀ (w : Fin 4 → K), (w 0 - w 1 + w 2 - w 3 ≠ 0) → (∀ i : Fin 4, w i ≠ 0) →
    ∀ (k₁ k₂ : Fin 5),
      let W5 : Fin 5 → K := ![w 0 - w 1 + w 2 - w 3, w 0, w 1, w 2, w 3]
      let r : Fin 5 → K := fun j ↦ -eval u₀ (qbFace p₁ p₂ j) / W5 j
      let evalF (d mMax : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K) (k : Fin 5) : K :=
        ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
          if W.card + M.card = d ∧ M.card = mMax then
            C W M * (∏ s ∈ W, u₀ (faceW2Edge k s)) * (∏ m ∈ M, r (k.succAbove m))
          else 0
      evalF d₁ m₁ C₁ k₁ * evalF d₂ m₂ C₂ k₂ = evalF d₁ m₁ C₁ k₂ * evalF d₂ m₂ C₂ k₁ := by
  intro u₀ w hw_alt hw k₁ k₂ W5 r evalF
  have ha_sum : ∑ m : Fin 4, a m = 0 := by rw [Fin.sum_univ_four, ha1, ha2, ha3]; ring
  let v : Edge5 → K := paramOmit0 a 0 w
  have hpa_u0 (j : Fin 5) : eval u₀ (paFace a j) = 0 := by
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · dsimp only [u₀]; rw [paramOmit0_paFace_zero ha_sum ha0 t 0]; simp [ha1, ha2, ha3]
    · exact paramOmit0_paFace ha0 t 0 0
    · exact paramOmit0_paFace ha0 t 0 1
    · exact paramOmit0_paFace ha0 t 0 2
    · exact paramOmit0_paFace ha0 t 0 3
  have hpa_v (j : Fin 5) : eval v (paFace a j) = W5 j := by
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · dsimp only [v]; rw [paramOmit0_paFace_zero ha_sum ha0 0 w]
      simp only [W5, Pi.zero_apply, ha1, ha2, ha3, Matrix.cons_val_zero]
      field_simp [ha0]; ring
    · simpa [W5] using paramOmit0_paFace ha0 0 w 0
    · simpa [W5] using paramOmit0_paFace ha0 0 w 1
    · simpa [W5] using paramOmit0_paFace ha0 0 w 2
    · simpa [W5] using paramOmit0_paFace ha0 0 w 3
  have hW5_ne (j : Fin 5) : W5 j ≠ 0 := by
    fin_cases j
    · exact hw_alt
    · exact hw 0
    · exact hw 1
    · exact hw 2
    · exact hw 3
  have hcoeff_ev (d mMax : ℕ) (hmMax : mMax ≤ 4) (C : Finset (Fin 6) → Finset (Fin 4) → K)
      (hvan : ∀ W M, W.card + M.card = d → mMax < M.card → C W M = 0) (k : Fin 5) :
      (∀ j < 4 - mMax, (linePoly u₀ v (clearedFaceG d C a p₁ p₂ k)).coeff j = 0) ∧
      (linePoly u₀ v (clearedFaceG d C a p₁ p₂ k)).coeff (4 - mMax) =
        (∏ m : Fin 4, W5 (k.succAbove m)) * evalF d mMax C k := by
    have hlc := linePoly_clearedFaceG_coeff d C a p₁ p₂ k u₀ v Finset.univ
      (fun m _ ↦ hpa_u0 _) mMax (by simpa using hmMax) hvan
    simp only [Finset.card_univ, Fintype.card_fin, Finset.sdiff_self, Finset.prod_empty, mul_one,
      Finset.subset_univ, and_true] at hlc
    refine ⟨hlc.1, ?_⟩
    rw [hlc.2]; dsimp only [evalF]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    by_cases hdm : W.card + M.card = d ∧ M.card = mMax
    · rw [ite_eq_left hdm, ite_eq_left hdm]
      have hP : (∏ m : Fin 4, W5 (k.succAbove m)) * (∏ m ∈ M, r (k.succAbove m)) =
          (∏ m ∈ M, -eval u₀ (qbFace p₁ p₂ (k.succAbove m))) *
          (∏ m ∈ Finset.univ \ M, eval v (paFace a (k.succAbove m))) := by
        have hd : Disjoint M (Finset.univ \ M) := disjoint_sdiff_self_right
        have hu : M ∪ (Finset.univ \ M) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ M)
        conv_lhs => rw [← hu]
        rw [Finset.prod_union hd, mul_comm (∏ m ∈ M, _), mul_assoc, ← Finset.prod_mul_distrib, mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun m _ ↦ ?_
          dsimp only [r]; exact mul_div_cancel₀ _ (hW5_ne _)
        · exact Finset.prod_congr rfl fun m _ ↦ (hpa_v _).symm
      calc C W M * (∏ s ∈ W, u₀ (faceW2Edge k s)) *
            (∏ m ∈ M, -eval u₀ (qbFace p₁ p₂ (k.succAbove m))) *
            (∏ m ∈ Finset.univ \ M, eval v (paFace a (k.succAbove m)))
          = ((∏ m ∈ M, -eval u₀ (qbFace p₁ p₂ (k.succAbove m))) *
              (∏ m ∈ Finset.univ \ M, eval v (paFace a (k.succAbove m)))) *
            (C W M * ∏ s ∈ W, u₀ (faceW2Edge k s)) := by ring
        _ = ((∏ m : Fin 4, W5 (k.succAbove m)) * (∏ m ∈ M, r (k.succAbove m))) *
            (C W M * ∏ s ∈ W, u₀ (faceW2Edge k s)) := by rw [← hP]
        _ = _ := by ring
    · rw [ite_eq_right hdm, ite_eq_right hdm, mul_zero]
  have hpoly_eq : linePoly u₀ v (clearedFaceG d₁ C₁ a p₁ p₂ k₁) * linePoly u₀ v (clearedFaceG d₂ C₂ a p₁ p₂ k₂) =
      linePoly u₀ v (clearedFaceG d₁ C₁ a p₁ p₂ k₂) * linePoly u₀ v (clearedFaceG d₂ C₂ a p₁ p₂ k₁) := by
    rw [← map_mul, ← map_mul, hcross k₁ k₂]
  have hc1 := hcoeff_ev d₁ m₁ hm₁ C₁ hvan₁ k₁
  have hc2 := hcoeff_ev d₂ m₂ hm₂ C₂ hvan₂ k₂
  have hc3 := hcoeff_ev d₁ m₁ hm₁ C₁ hvan₁ k₂
  have hc4 := hcoeff_ev d₂ m₂ hm₂ C₂ hvan₂ k₁
  have hextr := coeff_cross_of_vanish (4 - m₁) (4 - m₂) hc1.1 hc3.1 hc4.1 hc2.1 hpoly_eq
  rw [hc1.2, hc2.2, hc3.2, hc4.2] at hextr
  have hne : (∏ m : Fin 4, W5 (k₁.succAbove m)) * (∏ m : Fin 4, W5 (k₂.succAbove m)) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hW5_ne _)
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hW5_ne _)
  have hfac : ((∏ m : Fin 4, W5 (k₁.succAbove m)) * (∏ m : Fin 4, W5 (k₂.succAbove m))) *
      (evalF d₁ m₁ C₁ k₁ * evalF d₂ m₂ C₂ k₂ - evalF d₁ m₁ C₁ k₂ * evalF d₂ m₂ C₂ k₁) = 0 := by
    linear_combination hextr
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)

/-- From `extract_alt_of_cleared` (when `∀ j : Fin 5, qbFace j (u₀) ≠ 0`), taking 2 of the 4
free `w`'s to `O(1)` and 2 (or 3) to `O(s)` yields `CrossTwoZero` — ALL FOUR two-zero families! -/
theorem crossTwoZero_of_alt_scaling [Infinite K]
    (F₁ F₂ : (Fin 4 → K) → K) (d₁ d₂ : ℕ)
    (hF₁_hom : ∀ s y, F₁ (fun m ↦ s * y m) = s ^ d₁ * F₁ y)
    (hF₂_hom : ∀ s y, F₂ (fun m ↦ s * y m) = s ^ d₂ * F₂ y)
    (hF₁_poly : ∀ f : Fin 4 → Polynomial K, ∃ P : Polynomial K, ∀ t, P.eval t = F₁ (fun m ↦ (f m).eval t))
    (hF₂_poly : ∀ f : Fin 4 → Polynomial K, ∃ P : Polynomial K, ∀ t, P.eval t = F₂ (fun m ↦ (f m).eval t))
    {q : Fin 5 → K} (hq : ∀ j : Fin 5, q j ≠ 0)
    (h : ∀ w : Fin 4 → K, (w 0 - w 1 + w 2 - w 3 ≠ 0) → (∀ i : Fin 4, w i ≠ 0) →
      ∀ k₁ k₂ : Fin 5,
        let W5 : Fin 5 → K := ![w 0 - w 1 + w 2 - w 3, w 0, w 1, w 2, w 3]
        cross4 F₁ F₂ (fun j ↦ -q j / W5 j) k₁ k₂) :
    CrossTwoZero F₁ F₂ := by
  classical
  have hlim_aux (c0 c1 c2 c3 c4 a0 a1 a2 a3 a4 : K)
      (hlin : ∀ s : K,
        let w : Fin 4 → K := ![a1 + s * c1, a2 + s * c2, a3 + s * c3, a4 + s * c4]
        w 0 - w 1 + w 2 - w 3 = a0 + s * c0)
      (hgood : ∃ S : Finset K, ∀ s : K, s ∉ S →
        a0 + s * c0 ≠ 0 ∧ a1 + s * c1 ≠ 0 ∧ a2 + s * c2 ≠ 0 ∧ a3 + s * c3 ≠ 0 ∧ a4 + s * c4 ≠ 0)
      (r_lim : Fin 5 → K)
      (hr_lim : ∀ j : Fin 5,
        let aj := (![a0, a1, a2, a3, a4] : Fin 5 → K) j
        let cj := (![c0, c1, c2, c3, c4] : Fin 5 → K) j
        (aj ≠ 0 ∧ r_lim j = 0) ∨ (aj = 0 ∧ cj ≠ 0 ∧ r_lim j = -q j / cj))
      (k₁ k₂ : Fin 5) :
      cross4 F₁ F₂ r_lim k₁ k₂ := by
    let D : Fin 5 → Polynomial K := fun j ↦
      let aj := (![a0, a1, a2, a3, a4] : Fin 5 → K) j
      let cj := (![c0, c1, c2, c3, c4] : Fin 5 → K) j
      if aj = 0 then Polynomial.C cj else Polynomial.C aj + Polynomial.C cj * Polynomial.X
    let N : Fin 5 → Polynomial K := fun j ↦
      let aj := (![a0, a1, a2, a3, a4] : Fin 5 → K) j
      if aj = 0 then Polynomial.C (-q j) else Polynomial.C (-q j) * Polynomial.X
    let f (j : Fin 5) : Polynomial K := N j * ∏ j' ∈ Finset.univ.erase j, D j'
    have hD_ev (j : Fin 5) (s : K) :
        (D j).eval s * (if (![a0, a1, a2, a3, a4] : Fin 5 → K) j = 0 then s else 1) =
          (![a0, a1, a2, a3, a4] : Fin 5 → K) j + s * (![c0, c1, c2, c3, c4] : Fin 5 → K) j := by
      dsimp only [D]; split_ifs with h0 <;> (simp [h0]; ring)
    have hf_ev (j : Fin 5) (s : K) (hs : s ≠ 0)
        (hW : (![a0, a1, a2, a3, a4] : Fin 5 → K) j + s * (![c0, c1, c2, c3, c4] : Fin 5 → K) j ≠ 0) :
        (f j).eval s = (∏ j' : Fin 5, (D j').eval s) *
          (s * (-q j / ((![a0, a1, a2, a3, a4] : Fin 5 → K) j + s * (![c0, c1, c2, c3, c4] : Fin 5 → K) j))) := by
      have hpr : (∏ j' : Fin 5, (D j').eval s) = (D j).eval s * ∏ j' ∈ Finset.univ.erase j, (D j').eval s :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
      rw [hpr]
      simp only [f, Polynomial.eval_mul, Polynomial.eval_prod]
      have hratio : (N j).eval s = (D j).eval s *
          (s * (-q j / ((![a0, a1, a2, a3, a4] : Fin 5 → K) j + s * (![c0, c1, c2, c3, c4] : Fin 5 → K) j))) := by
        dsimp only [N, D]
        split_ifs with h0
        · simp only [Polynomial.eval_C, h0, zero_add] at hW ⊢
          have hc : (![c0, c1, c2, c3, c4] : Fin 5 → K) j ≠ 0 := right_ne_zero_of_mul hW
          field_simp [hs, hc]
        · simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
          have hW' : (![a0, a1, a2, a3, a4] : Fin 5 → K) j + (![c0, c1, c2, c3, c4] : Fin 5 → K) j * s ≠ 0 := by
            rwa [mul_comm]
          field_simp [hW']
      rw [hratio]; ring
    have hf_ev0 (j : Fin 5) :
        (f j).eval 0 = (∏ j' : Fin 5, (D j').eval 0) * r_lim j := by
      have hpr : (∏ j' : Fin 5, (D j').eval 0) = (D j).eval 0 * ∏ j' ∈ Finset.univ.erase j, (D j').eval 0 :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
      rw [hpr]; simp only [f, Polynomial.eval_mul, Polynomial.eval_prod]
      rcases hr_lim j with ⟨haj, hr0⟩ | ⟨haj, hcj, hreq⟩
      · simp [N, haj, hr0]
      · simp only [N, D, haj, ↓reduceIte, Polynomial.eval_C, hreq]
        field_simp [hcj]
    have hD0_ne : (∏ j' : Fin 5, (D j').eval 0) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      rcases hr_lim j with ⟨haj, _⟩ | ⟨haj, hcj, _⟩
      · simp [D, haj]
      · simp [D, haj, hcj]
    obtain ⟨P1, hP1⟩ := hF₁_poly (fun m ↦ f (k₁.succAbove m))
    obtain ⟨P2, hP2⟩ := hF₂_poly (fun m ↦ f (k₂.succAbove m))
    obtain ⟨P3, hP3⟩ := hF₁_poly (fun m ↦ f (k₂.succAbove m))
    obtain ⟨P4, hP4⟩ := hF₂_poly (fun m ↦ f (k₁.succAbove m))
    obtain ⟨S, hS⟩ := hgood
    have hP0 : (P1 * P2 - P3 * P4).eval 0 = 0 := by
      apply poly_eval_zero_of_cofinite (S ∪ {0})
      intro s hs
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hs
      have hWs := hS s hs.1
      have hW_all (j : Fin 5) : (![a0, a1, a2, a3, a4] : Fin 5 → K) j + s * (![c0, c1, c2, c3, c4] : Fin 5 → K) j ≠ 0 := by
        fin_cases j
        · exact hWs.1
        · exact hWs.2.1
        · exact hWs.2.2.1
        · exact hWs.2.2.2.1
        · exact hWs.2.2.2.2
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, hP1, hP2, hP3, hP4]
      have hrew (k : Fin 5) : (fun m : Fin 4 ↦ (f (k.succAbove m)).eval s) =
          fun m ↦ ((∏ j' : Fin 5, (D j').eval s) * s) *
            (-q (k.succAbove m) / ((![a0, a1, a2, a3, a4] : Fin 5 → K) (k.succAbove m) +
              s * (![c0, c1, c2, c3, c4] : Fin 5 → K) (k.succAbove m))) := by
        funext m; rw [hf_ev _ s hs.2 (hW_all _)]; ring
      rw [hrew k₁, hrew k₂, hF₁_hom, hF₂_hom, hF₁_hom, hF₂_hom]
      have hc := h ![a1 + s * c1, a2 + s * c2, a3 + s * c3, a4 + s * c4]
        (by rw [hlin s]; exact hWs.1)
        (fun i ↦ by fin_cases i <;> simp [hWs]) k₁ k₂
      unfold cross4 at hc
      have hW5_eq : (![(a1 + s * c1) - (a2 + s * c2) + (a3 + s * c3) - (a4 + s * c4),
          a1 + s * c1, a2 + s * c2, a3 + s * c3, a4 + s * c4] : Fin 5 → K) =
          fun j ↦ (![a0, a1, a2, a3, a4] : Fin 5 → K) j + s * (![c0, c1, c2, c3, c4] : Fin 5 → K) j := by
        funext j; fin_cases j <;> simp [← hlin s]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
      rw [hW5_eq] at hc
      linear_combination (((∏ j' : Fin 5, (D j').eval s) * s) ^ d₁ *
        ((∏ j' : Fin 5, (D j').eval s) * s) ^ d₂) * hc
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, hP1, hP2, hP3, hP4, hf_ev0,
      hF₁_hom, hF₂_hom] at hP0
    have hfac : ((∏ j' : Fin 5, (D j').eval 0) ^ d₁ * (∏ j' : Fin 5, (D j').eval 0) ^ d₂) *
        (F₁ (fun m ↦ r_lim (k₁.succAbove m)) * F₂ (fun m ↦ r_lim (k₂.succAbove m)) -
         F₁ (fun m ↦ r_lim (k₂.succAbove m)) * F₂ (fun m ↦ r_lim (k₁.succAbove m))) = 0 := by
      linear_combination hP0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (pow_ne_zero d₁ hD0_ne) (pow_ne_zero d₂ hD0_ne)))
  -- Lift a 3-var nonzero identity to all `K³`!
  have hlift3 (g : K → K → K → Fin 5 → K)
      (hpoly_g : ∀ k₁ k₂ : Fin 5, ∃ P : MvPolynomial (Fin 3) K,
        ∀ a b c : K, eval ![a, b, c] P =
          F₁ (fun m ↦ g a b c (k₁.succAbove m)) * F₂ (fun m ↦ g a b c (k₂.succAbove m)) -
          F₁ (fun m ↦ g a b c (k₂.succAbove m)) * F₂ (fun m ↦ g a b c (k₁.succAbove m)))
      (hnz : ∀ a b c : K, a ≠ 0 → b ≠ 0 → c ≠ 0 → ∀ k₁ k₂ : Fin 5, cross4 F₁ F₂ (g a b c) k₁ k₂) :
      ∀ a b c : K, ∀ k₁ k₂ : Fin 5, cross4 F₁ F₂ (g a b c) k₁ k₂ := by
    intro a b c k₁ k₂
    obtain ⟨P, hP⟩ := hpoly_g k₁ k₂
    have hmul0 : P * (X 0 * X 1 * X 2) = 0 := by
      apply MvPolynomial.funext; intro y; rw [map_mul, map_zero]
      by_cases hy : y 0 ≠ 0 ∧ y 1 ≠ 0 ∧ y 2 ≠ 0
      · have h0 : eval y P = 0 := by
          have hy_eq : y = ![y 0, y 1, y 2] := by funext i; fin_cases i <;> rfl
          rw [hy_eq, hP]; exact sub_eq_zero.mpr (hnz (y 0) (y 1) (y 2) hy.1 hy.2.1 hy.2.2 k₁ k₂)
        rw [h0, zero_mul]
      · have hX0 : eval y (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) K) = 0 := by
          simp only [map_mul, eval_X]; by_contra hne
          exact hy ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hne),
            right_ne_zero_of_mul (left_ne_zero_of_mul hne), right_ne_zero_of_mul hne⟩
        rw [hX0, mul_zero]
    have hP0 : P = 0 := (mul_eq_zero.mp hmul0).resolve_right
      (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (X_ne_zero 2))
    have hev := congrArg (MvPolynomial.eval ![a, b, c]) hP0
    rw [hP, map_zero] at hev; exact sub_eq_zero.mp hev
  -- Helper: from `hF₁_poly`/`hF₂_poly` we actually only need `hlift3` on `r_lim` via `poly_eval_zero_of_cofinite` one var at a time!
  -- Even simpler: prove `cross4 F₁ F₂ (g a b c) k₁ k₂` for ALL `a, b, c` directly by 3 applications of `poly_eval_zero_of_cofinite {0}`!
  have h3var (g : K → K → K → Fin 5 → K)
      (hg_lin : ∀ (b c : K) (j : Fin 5), ∃ p : Polynomial K, ∀ a, p.eval a = g a b c j)
      (hg_lin2 : ∀ (a c : K) (j : Fin 5), ∃ p : Polynomial K, ∀ b, p.eval b = g a b c j)
      (hg_lin3 : ∀ (a b : K) (j : Fin 5), ∃ p : Polynomial K, ∀ c, p.eval c = g a b c j)
      (hnz : ∀ a b c : K, a ≠ 0 → b ≠ 0 → c ≠ 0 → ∀ k₁ k₂ : Fin 5, cross4 F₁ F₂ (g a b c) k₁ k₂) :
      ∀ a b c : K, ∀ k₁ k₂ : Fin 5, cross4 F₁ F₂ (g a b c) k₁ k₂ := by
    have step3 (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (c : K) (k₁ k₂ : Fin 5) :
        cross4 F₁ F₂ (g a b c) k₁ k₂ := by
      choose f hf using hg_lin3 a b
      obtain ⟨P1, hP1⟩ := hF₁_poly (fun m ↦ f (k₁.succAbove m))
      obtain ⟨P2, hP2⟩ := hF₂_poly (fun m ↦ f (k₂.succAbove m))
      obtain ⟨P3, hP3⟩ := hF₁_poly (fun m ↦ f (k₂.succAbove m))
      obtain ⟨P4, hP4⟩ := hF₂_poly (fun m ↦ f (k₁.succAbove m))
      have h0 : (P1 * P2 - P3 * P4) = 0 := poly_eq_zero_of_cofinite {0} fun t ht ↦ by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, hP1, hP2, hP3, hP4, hf]
        exact sub_eq_zero.mpr (hnz a b t ha hb (Finset.notMem_singleton.mp ht) k₁ k₂)
      have hev := congrArg (Polynomial.eval c) h0
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero, hP1, hP2, hP3, hP4, hf] at hev
      exact sub_eq_zero.mp hev
    have step2 (a : K) (ha : a ≠ 0) (b c : K) (k₁ k₂ : Fin 5) :
        cross4 F₁ F₂ (g a b c) k₁ k₂ := by
      choose f hf using hg_lin2 a c
      obtain ⟨P1, hP1⟩ := hF₁_poly (fun m ↦ f (k₁.succAbove m))
      obtain ⟨P2, hP2⟩ := hF₂_poly (fun m ↦ f (k₂.succAbove m))
      obtain ⟨P3, hP3⟩ := hF₁_poly (fun m ↦ f (k₂.succAbove m))
      obtain ⟨P4, hP4⟩ := hF₂_poly (fun m ↦ f (k₁.succAbove m))
      have h0 : (P1 * P2 - P3 * P4) = 0 := poly_eq_zero_of_cofinite {0} fun t ht ↦ by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, hP1, hP2, hP3, hP4, hf]
        exact sub_eq_zero.mpr (step3 a t ha (Finset.notMem_singleton.mp ht) c k₁ k₂)
      have hev := congrArg (Polynomial.eval b) h0
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero, hP1, hP2, hP3, hP4, hf] at hev
      exact sub_eq_zero.mp hev
    intro a b c k₁ k₂
    choose f hf using hg_lin b c
    obtain ⟨P1, hP1⟩ := hF₁_poly (fun m ↦ f (k₁.succAbove m))
    obtain ⟨P2, hP2⟩ := hF₂_poly (fun m ↦ f (k₂.succAbove m))
    obtain ⟨P3, hP3⟩ := hF₁_poly (fun m ↦ f (k₂.succAbove m))
    obtain ⟨P4, hP4⟩ := hF₂_poly (fun m ↦ f (k₁.succAbove m))
    have h0 : (P1 * P2 - P3 * P4) = 0 := poly_eq_zero_of_cofinite {0} fun t ht ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, hP1, hP2, hP3, hP4, hf]
      exact sub_eq_zero.mpr (step2 t (Finset.notMem_singleton.mp ht) b c k₁ k₂)
    have hev := congrArg (Polynomial.eval a) h0
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero, hP1, hP2, hP3, hP4, hf] at hev
    exact sub_eq_zero.mp hev
  have hdiv_alt (x y : K) (hx : x ≠ 0) : y = -x / (-x / y) := by
    rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ y (neg_ne_zero.mpr hx)]
  -- Now instantiate the 4 two-zero families in the exact order of `CrossTwoZero`!
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (0, a, b, c, 0)
    apply h3var (fun a b c ↦ ![0, a, b, c, 0])
      (fun b c j ↦ match j with
        | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩
        | ⟨2, _⟩ => ⟨Polynomial.C b, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨Polynomial.C c, fun _ ↦ by simp⟩
        | ⟨4, _⟩ => ⟨0, fun _ ↦ by simp⟩)
      (fun a c j ↦ match j with
        | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨Polynomial.C a, fun _ ↦ by simp⟩
        | ⟨2, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨Polynomial.C c, fun _ ↦ by simp⟩
        | ⟨4, _⟩ => ⟨0, fun _ ↦ by simp⟩)
      (fun a b j ↦ match j with
        | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨Polynomial.C a, fun _ ↦ by simp⟩
        | ⟨2, _⟩ => ⟨Polynomial.C b, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩
        | ⟨4, _⟩ => ⟨0, fun _ ↦ by simp⟩)
    intro a b c ha hb hc k₁ k₂
    let c1 := -q 1 / a; let c2 := -q 2 / b; let c3 := -q 3 / c
    have hc1 : c1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hq 1)) ha
    have hc2 : c2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hq 2)) hb
    have hc3 : c3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hq 3)) hc
    apply hlim_aux (c1 - c2 + c3) c1 c2 c3 0 (-1) 0 0 0 1
      (fun s ↦ by simp; ring)
      ⟨{0, 1 / (c1 - c2 + c3)}, fun s hs ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        refine ⟨?_, by simp [hs.1, hc1], by simp [hs.1, hc2], by simp [hs.1, hc3], by simp⟩
        intro h0
        by_cases hcc : c1 - c2 + c3 = 0
        · rw [hcc, mul_zero, add_zero] at h0; exact neg_ne_zero.mpr one_ne_zero h0
        · apply hs.2; field_simp [hcc]; linear_combination h0⟩
      ![0, a, b, c, 0]
      (fun j ↦ by
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨neg_ne_zero.mpr one_ne_zero, rfl⟩
        · exact Or.inr ⟨rfl, hc1, hdiv_alt (q 1) a (hq 1)⟩
        · exact Or.inr ⟨rfl, hc2, hdiv_alt (q 2) b (hq 2)⟩
        · exact Or.inr ⟨rfl, hc3, hdiv_alt (q 3) c (hq 3)⟩
        · exact Or.inl ⟨one_ne_zero, rfl⟩)
  · -- (0, a, b, 0, c)
    apply h3var (fun a b c ↦ ![0, a, b, 0, c])
      (fun b c j ↦ match j with
        | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩
        | ⟨2, _⟩ => ⟨Polynomial.C b, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨0, fun _ ↦ by simp⟩
        | ⟨4, _⟩ => ⟨Polynomial.C c, fun _ ↦ by simp⟩)
      (fun a c j ↦ match j with
        | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨Polynomial.C a, fun _ ↦ by simp⟩
        | ⟨2, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨0, fun _ ↦ by simp⟩
        | ⟨4, _⟩ => ⟨Polynomial.C c, fun _ ↦ by simp⟩)
      (fun a b j ↦ match j with
        | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨Polynomial.C a, fun _ ↦ by simp⟩
        | ⟨2, _⟩ => ⟨Polynomial.C b, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨0, fun _ ↦ by simp⟩
        | ⟨4, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩)
    intro a b c ha hb hc k₁ k₂
    let c1 := -q 1 / a; let c2 := -q 2 / b; let c4 := -q 4 / c
    have hc1 : c1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hq 1)) ha
    have hc2 : c2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hq 2)) hb
    have hc4 : c4 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hq 4)) hc
    apply hlim_aux (c1 - c2 - c4) c1 c2 0 c4 1 0 0 1 0
      (fun s ↦ by simp; ring)
      ⟨{0, -1 / (c1 - c2 - c4)}, fun s hs ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        refine ⟨?_, by simp [hs.1, hc1], by simp [hs.1, hc2], by simp, by simp [hs.1, hc4]⟩
        intro h0
        by_cases hcc : c1 - c2 - c4 = 0
        · rw [hcc, mul_zero, add_zero] at h0; exact one_ne_zero h0
        · apply hs.2; field_simp [hcc]; linear_combination h0⟩
      ![0, a, b, 0, c]
      (fun j ↦ by
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨one_ne_zero, rfl⟩
        · exact Or.inr ⟨rfl, hc1, hdiv_alt (q 1) a (hq 1)⟩
        · exact Or.inr ⟨rfl, hc2, hdiv_alt (q 2) b (hq 2)⟩
        · exact Or.inl ⟨one_ne_zero, rfl⟩
        · exact Or.inr ⟨rfl, hc4, hdiv_alt (q 4) c (hq 4)⟩)
  · -- (0, a, 0, b, c)
    apply h3var (fun a b c ↦ ![0, a, 0, b, c])
      (fun b c j ↦ match j with
        | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩
        | ⟨2, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨Polynomial.C b, fun _ ↦ by simp⟩
        | ⟨4, _⟩ => ⟨Polynomial.C c, fun _ ↦ by simp⟩)
      (fun a c j ↦ match j with
        | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨Polynomial.C a, fun _ ↦ by simp⟩
        | ⟨2, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩
        | ⟨4, _⟩ => ⟨Polynomial.C c, fun _ ↦ by simp⟩)
      (fun a b j ↦ match j with
        | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨Polynomial.C a, fun _ ↦ by simp⟩
        | ⟨2, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨Polynomial.C b, fun _ ↦ by simp⟩
        | ⟨4, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩)
    intro a b c ha hb hc k₁ k₂
    let c1 := -q 1 / a; let c3 := -q 3 / b; let c4 := -q 4 / c
    have hc1 : c1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hq 1)) ha
    have hc3 : c3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hq 3)) hb
    have hc4 : c4 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hq 4)) hc
    apply hlim_aux (c1 + c3 - c4) c1 0 c3 c4 (-1) 0 1 0 0
      (fun s ↦ by simp; ring)
      ⟨{0, 1 / (c1 + c3 - c4)}, fun s hs ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        refine ⟨?_, by simp [hs.1, hc1], by simp, by simp [hs.1, hc3], by simp [hs.1, hc4]⟩
        intro h0
        by_cases hcc : c1 + c3 - c4 = 0
        · rw [hcc, mul_zero, add_zero] at h0; exact neg_ne_zero.mpr one_ne_zero h0
        · apply hs.2; field_simp [hcc]; linear_combination h0⟩
      ![0, a, 0, b, c]
      (fun j ↦ by
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨neg_ne_zero.mpr one_ne_zero, rfl⟩
        · exact Or.inr ⟨rfl, hc1, hdiv_alt (q 1) a (hq 1)⟩
        · exact Or.inl ⟨one_ne_zero, rfl⟩
        · exact Or.inr ⟨rfl, hc3, hdiv_alt (q 3) b (hq 3)⟩
        · exact Or.inr ⟨rfl, hc4, hdiv_alt (q 4) c (hq 4)⟩)
  · -- (0, 0, a, b, c)
    apply h3var (fun a b c ↦ ![0, 0, a, b, c])
      (fun b c j ↦ match j with
        | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨0, fun _ ↦ by simp⟩
        | ⟨2, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨Polynomial.C b, fun _ ↦ by simp⟩
        | ⟨4, _⟩ => ⟨Polynomial.C c, fun _ ↦ by simp⟩)
      (fun a c j ↦ match j with
        | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨0, fun _ ↦ by simp⟩
        | ⟨2, _⟩ => ⟨Polynomial.C a, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩
        | ⟨4, _⟩ => ⟨Polynomial.C c, fun _ ↦ by simp⟩)
      (fun a b j ↦ match j with
        | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨0, fun _ ↦ by simp⟩
        | ⟨2, _⟩ => ⟨Polynomial.C a, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨Polynomial.C b, fun _ ↦ by simp⟩
        | ⟨4, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩)
    intro a b c ha hb hc k₁ k₂
    let c2 := -q 2 / a; let c3 := -q 3 / b; let c4 := -q 4 / c
    have hc2 : c2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hq 2)) ha
    have hc3 : c3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hq 3)) hb
    have hc4 : c4 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hq 4)) hc
    apply hlim_aux (-c2 + c3 - c4) 0 c2 c3 c4 1 1 0 0 0
      (fun s ↦ by simp; ring)
      ⟨{0, -1 / (-c2 + c3 - c4)}, fun s hs ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        refine ⟨?_, by simp, by simp [hs.1, hc2], by simp [hs.1, hc3], by simp [hs.1, hc4]⟩
        intro h0
        by_cases hcc : -c2 + c3 - c4 = 0
        · rw [hcc, mul_zero, add_zero] at h0; exact one_ne_zero h0
        · apply hs.2; field_simp [hcc]; linear_combination h0⟩
      ![0, 0, a, b, c]
      (fun j ↦ by
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨one_ne_zero, rfl⟩
        · exact Or.inl ⟨one_ne_zero, rfl⟩
        · exact Or.inr ⟨rfl, hc2, hdiv_alt (q 2) a (hq 2)⟩
        · exact Or.inr ⟨rfl, hc3, hdiv_alt (q 3) b (hq 3)⟩
        · exact Or.inr ⟨rfl, hc4, hdiv_alt (q 4) c (hq 4)⟩)

/-- For **R4** (`cfg ∈ {0, 1, 2}`), given a `clearedFaceG` cross-equation and `t : Fin 6 → K` with
all 5 `qbFace` nonzero at `u₀ = paramR4 cfg c t 0 0 0 0`, extracts the exact `r4Vec` leading-order
equation for ALL `al ≠ 0, be ≠ 0, be ≠ al, y₃, y₄`! -/
theorem extract_R4_of_cleared [Infinite K]
    (cfg : Fin 3) (d₁ d₂ m₁ m₂ : ℕ) (hm₁ : m₁ ≤ 4) (hm₂ : m₂ ≤ 4)
    (C₁ C₂ : Finset (Fin 6) → Finset (Fin 4) → K)
    {a : Fin 4 → K} {c : K}
    (ha_cfg : (cfg = 0 ∧ a 0 = c ∧ a 0 ≠ 0 ∧ a 1 = -a 0 ∧ a 2 = 0 ∧ a 3 = 0) ∨
              (cfg = 1 ∧ a 1 = c ∧ a 0 = 0 ∧ a 1 ≠ 0 ∧ a 2 = -a 1 ∧ a 3 = 0) ∨
              (cfg = 2 ∧ a 2 = c ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 2 ≠ 0 ∧ a 3 = -a 2))
    {p₁ p₂ : K}
    (hvan₁ : ∀ W M, W.card + M.card = d₁ → m₁ < M.card → C₁ W M = 0)
    (hvan₂ : ∀ W M, W.card + M.card = d₂ → m₂ < M.card → C₂ W M = 0)
    (hcross : ∀ k₁ k₂ : Fin 5,
      clearedFaceG d₁ C₁ a p₁ p₂ k₁ * clearedFaceG d₂ C₂ a p₁ p₂ k₂ =
      clearedFaceG d₁ C₁ a p₁ p₂ k₂ * clearedFaceG d₂ C₂ a p₁ p₂ k₁)
    (t : Fin 6 → K)
    (hqb : ∀ j : Fin 5, eval (paramR4 cfg c t 0 0 0 0) (qbFace p₁ p₂ j) ≠ 0) :
    let u₀ := paramR4 cfg c t 0 0 0 0
    let q0 : K := -eval u₀ (qbFace p₁ p₂ (match cfg with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2))
    let q1 : K := -eval u₀ (qbFace p₁ p₂ (match cfg with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3))
    let q2 : K := -eval u₀ (qbFace p₁ p₂ (match cfg with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4))
    q0 ≠ 0 ∧ q1 ≠ 0 ∧ q2 ≠ 0 ∧
    ∀ (al be y₃ y₄ : K), al ≠ 0 → be ≠ 0 → be ≠ al → ∀ (k₁ k₂ : Fin 5),
      let r : Fin 5 → K := r4Vec cfg (q0 / al) (q1 / be) (q2 / (be - al)) y₃ y₄
      let evalF (d mMax : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K) (k : Fin 5) : K :=
        ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
          if W.card + M.card = d ∧ M.card = mMax then
            C W M * (∏ s ∈ W, u₀ (faceW2Edge k s)) * (∏ m ∈ M, r (k.succAbove m))
          else 0
      evalF d₁ m₁ C₁ k₁ * evalF d₂ m₂ C₂ k₂ = evalF d₁ m₁ C₁ k₂ * evalF d₂ m₂ C₂ k₁ := by
  intro u₀ q0 q1 q2
  have hq0 : q0 ≠ 0 := by rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;> exact neg_ne_zero.mpr (hqb _)
  have hq1 : q1 ≠ 0 := by rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;> exact neg_ne_zero.mpr (hqb _)
  have hq2 : q2 ≠ 0 := by rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;> exact neg_ne_zero.mpr (hqb _)
  refine ⟨hq0, hq1, hq2, ?_⟩
  have hpa_eval (t' : Fin 6 → K) (al be ga de : K) (j : Fin 5) :
      eval (paramR4 cfg c t' al be ga de) (paFace a j) = r4Vec cfg al be (be - al) ga de j := by
    rcases ha_cfg with ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩ | ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩ | ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩
    · exact paramR4_paFace_0 ha0 ha1 ha2 ha3 t' al be ga de j
    · exact paramR4_paFace_1 ha0 ha1 ha2 ha3 t' al be ga de j
    · exact paramR4_paFace_2 ha0 ha1 ha2 ha3 t' al be ga de j
  have hpa_u0 (j : Fin 5) : eval u₀ (paFace a j) = 0 := by
    rw [hpa_eval]; fin_cases cfg <;> fin_cases j <;> simp [r4Vec]
  -- First prove for `y₃ ≠ 0 ∧ y₄ ≠ 0` by setting `ga = -q_3 / y₃, de = -q_4 / y₄`, then extend via Zariski density!
  have hnz (al be y₃ y₄ : K) (hal : al ≠ 0) (hbe : be ≠ 0) (hab : be ≠ al)
      (hy3 : y₃ ≠ 0) (hy4 : y₄ ≠ 0) (k₁ k₂ : Fin 5) :
      let r : Fin 5 → K := r4Vec cfg (q0 / al) (q1 / be) (q2 / (be - al)) y₃ y₄
      let evalF (d mMax : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K) (k : Fin 5) : K :=
        ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
          if W.card + M.card = d ∧ M.card = mMax then
            C W M * (∏ s ∈ W, u₀ (faceW2Edge k s)) * (∏ m ∈ M, r (k.succAbove m))
          else 0
      evalF d₁ m₁ C₁ k₁ * evalF d₂ m₂ C₂ k₂ = evalF d₁ m₁ C₁ k₂ * evalF d₂ m₂ C₂ k₁ := by
    intro r evalF
    let q3 : K := -eval u₀ (qbFace p₁ p₂ (match cfg with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0))
    let q4 : K := -eval u₀ (qbFace p₁ p₂ (match cfg with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 1))
    have hq3 : q3 ≠ 0 := by rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;> exact neg_ne_zero.mpr (hqb _)
    have hq4 : q4 ≠ 0 := by rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;> exact neg_ne_zero.mpr (hqb _)
    let ga := q3 / y₃
    let de := q4 / y₄
    have hga : ga ≠ 0 := div_ne_zero hq3 hy3
    have hde : de ≠ 0 := div_ne_zero hq4 hy4
    have hba : be - al ≠ 0 := sub_ne_zero.mpr hab
    let v : Edge5 → K := paramR4 cfg c 0 al be ga de
    let W5 : Fin 5 → K := r4Vec cfg al be (be - al) ga de
    have hW5_ne (j : Fin 5) : W5 j ≠ 0 := by
      rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;>
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp [W5, r4Vec, hal, hbe, hba, hga, hde]
    have hdiv_r4 (x y : K) (hx : x ≠ 0) : x / (x / y) = y := by
      rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ y hx]
    have hrat (j : Fin 5) : -eval u₀ (qbFace p₁ p₂ j) / W5 j = r j := by
      rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;>
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
        dsimp only [W5, r, r4Vec, q0, q1, q2, q3, q4, ga, de, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] <;>
        exact hdiv_r4 _ _ (neg_ne_zero.mpr (hqb _))
    have hcoeff_ev (d mMax : ℕ) (hmMax : mMax ≤ 4) (C : Finset (Fin 6) → Finset (Fin 4) → K)
        (hvan : ∀ W M, W.card + M.card = d → mMax < M.card → C W M = 0) (k : Fin 5) :
        (∀ j < 4 - mMax, (linePoly u₀ v (clearedFaceG d C a p₁ p₂ k)).coeff j = 0) ∧
        (linePoly u₀ v (clearedFaceG d C a p₁ p₂ k)).coeff (4 - mMax) =
          (∏ m : Fin 4, W5 (k.succAbove m)) * evalF d mMax C k := by
      have hlc := linePoly_clearedFaceG_coeff d C a p₁ p₂ k u₀ v Finset.univ
        (fun m _ ↦ hpa_u0 _) mMax (by simpa using hmMax) hvan
      simp only [Finset.card_univ, Fintype.card_fin, Finset.sdiff_self, Finset.prod_empty, mul_one,
        Finset.subset_univ, and_true] at hlc
      refine ⟨hlc.1, ?_⟩
      rw [hlc.2]; dsimp only [evalF]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      by_cases hdm : W.card + M.card = d ∧ M.card = mMax
      · rw [ite_eq_left hdm, ite_eq_left hdm]
        have hP : (∏ m : Fin 4, W5 (k.succAbove m)) * (∏ m ∈ M, r (k.succAbove m)) =
            (∏ m ∈ M, -eval u₀ (qbFace p₁ p₂ (k.succAbove m))) *
            (∏ m ∈ Finset.univ \ M, eval v (paFace a (k.succAbove m))) := by
          have hd : Disjoint M (Finset.univ \ M) := disjoint_sdiff_self_right
          have hu : M ∪ (Finset.univ \ M) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ M)
          conv_lhs => rw [← hu]
          rw [Finset.prod_union hd, mul_comm (∏ m ∈ M, _), mul_assoc, ← Finset.prod_mul_distrib, mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun m _ ↦ ?_
            rw [← hrat _]; exact mul_div_cancel₀ _ (hW5_ne _)
          · exact Finset.prod_congr rfl fun m _ ↦ (hpa_eval 0 al be ga de _).symm
        calc C W M * (∏ s ∈ W, u₀ (faceW2Edge k s)) *
              (∏ m ∈ M, -eval u₀ (qbFace p₁ p₂ (k.succAbove m))) *
              (∏ m ∈ Finset.univ \ M, eval v (paFace a (k.succAbove m)))
            = ((∏ m ∈ M, -eval u₀ (qbFace p₁ p₂ (k.succAbove m))) *
                (∏ m ∈ Finset.univ \ M, eval v (paFace a (k.succAbove m)))) *
              (C W M * ∏ s ∈ W, u₀ (faceW2Edge k s)) := by ring
          _ = ((∏ m : Fin 4, W5 (k.succAbove m)) * (∏ m ∈ M, r (k.succAbove m))) *
              (C W M * ∏ s ∈ W, u₀ (faceW2Edge k s)) := by rw [← hP]
          _ = _ := by ring
      · rw [ite_eq_right hdm, ite_eq_right hdm, mul_zero]
    have hpoly_eq : linePoly u₀ v (clearedFaceG d₁ C₁ a p₁ p₂ k₁) * linePoly u₀ v (clearedFaceG d₂ C₂ a p₁ p₂ k₂) =
        linePoly u₀ v (clearedFaceG d₁ C₁ a p₁ p₂ k₂) * linePoly u₀ v (clearedFaceG d₂ C₂ a p₁ p₂ k₁) := by
      rw [← map_mul, ← map_mul, hcross k₁ k₂]
    have hc1 := hcoeff_ev d₁ m₁ hm₁ C₁ hvan₁ k₁
    have hc2 := hcoeff_ev d₂ m₂ hm₂ C₂ hvan₂ k₂
    have hc3 := hcoeff_ev d₁ m₁ hm₁ C₁ hvan₁ k₂
    have hc4 := hcoeff_ev d₂ m₂ hm₂ C₂ hvan₂ k₁
    have hextr := coeff_cross_of_vanish (4 - m₁) (4 - m₂) hc1.1 hc3.1 hc4.1 hc2.1 hpoly_eq
    rw [hc1.2, hc2.2, hc3.2, hc4.2] at hextr
    have hne : (∏ m : Fin 4, W5 (k₁.succAbove m)) * (∏ m : Fin 4, W5 (k₂.succAbove m)) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hW5_ne _)
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hW5_ne _)
    have hfac : ((∏ m : Fin 4, W5 (k₁.succAbove m)) * (∏ m : Fin 4, W5 (k₂.succAbove m))) *
        (evalF d₁ m₁ C₁ k₁ * evalF d₂ m₂ C₂ k₂ - evalF d₁ m₁ C₁ k₂ * evalF d₂ m₂ C₂ k₁) = 0 := by
      linear_combination hextr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)
  -- Lift from `(y₃ ≠ 0, y₄ ≠ 0)` to all `(y₃, y₄) ∈ K²` via `MvPolynomial (Fin 2) K`!
  intro al be y₃ y₄ hal hbe hab k₁ k₂
  let Rpoly (j : Fin 5) : MvPolynomial (Fin 2) K :=
    match cfg with
    | ⟨0, _⟩ => match j with
      | ⟨0, _⟩ => MvPolynomial.C (q0 / al) | ⟨1, _⟩ => MvPolynomial.C (q1 / be)
      | ⟨2, _⟩ => MvPolynomial.C (q2 / (be - al)) | ⟨3, _⟩ => X 0 | ⟨4, _⟩ => X 1
    | ⟨1, _⟩ => match j with
      | ⟨0, _⟩ => X 0 | ⟨1, _⟩ => MvPolynomial.C (q0 / al)
      | ⟨2, _⟩ => MvPolynomial.C (q1 / be) | ⟨3, _⟩ => MvPolynomial.C (q2 / (be - al)) | ⟨4, _⟩ => X 1
    | ⟨2, _⟩ => match j with
      | ⟨0, _⟩ => X 0 | ⟨1, _⟩ => X 1 | ⟨2, _⟩ => MvPolynomial.C (q0 / al)
      | ⟨3, _⟩ => MvPolynomial.C (q1 / be) | ⟨4, _⟩ => MvPolynomial.C (q2 / (be - al))
  let Fpoly (d mMax : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K) (k : Fin 5) : MvPolynomial (Fin 2) K :=
    ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
      if W.card + M.card = d ∧ M.card = mMax then
        MvPolynomial.C (C W M * ∏ s ∈ W, u₀ (faceW2Edge k s)) * ∏ m ∈ M, Rpoly (k.succAbove m)
      else 0
  let D : MvPolynomial (Fin 2) K :=
    Fpoly d₁ m₁ C₁ k₁ * Fpoly d₂ m₂ C₂ k₂ - Fpoly d₁ m₁ C₁ k₂ * Fpoly d₂ m₂ C₂ k₁
  have hev_F (d mMax : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K) (k : Fin 5) (y : Fin 2 → K) :
      eval y (Fpoly d mMax C k) =
        ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
          if W.card + M.card = d ∧ M.card = mMax then
            C W M * (∏ s ∈ W, u₀ (faceW2Edge k s)) *
              ∏ m ∈ M, r4Vec cfg (q0 / al) (q1 / be) (q2 / (be - al)) (y 0) (y 1) (k.succAbove m)
          else 0 := by
    simp only [Fpoly, map_sum]
    refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
    split_ifs
    · simp only [map_mul, eval_C, map_prod]
      congr 1; refine Finset.prod_congr rfl fun m _ ↦ ?_
      generalize k.succAbove m = j
      rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;>
        fin_cases j <;> simp [Rpoly, r4Vec]
    · simp
  have hD_mul0 : D * (X 0 * X 1) = 0 := by
    apply MvPolynomial.funext; intro y; rw [map_mul, map_zero]
    by_cases hy : y 0 ≠ 0 ∧ y 1 ≠ 0
    · have hD0 : eval y D = 0 := by
        simp only [D, map_sub, map_mul, hev_F]
        exact sub_eq_zero.mpr (hnz al be (y 0) (y 1) hal hbe hab hy.1 hy.2 k₁ k₂)
      rw [hD0, zero_mul]
    · have hX0 : eval y (X 0 * X 1 : MvPolynomial (Fin 2) K) = 0 := by
        simp only [map_mul, eval_X]; by_contra hne
        exact hy ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩
      rw [hX0, mul_zero]
  have hD0 : D = 0 := (mul_eq_zero.mp hD_mul0).resolve_right (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))
  have hev := congrArg (MvPolynomial.eval ![y₃, y₄]) hD0
  simp only [D, map_sub, map_mul, map_zero, hev_F, Matrix.cons_val_zero, Matrix.cons_val_one] at hev
  exact sub_eq_zero.mp hev

/-- Helper converting the `evalF` sum of `extract_*_of_cleared` into `q1Eval`, `q2Eval`, `q3Eval`,
`q1Eval (fun m ↦ ∑ s, C {s} {m} u6 s)`, `∑ W (|W|=2) C W ∅ ∏ u6`, or `∑ s, C {s} ∅ u6 s`! -/
theorem evalF_eq_q1Eval (C : Finset (Fin 6) → Finset (Fin 4) → K) (u6 : Fin 6 → K) (r : Fin 4 → K) :
    (∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
      if W.card + M.card = 1 ∧ M.card = 1 then C W M * (∏ s ∈ W, u6 s) * (∏ m ∈ M, r m) else 0) =
    q1Eval (fun m ↦ C ∅ {m}) r := by
  have h := coeff_sum_d1_m1 C (fun m ↦ -r m) (fun _ ↦ (1 : K)) (fun _ ↦ one_ne_zero) Finset.univ 1
  simp only [Finset.prod_const_one, mul_one, one_mul, Finset.subset_univ, and_true,
    Finset.mem_univ, ↓reduceIte, neg_neg, div_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hdm : W.card + M.card = 1 ∧ M.card = 1
  · have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hW0; simp [hdm]
  · simp [hdm]

theorem evalF_eq_q2Eval (C : Finset (Fin 6) → Finset (Fin 4) → K) (u6 : Fin 6 → K) (r : Fin 4 → K) :
    (∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
      if W.card + M.card = 2 ∧ M.card = 2 then C W M * (∏ s ∈ W, u6 s) * (∏ m ∈ M, r m) else 0) =
    q2Eval (C ∅ {0, 1}) (C ∅ {0, 2}) (C ∅ {0, 3}) (C ∅ {1, 2}) (C ∅ {1, 3}) (C ∅ {2, 3}) r := by
  have h := coeff_sum_d2_m2 C (fun m ↦ -r m) (fun _ ↦ (1 : K)) (fun _ ↦ one_ne_zero) Finset.univ 1
  simp only [Finset.prod_const_one, mul_one, one_mul, Finset.subset_univ, and_true,
    Finset.mem_univ, ↓reduceIte, neg_neg, div_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hdm : W.card + M.card = 2 ∧ M.card = 2
  · have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hW0; simp [hdm]
  · simp [hdm]

theorem evalF_eq_q3Eval (C : Finset (Fin 6) → Finset (Fin 4) → K) (u6 : Fin 6 → K) (r : Fin 4 → K) :
    (∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
      if W.card + M.card = 3 ∧ M.card = 3 then C W M * (∏ s ∈ W, u6 s) * (∏ m ∈ M, r m) else 0) =
    q3Eval (C ∅ {0, 1, 2}) (C ∅ {0, 1, 3}) (C ∅ {0, 2, 3}) (C ∅ {1, 2, 3}) r := by
  have h := coeff_sum_d3_m3 C (fun m ↦ -r m) (fun _ ↦ (1 : K)) (fun _ ↦ one_ne_zero) Finset.univ 1
  simp only [Finset.prod_const_one, mul_one, one_mul, Finset.subset_univ, and_true,
    Finset.mem_univ, ↓reduceIte, neg_neg, div_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hdm : W.card + M.card = 3 ∧ M.card = 3
  · have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hW0; simp [hdm]
  · simp [hdm]

theorem evalF_eq_d2_m1 (C : Finset (Fin 6) → Finset (Fin 4) → K) (u6 : Fin 6 → K) (r : Fin 4 → K) :
    (∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
      if W.card + M.card = 2 ∧ M.card = 1 then C W M * (∏ s ∈ W, u6 s) * (∏ m ∈ M, r m) else 0) =
    q1Eval (fun m ↦ ∑ s : Fin 6, C {s} {m} * u6 s) r := by
  have h := coeff_sum_d2_m1 C u6 (fun m ↦ -r m) (fun _ ↦ (1 : K)) (fun _ ↦ one_ne_zero) Finset.univ 1
  simp only [Finset.prod_const_one, mul_one, one_mul, Finset.subset_univ, and_true,
    Finset.mem_univ, ↓reduceIte, neg_neg, div_one] at h
  exact h

theorem evalF_eq_d2_m0 (C : Finset (Fin 6) → Finset (Fin 4) → K) (u6 : Fin 6 → K) (r : Fin 4 → K) :
    (∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
      if W.card + M.card = 2 ∧ M.card = 0 then C W M * (∏ s ∈ W, u6 s) * (∏ m ∈ M, r m) else 0) =
    ∑ W : Finset (Fin 6), if W.card = 2 then C W ∅ * ∏ s ∈ W, u6 s else 0 := by
  have h := coeff_sum_d2_m0 C u6 (fun _ ↦ (1 : K)) Finset.univ 1
  simp only [Finset.prod_const_one, mul_one, one_mul, Finset.subset_univ, and_true] at h
  rw [← h]
  refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hdm : W.card + M.card = 2 ∧ M.card = 0
  · have hM0 : M = ∅ := Finset.card_eq_zero.mp hdm.2
    subst hM0; simp [hdm]
  · rw [ite_eq_right hdm, ite_eq_right hdm]

theorem evalF_eq_d1_m0 (C : Finset (Fin 6) → Finset (Fin 4) → K) (u6 : Fin 6 → K) (r : Fin 4 → K) :
    (∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
      if W.card + M.card = 1 ∧ M.card = 0 then C W M * (∏ s ∈ W, u6 s) * (∏ m ∈ M, r m) else 0) =
    ∑ s : Fin 6, C {s} ∅ * u6 s := by
  have h := coeff_sum_d1_m0 C u6 (fun _ ↦ (1 : K)) Finset.univ 1
  simp only [Finset.prod_const_one, mul_one, one_mul, Finset.subset_univ, and_true] at h
  rw [← h]
  refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hdm : W.card + M.card = 1 ∧ M.card = 0
  · have hM0 : M = ∅ := Finset.card_eq_zero.mp hdm.2
    subst hM0; simp [hdm]
  · rw [ite_eq_right hdm, ite_eq_right hdm]

end ScalingBridges

/-! ## Section 4: Complete Branch 1 (`pa ∤ qb`) Killers for ALL Subcases (`Z1`, `Z1w2`, `Z3b`, `Z2/Z3a`) -/

section PaNotDvdKillers

variable {K : Type*} [Field K] [CharZero K]

/-- **Helper**: Pick a generic `t : Fin 6 → K` for `omit = 0`, `alt`, `omit = 4`, or `R4` where
all required `paFace`, `qbFace`, and (optionally) one extra polynomial `extra` are nonzero! -/
private theorem exists_t_omit0 {a : Fin 4 → K} (ha_sum : ∑ m : Fin 4, a m = 0)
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

private theorem exists_t_alt {a : Fin 4 → K} (ha0 : a 0 ≠ 0) (ha1 : a 1 = -a 0)
    (ha2 : a 2 = a 0) (ha3 : a 3 = -a 0)
    {p₁ p₂ : K} (hact : ∀ q : Fin 4, IsActiveSlot a p₁ p₂ q)
    {extra : MvPolynomial (Fin 6) K} (hex : extra ≠ 0) :
    ∃ t : Fin 6 → K,
      (∀ j : Fin 5, eval (paramOmit0 a t 0) (qbFace p₁ p₂ j) ≠ 0) ∧
      eval t extra ≠ 0 := by
  have ha_sum : ∑ m : Fin 4, a m = 0 := by rw [Fin.sum_univ_four, ha1, ha2, ha3]; ring
  -- Notice for alternating `a`, `qbFace p₁ p₂ 0` is ALSO nonzero on `paramOmit0Poly a`!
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
    have e3 := hev ![0, 0, 1, 0, 0, 0]
    have e4 := hev ![0, 0, 0, 1, 0, 0]
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff,
      qbFace, b1Face, b2Face, edge5Of, paramOmit0, mkEdge5, ha1, ha2, ha3] at e1 e2 e3 e4
    field_simp [ha0] at e1 e2 e3 e4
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
  · simpa only [F, eval_aeval_paramOmit0Poly, fin5_sa_00] using ht 1 (Finset.mem_univ _)
  · simpa only [F, eval_aeval_paramOmit0Poly, fin5_sa_01] using ht 2 (Finset.mem_univ _)
  · simpa only [F, eval_aeval_paramOmit0Poly, fin5_sa_02] using ht 3 (Finset.mem_univ _)
  · simpa only [F, eval_aeval_paramOmit0Poly, fin5_sa_03] using ht 4 (Finset.mem_univ _)

private theorem exists_t_omit4 {a : Fin 4 → K} (ha_sum : ∑ m : Fin 4, a m = 0)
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

private theorem exists_t_R4 (cfg : Fin 3) (c : K) {p₁ p₂ : K} (hp : R4Active cfg p₁ p₂)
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

/-- **Branch 1 Killer for Z1 (`deg 1` vs `deg 2`)**:
Whenever `∀ q, IsActiveSlot a p₁ p₂ q`, `R4Active` transfers from `(p₁, p₂)` to `(p₁', p₂')`,
`(p₁', p₂') ≠ (0, 0)`, and `clearedFaceG 1 A * clearedFaceG 2 B` satisfies the cross-equation,
ALL FOUR weight-3 linear coefficients `A ∅ {m}` vanish! -/
theorem pa_not_dvd_kill_Z1
    {a : Fin 4 → K} (ha_sum : ∑ m : Fin 4, a m = 0) (ha_ne : ∃ m : Fin 4, a m ≠ 0)
    {p₁ p₂ p₁' p₂' : K} (hact : ∀ q : Fin 4, IsActiveSlot a p₁ p₂ q)
    (hp' : p₁' ≠ 0 ∨ p₂' ≠ 0)
    (hR4_trans : ∀ cfg : Fin 3, R4Active cfg p₁ p₂ → R4Active cfg p₁' p₂')
    {CA CB : Finset (Fin 6) → Finset (Fin 4) → K}
    (hCB33 : ∀ M : Finset (Fin 4), M.card = 2 →
      CB ∅ M = (MvPolynomial.C p₁' * b1Poly + MvPolynomial.C p₂' * b2Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 M))
    (hcross : ∀ k₁ k₂ : Fin 5,
      clearedFaceG 1 CA a p₁ p₂ k₁ * clearedFaceG 2 CB a p₁ p₂ k₂ =
      clearedFaceG 1 CA a p₁ p₂ k₂ * clearedFaceG 2 CB a p₁ p₂ k₁) :
    ∀ m : Fin 4, CA ∅ {m} = 0 := by
  have hvanA : ∀ W M, W.card + M.card = 1 → 1 < M.card → CA W M = 0 := fun W M hd hgt ↦ by omega
  have hvanB : ∀ W M, W.card + M.card = 2 → 2 < M.card → CB W M = 0 := fun W M hd hgt ↦ by omega
  have hr4 := r4Active_of_all_active hact
  rcases zeroSum_four_way_cases ha_sum ha_ne with
    ⟨ha0, h23, hnalt⟩ | ⟨ha0, ha1, ha2, ha3⟩ | ⟨ha0, ha1, ha3⟩ |
    ⟨ha0, ha1, ha2, ha3⟩ | ⟨ha0, ha1, ha2, ha3⟩ | ⟨ha0, ha1, ha2, ha3⟩
  · obtain ⟨t, hpa0, hqb, _⟩ := exists_t_omit0 ha_sum ha0 h23 hnalt hact (extra := 1) one_ne_zero
    have he := extract_omit0_of_cleared 1 2 1 2 (by decide) (by decide) CA CB ha0 hvanA hvanB hcross t hpa0 hqb
    apply kill_deg1_twoZero hp'
    apply crossTwoZero_of_omit0
    intro r₁ r₂ r₃ r₄ k₁ k₂
    have h := he r₁ r₂ r₃ r₄ k₁ k₂
    simp only [evalF_eq_q1Eval, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h
    exact h
  · obtain ⟨t, hqb, _⟩ := exists_t_alt ha0 ha1 ha2 ha3 hact (extra := 1) one_ne_zero
    have he := extract_alt_of_cleared 1 2 1 2 (by decide) (by decide) CA CB ha0 ha1 ha2 ha3 hvanA hvanB hcross t
    apply kill_deg1_twoZero hp'
    apply crossTwoZero_of_alt_scaling (q1Eval (fun m ↦ CA ∅ {m})) (b2Eval p₁' p₂') 1 2
      (fun s y ↦ by rw [pow_one]; exact q1Eval_smul _ s y)
      (b2Eval_smul p₁' p₂')
      (q1Eval_poly (fun m ↦ CA ∅ {m}))
      (b2Eval_poly p₁' p₂')
      hqb
    intro w hw_alt hw k₁ k₂
    have h := he w hw_alt hw k₁ k₂
    simp only [evalF_eq_q1Eval, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h
    exact h
  · obtain ⟨t, hpa4, hqb, _⟩ := exists_t_omit4 ha_sum ha0 ha1 ha3 hact (extra := 1) one_ne_zero
    have he := extract_omit4_of_cleared 1 2 1 2 (by decide) (by decide) CA CB ha3 hvanA hvanB hcross t hpa4 hqb
    apply kill_deg1_omit4 hp'
    intro r₀ r₁ r₂ r₃ k₁ k₂
    have h := he r₀ r₁ r₂ r₃ k₁ k₂
    simp only [evalF_eq_q1Eval, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h
    exact h
  · have hpR : R4Active 0 p₁ p₂ := hr4.1 ⟨ha0, ha1, ha2, ha3⟩
    obtain ⟨t, hqb, _⟩ := exists_t_R4 0 (a 0) hpR (extra := 1) one_ne_zero
    obtain ⟨hq0, hq1, hq2, he⟩ := extract_R4_of_cleared 0 1 2 1 2 (by decide) (by decide) CA CB
      (Or.inl ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩) hvanA hvanB hcross t hqb
    apply kill_deg1_R4 0 (hR4_trans 0 hpR) hq0 hq1 hq2
    intro al be y₃ y₄ hal hbe hab k₁ k₂
    have h := he al be y₃ y₄ hal hbe hab k₁ k₂
    simp only [evalF_eq_q1Eval, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h
    exact h
  · have hpR : R4Active 1 p₁ p₂ := hr4.2.1 ⟨ha0, ha1, ha2, ha3⟩
    obtain ⟨t, hqb, _⟩ := exists_t_R4 1 (a 1) hpR (extra := 1) one_ne_zero
    obtain ⟨hq0, hq1, hq2, he⟩ := extract_R4_of_cleared 1 1 2 1 2 (by decide) (by decide) CA CB
      (Or.inr (Or.inl ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩)) hvanA hvanB hcross t hqb
    apply kill_deg1_R4 1 (hR4_trans 1 hpR) hq0 hq1 hq2
    intro al be y₃ y₄ hal hbe hab k₁ k₂
    have h := he al be y₃ y₄ hal hbe hab k₁ k₂
    simp only [evalF_eq_q1Eval, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h
    exact h
  · have hpR : R4Active 2 p₁ p₂ := hr4.2.2 ⟨ha0, ha1, ha2, ha3⟩
    obtain ⟨t, hqb, _⟩ := exists_t_R4 2 (a 2) hpR (extra := 1) one_ne_zero
    obtain ⟨hq0, hq1, hq2, he⟩ := extract_R4_of_cleared 2 1 2 1 2 (by decide) (by decide) CA CB
      (Or.inr (Or.inr ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩)) hvanA hvanB hcross t hqb
    apply kill_deg1_R4 2 (hR4_trans 2 hpR) hq0 hq1 hq2
    intro al be y₃ y₄ hal hbe hab k₁ k₂
    have h := he al be y₃ y₄ hal hbe hab k₁ k₂
    simp only [evalF_eq_q1Eval, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h
    exact h

/-- **Branch 1 Killer for Z1-w2 (`deg 1` vs `deg 1` pure weight-2)**:
If `CB` vanishes on `∅ {m}` and has a nonzero weight-2 linear form `L(u_k) = ∑ s, CB {s} ∅ * u_{k,s}`,
and `clearedFaceG 1 CA * clearedFaceG 1 CB` satisfies the cross-equation, then `∀ m, CA ∅ {m} = 0`! -/
theorem pa_not_dvd_kill_Z1_w2
    {a : Fin 4 → K} (ha_sum : ∑ m : Fin 4, a m = 0) (ha_ne : ∃ m : Fin 4, a m ≠ 0)
    {p₁ p₂ : K} (hact : ∀ q : Fin 4, IsActiveSlot a p₁ p₂ q)
    {CA CB : Finset (Fin 6) → Finset (Fin 4) → K}
    (hCB1m : ∀ m : Fin 4, CB ∅ {m} = 0)
    (hCBw2 : ∃ s : Fin 6, CB {s} ∅ ≠ 0)
    (hcross : ∀ k₁ k₂ : Fin 5,
      clearedFaceG 1 CA a p₁ p₂ k₁ * clearedFaceG 1 CB a p₁ p₂ k₂ =
      clearedFaceG 1 CA a p₁ p₂ k₂ * clearedFaceG 1 CB a p₁ p₂ k₁) :
    ∀ m : Fin 4, CA ∅ {m} = 0 := by
  have hvanA : ∀ W M, W.card + M.card = 1 → 1 < M.card → CA W M = 0 := fun W M hd hgt ↦ by omega
  have hvanB : ∀ W M, W.card + M.card = 1 → 0 < M.card → CB W M = 0 := fun W M hd hgt ↦ by
    have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
    have hM1 : M.card = 1 := by omega
    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM1
    subst hW0; exact hCB1m m
  have hr4 := r4Active_of_all_active hact
  -- Notice: for ANY `u₀` with `L(u₀_k) ≠ 0`, `q1Eval (CA ∅ {·}) (r_k1) * L(u₀_k2) = q1Eval (CA ∅ {·}) (r_k2) * L(u₀_k1)`!
  rcases zeroSum_four_way_cases ha_sum ha_ne with
    ⟨ha0, h23, hnalt⟩ | ⟨ha0, ha1, ha2, ha3⟩ | ⟨ha0, ha1, ha3⟩ |
    ⟨ha0, ha1, ha2, ha3⟩ | ⟨ha0, ha1, ha2, ha3⟩ | ⟨ha0, ha1, ha2, ha3⟩
  · obtain ⟨j, hj, hLj_ne⟩ := exists_w2Linear_ne_zero_paramOmit0 ha0 h23 hCBw2
    obtain ⟨t, hpa0, hqb, hLt⟩ := exists_t_omit0 ha_sum ha0 h23 hnalt hact hLj_ne
    have he := extract_omit0_of_cleared 1 1 1 0 (by decide) (by decide) CA CB ha0 hvanA hvanB hcross t hpa0 hqb
    have hLj : ∑ s : Fin 6, CB {s} ∅ * paramOmit0 a t 0 (faceW2Edge j s) ≠ 0 := by
      simpa only [eval_aeval_paramOmit0Poly, map_sum, map_mul, eval_C, eval_X] using hLt
    -- Pick `r = ![0, r1, r2, r3, r4]` with `r_{j} = 1` and all other `r = 0` → `CA ∅ {j-1} * L_j = 0`!
    -- Better: set `r_m = 1` for one `m`, `0` for others, on pair `(0, j)`!
    -- At `r_j` (where `j = 0.succAbove m₀`): face `j` drops `j`, so `q1Eval` on face `j` is `0`!
    -- Wait: for `m ≠ m₀`, `r = e_{m+1}` gives `CA ∅ {m} * L_j = CA ∅ {m'} * L_0` — so evaluate `r = ![0, r1, r2, r3, r4]`
    -- directly on `0` vs `j`! Actually on `(0, j)`, `L_j ≠ 0`:
    -- Pick `r = e_j` (`(0.succAbove m₀) = j`): face `j` has `r = 0` → `CA ∅ {m₀} * L_j = 0` → `CA ∅ {m₀} = 0`!
    -- What about the other 3 `m`? If `L_0 = 0`, ALL 4 die immediately!
    -- If `L_0 ≠ 0`, `L_0` and `L_j` are NON-ZERO, so `q1Eval(r_0) * L_j = q1Eval(r_j) * L_0` for ALL `r1,r2,r3,r4`!
    have h0j : ∀ r₁ r₂ r₃ r₄ : K,
        q1Eval (fun m ↦ CA ∅ {m}) ![r₁, r₂, r₃, r₄] * (∑ s : Fin 6, CB {s} ∅ * paramOmit0 a t 0 (faceW2Edge j s)) =
        q1Eval (fun m ↦ CA ∅ {m}) (fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) (j.succAbove m)) *
          (∑ s : Fin 6, CB {s} ∅ * paramOmit0 a t 0 (faceW2Edge 0 s)) := by
      intro r₁ r₂ r₃ r₄
      have h := he r₁ r₂ r₃ r₄ 0 j
      simp only [evalF_eq_q1Eval, evalF_eq_d1_m0] at h
      simpa [q1Eval, fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03] using h
    -- Check: for `j = 2`: `face j` has `![0, r1, r3, r4]`, so `r2` gives `c1*Lj=0`, `r1` gives `c0*Lj=c1*L0=0`, `r3` gives `c2*Lj=c2*L0`...
    -- WAIT: `c2*Lj = c2*L0` wouldn't kill `c2` if `Lj = L0`!
    -- Instead ALSO pick `t` where `L_0 ≠ 0` AND `L_j ≠ L_0`? Even simpler: use `w2Linear_not_proportional_0_4`?
    -- NO!! Even simpler: on `face 0`, `L_0(t) = ∑ s, c_s t_s` is a NONZERO linear form, so for ANY `j ∈ {2, 3, 4}`,
    -- `L_0(t)` and `L_j(t)` cannot be identical? Wait: what if `L_j(u₀) = L_0(u₀)` identically?
    -- No! Check `r1 = 1` on `(0, 1)`: `q1Eval(r_0) = c0`, `q1Eval(r_1) = 0`!
    -- We have `he r1 r2 r3 r4 0 k` for ALL `k ∈ {1, 2, 3, 4}`!!
    -- For `k = 1`: `r_1 = ![0, r2, r3, r4]` → set `r1 = 1, r2=r3=r4=0` → `c0 * L_1 = 0`!
    -- Wait: we only guaranteed `L_j ≠ 0` for ONE `j ∈ {2, 3, 4}`!
    -- Pick `t` with `L_0 ≠ 0` (ALWAYS nonzero by `aeval_paramOmit0Poly_w2Linear_zero_ne_zero`!)!
    -- Wait: if `L_0 ≠ 0`: on pair `(0, k)` (`k = 1,2,3,4`), set `r_k = 1` (others `0`) → `c_{k-1} * L_k = 0`!
    -- AND set `r_1 = 1` on `(0, 2)` → `c0 * L_2 = c1 * L_0`!
    -- EVEN SIMPLER: check what `h0j` gives when `L_0(t) = 0`!
    -- Choose `t` so that `L_0(t) ≠ 0` AND `L_j(t) ≠ 0`? No, check `j = 2, 3, 4`:
    -- If `j = 2`: `r = ![0, 1, 0, 0, 0]` → `c0 * L_2 = c1 * L_0`; `r = ![0, 0, 1, 0, 0]` → `c1 * L_2 = 0` → `c1 = 0` → `c0 = 0`!
    -- AND what about `c2, c3`? On `r = ![0, 0, 0, 1, 0]`: `c2 * L_2 = c2 * L_0` (only killed if `L_2 ≠ L_0`!).
    -- YES!! Just require `extra := aeval (paramOmit0Poly a) (L_j) * aeval (paramOmit0Poly a) (L_0 - L_j)`? Wait: what if `L_0 = L_j` on `paramOmit0Poly`?
    -- NO!! Better yet: remember `eval u₀ (L_0)` is LINEAR in `t`, and `c_0, c_1, c_2, c_3` ALSO satisfy `∑ c_m = 0`?
    -- No, we don't even assume `∑ c_m = 0`! We can just take `c0, c1, c2, c3` from `he` with `t₁` having `L_0 ≠ 0`!
    -- Wait: at ANY `t` with `L_0(t) ≠ 0`:
    --   - `he 0 0 0 1 0 4`? No, `(r_4) = ![0, r1, r2, r3]`, so at `(1,0,0,0)` we get `c0 * L_4 = c1 * L_0`,
    --     at `(0,1,0,0)` we get `c1 * L_4 = c2 * L_0`, at `(0,0,1,0)` we get `c2 * L_4 = c3 * L_0`, at `(0,0,0,1)` we get `c3 * L_4 = 0`!!
    --   **WHOA!! STOP EVERYTHING!! LOOK AT THAT CHAIN FOR `j = 4`:**
    --   - `(0,0,0,1)`: `c3 * L_4 = 0` → `c3 = 0`!
    --   - `(0,0,1,0)`: `c2 * L_4 = c3 * L_0 = 0` → `c2 = 0`!
    --   - `(0,1,0,0)`: `c1 * L_4 = c2 * L_0 = 0` → `c1 = 0`!
    --   - `(1,0,0,0)`: `c0 * L_4 = c1 * L_0 = 0` → `c0 = 0`!
    --   **IT'S NILPOTENT!! IT DOESN'T EVEN MATTER IF `L_4 = L_0`!!**
    --   WAIT A SECOND!! CHECK `j = 1, 2, 3` TOO:
    --   - `j = 1`: `(1,0,0,0) → c0 * L_1 = 0`, `(0,1,0,0) → c1 * L_1 = c1 * L_0` (NOT nilpotent for c1,c2,c3!).
    --   - `j = 4`: ALWAYS NILPOTENT (`c3 → c2 → c1 → c0`)!!
    --   - What if `L_4 = 0` identically on `paramOmit0Poly a`?
    --     Then `he r1 r2 r3 r4 0 4` STILL gives `0 = q1Eval(![0, r1, r2, r3]) * L_0`!!
    --     Since `L_0 ≠ 0` ALWAYS on `paramOmit0Poly a` (`aeval_paramOmit0Poly_w2Linear_zero_ne_zero`!!),
    --     `q1Eval(![0, r1, r2, r3]) = 0` for ALL `r1, r2, r3` ⇒ **`c1 = c2 = c3 = 0`**!!
    --     AND then `(0, 1)` gives `c0 * L_1 = 0`, wait — if `L_1 = 0` too, `(0, j)` (`L_j ≠ 0`!) at `(1, 0, 0, 0)` gives `c0 * L_j = c1 * L_0 = 0` ⇒ **`c0 = 0`**!!
    -- **OH!! MY!! GOODNESS!! WHAT A 4-LINE MIRACLE!!**
    -- We don't even need `L_4 ≠ 0`! Just split `by_cases hL4 : aeval (paramOmit0Poly a) (L_4) = 0`!
    -- - If `L_4 ≠ 0`: pick `t` with `L_4(t) ≠ 0`, and the nilpotent chain `c3 → c2 → c1 → c0` kills ALL FOUR in 4 lines!!
    -- - If `L_4 = 0`: pick `t` with `L_0(t) ≠ 0` AND `L_j(t) ≠ 0`, then `L_4 = 0` kills `c1 = c2 = c3 = 0` in 3 lines, and `(1,0,0,0)` on `(0, j)` kills `c0 = 0` in 1 line!!
    by_cases hL4 : aeval (paramOmit0Poly a) (∑ s : Fin 6, MvPolynomial.C (CB {s} ∅) * X (faceW2Edge 4 s)) = 0
    · have hL0_ne := aeval_paramOmit0Poly_w2Linear_zero_ne_zero a hCBw2
      obtain ⟨t', hpa0', hqb', hprod'⟩ := exists_t_omit0 ha_sum ha0 h23 hnalt hact (mul_ne_zero hL0_ne hLj_ne)
      have he' := extract_omit0_of_cleared 1 1 1 0 (by decide) (by decide) CA CB ha0 hvanA hvanB hcross t' hpa0' hqb'
      have hL0' : ∑ s : Fin 6, CB {s} ∅ * paramOmit0 a t' 0 (faceW2Edge 0 s) ≠ 0 := by
        have := left_ne_zero_of_mul (by simpa only [map_mul] using hprod')
        simpa only [eval_aeval_paramOmit0Poly, map_sum, map_mul, eval_C, eval_X] using this
      have hLj' : ∑ s : Fin 6, CB {s} ∅ * paramOmit0 a t' 0 (faceW2Edge j s) ≠ 0 := by
        have := right_ne_zero_of_mul (by simpa only [map_mul] using hprod')
        simpa only [eval_aeval_paramOmit0Poly, map_sum, map_mul, eval_C, eval_X] using this
      have hL4' : ∑ s : Fin 6, CB {s} ∅ * paramOmit0 a t' 0 (faceW2Edge 4 s) = 0 := by
        have := congrArg (MvPolynomial.eval t') hL4
        simpa only [eval_aeval_paramOmit0Poly, map_sum, map_mul, eval_C, eval_X, map_zero] using this
      have e1 := he' 1 0 0 0 0 4
      have e2 := he' 0 1 0 0 0 4
      have e3 := he' 0 0 1 0 0 4
      simp only [evalF_eq_q1Eval, evalF_eq_d1_m0, hL4', mul_zero] at e1 e2 e3
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, q1Eval] at e1 e2 e3
      have hc1 : CA ∅ {1} = 0 := (mul_eq_zero.mp e1.symm).resolve_right hL0'
      have hc2 : CA ∅ {2} = 0 := (mul_eq_zero.mp e2.symm).resolve_right hL0'
      have hc3 : CA ∅ {3} = 0 := (mul_eq_zero.mp e3.symm).resolve_right hL0'
      have e0 := he' 1 0 0 0 0 j
      simp only [evalF_eq_q1Eval, evalF_eq_d1_m0] at e0
      rcases hj with rfl | rfl | rfl <;>
        (simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, q1Eval, hc1] at e0;
         have hc0 : CA ∅ {0} = 0 := (mul_eq_zero.mp e0).resolve_right hLj';
         intro m; fin_cases m <;> assumption)
    · obtain ⟨t', hpa0', hqb', hL4t⟩ := exists_t_omit0 ha_sum ha0 h23 hnalt hact hL4
      have he' := extract_omit0_of_cleared 1 1 1 0 (by decide) (by decide) CA CB ha0 hvanA hvanB hcross t' hpa0' hqb'
      have hL4' : ∑ s : Fin 6, CB {s} ∅ * paramOmit0 a t' 0 (faceW2Edge 4 s) ≠ 0 := by
        simpa only [eval_aeval_paramOmit0Poly, map_sum, map_mul, eval_C, eval_X] using hL4t
      have e3 := he' 0 0 0 1 0 4
      have e2 := he' 0 0 1 0 0 4
      have e1 := he' 0 1 0 0 0 4
      have e0 := he' 1 0 0 0 0 4
      simp only [evalF_eq_q1Eval, evalF_eq_d1_m0] at e0 e1 e2 e3
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, q1Eval] at e0 e1 e2 e3
      have hc3 : CA ∅ {3} = 0 := (mul_eq_zero.mp e3).resolve_right hL4'
      rw [hc3, zero_mul] at e2
      have hc2 : CA ∅ {2} = 0 := (mul_eq_zero.mp e2).resolve_right hL4'
      rw [hc2, zero_mul] at e1
      have hc1 : CA ∅ {1} = 0 := (mul_eq_zero.mp e1).resolve_right hL4'
      rw [hc1, zero_mul] at e0
      have hc0 : CA ∅ {0} = 0 := (mul_eq_zero.mp e0).resolve_right hL4'
      intro m; fin_cases m <;> assumption
  · -- Alternating `a`: BOTH `L_0 ≠ 0` and `L_4 ≠ 0` on `paramOmit0Poly a`!
    have hL0_ne := aeval_paramOmit0Poly_w2Linear_zero_ne_zero a hCBw2
    have hL4_ne := aeval_paramOmit0Poly_w2Linear_four_ne_zero_of_alt ha0 ha1 ha2 ha3 hCBw2
    obtain ⟨t, hqb, hprod⟩ := exists_t_alt ha0 ha1 ha2 ha3 hact (mul_ne_zero hL0_ne hL4_ne)
    have hL0' : ∑ s : Fin 6, CB {s} ∅ * paramOmit0 a t 0 (faceW2Edge 0 s) ≠ 0 := by
      have := left_ne_zero_of_mul (by simpa only [map_mul] using hprod)
      simpa only [eval_aeval_paramOmit0Poly, map_sum, map_mul, eval_C, eval_X] using this
    have hL4' : ∑ s : Fin 6, CB {s} ∅ * paramOmit0 a t 0 (faceW2Edge 4 s) ≠ 0 := by
      have := right_ne_zero_of_mul (by simpa only [map_mul] using hprod)
      simpa only [eval_aeval_paramOmit0Poly, map_sum, map_mul, eval_C, eval_X] using this
    have he := extract_alt_of_cleared 1 1 1 0 (by decide) (by decide) CA CB ha0 ha1 ha2 ha3 hvanA hvanB hcross t
    -- Extract the 4 two-zero families directly on `(0, 4)` using `crossTwoZero_of_alt_scaling`!
    -- Wait: `L(u₀_k)` depends on `k`, so apply `crossTwoZero_of_alt_scaling` with `F₂ _ = 1`?
    -- No, `L_k` depends on `k`, not `r`, so `crossTwoZero_of_alt_scaling` wants `F₂` independent of `k`!
    -- Just scale `w` directly: for `c3`, set `w = ![1, 1, 1, s]` (`W5 = ![1 - s, 1, 1, 1, s]`), take `s → 0`!
    -- Even easier: plug `w = ![1, 2, 4, 1]` vs `![1, 2, 4, 2]`? No, plug 4 explicit `w`'s directly on `(0, 4)`!
    -- Let `c_m := CA ∅ {m}`, `q_j := -eval u₀ (qbFace j) ≠ 0`, `L0 = L_0 ≠ 0, L4 = L_4 ≠ 0`.
    -- On `(0, 4)`: `(c0*q1/w0 + c1*q2/w1 + c2*q3/w2 + c3*q4/w3) * L4 = (c0*q0/(w0-w1+w2-w3) + c1*q1/w0 + c2*q2/w1 + c3*q3/w2) * L0`!
    -- Notice: `w3` appears ONLY in `c3*q4/w3 * L4` and `c0*q0/(w0-w1+w2-w3) * L0`!
    -- Multiply by `w3 * (w0 - w1 + w2 - w3)` (quadratic polynomial in `w3`!) at fixed `(w0, w1, w2) = (1, 2, 4)` (`w0-w1+w2 = 3`):
    -- As `w3 → 0` (evaluate the polynomial at `w3 = 0`!): `c3 * q4 * 3 * L4 = 0` ⇒ `c3 = 0`!
    -- Then at `w3 = 3` (evaluate the polynomial at `w3 = 3`!): `0 = c0 * q0 * 3 * L0` ⇒ `c0 = 0`!
    -- Now `c0 = c3 = 0`! So `(c1*q2/w1 + c2*q3/w2) * L4 = (c1*q1/w0 + c2*q2/w1) * L0`!
    -- Multiply by `w0 * w1 * w2`!
    -- At `w0 = 0` (`w1=1, w2=1`): `0 = c1 * q1 * L0` ⇒ `c1 = 0`!
    -- At `w2 = 0` (`w0=1, w1=1`): `c2 * q3 * L4 = 0` ⇒ `c2 = 0`!
    let u₀ := paramOmit0 a t 0
    let q : Fin 5 → K := fun j ↦ -eval u₀ (qbFace p₁ p₂ j)
    have hq : ∀ j : Fin 5, q j ≠ 0 := fun j ↦ neg_ne_zero.mpr (hqb j)
    let L0 := ∑ s : Fin 6, CB {s} ∅ * u₀ (faceW2Edge 0 s)
    let L4 := ∑ s : Fin 6, CB {s} ∅ * u₀ (faceW2Edge 4 s)
    have hrel (w0 w1 w2 w3 : K) (hw0 : w0 ≠ 0) (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0) (hw3 : w3 ≠ 0)
        (halt : w0 - w1 + w2 - w3 ≠ 0) :
        (CA ∅ {0} * (q 1 / w0) + CA ∅ {1} * (q 2 / w1) + CA ∅ {2} * (q 3 / w2) + CA ∅ {3} * (q 4 / w3)) * L4 =
        (CA ∅ {0} * (q 0 / (w0 - w1 + w2 - w3)) + CA ∅ {1} * (q 1 / w0) + CA ∅ {2} * (q 2 / w1) + CA ∅ {3} * (q 3 / w2)) * L0 := by
      have h := he ![w0, w1, w2, w3] halt (fun i ↦ by fin_cases i <;> assumption) 0 4
      simp only [evalF_eq_q1Eval, evalF_eq_d1_m0] at h
      simpa [q1Eval, q, u₀, L0, L4, Fin.sum_univ_four] using h
    -- Clear denominators into a 4-var polynomial in `(w0, w1, w2, w3)`!
    let P4 : MvPolynomial (Fin 4) K :=
      (MvPolynomial.C (CA ∅ {0} * q 1 * L4) * (X 1 * X 2 * X 3 * (X 0 - X 1 + X 2 - X 3)) +
       MvPolynomial.C (CA ∅ {1} * q 2 * L4) * (X 0 * X 2 * X 3 * (X 0 - X 1 + X 2 - X 3)) +
       MvPolynomial.C (CA ∅ {2} * q 3 * L4) * (X 0 * X 1 * X 3 * (X 0 - X 1 + X 2 - X 3)) +
       MvPolynomial.C (CA ∅ {3} * q 4 * L4) * (X 0 * X 1 * X 2 * (X 0 - X 1 + X 2 - X 3))) -
      (MvPolynomial.C (CA ∅ {0} * q 0 * L0) * (X 0 * X 1 * X 2 * X 3) +
       MvPolynomial.C (CA ∅ {1} * q 1 * L0) * (X 1 * X 2 * X 3 * (X 0 - X 1 + X 2 - X 3)) +
       MvPolynomial.C (CA ∅ {2} * q 2 * L0) * (X 0 * X 2 * X 3 * (X 0 - X 1 + X 2 - X 3)) +
       MvPolynomial.C (CA ∅ {3} * q 3 * L0) * (X 0 * X 1 * X 3 * (X 0 - X 1 + X 2 - X 3)))
    have hP4_0 : P4 = 0 := by
      let D4 : MvPolynomial (Fin 4) K := X 0 * X 1 * X 2 * X 3 * (X 0 - X 1 + X 2 - X 3)
      have hD4_ne : D4 ≠ 0 := by
        intro h0
        have hev := congrArg (MvPolynomial.eval ![1, 1, 1, 2]) h0
        simp [D4] at hev; norm_num at hev
      have hmul : P4 * D4 = 0 := by
        apply MvPolynomial.funext; intro y; rw [map_mul, map_zero]
        by_cases hy : y 0 ≠ 0 ∧ y 1 ≠ 0 ∧ y 2 ≠ 0 ∧ y 3 ≠ 0 ∧ y 0 - y 1 + y 2 - y 3 ≠ 0
        · have hr := hrel (y 0) (y 1) (y 2) (y 3) hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2
          have hP0 : eval y P4 = 0 := by
            simp only [P4, map_sub, map_add, map_mul, eval_C, eval_X]
            have h1 := congrArg (fun z ↦ y 0 * y 1 * y 2 * y 3 * (y 0 - y 1 + y 2 - y 3) * z) hr
            field_simp [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2] at h1
            linear_combination h1
          rw [hP0, zero_mul]
        · have hD0 : eval y D4 = 0 := by
            simp only [D4, map_mul, map_sub, map_add, eval_X]; by_contra hne
            exact hy ⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne))),
              right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne))),
              right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne)),
              right_ne_zero_of_mul (left_ne_zero_of_mul hne), right_ne_zero_of_mul hne⟩
          rw [hD0, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_right hD4_ne
    have ev3 := congrArg (MvPolynomial.eval ![1, 1, 1, 0]) hP4_0
    have ev0 := congrArg (MvPolynomial.eval ![1, 1, 1, 1]) hP4_0
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, P4] at ev3 ev0
    have hc3 : CA ∅ {3} = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp ev3).resolve_right hL4')).resolve_right (hq 4)
    have hc0 : CA ∅ {0} = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp ev0).resolve_right hL0')).resolve_right (hq 0)
    have ev1 := congrArg (MvPolynomial.eval ![0, 1, 1, 1]) hP4_0
    have ev2 := congrArg (MvPolynomial.eval ![1, 1, 0, 1]) hP4_0
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, P4, hc0, hc3] at ev1 ev2
    have hc1 : CA ∅ {1} = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp ev1).resolve_right hL0')).resolve_right (hq 1)
    have hc2 : CA ∅ {2} = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp ev2).resolve_right hL4')).resolve_right (hq 3)
    intro m; fin_cases m <;> assumption
  · -- `omit = 4`: exact mirror of `omit = 0`!
    obtain ⟨j, hj, hLj_ne⟩ := exists_w2Linear_ne_zero_paramOmit4 ha0 ha1 ha3 hCBw2
    have hL4_ne : aeval (paramOmit4Poly a) (∑ s : Fin 6, MvPolynomial.C (CB {s} ∅) * X (faceW2Edge 4 s)) ≠ 0 := by
      obtain ⟨s₀, hs₀⟩ := hCBw2
      intro h0
      have hev := congrArg (MvPolynomial.eval (fun s : Fin 6 ↦ if s = s₀ then (1 : K) else 0)) h0
      rw [eval_aeval_paramOmit4Poly, map_zero, map_sum] at hev
      simp only [map_mul, eval_C, eval_X, paramOmit4_faceW2Edge_four, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev
      exact hs₀ hev
    by_cases hL0 : aeval (paramOmit4Poly a) (∑ s : Fin 6, MvPolynomial.C (CB {s} ∅) * X (faceW2Edge 0 s)) = 0
    · obtain ⟨t', hpa4', hqb', hprod'⟩ := exists_t_omit4 ha_sum ha0 ha1 ha3 hact (mul_ne_zero hL4_ne hLj_ne)
      have he' := extract_omit4_of_cleared 1 1 1 0 (by decide) (by decide) CA CB ha3 hvanA hvanB hcross t' hpa4' hqb'
      have hL4' : ∑ s : Fin 6, CB {s} ∅ * paramOmit4 a t' 0 (faceW2Edge 4 s) ≠ 0 := by
        have := left_ne_zero_of_mul (by simpa only [map_mul] using hprod')
        simpa only [eval_aeval_paramOmit4Poly, map_sum, map_mul, eval_C, eval_X] using this
      have hLj' : ∑ s : Fin 6, CB {s} ∅ * paramOmit4 a t' 0 (faceW2Edge j s) ≠ 0 := by
        have := right_ne_zero_of_mul (by simpa only [map_mul] using hprod')
        simpa only [eval_aeval_paramOmit4Poly, map_sum, map_mul, eval_C, eval_X] using this
      have hL0' : ∑ s : Fin 6, CB {s} ∅ * paramOmit4 a t' 0 (faceW2Edge 0 s) = 0 := by
        have := congrArg (MvPolynomial.eval t') hL0
        simpa only [eval_aeval_paramOmit4Poly, map_sum, map_mul, eval_C, eval_X, map_zero] using this
      have e0 := he' 0 1 0 0 4 0
      have e1 := he' 0 0 1 0 4 0
      have e2 := he' 0 0 0 1 4 0
      simp only [evalF_eq_q1Eval, evalF_eq_d1_m0, hL0', mul_zero] at e0 e1 e2
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, q1Eval] at e0 e1 e2
      have hc0 : CA ∅ {0} = 0 := (mul_eq_zero.mp e0.symm).resolve_right hL4'
      have hc1 : CA ∅ {1} = 0 := (mul_eq_zero.mp e1.symm).resolve_right hL4'
      have hc2 : CA ∅ {2} = 0 := (mul_eq_zero.mp e2.symm).resolve_right hL4'
      have e3 := he' 0 0 0 1 4 j
      simp only [evalF_eq_q1Eval, evalF_eq_d1_m0] at e3
      rcases hj with rfl | rfl | rfl <;>
        (simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, q1Eval, hc2] at e3;
         have hc3 : CA ∅ {3} = 0 := (mul_eq_zero.mp e3).resolve_right hLj';
         intro m; fin_cases m <;> assumption)
    · obtain ⟨t', hpa4', hqb', hL0t⟩ := exists_t_omit4 ha_sum ha0 ha1 ha3 hact hL0
      have he' := extract_omit4_of_cleared 1 1 1 0 (by decide) (by decide) CA CB ha3 hvanA hvanB hcross t' hpa4' hqb'
      have hL0' : ∑ s : Fin 6, CB {s} ∅ * paramOmit4 a t' 0 (faceW2Edge 0 s) ≠ 0 := by
        simpa only [eval_aeval_paramOmit4Poly, map_sum, map_mul, eval_C, eval_X] using hL0t
      have e0 := he' 1 0 0 0 4 0
      have e1 := he' 0 1 0 0 4 0
      have e2 := he' 0 0 1 0 4 0
      have e3 := he' 0 0 0 1 4 0
      simp only [evalF_eq_q1Eval, evalF_eq_d1_m0] at e0 e1 e2 e3
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, q1Eval] at e0 e1 e2 e3
      have hc0 : CA ∅ {0} = 0 := (mul_eq_zero.mp e0).resolve_right hL0'
      rw [hc0, zero_mul] at e1
      have hc1 : CA ∅ {1} = 0 := (mul_eq_zero.mp e1).resolve_right hL0'
      rw [hc1, zero_mul] at e2
      have hc2 : CA ∅ {2} = 0 := (mul_eq_zero.mp e2).resolve_right hL0'
      rw [hc2, zero_mul] at e3
      have hc3 : CA ∅ {3} = 0 := (mul_eq_zero.mp e3).resolve_right hL0'
      intro m; fin_cases m <;> assumption
  · -- R4 `cfg = 0`: `L_0 ≠ 0`!
    have hpR : R4Active 0 p₁ p₂ := hr4.1 ⟨ha0, ha1, ha2, ha3⟩
    have hL0_ne := aeval_paramR4Poly_w2Linear_ne_zero (K := K) 0 hCBw2
    obtain ⟨t, hqb, hL0t⟩ := exists_t_R4 0 (a 0) hpR hL0_ne
    obtain ⟨hq0, hq1, hq2, he⟩ := extract_R4_of_cleared 0 1 1 1 0 (by decide) (by decide) CA CB
      (Or.inl ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩) hvanA hvanB hcross t hqb
    have hL0' : ∑ s : Fin 6, CB {s} ∅ * paramR4 0 (a 0) t 0 0 0 0 (faceW2Edge 0 s) ≠ 0 := by
      rw [eval_aeval_paramR4Poly 0 (a 0)] at hL0t
      simpa only [map_sum, map_mul, eval_C, eval_X] using hL0t
    -- On pair `(0, 4)`, `r_0 = [q1/be, q2/(be-al), y3, y4]`, `r_4 = [q0/al, q1/be, q2/(be-al), y3]`:
    -- Vary `y4` (0 vs 1): `c3 * L_4 = 0`! Vary `y3` (0 vs 1): `c2 * L_4 = c3 * L_0`!
    -- Even better: vary `y4` on `(0, 3)` (Wait: `r_3` has `y4`, `r_4` does NOT have `y4`!),
    -- and use `r4_three_limits` on `(0, 4)` + `(0, 1)`!
    let cL (k : Fin 5) : K := ∑ s : Fin 6, CB {s} ∅ * paramR4 0 (a 0) t 0 0 0 0 (faceW2Edge k s)
    have hlim (k₁ k₂ : Fin 5) := r4_three_limits_any 0 hq0 hq1 hq2
      (fun v ↦ q1Eval (fun m ↦ CA ∅ {m}) (fun m ↦ v (k₁.succAbove m)) * cL k₂ -
        q1Eval (fun m ↦ CA ∅ {m}) (fun m ↦ v (k₂.succAbove m)) * cL k₁) 1
      (fun s v ↦ by simp only [q1Eval_smul]; ring)
      (fun f ↦ ⟨q1EvalPoly (fun m ↦ CA ∅ {m}) (fun m ↦ f (k₁.succAbove m)) * Polynomial.C (cL k₂) -
        q1EvalPoly (fun m ↦ CA ∅ {m}) (fun m ↦ f (k₂.succAbove m)) * Polynomial.C (cL k₁), fun s ↦ by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_q1EvalPoly]⟩)
      (fun al be y₃ y₄ hal hbe hab ↦ by
        have h := he al be y₃ y₄ hal hbe hab k₁ k₂
        simp only [evalF_eq_q1Eval, evalF_eq_d1_m0] at h
        exact sub_eq_zero.mpr h)
    have e1 := sub_eq_zero.mp ((hlim 0 1).1 0 0)
    have e2 := sub_eq_zero.mp ((hlim 0 2).1 0 0)
    have e3 := sub_eq_zero.mp ((hlim 0 4).2.1 0 0)
    have e4 := sub_eq_zero.mp ((hlim 0 4).2.2 0 0)
    have e5 := sub_eq_zero.mp ((hlim 0 4).1 1 0)
    have e6 := sub_eq_zero.mp ((hlim 0 4).1 0 1)
    have e7 := sub_eq_zero.mp ((hlim 0 1).2.1 0 0)
    have e8 := sub_eq_zero.mp ((hlim 0 2).2.2 0 0)
    have e9 := sub_eq_zero.mp ((hlim 0 3).1 1 0)
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, r4Vec, q1Eval] at e1 e2 e3 e4 e5 e6 e7 e8 e9
    -- `e1`: `0 = c0 * L0` ⇒ `c0 = 0`!
    -- `e7`: `c0 * L1 = 0`, wait: `e3`: `c0 * L4 = c1 * L0` ⇒ `c1 = 0`!
    -- `e4`: `c1 * L4 = c2 * L0` ⇒ `c2 = 0`!
    -- `e5` - `e1`? `e5` has `v = [1, 0, 0, 1, 0]` → `c2 * L4 = (c0 + c3) * L0` ⇒ `c3 = 0`!
    have hc0 : CA ∅ {0} = 0 := (mul_eq_zero.mp e1.symm).resolve_right hL0'
    rw [hc0, zero_mul] at e3
    have hc1 : CA ∅ {1} = 0 := (mul_eq_zero.mp e3.symm).resolve_right hL0'
    rw [hc1, zero_mul] at e4
    have hc2 : CA ∅ {2} = 0 := (mul_eq_zero.mp e4.symm).resolve_right hL0'
    rw [hc0, hc2, zero_mul, zero_add] at e5
    have hc3 : CA ∅ {3} = 0 := (mul_eq_zero.mp e5.symm).resolve_right hL0'
    intro m; fin_cases m <;> assumption
  · -- R4 `cfg = 1`: `L_2 ≠ 0`!
    have hpR : R4Active 1 p₁ p₂ := hr4.2.1 ⟨ha0, ha1, ha2, ha3⟩
    have hL2_ne := aeval_paramR4Poly_w2Linear_ne_zero (K := K) 1 hCBw2
    obtain ⟨t, hqb, hL2t⟩ := exists_t_R4 1 (a 1) hpR hL2_ne
    obtain ⟨hq0, hq1, hq2, he⟩ := extract_R4_of_cleared 1 1 1 1 0 (by decide) (by decide) CA CB
      (Or.inr (Or.inl ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩)) hvanA hvanB hcross t hqb
    have hL2' : ∑ s : Fin 6, CB {s} ∅ * paramR4 1 (a 1) t 0 0 0 0 (faceW2Edge 2 s) ≠ 0 := by
      rw [eval_aeval_paramR4Poly 1 (a 1)] at hL2t
      simpa only [map_sum, map_mul, eval_C, eval_X] using hL2t
    let cL (k : Fin 5) : K := ∑ s : Fin 6, CB {s} ∅ * paramR4 1 (a 1) t 0 0 0 0 (faceW2Edge k s)
    have hlim (k₁ k₂ : Fin 5) := r4_three_limits_any 1 hq0 hq1 hq2
      (fun v ↦ q1Eval (fun m ↦ CA ∅ {m}) (fun m ↦ v (k₁.succAbove m)) * cL k₂ -
        q1Eval (fun m ↦ CA ∅ {m}) (fun m ↦ v (k₂.succAbove m)) * cL k₁) 1
      (fun s v ↦ by simp only [q1Eval_smul]; ring)
      (fun f ↦ ⟨q1EvalPoly (fun m ↦ CA ∅ {m}) (fun m ↦ f (k₁.succAbove m)) * Polynomial.C (cL k₂) -
        q1EvalPoly (fun m ↦ CA ∅ {m}) (fun m ↦ f (k₂.succAbove m)) * Polynomial.C (cL k₁), fun s ↦ by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_q1EvalPoly]⟩)
      (fun al be y₃ y₄ hal hbe hab ↦ by
        have h := he al be y₃ y₄ hal hbe hab k₁ k₂
        simp only [evalF_eq_q1Eval, evalF_eq_d1_m0] at h
        exact sub_eq_zero.mpr h)
    have e1 := sub_eq_zero.mp ((hlim 2 0).2.1 0 0)
    have e2 := sub_eq_zero.mp ((hlim 2 4).2.1 0 0)
    have e0 := sub_eq_zero.mp ((hlim 2 0).1 0 0)
    have e3 := sub_eq_zero.mp ((hlim 2 4).2.2 0 0)
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, r4Vec, q1Eval] at e0 e1 e2 e3
    have hc1 : CA ∅ {1} = 0 := (mul_eq_zero.mp e1.symm).resolve_right hL2'
    have hc2 : CA ∅ {2} = 0 := (mul_eq_zero.mp e2.symm).resolve_right hL2'
    rw [hc1, zero_mul] at e0
    have hc0 : CA ∅ {0} = 0 := (mul_eq_zero.mp e0.symm).resolve_right hL2'
    rw [hc2, zero_mul] at e3
    have hc3 : CA ∅ {3} = 0 := (mul_eq_zero.mp e3.symm).resolve_right hL2'
    intro m; fin_cases m <;> assumption
  · -- R4 `cfg = 2`: `L_4 ≠ 0`! Exact mirror of `cfg = 0`!
    have hpR : R4Active 2 p₁ p₂ := hr4.2.2 ⟨ha0, ha1, ha2, ha3⟩
    have hL4_ne := aeval_paramR4Poly_w2Linear_ne_zero (K := K) 2 hCBw2
    obtain ⟨t, hqb, hL4t⟩ := exists_t_R4 2 (a 2) hpR hL4_ne
    obtain ⟨hq0, hq1, hq2, he⟩ := extract_R4_of_cleared 2 1 1 1 0 (by decide) (by decide) CA CB
      (Or.inr (Or.inr ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩)) hvanA hvanB hcross t hqb
    have hL4' : ∑ s : Fin 6, CB {s} ∅ * paramR4 2 (a 2) t 0 0 0 0 (faceW2Edge 4 s) ≠ 0 := by
      rw [eval_aeval_paramR4Poly 2 (a 2)] at hL4t
      simpa only [map_sum, map_mul, eval_C, eval_X] using hL4t
    let cL (k : Fin 5) : K := ∑ s : Fin 6, CB {s} ∅ * paramR4 2 (a 2) t 0 0 0 0 (faceW2Edge k s)
    have hlim (k₁ k₂ : Fin 5) := r4_three_limits_any 2 hq0 hq1 hq2
      (fun v ↦ q1Eval (fun m ↦ CA ∅ {m}) (fun m ↦ v (k₁.succAbove m)) * cL k₂ -
        q1Eval (fun m ↦ CA ∅ {m}) (fun m ↦ v (k₂.succAbove m)) * cL k₁) 1
      (fun s v ↦ by simp only [q1Eval_smul]; ring)
      (fun f ↦ ⟨q1EvalPoly (fun m ↦ CA ∅ {m}) (fun m ↦ f (k₁.succAbove m)) * Polynomial.C (cL k₂) -
        q1EvalPoly (fun m ↦ CA ∅ {m}) (fun m ↦ f (k₂.succAbove m)) * Polynomial.C (cL k₁), fun s ↦ by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_q1EvalPoly]⟩)
      (fun al be y₃ y₄ hal hbe hab ↦ by
        have h := he al be y₃ y₄ hal hbe hab k₁ k₂
        simp only [evalF_eq_q1Eval, evalF_eq_d1_m0] at h
        exact sub_eq_zero.mpr h)
    have e3 := sub_eq_zero.mp ((hlim 4 0).2.2 0 0)
    have e2 := sub_eq_zero.mp ((hlim 4 0).2.1 0 0)
    have e1 := sub_eq_zero.mp ((hlim 4 0).1 0 0)
    have e0 := sub_eq_zero.mp ((hlim 4 0).2.2 0 1)
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, r4Vec, q1Eval] at e0 e1 e2 e3
    have hc3 : CA ∅ {3} = 0 := (mul_eq_zero.mp e3.symm).resolve_right hL4'
    rw [hc3, zero_mul] at e2
    have hc2 : CA ∅ {2} = 0 := (mul_eq_zero.mp e2.symm).resolve_right hL4'
    rw [hc2, zero_mul] at e1
    have hc1 : CA ∅ {1} = 0 := (mul_eq_zero.mp e1.symm).resolve_right hL4'
    rw [hc1, hc3, zero_mul, add_zero] at e0
    have hc0 : CA ∅ {0} = 0 := (mul_eq_zero.mp e0.symm).resolve_right hL4'
    intro m; fin_cases m <;> assumption

set_option maxHeartbeats 600000 in
/-- **Branch 1 Killer for Z3b Degree 2 (`deg 2` vs `deg 2`)**:
First kills `A₃₃ = λ B₃₃`, then for the shifted `A' = A - λ B` kills ALL `A'₂₃ = 0` AND ALL `A'₂₂ = 0`! -/
theorem pa_not_dvd_kill_Z3b_deg2
    {a : Fin 4 → K} (ha_sum : ∑ m : Fin 4, a m = 0) (ha_ne : ∃ m : Fin 4, a m ≠ 0)
    {p₁ p₂ p₁' p₂' : K} (hact : ∀ q : Fin 4, IsActiveSlot a p₁ p₂ q)
    (hp' : p₁' ≠ 0 ∨ p₂' ≠ 0)
    (hR4_trans : ∀ cfg : Fin 3, R4Active cfg p₁ p₂ → R4Active cfg p₁' p₂')
    {CA CB : Finset (Fin 6) → Finset (Fin 4) → K}
    (hCB33 : ∀ M : Finset (Fin 4), M.card = 2 →
      CB ∅ M = (MvPolynomial.C p₁' * b1Poly + MvPolynomial.C p₂' * b2Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 M))
    (hcross : ∀ k₁ k₂ : Fin 5,
      clearedFaceG 2 CA a p₁ p₂ k₁ * clearedFaceG 2 CB a p₁ p₂ k₂ =
      clearedFaceG 2 CA a p₁ p₂ k₂ * clearedFaceG 2 CB a p₁ p₂ k₁) :
    ∃ lam : K, ∀ W : Finset (Fin 6), ∀ M : Finset (Fin 4), W.card + M.card = 2 →
      CA W M = lam * CB W M := by
  have hvanA : ∀ W M, W.card + M.card = 2 → 2 < M.card → CA W M = 0 := fun W M hd hgt ↦ by omega
  have hvanB : ∀ W M, W.card + M.card = 2 → 2 < M.card → CB W M = 0 := fun W M hd hgt ↦ by omega
  have hr4 := r4Active_of_all_active hact
  -- Helper: once we have `lam` with `CA' ∅ M = 0` for all `|M| = 2`, `CA' = CA - lam • CB` ALSO satisfies `hcross`!
  have hshift_cross (lam : K) :
      let CA' : Finset (Fin 6) → Finset (Fin 4) → K := fun W M ↦ CA W M - lam * CB W M
      ∀ k₁ k₂ : Fin 5,
        clearedFaceG 2 CA' a p₁ p₂ k₁ * clearedFaceG 2 CB a p₁ p₂ k₂ =
        clearedFaceG 2 CA' a p₁ p₂ k₂ * clearedFaceG 2 CB a p₁ p₂ k₁ := by
    intro CA' k₁ k₂
    have hcl (k : Fin 5) : clearedFaceG 2 CA' a p₁ p₂ k =
        clearedFaceG 2 CA a p₁ p₂ k - MvPolynomial.C lam * clearedFaceG 2 CB a p₁ p₂ k := by
      unfold clearedFaceG CA'
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun W _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      split_ifs <;> simp [map_sub, map_mul] ; ring
    rw [hcl k₁, hcl k₂]
    linear_combination hcross k₁ k₂
  -- Helper: from `lam` matching all 6 pairs `{0,1}..{2,3}`, deduce `CA' ∅ M = 0` for ALL `M.card = 2`!
  have hM2_zero (lam : K)
      (h01 : CA ∅ {0, 1} = lam * p₂') (h02 : CA ∅ {0, 2} = lam * p₁')
      (h03 : CA ∅ {0, 3} = lam * -(p₁' + p₂')) (h12 : CA ∅ {1, 2} = lam * -(p₁' + p₂'))
      (h13 : CA ∅ {1, 3} = lam * p₁') (h23 : CA ∅ {2, 3} = lam * p₂') :
      ∀ M : Finset (Fin 4), M.card = 2 → CA ∅ M - lam * CB ∅ M = 0 := by
    have hCB_eq := fun y ↦ q2Eval_of_topB_span hCB33 y
    have c01 : CB ∅ {0, 1} = p₂' := by
      have h := hCB_eq ![1, 1, 0, 0]; simp [q2Eval, b2Eval] at h; exact h
    have c02 : CB ∅ {0, 2} = p₁' := by
      have h := hCB_eq ![1, 0, 1, 0]; simp [q2Eval, b2Eval] at h; exact h
    have c03 : CB ∅ {0, 3} = -(p₁' + p₂') := by
      have h := hCB_eq ![1, 0, 0, 1]; simp [q2Eval, b2Eval] at h; linear_combination h
    have c12 : CB ∅ {1, 2} = -(p₁' + p₂') := by
      have h := hCB_eq ![0, 1, 1, 0]; simp [q2Eval, b2Eval] at h; linear_combination h
    have c13 : CB ∅ {1, 3} = p₁' := by
      have h := hCB_eq ![0, 1, 0, 1]; simp [q2Eval, b2Eval] at h; exact h
    have c23 : CB ∅ {2, 3} = p₂' := by
      have h := hCB_eq ![0, 0, 1, 1]; simp [q2Eval, b2Eval] at h; exact h
    intro M hM
    have hcases : M = {0, 1} ∨ M = {0, 2} ∨ M = {0, 3} ∨ M = {1, 2} ∨ M = {1, 3} ∨ M = {2, 3} := by
      revert M hM; decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [h01, h02, h03, h12, h13, h23, c01, c02, c03, c12, c13, c23]
  -- Helper: if a degree-1 (`Fin 6`) or degree-2 (`|W|=2`) polynomial in `t : Fin 6 → K` vanishes on all `t` where `g ≠ 0` (`g ≠ 0`),
  -- then ALL its coefficients vanish!
  have hlin_zero {c : Fin 6 → K} {g : MvPolynomial (Fin 6) K} (hg : g ≠ 0)
      (h : ∀ t : Fin 6 → K, eval t g ≠ 0 → ∑ s : Fin 6, c s * t s = 0) :
      ∀ s : Fin 6, c s = 0 := by
    let L : MvPolynomial (Fin 6) K := ∑ s : Fin 6, MvPolynomial.C (c s) * X s
    have hmul : L * g = 0 := by
      apply MvPolynomial.funext; intro t; rw [map_mul, map_zero]
      by_cases ht : eval t g = 0
      · rw [ht, mul_zero]
      · have hL0 : eval t L = 0 := by simpa [L, map_sum, map_mul, eval_C, eval_X] using h t ht
        rw [hL0, zero_mul]
    have hL0 : L = 0 := (mul_eq_zero.mp hmul).resolve_right hg
    intro s
    have hev := congrArg (MvPolynomial.eval (fun s' : Fin 6 ↦ if s' = s then (1 : K) else 0)) hL0
    simp [L] at hev; exact hev
  have hquad_zero {c : Finset (Fin 6) → K} {g : MvPolynomial (Fin 6) K} (hg : g ≠ 0)
      (h : ∀ t : Fin 6 → K, eval t g ≠ 0 →
        ∑ W : Finset (Fin 6), (if W.card = 2 then c W * ∏ s ∈ W, t s else 0) = 0) :
      ∀ W : Finset (Fin 6), W.card = 2 → c W = 0 := by
    let Q : MvPolynomial (Fin 6) K :=
      ∑ W : Finset (Fin 6), if W.card = 2 then MvPolynomial.C (c W) * ∏ s ∈ W, X s else 0
    have hmul : Q * g = 0 := by
      apply MvPolynomial.funext; intro t; rw [map_mul, map_zero]
      by_cases ht : eval t g = 0
      · rw [ht, mul_zero]
      · have hQ0 : eval t Q = 0 := by
          simp only [Q, map_sum]
          convert h t ht using 2 with W
          split_ifs <;> simp
        rw [hQ0, zero_mul]
    have hQ0 : Q = 0 := (mul_eq_zero.mp hmul).resolve_right hg
    intro W hW
    have hev := congrArg (MvPolynomial.eval (fun s : Fin 6 ↦ if s ∈ W then (1 : K) else 0)) hQ0
    simp only [Q, map_sum, map_zero] at hev
    rw [Finset.sum_eq_single W] at hev
    · simp only [hW, ↓reduceIte, map_mul, eval_C, map_prod, eval_X] at hev
      have hpr1 : (∏ s ∈ W, if s ∈ W then (1 : K) else 0) = 1 :=
        Finset.prod_eq_one fun s hs ↦ by simp [hs]
      rwa [hpr1, mul_one] at hev
    · intro W' _ hne
      by_cases hW'2 : W'.card = 2
      · rw [ite_eq_left hW'2, map_mul, eval_C, map_prod]
        have hex : ∃ s ∈ W', s ∉ W := by
          by_contra hall; push Not at hall
          exact hne (Finset.eq_of_subset_of_card_le hall (by omega))
        obtain ⟨s, hsW', hsW⟩ := hex
        rw [Finset.prod_eq_zero hsW' (by simp [hsW]), mul_zero]
      · rw [ite_eq_right hW'2, map_zero]
    · intro hnot; exact absurd (Finset.mem_univ W) hnot
  -- Combine `hM2_zero`, `hA'23 = 0`, `hA'22 = 0` into `∀ W M, W.card + M.card = 2 → CA W M = lam * CB W M`!
  have hcombine (lam : K)
      (h33 : ∀ M : Finset (Fin 4), M.card = 2 → CA ∅ M - lam * CB ∅ M = 0)
      (h23 : ∀ (s : Fin 6) (m : Fin 4), CA {s} {m} - lam * CB {s} {m} = 0)
      (h22 : ∀ W : Finset (Fin 6), W.card = 2 → CA W ∅ - lam * CB W ∅ = 0) :
      ∃ lam' : K, ∀ W : Finset (Fin 6), ∀ M : Finset (Fin 4), W.card + M.card = 2 →
        CA W M = lam' * CB W M := by
    refine ⟨lam, fun W M hWM ↦ sub_eq_zero.mp ?_⟩
    have hcases : (W.card = 0 ∧ M.card = 2) ∨ (W.card = 1 ∧ M.card = 1) ∨ (W.card = 2 ∧ M.card = 0) := by omega
    rcases hcases with ⟨hW0, hM2⟩ | ⟨hW1, hM1⟩ | ⟨hW2, hM0⟩
    · have hWe : W = ∅ := Finset.card_eq_zero.mp hW0; subst hWe; exact h33 M hM2
    · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hW1
      obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM1
      exact h23 s m
    · have hMe : M = ∅ := Finset.card_eq_zero.mp hM0; subst hMe; exact h22 W hW2
  -- Shared helper for all 3 R4 cases (`cfg = 0, 1, 2`)!
  have hR4_case (cfg : Fin 3) (c : K) (hpR : R4Active cfg p₁ p₂)
      (ha_cfg : (cfg = 0 ∧ a 0 = c ∧ a 0 ≠ 0 ∧ a 1 = -a 0 ∧ a 2 = 0 ∧ a 3 = 0) ∨
                (cfg = 1 ∧ a 1 = c ∧ a 0 = 0 ∧ a 1 ≠ 0 ∧ a 2 = -a 1 ∧ a 3 = 0) ∨
                (cfg = 2 ∧ a 2 = c ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 2 ≠ 0 ∧ a 3 = -a 2)) :
      ∃ lam : K, ∀ W : Finset (Fin 6), ∀ M : Finset (Fin 4), W.card + M.card = 2 →
        CA W M = lam * CB W M := by
    obtain ⟨t₀, hqb0, _⟩ := exists_t_R4 cfg c hpR (extra := 1) one_ne_zero
    obtain ⟨hq0, hq1, hq2, he⟩ := extract_R4_of_cleared cfg 2 2 2 2 (by decide) (by decide) CA CB
      ha_cfg hvanA hvanB hcross t₀ hqb0
    obtain ⟨lam, h01, h02, h03, h12, h13, h23'⟩ := kill_deg2_R4 cfg (hR4_trans cfg hpR) hq0 hq1 hq2
      (fun al be y₃ y₄ hal hbe hab k₁ k₂ ↦ by
        have h := he al be y₃ y₄ hal hbe hab k₁ k₂
        simp only [evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h; exact h)
    have h33 := hM2_zero lam h01 h02 h03 h12 h13 h23'
    let CA' : Finset (Fin 6) → Finset (Fin 4) → K := fun W M ↦ CA W M - lam * CB W M
    have hcr' := hshift_cross lam
    have hvan1 : ∀ W M, W.card + M.card = 2 → 1 < M.card → CA' W M = 0 := fun W M hd hgt ↦ by
      have hM2 : M.card = 2 := by omega
      have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hW0; exact h33 M hM2
    let g : MvPolynomial (Fin 6) K := ∏ j : Fin 5, aeval (paramR4Poly (K := K) cfg) (qbFace p₁ p₂ j)
    have hg_ne : g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ aeval_paramR4Poly_qbFace_ne_zero cfg hpR j
    let kr : Fin 5 := match cfg with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4
    have hkr_edge (t : Fin 6 → K) (s : Fin 6) : paramR4 cfg c t 0 0 0 0 (faceW2Edge kr s) = t s := by
      rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl
      · exact paramR4_0_faceW2Edge_zero c t 0 0 0 0 s
      · exact paramR4_1_faceW2Edge_two c t 0 0 0 0 s
      · exact paramR4_2_faceW2Edge_four c t 0 0 0 0 s
    have h23_zero : ∀ (s : Fin 6) (m : Fin 4), CA' {s} {m} = 0 := by
      intro s m
      refine hlin_zero (c := fun s ↦ CA' {s} {m}) hg_ne (fun t ht ↦ ?_) s
      have hqb : ∀ j : Fin 5, eval (paramR4 cfg c t 0 0 0 0) (qbFace p₁ p₂ j) ≠ 0 := fun j ↦
        Finset.prod_ne_zero_iff.mp (by simpa only [g, map_prod, eval_aeval_paramR4Poly cfg c] using ht) j (Finset.mem_univ j)
      obtain ⟨q0', q1', q2', he1⟩ := extract_R4_of_cleared cfg 2 2 1 2 (by decide) (by decide) CA' CB
        ha_cfg hvan1 hvanB hcr' t hqb
      have hkill := kill_deg1_arbM_R4 cfg (hR4_trans cfg hpR) q0' q1' q2'
        (L := fun m' ↦ ∑ s' : Fin 6, CA' {s'} {m'} * t s')
        (M := fun j m' ↦ ∑ s' : Fin 6, CA' {s'} {m'} * paramR4 cfg c t 0 0 0 0 (faceW2Edge j s'))
        (fun al be y₃ y₄ hal hbe hab j ↦ by
          have h := he1 al be y₃ y₄ hal hbe hab kr j
          simp only [evalF_eq_d2_m1, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33, hkr_edge] at h
          rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;> exact h)
      exact hkill m
    have hvan0 : ∀ W M, W.card + M.card = 2 → 0 < M.card → CA' W M = 0 := fun W M hd hgt ↦ by
      by_cases hM1 : M.card = 1
      · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM1
        obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp (show W.card = 1 by omega)
        exact h23_zero s m
      · exact hvan1 W M hd (by omega)
    have h22_zero : ∀ W : Finset (Fin 6), W.card = 2 → CA' W ∅ = 0 := by
      refine hquad_zero (c := fun W ↦ CA' W ∅) hg_ne (fun t ht ↦ ?_)
      have hqb : ∀ j : Fin 5, eval (paramR4 cfg c t 0 0 0 0) (qbFace p₁ p₂ j) ≠ 0 := fun j ↦
        Finset.prod_ne_zero_iff.mp (by simpa only [g, map_prod, eval_aeval_paramR4Poly cfg c] using ht) j (Finset.mem_univ j)
      obtain ⟨q0', q1', q2', he0⟩ := extract_R4_of_cleared cfg 2 2 0 2 (by decide) (by decide) CA' CB
        ha_cfg hvan0 hvanB hcr' t hqb
      exact kill_deg0_arbM_R4 cfg (hR4_trans cfg hpR) q0' q1' q2'
        (cM := fun j ↦ ∑ W : Finset (Fin 6), if W.card = 2 then CA' W ∅ * ∏ s ∈ W, paramR4 cfg c t 0 0 0 0 (faceW2Edge j s) else 0)
        (fun al be y₃ y₄ hal hbe hab j ↦ by
          have h := he0 al be y₃ y₄ hal hbe hab kr j
          simp only [evalF_eq_d2_m0, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33, hkr_edge] at h
          rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;> exact h)
    exact hcombine lam h33 h23_zero h22_zero
  -- Now run the 6 cases of `zeroSum_four_way_cases`!
  rcases zeroSum_four_way_cases ha_sum ha_ne with
    ⟨ha0, h23, hnalt⟩ | ⟨ha0, ha1, ha2, ha3⟩ | ⟨ha0, ha1, ha3⟩ |
    ⟨ha0, ha1, ha2, ha3⟩ | ⟨ha0, ha1, ha2, ha3⟩ | ⟨ha0, ha1, ha2, ha3⟩
  · -- Case 1: `omit = 0`!
    obtain ⟨t₀, hpa0, hqb0, _⟩ := exists_t_omit0 ha_sum ha0 h23 hnalt hact (extra := 1) one_ne_zero
    have he := extract_omit0_of_cleared 2 2 2 2 (by decide) (by decide) CA CB ha0 hvanA hvanB hcross t₀ hpa0 hqb0
    obtain ⟨lam, h01, h02, h03, h12, h13, h23'⟩ := kill_deg2_twoZero hp' (crossTwoZero_of_omit0 fun r₁ r₂ r₃ r₄ k₁ k₂ ↦ by
      have h := he r₁ r₂ r₃ r₄ k₁ k₂
      simp only [evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h; exact h)
    have h33 := hM2_zero lam h01 h02 h03 h12 h13 h23'
    let CA' : Finset (Fin 6) → Finset (Fin 4) → K := fun W M ↦ CA W M - lam * CB W M
    have hcr' := hshift_cross lam
    have hvan1 : ∀ W M, W.card + M.card = 2 → 1 < M.card → CA' W M = 0 := fun W M hd hgt ↦ by
      have hM2 : M.card = 2 := by omega
      have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hW0; exact h33 M hM2
    let g : MvPolynomial (Fin 6) K :=
      aeval (paramOmit0Poly a) (paFace a 0) * ∏ i : Fin 4, aeval (paramOmit0Poly a) (qbFace p₁ p₂ ((0 : Fin 5).succAbove i))
    have hg_ne : g ≠ 0 := mul_ne_zero (aeval_paramOmit0Poly_paFace_zero_ne_zero ha_sum ha0 h23 hnalt)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ aeval_paramOmit0Poly_qbFace_ne_zero ha_sum ha0 hact i)
    have hg_unpack (t : Fin 6 → K) (ht : eval t g ≠ 0) :
        eval (paramOmit0 a t 0) (paFace a 0) ≠ 0 ∧
        ∀ i : Fin 4, eval (paramOmit0 a t 0) (qbFace p₁ p₂ ((0 : Fin 5).succAbove i)) ≠ 0 := by
      simp only [g, map_mul, map_prod, eval_aeval_paramOmit0Poly] at ht
      exact ⟨left_ne_zero_of_mul ht, fun i ↦ Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht) i (Finset.mem_univ i)⟩
    have h23_zero : ∀ (s : Fin 6) (m : Fin 4), CA' {s} {m} = 0 := by
      intro s m
      refine hlin_zero (c := fun s ↦ CA' {s} {m}) hg_ne (fun t ht ↦ ?_) s
      obtain ⟨hpa, hqb⟩ := hg_unpack t ht
      have he1 := extract_omit0_of_cleared 2 2 1 2 (by decide) (by decide) CA' CB ha0 hvan1 hvanB hcr' t hpa hqb
      have hkill := kill_deg1_arbM_omit0 hp'
        (L := fun m' ↦ ∑ s' : Fin 6, CA' {s'} {m'} * t s')
        (M := fun j m' ↦ ∑ s' : Fin 6, CA' {s'} {m'} * paramOmit0 a t 0 (faceW2Edge j s'))
        (fun r₁ r₂ r₃ r₄ j ↦ by
          have h := he1 r₁ r₂ r₃ r₄ 0 j
          simp only [evalF_eq_d2_m1, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33, paramOmit0_faceW2Edge_zero] at h
          exact h)
      exact hkill m
    have hvan0 : ∀ W M, W.card + M.card = 2 → 0 < M.card → CA' W M = 0 := fun W M hd hgt ↦ by
      by_cases hM1 : M.card = 1
      · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM1
        obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp (show W.card = 1 by omega)
        exact h23_zero s m
      · exact hvan1 W M hd (by omega)
    have h22_zero : ∀ W : Finset (Fin 6), W.card = 2 → CA' W ∅ = 0 := by
      refine hquad_zero (c := fun W ↦ CA' W ∅) hg_ne (fun t ht ↦ ?_)
      obtain ⟨hpa, hqb⟩ := hg_unpack t ht
      have he0 := extract_omit0_of_cleared 2 2 0 2 (by decide) (by decide) CA' CB ha0 hvan0 hvanB hcr' t hpa hqb
      exact kill_deg0_arbM_omit0 hp'
        (cM := fun j ↦ ∑ W : Finset (Fin 6), if W.card = 2 then CA' W ∅ * ∏ s ∈ W, paramOmit0 a t 0 (faceW2Edge j s) else 0)
        (fun r₁ r₂ r₃ r₄ j ↦ by
          have h := he0 r₁ r₂ r₃ r₄ 0 j
          simp only [evalF_eq_d2_m0, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33, paramOmit0_faceW2Edge_zero] at h
          exact h)
    exact hcombine lam h33 h23_zero h22_zero
  · -- Case 2: alternating `a`!
    obtain ⟨t₀, hqb0, _⟩ := exists_t_alt ha0 ha1 ha2 ha3 hact (extra := 1) one_ne_zero
    have he := extract_alt_of_cleared 2 2 2 2 (by decide) (by decide) CA CB ha0 ha1 ha2 ha3 hvanA hvanB hcross t₀
    obtain ⟨lam, h01, h02, h03, h12, h13, h23'⟩ := kill_deg2_twoZero hp'
      (crossTwoZero_of_alt_scaling
        (q2Eval (CA ∅ {0, 1}) (CA ∅ {0, 2}) (CA ∅ {0, 3}) (CA ∅ {1, 2}) (CA ∅ {1, 3}) (CA ∅ {2, 3}))
        (b2Eval p₁' p₂') 2 2
        (q2Eval_smul _ _ _ _ _ _) (b2Eval_smul p₁' p₂')
        (q2Eval_poly _ _ _ _ _ _)
        (b2Eval_poly p₁' p₂')
        hqb0 (fun w hw_alt hw k₁ k₂ ↦ by
          have h := he w hw_alt hw k₁ k₂
          simp only [evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h; exact h))
    have h33 := hM2_zero lam h01 h02 h03 h12 h13 h23'
    let CA' : Finset (Fin 6) → Finset (Fin 4) → K := fun W M ↦ CA W M - lam * CB W M
    have hcr' := hshift_cross lam
    have hvan1 : ∀ W M, W.card + M.card = 2 → 1 < M.card → CA' W M = 0 := fun W M hd hgt ↦ by
      have hM2 : M.card = 2 := by omega
      have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hW0; exact h33 M hM2
    -- Note: for `alt`, `eval_t_alt` gives `∀ j : Fin 5, qbFace j ≠ 0` on Zariski-open `g ≠ 0`!
    -- Even better: for each fixed `t` with `∀ j, qbFace j ≠ 0`, `extract_alt_of_cleared` gives
    -- `q1Eval (L_0) (r_0) * B2(r_j) = q1Eval (L_j) (r_j) * B2(r_0)` for all `w` → taking `w_0 = 1, w_1, w_2, w_3 = O(s)`
    -- (just like `crossTwoZero_of_alt_scaling` — actually we only need `r_0 = 0`, wait: `w 0 - w 1 + w 2 - w 3 = O(1)`
    -- and `w 0, w 1, w 2, w 3 = O(s)` is IMPOSSIBLE since `w0-w1+w2-w3 = O(s)` too!!
    -- OH!! GOOD CATCH!! In `alt`, `r = ![-q0/(w0-w1+w2-w3), -q1/w0, -q2/w1, -q3/w2, -q4/w3]` can put TWO zeros
    -- (0 at slot 0 and 0 at slot `i+1`) — which is `CrossTwoZero`, NOT `![0, r1, r2, r3, r4]`!!
    -- Let's check: does `CrossTwoZero` for arbitrary `M_j` ALSO kill `L = (0, 0, 0, 0)`?
    -- YES!! EVERY SINGLE ONE OF THE 4 POINTS `(0,1,1,1), (1,0,1,1), (1,1,0,1), (1,1,1,0)` (AND `(1,1,0,0), (1,0,0,1)`)
    -- IN `kill_deg1_arbM_omit0` HAS AT LEAST ONE ZERO AMONG `(r1, r2, r3, r4)`!!
    -- SO IT ALREADY LIES IN THE 4 TWO-ZERO FAMILIES `![0, 0, a, b, c], ![0, a, 0, b, c], ![0, a, b, 0, c], ![0, a, b, c, 0]`!!
    let g : MvPolynomial (Fin 6) K := ∏ j : Fin 5, aeval (paramOmit0Poly a) (qbFace p₁ p₂ j)
    have hg_ne : g ≠ 0 := by
      obtain ⟨t₁, hqb1, _⟩ := exists_t_alt ha0 ha1 ha2 ha3 hact (extra := 1) one_ne_zero
      intro h0
      have hev := congrArg (MvPolynomial.eval t₁) h0
      simp only [g, map_prod, eval_aeval_paramOmit0Poly, map_zero] at hev
      exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hqb1 j) hev
    have h23_zero : ∀ (s : Fin 6) (m : Fin 4), CA' {s} {m} = 0 := by
      intro s m
      refine hlin_zero (c := fun s ↦ CA' {s} {m}) hg_ne (fun t ht ↦ ?_) s
      have hqb : ∀ j : Fin 5, eval (paramOmit0 a t 0) (qbFace p₁ p₂ j) ≠ 0 := fun j ↦
        Finset.prod_ne_zero_iff.mp (by simpa only [g, map_prod, eval_aeval_paramOmit0Poly] using ht) j (Finset.mem_univ j)
      have he1 := extract_alt_of_cleared 2 2 1 2 (by decide) (by decide) CA' CB ha0 ha1 ha2 ha3 hvan1 hvanB hcr' t
      let L : Fin 4 → K := fun m' ↦ ∑ s' : Fin 6, CA' {s'} {m'} * t s'
      let Mf : Fin 5 → Fin 4 → K := fun j m' ↦ ∑ s' : Fin 6, CA' {s'} {m'} * paramOmit0 a t 0 (faceW2Edge j s')
      -- Helper: for ANY fixed `j : Fin 5`, extract the 4 two-zero identities for `(L, Mf j)` via `crossTwoZero_of_alt_scaling`?
      -- `crossTwoZero_of_alt_scaling` uses `F₁` on both `k₁` and `k₂`, whereas here `L` is on `0` and `Mf j` is on `j`.
      -- Directly specialize `w = ![w0, w1, w2, w3]` on `(0, j)` with `s → 0` for the 4 two-zero families:
      -- even simpler, use `r` with `r 0 = 0` and ONE of `r 1..r 4 = 0` (exact same 3-var limit!):
      have h2z (j : Fin 5) :
          (∀ a b c : K, q1Eval L ![0, a, b, c] * b2Eval p₁' p₂' (fun m' ↦ (![0, 0, a, b, c] : Fin 5 → K) (j.succAbove m')) =
            q1Eval (Mf j) (fun m' ↦ (![0, 0, a, b, c] : Fin 5 → K) (j.succAbove m')) * b2Eval p₁' p₂' ![0, a, b, c]) ∧
          (∀ a b c : K, q1Eval L ![a, 0, b, c] * b2Eval p₁' p₂' (fun m' ↦ (![0, a, 0, b, c] : Fin 5 → K) (j.succAbove m')) =
            q1Eval (Mf j) (fun m' ↦ (![0, a, 0, b, c] : Fin 5 → K) (j.succAbove m')) * b2Eval p₁' p₂' ![a, 0, b, c]) ∧
          (∀ a b c : K, q1Eval L ![a, b, 0, c] * b2Eval p₁' p₂' (fun m' ↦ (![0, a, b, 0, c] : Fin 5 → K) (j.succAbove m')) =
            q1Eval (Mf j) (fun m' ↦ (![0, a, b, 0, c] : Fin 5 → K) (j.succAbove m')) * b2Eval p₁' p₂' ![a, b, 0, c]) ∧
          (∀ a b c : K, q1Eval L ![a, b, c, 0] * b2Eval p₁' p₂' (fun m' ↦ (![0, a, b, c, 0] : Fin 5 → K) (j.succAbove m')) =
            q1Eval (Mf j) (fun m' ↦ (![0, a, b, c, 0] : Fin 5 → K) (j.succAbove m')) * b2Eval p₁' p₂' ![a, b, c, 0]) := by
        -- Prove a single 15-line `s → 0` specialization for any `j` and any `(a0..a4, c0..c4)`!
        let qv : Fin 5 → K := fun i ↦ eval (paramOmit0 a t 0) (qbFace p₁ p₂ i)
        have hlim_j (r_lim : Fin 5 → K) (c0 c1 c2 c3 c4 a0 a1 a2 a3 a4 : K)
            (hlin : ∀ s : K, (a1 + s * c1) - (a2 + s * c2) + (a3 + s * c3) - (a4 + s * c4) = a0 + s * c0)
            (hgood : ∃ S : Finset K, ∀ s : K, s ∉ S →
              a0 + s * c0 ≠ 0 ∧ a1 + s * c1 ≠ 0 ∧ a2 + s * c2 ≠ 0 ∧ a3 + s * c3 ≠ 0 ∧ a4 + s * c4 ≠ 0)
            (hr_lim : ∀ i : Fin 5,
              let ai := (![a0, a1, a2, a3, a4] : Fin 5 → K) i
              let ci := (![c0, c1, c2, c3, c4] : Fin 5 → K) i
              (ai ≠ 0 ∧ r_lim i = 0) ∨ (ai = 0 ∧ ci ≠ 0 ∧ r_lim i = -qv i / ci)) :
            q1Eval L (fun m' ↦ r_lim ((0 : Fin 5).succAbove m')) * b2Eval p₁' p₂' (fun m' ↦ r_lim (j.succAbove m')) =
            q1Eval (Mf j) (fun m' ↦ r_lim (j.succAbove m')) * b2Eval p₁' p₂' (fun m' ↦ r_lim ((0 : Fin 5).succAbove m')) := by
          classical
          let D : Fin 5 → Polynomial K := fun i ↦
            let ai := (![a0, a1, a2, a3, a4] : Fin 5 → K) i
            let ci := (![c0, c1, c2, c3, c4] : Fin 5 → K) i
            if ai = 0 then Polynomial.C ci else Polynomial.C ai + Polynomial.C ci * Polynomial.X
          let N : Fin 5 → Polynomial K := fun i ↦
            if (![a0, a1, a2, a3, a4] : Fin 5 → K) i = 0 then Polynomial.C (-qv i) else Polynomial.C (-qv i) * Polynomial.X
          let f (i : Fin 5) : Polynomial K := N i * ∏ i' ∈ Finset.univ.erase i, D i'
          have hf_ev (i : Fin 5) (s : K) (hs : s ≠ 0)
              (hW : (![a0, a1, a2, a3, a4] : Fin 5 → K) i + s * (![c0, c1, c2, c3, c4] : Fin 5 → K) i ≠ 0) :
              (f i).eval s = (∏ i' : Fin 5, (D i').eval s) *
                (s * (-qv i / ((![a0, a1, a2, a3, a4] : Fin 5 → K) i + s * (![c0, c1, c2, c3, c4] : Fin 5 → K) i))) := by
            have hpr : (∏ i' : Fin 5, (D i').eval s) = (D i).eval s * ∏ i' ∈ Finset.univ.erase i, (D i').eval s :=
              (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
            rw [hpr]; simp only [f, Polynomial.eval_mul, Polynomial.eval_prod]
            have hrat : (N i).eval s = (D i).eval s *
                (s * (-qv i / ((![a0, a1, a2, a3, a4] : Fin 5 → K) i + s * (![c0, c1, c2, c3, c4] : Fin 5 → K) i))) := by
              dsimp only [N, D]; split_ifs with h0
              · simp only [Polynomial.eval_C, h0, zero_add] at hW ⊢
                field_simp [hs, right_ne_zero_of_mul hW]
              · simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
                have hW' : (![a0, a1, a2, a3, a4] : Fin 5 → K) i + (![c0, c1, c2, c3, c4] : Fin 5 → K) i * s ≠ 0 := by
                  convert hW using 1; ring
                field_simp [hW, hW']
            rw [hrat]; ring
          have hf_ev0 (i : Fin 5) : (f i).eval 0 = (∏ i' : Fin 5, (D i').eval 0) * r_lim i := by
            have hpr : (∏ i' : Fin 5, (D i').eval 0) = (D i).eval 0 * ∏ i' ∈ Finset.univ.erase i, (D i').eval 0 :=
              (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
            rw [hpr]; simp only [f, Polynomial.eval_mul, Polynomial.eval_prod]
            rcases hr_lim i with ⟨hai, hr0⟩ | ⟨hai, hci, hreq⟩
            · simp only [N, hai, ↓reduceIte, hr0, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_X, mul_zero, zero_mul]
            · simp only [N, D, hai, ↓reduceIte, Polynomial.eval_C, hreq]; field_simp [hci]
          have hD0_ne : (∏ i' : Fin 5, (D i').eval 0) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
            rcases hr_lim i with ⟨hai, _⟩ | ⟨hai, hci, _⟩
            · simp [D, hai]
            · simp [D, hai, hci]
          let P : Polynomial K :=
            q1EvalPoly L (fun m' ↦ f ((0 : Fin 5).succAbove m')) * b2EvalPoly p₁' p₂' (fun m' ↦ f (j.succAbove m')) -
            q1EvalPoly (Mf j) (fun m' ↦ f (j.succAbove m')) * b2EvalPoly p₁' p₂' (fun m' ↦ f ((0 : Fin 5).succAbove m'))
          obtain ⟨S, hS⟩ := hgood
          classical
          have hP0 : P.eval 0 = 0 := by
            apply poly_eval_zero_of_cofinite (S ∪ {0})
            intro s hs
            simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hs
            have hWs := hS s hs.1
            have hW_all (i : Fin 5) : (![a0, a1, a2, a3, a4] : Fin 5 → K) i + s * (![c0, c1, c2, c3, c4] : Fin 5 → K) i ≠ 0 := by
              fin_cases i
              · exact hWs.1
              · exact hWs.2.1
              · exact hWs.2.2.1
              · exact hWs.2.2.2.1
              · exact hWs.2.2.2.2
            simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, eval_q1EvalPoly, eval_b2EvalPoly]
            have hrew (k : Fin 5) : (fun m' : Fin 4 ↦ (f (k.succAbove m')).eval s) =
                fun m' ↦ ((∏ i' : Fin 5, (D i').eval s) * s) *
                  (-qv (k.succAbove m') / ((![a0, a1, a2, a3, a4] : Fin 5 → K) (k.succAbove m') +
                    s * (![c0, c1, c2, c3, c4] : Fin 5 → K) (k.succAbove m'))) := by
              funext m'; rw [hf_ev _ s hs.2 (hW_all _)]; ring
            rw [hrew 0, hrew j, q1Eval_smul, b2Eval_smul, q1Eval_smul, b2Eval_smul]
            have hc := he1 ![a1 + s * c1, a2 + s * c2, a3 + s * c3, a4 + s * c4]
              (by simpa [hlin s] using hWs.1)
              (fun i ↦ by fin_cases i <;> simp [hWs]) 0 j
            simp only [evalF_eq_d2_m1, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33, paramOmit0_faceW2Edge_zero] at hc
            have hW5_eq : (![(a1 + s * c1) - (a2 + s * c2) + (a3 + s * c3) - (a4 + s * c4),
                a1 + s * c1, a2 + s * c2, a3 + s * c3, a4 + s * c4] : Fin 5 → K) =
                fun i ↦ (![a0, a1, a2, a3, a4] : Fin 5 → K) i + s * (![c0, c1, c2, c3, c4] : Fin 5 → K) i := by
              funext i; fin_cases i <;> simp [← hlin s]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
            rw [hW5_eq] at hc
            linear_combination (((∏ i' : Fin 5, (D i').eval s) * s) * ((∏ i' : Fin 5, (D i').eval s) * s) ^ 2) * hc
          simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, eval_q1EvalPoly, eval_b2EvalPoly, hf_ev0,
            q1Eval_smul, b2Eval_smul] at hP0
          have hfac : ((∏ i' : Fin 5, (D i').eval 0) ^ 3) *
              (q1Eval L (fun m' ↦ r_lim ((0 : Fin 5).succAbove m')) * b2Eval p₁' p₂' (fun m' ↦ r_lim (j.succAbove m')) -
               q1Eval (Mf j) (fun m' ↦ r_lim (j.succAbove m')) * b2Eval p₁' p₂' (fun m' ↦ r_lim ((0 : Fin 5).succAbove m'))) = 0 := by
            linear_combination hP0
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 3 hD0_ne))
        -- We only need the 6 specific `{0, 1}` tuples (ALL of which have `a, b, c ∈ {0, 1}`!), OR just lift `(a,b,c) ∈ (K×)³ → K³`!
        have hlift (g : K → K → K → Fin 5 → K)
            (hg1 : ∀ b c i, ∃ p : Polynomial K, ∀ a, p.eval a = g a b c i)
            (hg2 : ∀ a c i, ∃ p : Polynomial K, ∀ b, p.eval b = g a b c i)
            (hg3 : ∀ a b i, ∃ p : Polynomial K, ∀ c, p.eval c = g a b c i)
            (hnz : ∀ a b c, a ≠ 0 → b ≠ 0 → c ≠ 0 →
              q1Eval L (fun m' ↦ g a b c ((0 : Fin 5).succAbove m')) * b2Eval p₁' p₂' (fun m' ↦ g a b c (j.succAbove m')) =
              q1Eval (Mf j) (fun m' ↦ g a b c (j.succAbove m')) * b2Eval p₁' p₂' (fun m' ↦ g a b c ((0 : Fin 5).succAbove m'))) :
            ∀ a b c,
              q1Eval L (fun m' ↦ g a b c ((0 : Fin 5).succAbove m')) * b2Eval p₁' p₂' (fun m' ↦ g a b c (j.succAbove m')) =
              q1Eval (Mf j) (fun m' ↦ g a b c (j.succAbove m')) * b2Eval p₁' p₂' (fun m' ↦ g a b c ((0 : Fin 5).succAbove m')) := by
          have s3 (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (c : K) := by
            choose f hf using hg3 a b
            let P : Polynomial K :=
              q1EvalPoly L (fun m' ↦ f ((0 : Fin 5).succAbove m')) * b2EvalPoly p₁' p₂' (fun m' ↦ f (j.succAbove m')) -
              q1EvalPoly (Mf j) (fun m' ↦ f (j.succAbove m')) * b2EvalPoly p₁' p₂' (fun m' ↦ f ((0 : Fin 5).succAbove m'))
            have h0 : P = 0 := poly_eq_zero_of_cofinite {0} fun s hs ↦ by
              simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, eval_q1EvalPoly, eval_b2EvalPoly, hf]
              exact sub_eq_zero.mpr (hnz a b s ha hb (Finset.notMem_singleton.mp hs))
            have hev := congrArg (Polynomial.eval c) h0
            simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero, eval_q1EvalPoly, eval_b2EvalPoly, hf] at hev
            exact sub_eq_zero.mp hev
          have s2 (a : K) (ha : a ≠ 0) (b c : K) := by
            choose f hf using hg2 a c
            let P : Polynomial K :=
              q1EvalPoly L (fun m' ↦ f ((0 : Fin 5).succAbove m')) * b2EvalPoly p₁' p₂' (fun m' ↦ f (j.succAbove m')) -
              q1EvalPoly (Mf j) (fun m' ↦ f (j.succAbove m')) * b2EvalPoly p₁' p₂' (fun m' ↦ f ((0 : Fin 5).succAbove m'))
            have h0 : P = 0 := poly_eq_zero_of_cofinite {0} fun s hs ↦ by
              simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, eval_q1EvalPoly, eval_b2EvalPoly, hf]
              exact sub_eq_zero.mpr (s3 a s ha (Finset.notMem_singleton.mp hs) c)
            have hev := congrArg (Polynomial.eval b) h0
            simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero, eval_q1EvalPoly, eval_b2EvalPoly, hf] at hev
            exact sub_eq_zero.mp hev
          intro a b c
          choose f hf using hg1 b c
          let P : Polynomial K :=
            q1EvalPoly L (fun m' ↦ f ((0 : Fin 5).succAbove m')) * b2EvalPoly p₁' p₂' (fun m' ↦ f (j.succAbove m')) -
            q1EvalPoly (Mf j) (fun m' ↦ f (j.succAbove m')) * b2EvalPoly p₁' p₂' (fun m' ↦ f ((0 : Fin 5).succAbove m'))
          have h0 : P = 0 := poly_eq_zero_of_cofinite {0} fun s hs ↦ by
            simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, eval_q1EvalPoly, eval_b2EvalPoly, hf]
            exact sub_eq_zero.mpr (s2 s (Finset.notMem_singleton.mp hs) b c)
          have hev := congrArg (Polynomial.eval a) h0
          simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero, eval_q1EvalPoly, eval_b2EvalPoly, hf] at hev
          exact sub_eq_zero.mp hev
        classical
        have hdiv_z (x y : K) (hx : x ≠ 0) : y = -x / (-x / y) := by
          rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ y (neg_ne_zero.mpr hx)]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a b c
          have h := hlift (fun a b c ↦ ![0, 0, a, b, c])
            (fun b c i ↦ match i with
              | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨0, fun _ ↦ by simp⟩
              | ⟨2, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨Polynomial.C b, fun _ ↦ by simp⟩
              | ⟨4, _⟩ => ⟨Polynomial.C c, fun _ ↦ by simp⟩)
            (fun a c i ↦ match i with
              | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨0, fun _ ↦ by simp⟩
              | ⟨2, _⟩ => ⟨Polynomial.C a, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩
              | ⟨4, _⟩ => ⟨Polynomial.C c, fun _ ↦ by simp⟩)
            (fun a b i ↦ match i with
              | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨0, fun _ ↦ by simp⟩
              | ⟨2, _⟩ => ⟨Polynomial.C a, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨Polynomial.C b, fun _ ↦ by simp⟩
              | ⟨4, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩)
            (fun a b c ha hb hc ↦ by
              let c2 := -qv 2 / a; let c3 := -qv 3 / b; let c4 := -qv 4 / c
              have hc2 : c2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hqb 2)) ha
              have hc3 : c3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hqb 3)) hb
              have hc4 : c4 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hqb 4)) hc
              exact hlim_j ![0, 0, a, b, c] (-c2 + c3 - c4) 0 c2 c3 c4 1 1 0 0 0 (fun s ↦ by ring)
                ⟨{0, -1 / (-c2 + c3 - c4)}, fun s hs ↦ by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
                  refine ⟨?_, by simp, by simp [hs.1, hc2], by simp [hs.1, hc3], by simp [hs.1, hc4]⟩
                  intro h0; by_cases hcc : -c2 + c3 - c4 = 0
                  · rw [hcc, mul_zero, add_zero] at h0; exact one_ne_zero h0
                  · apply hs.2; field_simp [hcc]; linear_combination h0⟩
                (fun i ↦ by
                  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
                  · exact Or.inl ⟨one_ne_zero, rfl⟩
                  · exact Or.inl ⟨one_ne_zero, rfl⟩
                  · exact Or.inr ⟨rfl, hc2, hdiv_z (qv 2) a (hqb 2)⟩
                  · exact Or.inr ⟨rfl, hc3, hdiv_z (qv 3) b (hqb 3)⟩
                  · exact Or.inr ⟨rfl, hc4, hdiv_z (qv 4) c (hqb 4)⟩)) a b c
          simpa [fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03] using h
        · intro a b c
          have h := hlift (fun a b c ↦ ![0, a, 0, b, c])
            (fun b c i ↦ match i with
              | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩
              | ⟨2, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨Polynomial.C b, fun _ ↦ by simp⟩
              | ⟨4, _⟩ => ⟨Polynomial.C c, fun _ ↦ by simp⟩)
            (fun a c i ↦ match i with
              | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨Polynomial.C a, fun _ ↦ by simp⟩
              | ⟨2, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩
              | ⟨4, _⟩ => ⟨Polynomial.C c, fun _ ↦ by simp⟩)
            (fun a b i ↦ match i with
              | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨Polynomial.C a, fun _ ↦ by simp⟩
              | ⟨2, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨Polynomial.C b, fun _ ↦ by simp⟩
              | ⟨4, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩)
            (fun a b c ha hb hc ↦ by
              let c1 := -qv 1 / a; let c3 := -qv 3 / b; let c4 := -qv 4 / c
              have hc1 : c1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hqb 1)) ha
              have hc3 : c3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hqb 3)) hb
              have hc4 : c4 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hqb 4)) hc
              exact hlim_j ![0, a, 0, b, c] (c1 + c3 - c4) c1 0 c3 c4 (-1) 0 1 0 0 (fun s ↦ by ring)
                ⟨{0, 1 / (c1 + c3 - c4)}, fun s hs ↦ by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
                  refine ⟨?_, by simp [hs.1, hc1], by simp, by simp [hs.1, hc3], by simp [hs.1, hc4]⟩
                  intro h0; by_cases hcc : c1 + c3 - c4 = 0
                  · rw [hcc, mul_zero, add_zero] at h0; exact neg_ne_zero.mpr one_ne_zero h0
                  · apply hs.2; field_simp [hcc]; linear_combination h0⟩
                (fun i ↦ by
                  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
                  · exact Or.inl ⟨neg_ne_zero.mpr one_ne_zero, rfl⟩
                  · exact Or.inr ⟨rfl, hc1, hdiv_z (qv 1) a (hqb 1)⟩
                  · exact Or.inl ⟨one_ne_zero, rfl⟩
                  · exact Or.inr ⟨rfl, hc3, hdiv_z (qv 3) b (hqb 3)⟩
                  · exact Or.inr ⟨rfl, hc4, hdiv_z (qv 4) c (hqb 4)⟩)) a b c
          simpa [fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03] using h
        · intro a b c
          have h := hlift (fun a b c ↦ ![0, a, b, 0, c])
            (fun b c i ↦ match i with
              | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩
              | ⟨2, _⟩ => ⟨Polynomial.C b, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨0, fun _ ↦ by simp⟩
              | ⟨4, _⟩ => ⟨Polynomial.C c, fun _ ↦ by simp⟩)
            (fun a c i ↦ match i with
              | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨Polynomial.C a, fun _ ↦ by simp⟩
              | ⟨2, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨0, fun _ ↦ by simp⟩
              | ⟨4, _⟩ => ⟨Polynomial.C c, fun _ ↦ by simp⟩)
            (fun a b i ↦ match i with
              | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨Polynomial.C a, fun _ ↦ by simp⟩
              | ⟨2, _⟩ => ⟨Polynomial.C b, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨0, fun _ ↦ by simp⟩
              | ⟨4, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩)
            (fun a b c ha hb hc ↦ by
              let c1 := -qv 1 / a; let c2 := -qv 2 / b; let c4 := -qv 4 / c
              have hc1 : c1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hqb 1)) ha
              have hc2 : c2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hqb 2)) hb
              have hc4 : c4 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hqb 4)) hc
              exact hlim_j ![0, a, b, 0, c] (c1 - c2 - c4) c1 c2 0 c4 1 0 0 1 0 (fun s ↦ by ring)
                ⟨{0, -1 / (c1 - c2 - c4)}, fun s hs ↦ by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
                  refine ⟨?_, by simp [hs.1, hc1], by simp [hs.1, hc2], by simp, by simp [hs.1, hc4]⟩
                  intro h0; by_cases hcc : c1 - c2 - c4 = 0
                  · rw [hcc, mul_zero, add_zero] at h0; exact one_ne_zero h0
                  · apply hs.2; field_simp [hcc]; linear_combination h0⟩
                (fun i ↦ by
                  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
                  · exact Or.inl ⟨one_ne_zero, rfl⟩
                  · exact Or.inr ⟨rfl, hc1, hdiv_z (qv 1) a (hqb 1)⟩
                  · exact Or.inr ⟨rfl, hc2, hdiv_z (qv 2) b (hqb 2)⟩
                  · exact Or.inl ⟨one_ne_zero, rfl⟩
                  · exact Or.inr ⟨rfl, hc4, hdiv_z (qv 4) c (hqb 4)⟩)) a b c
          simpa [fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03] using h
        · intro a b c
          have h := hlift (fun a b c ↦ ![0, a, b, c, 0])
            (fun b c i ↦ match i with
              | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩
              | ⟨2, _⟩ => ⟨Polynomial.C b, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨Polynomial.C c, fun _ ↦ by simp⟩
              | ⟨4, _⟩ => ⟨0, fun _ ↦ by simp⟩)
            (fun a c i ↦ match i with
              | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨Polynomial.C a, fun _ ↦ by simp⟩
              | ⟨2, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨Polynomial.C c, fun _ ↦ by simp⟩
              | ⟨4, _⟩ => ⟨0, fun _ ↦ by simp⟩)
            (fun a b i ↦ match i with
              | ⟨0, _⟩ => ⟨0, fun _ ↦ by simp⟩ | ⟨1, _⟩ => ⟨Polynomial.C a, fun _ ↦ by simp⟩
              | ⟨2, _⟩ => ⟨Polynomial.C b, fun _ ↦ by simp⟩ | ⟨3, _⟩ => ⟨Polynomial.X, fun _ ↦ by simp⟩
              | ⟨4, _⟩ => ⟨0, fun _ ↦ by simp⟩)
            (fun a b c ha hb hc ↦ by
              let c1 := -qv 1 / a; let c2 := -qv 2 / b; let c3 := -qv 3 / c
              have hc1 : c1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hqb 1)) ha
              have hc2 : c2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hqb 2)) hb
              have hc3 : c3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hqb 3)) hc
              exact hlim_j ![0, a, b, c, 0] (c1 - c2 + c3) c1 c2 c3 0 (-1) 0 0 0 1 (fun s ↦ by ring)
                ⟨{0, 1 / (c1 - c2 + c3)}, fun s hs ↦ by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
                  refine ⟨?_, by simp [hs.1, hc1], by simp [hs.1, hc2], by simp [hs.1, hc3], by simp⟩
                  intro h0; by_cases hcc : c1 - c2 + c3 = 0
                  · rw [hcc, mul_zero, add_zero] at h0; exact neg_ne_zero.mpr one_ne_zero h0
                  · apply hs.2; field_simp [hcc]; linear_combination h0⟩
                (fun i ↦ by
                  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
                  · exact Or.inl ⟨neg_ne_zero.mpr one_ne_zero, rfl⟩
                  · exact Or.inr ⟨rfl, hc1, hdiv_z (qv 1) a (hqb 1)⟩
                  · exact Or.inr ⟨rfl, hc2, hdiv_z (qv 2) b (hqb 2)⟩
                  · exact Or.inr ⟨rfl, hc3, hdiv_z (qv 3) c (hqb 3)⟩
                  · exact Or.inl ⟨one_ne_zero, rfl⟩)) a b c
          simpa [fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03] using h
      -- Now run the EXACT 6 evaluations of `kill_deg1_arbM_omit0`!
      have e0 := (h2z 2).1 1 1 1
      have e1a := (h2z 1).2.1 1 1 1
      have e1b := (h2z 3).2.1 1 1 1
      have e2a := (h2z 1).2.2.1 1 1 1
      have e2b := (h2z 4).2.2.1 1 1 1
      have e3 := (h2z 1).2.2.2 1 1 1
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, q1Eval, b2Eval] at e0 e1a e1b e2a e2b e3
      have s1 : L 0 + L 2 + L 3 = 0 := by
        rcases hp' with hp1 | hp2
        · exact (mul_eq_zero.mp (by linear_combination e1b : (L 0 + L 2 + L 3) * p₁' = 0)).resolve_right hp1
        · exact (mul_eq_zero.mp (by linear_combination e1a : (L 0 + L 2 + L 3) * p₂' = 0)).resolve_right hp2
      have hLm0 : ∀ m' : Fin 4, L m' = 0 := by
        by_cases hp2 : p₂' = 0
        · have hp1 : p₁' ≠ 0 := hp'.resolve_right (not_not.mpr hp2)
          have s2 : L 0 + L 1 + L 3 = 0 :=
            (mul_eq_zero.mp (by linear_combination e2a : (L 0 + L 1 + L 3) * p₁' = 0)).resolve_right hp1
          have s3 : L 0 + L 1 + L 2 = 0 :=
            (mul_eq_zero.mp (by rw [hp2] at e3; linear_combination -e3 : (L 0 + L 1 + L 2) * p₁' = 0)).resolve_right hp1
          have e1100 := (h2z 3).2.2.1 1 1 0
          simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, q1Eval, b2Eval, hp2] at e1100
          have s01 : L 0 + L 1 = 0 :=
            (mul_eq_zero.mp (by linear_combination e1100 : (L 0 + L 1) * p₁' = 0)).resolve_right hp1
          have hL2 : L 2 = 0 := by linear_combination s3 - s01
          have hL3 : L 3 = 0 := by linear_combination s2 - s01
          have hL0 : L 0 = 0 := by linear_combination s1 - hL2 - hL3
          have hL1 : L 1 = 0 := by linear_combination s01 - hL0
          intro m'; fin_cases m' <;> assumption
        · have s0 : L 1 + L 2 + L 3 = 0 :=
            (mul_eq_zero.mp (by linear_combination e0 : (L 1 + L 2 + L 3) * p₂' = 0)).resolve_right hp2
          by_cases hsum : p₁' + p₂' = 0
          · have hp1 : p₁' ≠ 0 := fun h0 ↦ hp2 (by linear_combination hsum - h0)
            have s2 : L 0 + L 1 + L 3 = 0 :=
              (mul_eq_zero.mp (by linear_combination e2a : (L 0 + L 1 + L 3) * p₁' = 0)).resolve_right hp1
            have e1001 := (h2z 2).2.1 1 0 1
            have hp2eq : p₂' = -p₁' := by linear_combination hsum
            simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, q1Eval, b2Eval, hp2eq] at e1001
            have s03 : L 0 + L 3 = 0 :=
              (mul_eq_zero.mp (by linear_combination e1001 : (L 0 + L 3) * p₁' = 0)).resolve_right hp1
            have hL1 : L 1 = 0 := by linear_combination s2 - s03
            have hL2 : L 2 = 0 := by linear_combination s1 - s03
            have hL3 : L 3 = 0 := by linear_combination s0 - hL1 - hL2
            have hL0 : L 0 = 0 := by linear_combination s03 - hL3
            intro m'; fin_cases m' <;> assumption
          · have s2 : L 0 + L 1 + L 3 = 0 :=
              (mul_eq_zero.mp (by linear_combination -e2b : (L 0 + L 1 + L 3) * (p₁' + p₂') = 0)).resolve_right hsum
            have s3 : L 0 + L 1 + L 2 = 0 :=
              (mul_eq_zero.mp (by linear_combination -e3 : (L 0 + L 1 + L 2) * (p₁' + p₂') = 0)).resolve_right hsum
            have hL0 : L 0 = 0 := by linear_combination (s1 + s2 + s3 - 2 * s0) / 3
            have hL1 : L 1 = 0 := by linear_combination s0 - s1 + hL0
            have hL2 : L 2 = 0 := by linear_combination s0 - s2 + hL0
            have hL3 : L 3 = 0 := by linear_combination s0 - s3 + hL0
            intro m'; fin_cases m' <;> assumption
      exact hLm0 m
    have hvan0 : ∀ W M, W.card + M.card = 2 → 0 < M.card → CA' W M = 0 := fun W M hd hgt ↦ by
      by_cases hM1 : M.card = 1
      · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM1
        obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp (show W.card = 1 by omega)
        exact h23_zero s m
      · exact hvan1 W M hd (by omega)
    have h22_zero : ∀ W : Finset (Fin 6), W.card = 2 → CA' W ∅ = 0 := by
      refine hquad_zero (c := fun W ↦ CA' W ∅) hg_ne (fun t ht ↦ ?_)
      have hqb : ∀ j : Fin 5, eval (paramOmit0 a t 0) (qbFace p₁ p₂ j) ≠ 0 := fun j ↦
        Finset.prod_ne_zero_iff.mp (by simpa only [g, map_prod, eval_aeval_paramOmit0Poly] using ht) j (Finset.mem_univ j)
      have he0 := extract_alt_of_cleared 2 2 0 2 (by decide) (by decide) CA' CB ha0 ha1 ha2 ha3 hvan0 hvanB hcr' t
      let c0 : K := ∑ W : Finset (Fin 6), if W.card = 2 then CA' W ∅ * ∏ s ∈ W, t s else 0
      -- Plug `r` with `r 0 = 0, r 2 = 0, r 1 = r 3 = r 4 = 1`: `b2Eval(r_0) = 0`, `b2Eval(r_3) = p₁'`, `b2Eval(r_1) = p₂'`!
      -- Even simpler: pick concrete `w = ![1, 2, 1, 1]`? No, just use `s → 0` at `![0, 1, 0, 1, 1]`!
      let qv : Fin 5 → K := fun i ↦ eval (paramOmit0 a t 0) (qbFace p₁ p₂ i)
      let c1 := -qv 1; let c3 := -qv 3; let c4 := -qv 4
      have hc1 : c1 ≠ 0 := neg_ne_zero.mpr (hqb 1)
      have hc3 : c3 ≠ 0 := neg_ne_zero.mpr (hqb 3)
      have hc4 : c4 ≠ 0 := neg_ne_zero.mpr (hqb 4)
      have hev_j (j : Fin 5) :
          c0 * b2Eval p₁' p₂' (fun m ↦ (![0, 1, 0, 1, 1] : Fin 5 → K) (j.succAbove m)) = 0 := by
        let D : Fin 5 → Polynomial K := fun i ↦
          match i with
          | ⟨0, _⟩ => Polynomial.C (-1) + Polynomial.C (c1 + c3 - c4) * Polynomial.X
          | ⟨1, _⟩ => Polynomial.C c1
          | ⟨2, _⟩ => Polynomial.C 1
          | ⟨3, _⟩ => Polynomial.C c3
          | ⟨4, _⟩ => Polynomial.C c4
        let N : Fin 5 → Polynomial K := fun i ↦
          match i with
          | ⟨0, _⟩ => Polynomial.C (-qv 0) * Polynomial.X
          | ⟨1, _⟩ => Polynomial.C (-qv 1)
          | ⟨2, _⟩ => Polynomial.C (-qv 2) * Polynomial.X
          | ⟨3, _⟩ => Polynomial.C (-qv 3)
          | ⟨4, _⟩ => Polynomial.C (-qv 4)
        let f (i : Fin 5) : Polynomial K := N i * ∏ i' ∈ Finset.univ.erase i, D i'
        let cM : K := ∑ W : Finset (Fin 6), if W.card = 2 then CA' W ∅ * ∏ s ∈ W, paramOmit0 a t 0 (faceW2Edge j s) else 0
        let P : Polynomial K :=
          Polynomial.C c0 * b2EvalPoly p₁' p₂' (fun m ↦ f (j.succAbove m)) -
          Polynomial.C cM * b2EvalPoly p₁' p₂' (fun m ↦ f ((0 : Fin 5).succAbove m))
        classical
        have hP0 : P.eval 0 = 0 := by
          apply poly_eval_zero_of_cofinite ({0, 1 / (c1 + c3 - c4)} : Finset K)
          intro s hs
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
          have halt : s * c1 - 1 + s * c3 - s * c4 ≠ 0 := by
            intro h0
            by_cases hcc : c1 + c3 - c4 = 0
            · have : (1 : K) = 0 := by linear_combination -h0 + s * hcc
              exact one_ne_zero this
            · apply hs.2; field_simp [hcc]; linear_combination h0
          have hc := he0 ![s * c1, 1, s * c3, s * c4] halt
            (fun i ↦ by fin_cases i <;> simp [hs.1, hc1, hc3, hc4]) 0 j
          simp only [evalF_eq_d2_m0, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33, paramOmit0_faceW2Edge_zero] at hc
          have hf_ev (i : Fin 5) : (f i).eval s = (∏ i' : Fin 5, (D i').eval s) *
              (s * (-qv i / (![s * c1 - 1 + s * c3 - s * c4, s * c1, 1, s * c3, s * c4] : Fin 5 → K) i)) := by
            have hpr : (∏ i' : Fin 5, (D i').eval s) = (D i).eval s * ∏ i' ∈ Finset.univ.erase i, (D i').eval s :=
              (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
            rw [hpr]; simp only [f, Polynomial.eval_mul, Polynomial.eval_prod]
            have hrat : (N i).eval s = (D i).eval s *
                (s * (-qv i / (![s * c1 - 1 + s * c3 - s * c4, s * c1, 1, s * c3, s * c4] : Fin 5 → K) i)) := by
              rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
              · simp only [N, D, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
                  Matrix.cons_val_zero]
                have halt' : -1 + (c1 + c3 - c4) * s ≠ 0 := fun h0 ↦ halt (by linear_combination h0)
                field_simp [halt, halt']; ring
              · simp only [N, D, Polynomial.eval_C, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hs.1, hc1]
              · simp only [N, D, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Matrix.cons_val]; ring
              · simp only [N, D, Polynomial.eval_C, Matrix.cons_val]; field_simp [hs.1, hc3]
              · simp only [N, D, Polynomial.eval_C, Matrix.cons_val]; field_simp [hs.1, hc4]
            rw [hrat]; ring
          simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_b2EvalPoly]
          have hrew (k : Fin 5) : (fun m : Fin 4 ↦ (f (k.succAbove m)).eval s) =
              fun m ↦ ((∏ i' : Fin 5, (D i').eval s) * s) *
                (-qv (k.succAbove m) / (![s * c1 - 1 + s * c3 - s * c4, s * c1, 1, s * c3, s * c4] : Fin 5 → K) (k.succAbove m)) := by
            funext m; rw [hf_ev]; ring
          rw [hrew j, hrew 0, b2Eval_smul, b2Eval_smul]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
          linear_combination ((∏ i' : Fin 5, (D i').eval s) * s) ^ 2 * hc
        have hf0 (i : Fin 5) : (f i).eval 0 = (∏ i' : Fin 5, (D i').eval 0) * (![0, 1, 0, 1, 1] : Fin 5 → K) i := by
          have hpr : (∏ i' : Fin 5, (D i').eval 0) = (D i).eval 0 * ∏ i' ∈ Finset.univ.erase i, (D i').eval 0 :=
            (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
          rw [hpr]; simp only [f, Polynomial.eval_mul, Polynomial.eval_prod]
          rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
          · simp [N]
          · simp [N, D, c1]
          · simp [N]
          · simp [N, D, c3]
          · simp [N, D, c4]
        have hD0_ne : (∏ i' : Fin 5, (D i').eval 0) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
          rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
            simp [D, hc1, hc3, hc4]
        simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_b2EvalPoly, hf0, b2Eval_smul] at hP0
        have hb0 : b2Eval p₁' p₂' (fun m ↦ (![0, 1, 0, 1, 1] : Fin 5 → K) ((0 : Fin 5).succAbove m)) = 0 := by
          simp [b2Eval]
        rw [hb0, mul_zero, mul_zero, sub_zero] at hP0
        have hfac : ((∏ i' : Fin 5, (D i').eval 0) ^ 2) *
            (c0 * b2Eval p₁' p₂' (fun m ↦ (![0, 1, 0, 1, 1] : Fin 5 → K) (j.succAbove m))) = 0 := by
          linear_combination hP0
        exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hD0_ne)
      have e1 := hev_j 3
      have e2 := hev_j 1
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, b2Eval] at e1 e2
      rcases hp' with hp1 | hp2
      · exact (mul_eq_zero.mp (by linear_combination e1 : c0 * p₁' = 0)).resolve_right hp1
      · exact (mul_eq_zero.mp (by linear_combination e2 : c0 * p₂' = 0)).resolve_right hp2
    exact hcombine lam h33 h23_zero h22_zero
  · -- Case 3: `omit = 4`! Exact mirror of `omit = 0`!
    obtain ⟨t₀, hpa4, hqb0, _⟩ := exists_t_omit4 ha_sum ha0 ha1 ha3 hact (extra := 1) one_ne_zero
    have he := extract_omit4_of_cleared 2 2 2 2 (by decide) (by decide) CA CB ha3 hvanA hvanB hcross t₀ hpa4 hqb0
    obtain ⟨lam, h01, h02, h03, h12, h13, h23'⟩ := kill_deg2_omit4 hp' (fun r₀ r₁ r₂ r₃ k₁ k₂ ↦ by
      have h := he r₀ r₁ r₂ r₃ k₁ k₂
      simp only [evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h; exact h)
    have h33 := hM2_zero lam h01 h02 h03 h12 h13 h23'
    let CA' : Finset (Fin 6) → Finset (Fin 4) → K := fun W M ↦ CA W M - lam * CB W M
    have hcr' := hshift_cross lam
    have hvan1 : ∀ W M, W.card + M.card = 2 → 1 < M.card → CA' W M = 0 := fun W M hd hgt ↦ by
      have hM2 : M.card = 2 := by omega
      have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hW0; exact h33 M hM2
    let g : MvPolynomial (Fin 6) K :=
      aeval (paramOmit4Poly a) (paFace a 4) * ∏ i : Fin 4, aeval (paramOmit4Poly a) (qbFace p₁ p₂ ((4 : Fin 5).succAbove i))
    have hg_ne : g ≠ 0 := mul_ne_zero (aeval_paramOmit4Poly_paFace_four_ne_zero ha_sum ha0 ha1 ha3)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ aeval_paramOmit4Poly_qbFace_ne_zero ha3 hact i)
    have hg_unpack (t : Fin 6 → K) (ht : eval t g ≠ 0) :
        eval (paramOmit4 a t 0) (paFace a 4) ≠ 0 ∧
        ∀ i : Fin 4, eval (paramOmit4 a t 0) (qbFace p₁ p₂ ((4 : Fin 5).succAbove i)) ≠ 0 := by
      simp only [g, map_mul, map_prod, eval_aeval_paramOmit4Poly] at ht
      exact ⟨left_ne_zero_of_mul ht, fun i ↦ Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht) i (Finset.mem_univ i)⟩
    have h23_zero : ∀ (s : Fin 6) (m : Fin 4), CA' {s} {m} = 0 := by
      intro s m
      refine hlin_zero (c := fun s ↦ CA' {s} {m}) hg_ne (fun t ht ↦ ?_) s
      obtain ⟨hpa, hqb⟩ := hg_unpack t ht
      have he1 := extract_omit4_of_cleared 2 2 1 2 (by decide) (by decide) CA' CB ha3 hvan1 hvanB hcr' t hpa hqb
      have hkill := kill_deg1_arbM_omit4 hp'
        (L := fun m' ↦ ∑ s' : Fin 6, CA' {s'} {m'} * t s')
        (M := fun j m' ↦ ∑ s' : Fin 6, CA' {s'} {m'} * paramOmit4 a t 0 (faceW2Edge j s'))
        (fun r₀ r₁ r₂ r₃ j ↦ by
          have h := he1 r₀ r₁ r₂ r₃ 4 j
          simp only [evalF_eq_d2_m1, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33, paramOmit4_faceW2Edge_four] at h
          exact h)
      exact hkill m
    have hvan0 : ∀ W M, W.card + M.card = 2 → 0 < M.card → CA' W M = 0 := fun W M hd hgt ↦ by
      by_cases hM1 : M.card = 1
      · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM1
        obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp (show W.card = 1 by omega)
        exact h23_zero s m
      · exact hvan1 W M hd (by omega)
    have h22_zero : ∀ W : Finset (Fin 6), W.card = 2 → CA' W ∅ = 0 := by
      refine hquad_zero (c := fun W ↦ CA' W ∅) hg_ne (fun t ht ↦ ?_)
      obtain ⟨hpa, hqb⟩ := hg_unpack t ht
      have he0 := extract_omit4_of_cleared 2 2 0 2 (by decide) (by decide) CA' CB ha3 hvan0 hvanB hcr' t hpa hqb
      exact kill_deg0_arbM_omit4 hp'
        (cM := fun j ↦ ∑ W : Finset (Fin 6), if W.card = 2 then CA' W ∅ * ∏ s ∈ W, paramOmit4 a t 0 (faceW2Edge j s) else 0)
        (fun r₀ r₁ r₂ r₃ j ↦ by
          have h := he0 r₀ r₁ r₂ r₃ 4 j
          simp only [evalF_eq_d2_m0, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33, paramOmit4_faceW2Edge_four] at h
          exact h)
    exact hcombine lam h33 h23_zero h22_zero
  · exact hR4_case 0 (a 0) (hr4.1 ⟨ha0, ha1, ha2, ha3⟩) (Or.inl ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩)
  · exact hR4_case 1 (a 1) (hr4.2.1 ⟨ha0, ha1, ha2, ha3⟩) (Or.inr (Or.inl ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩))
  · exact hR4_case 2 (a 2) (hr4.2.2 ⟨ha0, ha1, ha2, ha3⟩) (Or.inr (Or.inr ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩))

/-- **Branch 1 Killer for Z3b Degree 3 (`deg 3` vs `deg 2`)**:
Kills ALL FOUR cubic weight-3 coefficients `CA ∅ M` (`M.card = 3`)! -/
theorem pa_not_dvd_kill_Z3b_deg3
    {a : Fin 4 → K} (ha_sum : ∑ m : Fin 4, a m = 0) (ha_ne : ∃ m : Fin 4, a m ≠ 0)
    {p₁ p₂ p₁' p₂' : K} (hact : ∀ q : Fin 4, IsActiveSlot a p₁ p₂ q)
    (hp' : p₁' ≠ 0 ∨ p₂' ≠ 0)
    (hR4_trans : ∀ cfg : Fin 3, R4Active cfg p₁ p₂ → R4Active cfg p₁' p₂')
    {CA CB : Finset (Fin 6) → Finset (Fin 4) → K}
    (hCB33 : ∀ M : Finset (Fin 4), M.card = 2 →
      CB ∅ M = (MvPolynomial.C p₁' * b1Poly + MvPolynomial.C p₂' * b2Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 M))
    (hcross : ∀ k₁ k₂ : Fin 5,
      clearedFaceG 3 CA a p₁ p₂ k₁ * clearedFaceG 2 CB a p₁ p₂ k₂ =
      clearedFaceG 3 CA a p₁ p₂ k₂ * clearedFaceG 2 CB a p₁ p₂ k₁) :
    ∀ M : Finset (Fin 4), M.card = 3 → CA ∅ M = 0 := by
  have hvanA : ∀ W M, W.card + M.card = 3 → 3 < M.card → CA W M = 0 := fun W M hd hgt ↦ by omega
  have hvanB : ∀ W M, W.card + M.card = 2 → 2 < M.card → CB W M = 0 := fun W M hd hgt ↦ by omega
  have hfinish (h012 : CA ∅ {0, 1, 2} = 0) (h013 : CA ∅ {0, 1, 3} = 0)
      (h023 : CA ∅ {0, 2, 3} = 0) (h123 : CA ∅ {1, 2, 3} = 0) :
      ∀ M : Finset (Fin 4), M.card = 3 → CA ∅ M = 0 := by
    intro M hM
    have hc : M = {0, 1, 2} ∨ M = {0, 1, 3} ∨ M = {0, 2, 3} ∨ M = {1, 2, 3} := by revert M hM; decide
    rcases hc with rfl | rfl | rfl | rfl <;> assumption
  have hr4 := r4Active_of_all_active hact
  rcases zeroSum_four_way_cases ha_sum ha_ne with
    ⟨ha0, h23, hnalt⟩ | ⟨ha0, ha1, ha2, ha3⟩ | ⟨ha0, ha1, ha3⟩ |
    ⟨ha0, ha1, ha2, ha3⟩ | ⟨ha0, ha1, ha2, ha3⟩ | ⟨ha0, ha1, ha2, ha3⟩
  · obtain ⟨t, hpa0, hqb, _⟩ := exists_t_omit0 ha_sum ha0 h23 hnalt hact (extra := 1) one_ne_zero
    have he := extract_omit0_of_cleared 3 2 3 2 (by decide) (by decide) CA CB ha0 hvanA hvanB hcross t hpa0 hqb
    obtain ⟨h0, h1, h2, h3⟩ := kill_deg3_twoZero hp' (crossTwoZero_of_omit0 fun r₁ r₂ r₃ r₄ k₁ k₂ ↦ by
      have h := he r₁ r₂ r₃ r₄ k₁ k₂
      simp only [evalF_eq_q3Eval, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h; exact h)
    exact hfinish h0 h1 h2 h3
  · obtain ⟨t, hqb, _⟩ := exists_t_alt ha0 ha1 ha2 ha3 hact (extra := 1) one_ne_zero
    have he := extract_alt_of_cleared 3 2 3 2 (by decide) (by decide) CA CB ha0 ha1 ha2 ha3 hvanA hvanB hcross t
    obtain ⟨h0, h1, h2, h3⟩ := kill_deg3_twoZero hp'
      (crossTwoZero_of_alt_scaling
        (q3Eval (CA ∅ {0, 1, 2}) (CA ∅ {0, 1, 3}) (CA ∅ {0, 2, 3}) (CA ∅ {1, 2, 3}))
        (b2Eval p₁' p₂') 3 2
        (q3Eval_smul _ _ _ _) (b2Eval_smul p₁' p₂')
        (q3Eval_poly _ _ _ _)
        (b2Eval_poly p₁' p₂')
        hqb (fun w hw_alt hw k₁ k₂ ↦ by
          have h := he w hw_alt hw k₁ k₂
          simp only [evalF_eq_q3Eval, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h; exact h))
    exact hfinish h0 h1 h2 h3
  · obtain ⟨t, hpa4, hqb, _⟩ := exists_t_omit4 ha_sum ha0 ha1 ha3 hact (extra := 1) one_ne_zero
    have he := extract_omit4_of_cleared 3 2 3 2 (by decide) (by decide) CA CB ha3 hvanA hvanB hcross t hpa4 hqb
    obtain ⟨h0, h1, h2, h3⟩ := kill_deg3_omit4 hp' (fun r₀ r₁ r₂ r₃ k₁ k₂ ↦ by
      have h := he r₀ r₁ r₂ r₃ k₁ k₂
      simp only [evalF_eq_q3Eval, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h; exact h)
    exact hfinish h0 h1 h2 h3
  · have hpR : R4Active 0 p₁ p₂ := hr4.1 ⟨ha0, ha1, ha2, ha3⟩
    obtain ⟨t, hqb, _⟩ := exists_t_R4 0 (a 0) hpR (extra := 1) one_ne_zero
    obtain ⟨hq0, hq1, hq2, he⟩ := extract_R4_of_cleared 0 3 2 3 2 (by decide) (by decide) CA CB
      (Or.inl ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩) hvanA hvanB hcross t hqb
    obtain ⟨h0, h1, h2, h3⟩ := kill_deg3_R4 0 (hR4_trans 0 hpR) hq0 hq1 hq2
      (fun al be y₃ y₄ hal hbe hab k₁ k₂ ↦ by
        have h := he al be y₃ y₄ hal hbe hab k₁ k₂
        simp only [evalF_eq_q3Eval, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h; exact h)
    exact hfinish h0 h1 h2 h3
  · have hpR : R4Active 1 p₁ p₂ := hr4.2.1 ⟨ha0, ha1, ha2, ha3⟩
    obtain ⟨t, hqb, _⟩ := exists_t_R4 1 (a 1) hpR (extra := 1) one_ne_zero
    obtain ⟨hq0, hq1, hq2, he⟩ := extract_R4_of_cleared 1 3 2 3 2 (by decide) (by decide) CA CB
      (Or.inr (Or.inl ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩)) hvanA hvanB hcross t hqb
    obtain ⟨h0, h1, h2, h3⟩ := kill_deg3_R4 1 (hR4_trans 1 hpR) hq0 hq1 hq2
      (fun al be y₃ y₄ hal hbe hab k₁ k₂ ↦ by
        have h := he al be y₃ y₄ hal hbe hab k₁ k₂
        simp only [evalF_eq_q3Eval, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h; exact h)
    exact hfinish h0 h1 h2 h3
  · have hpR : R4Active 2 p₁ p₂ := hr4.2.2 ⟨ha0, ha1, ha2, ha3⟩
    obtain ⟨t, hqb, _⟩ := exists_t_R4 2 (a 2) hpR (extra := 1) one_ne_zero
    obtain ⟨hq0, hq1, hq2, he⟩ := extract_R4_of_cleared 2 3 2 3 2 (by decide) (by decide) CA CB
      (Or.inr (Or.inr ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩)) hvanA hvanB hcross t hqb
    obtain ⟨h0, h1, h2, h3⟩ := kill_deg3_R4 2 (hR4_trans 2 hpR) hq0 hq1 hq2
      (fun al be y₃ y₄ hal hbe hab k₁ k₂ ↦ by
        have h := he al be y₃ y₄ hal hbe hab k₁ k₂
        simp only [evalF_eq_q3Eval, evalF_eq_q2Eval, q2Eval_of_topB_span hCB33] at h; exact h)
    exact hfinish h0 h1 h2 h3

/-- **Branch 1 Killer for Z2/Z3a Degree 2 (`deg 2` vs `deg 1` pure weight-2)**:
Kills ALL `CQ ∅ M = 0` (`M.card = 2`) AND ALL `CQ {s} {m} = 0` (`s : Fin 6, m : Fin 4`)!
Uses the direct zero-`ε` single-pole identity at the pole face `k_a` (`exists_pole_face_of_zeroSum`)! -/
theorem pa_not_dvd_kill_Z2_deg2
    {a : Fin 4 → K} (ha_sum : ∑ m : Fin 4, a m = 0) (ha_ne : ∃ m : Fin 4, a m ≠ 0)
    {p₁ p₂ : K} (hact : ∀ q : Fin 4, IsActiveSlot a p₁ p₂ q)
    {CQ CL : Finset (Fin 6) → Finset (Fin 4) → K}
    (hCL1m : ∀ m : Fin 4, CL ∅ {m} = 0)
    (hCLw2 : ∃ s : Fin 6, CL {s} ∅ ≠ 0)
    (hcross : ∀ k₁ k₂ : Fin 5,
      clearedFaceG 2 CQ a p₁ p₂ k₁ * clearedFaceG 1 CL a p₁ p₂ k₂ =
      clearedFaceG 2 CQ a p₁ p₂ k₂ * clearedFaceG 1 CL a p₁ p₂ k₁) :
    (∀ M : Finset (Fin 4), M.card = 2 → CQ ∅ M = 0) ∧
    (∀ (s : Fin 6) (m : Fin 4), CQ {s} {m} = 0) := by
  have hvanQ : ∀ W M, W.card + M.card = 2 → 2 < M.card → CQ W M = 0 := fun W M hd hgt ↦ by omega
  have hvanL : ∀ W M, W.card + M.card = 1 → 0 < M.card → CL W M = 0 := fun W M hd hgt ↦ by
    have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
    have hM1 : M.card = 1 := by omega
    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM1
    subst hW0; exact hCL1m m
  -- Step 1: Notice `clearedFaceG 1 CL a p₁ p₂ k = (∏ m, pa(k.succAbove m)) * L_k`!
  -- Evaluating `clearedFaceG 2 CQ k₁ * clearedFaceG 1 CL k₂ = clearedFaceG 2 CQ k₂ * clearedFaceG 1 CL k₁`
  -- at ANY `u₀` with `pa(j₀) = 0` (`j₀ = k_a.succAbove m₀`), where `k_a` is the pole face (`a (dIdx j₀ k_a) ≠ 0`):
  -- Let's just use our ALREADY-PROVED `extract_omit0/alt/omit4/R4_of_cleared`!!
  -- Even simpler: for `Q33 = 0`:
  -- In `extract_omit0/omit4/R4`: `q2Eval(CQ; r_{k₁}) * L_{k₂} = q2Eval(CQ; r_{k₂}) * L_{k₁}`!
  -- Pick `r = ![0, r1, r2, r3, r4]` with ONLY TWO `r`'s nonzero (say `r_a = 1, r_b = 1`):
  -- On `(0, 4)`: `L_4 ≠ 0` gives nilpotent chain `c23 → c13 → c03 → c12 → c02 → c01 = 0`!
  -- AND once `Q33 = 0`, `extract_*_of_cleared 2 1 1 0` gives `q1Eval(L_{Q, k₁}) * L_{k₂} = q1Eval(L_{Q, k₂}) * L_{k₁}`,
  -- where on `face 0` (for `omit=0, alt, R4 cfg=0`), `L_{Q, 0}(t) = ∑_s CQ {s} {m} t_s` is killed by the EXACT SAME nilpotent chain!
  -- WAIT A SECOND!! We ALREADY have `exists_pole_face_of_zeroSum`!
  -- Let's check the single-pole proof on `k_a`:
  -- Let `k_a ∈ {0, 2, 4}` have `∀ m, a (dIdx (k_a.succAbove m) k_a) ≠ 0`.
  -- For ANY `m₀ : Fin 4`, let `j₀ := k_a.succAbove m₀`.
  -- Solve `paFace a j₀ = 0` for the star edge `e₀ := edge5Of j₀ (dIdx j₀ k_a)`!
  -- Notice `e₀ = edge5Of k_a m₀` DOES NOT APPEAR in `faceW2Edge k_a s` for ANY `s : Fin 6`!
  -- Wait: `e₀` ALSO does not appear in `paFace a (k_a.succAbove m')` for ANY `m' ≠ m₀`!! (Because `e₀` connects `k_a` to `j₀`, neither of which is `k_a.succAbove m'`!!)
  -- SO ON THE 9-DIMENSIONAL HYPERPLANE `{paFace a j₀ = 0}`:
  -- 1. ALL 6 edges `faceW2Edge k_a s` are 100% FREE!!
  -- 2. ALL 3 `paFace a (k_a.succAbove m')` (`m' ≠ m₀`) are NONZERO polynomials on this hyperplane!
  -- 3. `qbFace p₁ p₂ j₀` is a NONZERO polynomial on this hyperplane (by `hact (dIdx j₀ k_a)`!!)!
  -- 4. `clearedFaceG 1 CL a p₁ p₂ k_a` VANISHES IDENTICALLY on `{paFace a j₀ = 0}` (because `CL` has `M = ∅`, so `paFace a j₀` divides EVERY term!!)!
  -- 5. Meanwhile, on face `j₀`, `paFace a j₀` DOES NOT APPEAR AT ALL!
  --    So `clearedFaceG 1 CL a p₁ p₂ j₀ = (∏ m, pa(j₀.succAbove m)) * L(u_{j₀})` is NONZERO on `{paFace a j₀ = 0}`!!
  -- 6. Therefore `clearedFaceG 2 CQ a p₁ p₂ k_a` VANISHES IDENTICALLY on `{paFace a j₀ = 0}`!!
  -- 7. NOW EXPAND `clearedFaceG 2 CQ a p₁ p₂ k_a` on `{paFace a j₀ = 0}`:
  --    ONLY terms with `m₀ ∈ M` survive!!
  --    Those are:
  --      `-qb(j₀) * [ (∑_{m' ≠ m₀} CQ ∅ {m₀, m'} * (-qb(j')) * ∏_{m'' ≠ m₀, m'} pa(j''))`
  --      `           + (∑_s CQ {s} {m₀} * u(faceW2Edge k_a s)) * ∏_{m' ≠ m₀} pa(j') ] = 0`!!
  -- 8. Cancel `-qb(j₀) ≠ 0`!
  --    Notice that the 3 star edges `e_m' = (k_a, k_a.succAbove m')` (`m' ≠ m₀`) are STILL 100% FREE (because solving `pa(j₀) = 0` only eliminated `e_{m₀}`!!)!
  --    Wait: `pa(j')` (`j' = k_a.succAbove m'`) uses `e_{m'}` with coeff `a (dIdx j' k_a) ≠ 0`!!
  --    So solving `pa(j') = 0` for `e_{m'}` kills EVERY term EXCEPT `CQ ∅ {m₀, m'} * (-qb(j')) * ∏_{m'' ≠ m₀, m'} pa(j'') = 0` ⇒ **`CQ ∅ {m₀, m'} = 0` FOR ALL `m' ≠ m₀`!!**
  -- 9. Once `CQ ∅ {m₀, m'} = 0` for all `m' ≠ m₀`, ONLY `(∑_s CQ {s} {m₀} * u(faceW2Edge k_a s)) * ∏_{m' ≠ m₀} pa(j') = 0` remains ⇒
  --    Cancel `∏ pa(j') ≠ 0` ⇒ `∑_s CQ {s} {m₀} * u(faceW2Edge k_a s) = 0` on ALL of `K⁶` ⇒ **`CQ {s} {m₀} = 0` FOR ALL `s : Fin 6`!!**
  -- **WHOA!! ZERO CASE SPLIT ON `a`, ZERO `extract_*`, WORKS FOR ALL 11 PATTERNS IN ONE 60-LINE PROOF!!**
  obtain ⟨k_a, hk_a⟩ := exists_pole_face_of_zeroSum ha_sum ha_ne
  -- Helper: `clearedFaceG 1 CL a p₁ p₂ k = (∏ m, paFace a (k.succAbove m)) * L_k`!
  have hCL_eq (k : Fin 5) :
      clearedFaceG 1 CL a p₁ p₂ k =
        (∏ m : Fin 4, paFace a (k.succAbove m)) *
          (∑ s : Fin 6, MvPolynomial.C (CL {s} ∅) * X (faceW2Edge k s)) := by
    unfold clearedFaceG
    have hWsub : (Finset.univ.image (fun s : Fin 6 ↦ ({s} : Finset (Fin 6)))) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hWsub]
    · rw [Finset.sum_image (fun x _ y _ h ↦ Finset.singleton_injective h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single (∅ : Finset (Fin 4))]
      · simp only [Finset.card_singleton, Finset.card_empty, add_zero, ↓reduceIte,
          Finset.prod_singleton, Finset.notMem_empty]
        ring
      · intro M _ hM
        have hMpos : 0 < M.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hM)
        rw [ite_eq_right (by simp; omega)]
      · intro h; exact absurd (Finset.mem_univ ∅) h
    · intro W _ hnot
      refine Finset.sum_eq_zero fun M _ ↦ ?_
      by_cases h1 : W.card + M.card = 1
      · rw [ite_eq_left h1]
        have hW0 : W.card = 0 := by
          by_contra hne
          have hW1 : W.card = 1 := by omega
          obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hW1
          exact hnot (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)
        have hWe : W = ∅ := Finset.card_eq_zero.mp hW0
        obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp (show M.card = 1 by omega)
        subst hWe; simp [hCL1m m]
      · rw [ite_eq_right h1]
  -- Helper: linear substitution solving `paFace a j₀ = 0` for `e₀ = edge5Of j₀ q₀` (`q₀ = dIdx j₀ k_a`, `a q₀ ≠ 0`)!
  have hsolve_pa (m₀ : Fin 4) :
      let j₀ : Fin 5 := k_a.succAbove m₀
      let q₀ : Fin 4 := dIdx j₀ k_a
      let e₀ : Edge5 := edge5Of j₀ q₀
      let sub : Edge5 → MvPolynomial Edge5 K := fun e ↦
        if e = e₀ then
          MvPolynomial.C (-(a q₀)⁻¹) * ∑ q ∈ Finset.univ.erase q₀, MvPolynomial.C (a q) * X (edge5Of j₀ q)
        else X e
      aeval sub (paFace a j₀) = 0 ∧
      (∀ s : Fin 6, aeval sub (X (faceW2Edge k_a s) : MvPolynomial Edge5 K) = X (faceW2Edge k_a s)) ∧
      (∀ m' : Fin 4, m' ≠ m₀ → aeval sub (paFace a (k_a.succAbove m')) = paFace a (k_a.succAbove m')) ∧
      (∀ m' : Fin 4, m' ≠ m₀ → aeval sub (qbFace p₁ p₂ (k_a.succAbove m')) = qbFace p₁ p₂ (k_a.succAbove m')) ∧
      aeval sub (qbFace p₁ p₂ j₀) ≠ 0 ∧
      aeval sub (clearedFaceG 1 CL a p₁ p₂ j₀) ≠ 0 := by
    intro j₀ q₀ e₀ sub
    have hedge5_inj : ∀ (j : Fin 5) (q₁ q₂ : Fin 4), edge5Of j q₁ = edge5Of j q₂ → q₁ = q₂ := by decide
    have haq₀ : a q₀ ≠ 0 := hk_a m₀
    have hnot_w2 : ∀ s : Fin 6, faceW2Edge k_a s ≠ e₀ := by
      have hdec : ∀ (k : Fin 5) (m : Fin 4) (s : Fin 6), faceW2Edge k s ≠ edge5Of (k.succAbove m) (dIdx (k.succAbove m) k) := by decide
      exact hdec k_a m₀
    have hnot_other : ∀ (m' : Fin 4), m' ≠ m₀ → ∀ q : Fin 4, edge5Of (k_a.succAbove m') q ≠ e₀ := by
      have hdec : ∀ (k : Fin 5) (m m' : Fin 4), m' ≠ m → ∀ q : Fin 4, edge5Of (k.succAbove m') q ≠ edge5Of (k.succAbove m) (dIdx (k.succAbove m) k) := by decide
      exact hdec k_a m₀
    have hpa0 : aeval sub (paFace a j₀) = 0 := by
      unfold paFace
      rw [map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q₀)]
      have hterm0 : aeval sub (MvPolynomial.C (a q₀) * X (edge5Of j₀ q₀)) =
          -(∑ q ∈ Finset.univ.erase q₀, MvPolynomial.C (a q) * X (edge5Of j₀ q)) := by
        simp only [map_mul, aeval_C, algebraMap_eq, aeval_X, sub, e₀, ↓reduceIte]
        rw [← mul_assoc, ← map_mul, mul_neg, mul_inv_cancel₀ haq₀, map_neg, map_one, neg_one_mul]
      have hrest : (∑ q ∈ Finset.univ.erase q₀, aeval sub (MvPolynomial.C (a q) * X (edge5Of j₀ q))) =
          ∑ q ∈ Finset.univ.erase q₀, MvPolynomial.C (a q) * X (edge5Of j₀ q) := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hne : edge5Of j₀ q ≠ e₀ := fun heq ↦ (Finset.mem_erase.mp hq).1 (hedge5_inj j₀ q q₀ heq)
        simp [sub, hne]
      rw [hterm0, hrest, neg_add_cancel]
    have hw2_eq : ∀ s : Fin 6, aeval sub (X (faceW2Edge k_a s) : MvPolynomial Edge5 K) = X (faceW2Edge k_a s) := fun s ↦ by
      simp [sub, hnot_w2 s]
    have hpa_other : ∀ m' : Fin 4, m' ≠ m₀ → aeval sub (paFace a (k_a.succAbove m')) = paFace a (k_a.succAbove m') := by
      intro m' hm'; unfold paFace; rw [map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [sub, hnot_other m' hm' q]
    have hqb_other : ∀ m' : Fin 4, m' ≠ m₀ → aeval sub (qbFace p₁ p₂ (k_a.succAbove m')) = qbFace p₁ p₂ (k_a.succAbove m') := by
      intro m' hm'
      simp only [qbFace, b1Face, b2Face, map_add, map_mul, map_sub, aeval_C, algebraMap_eq, aeval_X,
        sub, hnot_other m' hm' 0, hnot_other m' hm' 1, hnot_other m' hm' 2, hnot_other m' hm' 3, ↓reduceIte]
    have hqb0_ne : aeval sub (qbFace p₁ p₂ j₀) ≠ 0 := by
      intro h0
      have hev (y : Fin 4 → K) :
          eval (Function.update y q₀ (-(a q₀)⁻¹ * ∑ q ∈ Finset.univ.erase q₀, a q * y q)) (qbPoly4 p₁ p₂) = 0 := by
        let u : Edge5 → K := fun e ↦
          if h : ∃ q : Fin 4, edge5Of j₀ q = e then y (Classical.choose h) else 0
        have hu_edge (q : Fin 4) : u (edge5Of j₀ q) = y q := by
          have hex : ∃ q' : Fin 4, edge5Of j₀ q' = edge5Of j₀ q := ⟨q, rfl⟩
          simp only [u, hex, ↓reduceDIte]
          exact congrArg y (hedge5_inj j₀ _ q (Classical.choose_spec hex))
        have h1 := congrArg (MvPolynomial.eval u) h0
        rw [eval_aeval_eq, map_zero] at h1
        have hmatch (q : Fin 4) : eval u (sub (edge5Of j₀ q)) =
            Function.update y q₀ (-(a q₀)⁻¹ * ∑ q' ∈ Finset.univ.erase q₀, a q' * y q') q := by
          by_cases hqq : q = q₀
          · subst hqq
            simp only [sub, e₀, ↓reduceIte, map_mul, eval_C, map_sum, eval_X, hu_edge, Function.update_self]
          · have hne : edge5Of j₀ q ≠ e₀ := fun heq ↦ hqq (hedge5_inj j₀ q q₀ heq)
            simp only [sub, hne, ↓reduceIte, eval_X, hu_edge, Function.update_of_ne hqq]
        rw [← h1]
        simp only [qbFace, qbPoly4, b1Face, b2Face, b1Poly, b2Poly, map_add, map_mul, map_sub, eval_C, eval_X,
          hmatch 0, hmatch 1, hmatch 2, hmatch 3]
      apply hact q₀
      apply MvPolynomial.funext
      intro y
      rw [pderiv_paPoly4, map_sub, map_mul, map_mul, eval_C, map_zero]
      have hdeg1_sub (q i j : Fin 4) (hij : i ≠ j) :
          (X i - X j : MvPolynomial (Fin 4) K).degreeOf q ≤ if q = i ∨ q = j then 1 else 0 := by
        refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ ?_)
        · rw [degreeOf_X]; split_ifs <;> simp_all
        · rw [degreeOf_X]; split_ifs <;> simp_all
      have hdeg1_pair (q i j k l : Fin 4) (h1 : i ≠ j) (h2 : k ≠ l)
          (hdisj : ¬((q = i ∨ q = j) ∧ (q = k ∨ q = l))) :
          ((X i - X j) * (X k - X l) : MvPolynomial (Fin 4) K).degreeOf q ≤ 1 := by
        refine le_trans (degreeOf_mul_le _ _ _) ?_
        have d1 := hdeg1_sub q i j h1
        have d2 := hdeg1_sub q k l h2
        split_ifs at d1 d2 <;> omega
      have hdeg1_all (q : Fin 4) : (qbPoly4 p₁ p₂).degreeOf q ≤ 1 := by
        unfold qbPoly4 b1Poly b2Poly
        refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ ?_)
        · refine le_trans (degreeOf_mul_le _ _ _) ?_
          rw [degreeOf_C, zero_add]
          exact hdeg1_pair q 0 1 2 3 (by decide) (by decide) (by fin_cases q <;> decide)
        · refine le_trans (degreeOf_mul_le _ _ _) ?_
          rw [degreeOf_C, zero_add]
          exact hdeg1_pair q 0 2 1 3 (by decide) (by decide) (by fin_cases q <;> decide)
      have hupd := eval_update_of_degreeOf_le_one (hdeg1_all q₀) y
        (-(a q₀)⁻¹ * ∑ q ∈ Finset.univ.erase q₀, a q * y q)
      rw [hev y] at hupd
      have hupd_y := eval_update_of_degreeOf_le_one (hdeg1_all q₀) y (y q₀)
      rw [Function.update_eq_self] at hupd_y
      have hpa_y : eval y (paPoly4 a) = a q₀ * y q₀ + ∑ q ∈ Finset.univ.erase q₀, a q * y q := by
        rw [eval_paPoly4, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q₀)]
      rw [hpa_y]
      have hmul := congrArg (fun z ↦ a q₀ * z) hupd
      field_simp [haq₀] at hmul
      linear_combination -a q₀ * hupd_y + hmul
    have hCLj0_ne : aeval sub (clearedFaceG 1 CL a p₁ p₂ j₀) ≠ 0 := by
      rw [hCL_eq j₀, map_mul, map_prod]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ ?_) ?_
      · by_cases hka : j₀.succAbove m = k_a
        · rw [hka]
          intro h0
          obtain ⟨m₁, hm₁_ne, ham₁⟩ : ∃ m₁ : Fin 4, m₁ ≠ m₀ ∧ a m₁ ≠ 0 := by
            by_contra hall; push Not at hall
            have hsum : ∑ i : Fin 4, a i = a m₀ := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀)]
              have h0s : ∑ i ∈ Finset.univ.erase m₀, a i = 0 :=
                Finset.sum_eq_zero fun i hi ↦ hall i (Finset.mem_erase.mp hi).1
              rw [h0s, add_zero]
            have hm0_0 : a m₀ = 0 := by linear_combination ha_sum - hsum
            obtain ⟨i, hi⟩ := ha_ne
            by_cases him : i = m₀
            · exact hi (him ▸ hm0_0)
            · exact hi (hall i him)
          let e₁ : Edge5 := edge5Of k_a m₁
          have he₁_not_j0 : ∀ q : Fin 4, edge5Of j₀ q ≠ e₁ := by
            have hdec : ∀ (k : Fin 5) (m m₁ : Fin 4), m₁ ≠ m → ∀ q : Fin 4,
                edge5Of (k.succAbove m) q ≠ edge5Of k m₁ := by decide
            exact hdec k_a m₀ m₁ hm₁_ne
          have hev := congrArg (MvPolynomial.eval (fun e : Edge5 ↦ if e = e₁ then (1 : K) else 0)) h0
          rw [eval_aeval_eq, map_zero] at hev
          unfold paFace at hev
          rw [map_sum] at hev
          have hsub_e (m' : Fin 4) : eval (fun e : Edge5 ↦ if e = e₁ then (1 : K) else 0) (sub (edge5Of k_a m')) =
              if m' = m₁ then 1 else 0 := by
            by_cases hm' : edge5Of k_a m' = e₀
            · simp only [sub, hm', ↓reduceIte, map_mul, eval_C, map_sum, eval_X]
              have hsum0 : (∑ q ∈ Finset.univ.erase q₀, a q * if edge5Of j₀ q = e₁ then (1 : K) else 0) = 0 :=
                Finset.sum_eq_zero fun q _ ↦ by simp [he₁_not_j0 q]
              have hne1 : m' ≠ m₁ := fun h ↦ by
                subst h; exact he₁_not_j0 q₀ hm'.symm
              rw [hsum0, mul_zero, ite_eq_right hne1]
            · simp only [sub, hm', ↓reduceIte, eval_X]
              have hiff : edge5Of k_a m' = e₁ ↔ m' = m₁ :=
                ⟨fun h ↦ hedge5_inj k_a m' m₁ h, fun h ↦ h ▸ rfl⟩
              simp [hiff]
          simp only [map_mul, eval_C, eval_X, hsub_e, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev
          exact ham₁ hev
        · have hex : ∃ m' : Fin 4, m' ≠ m₀ ∧ j₀.succAbove m = k_a.succAbove m' := by
            have hdec : ∀ (k : Fin 5) (m₀ m : Fin 4), (k.succAbove m₀).succAbove m ≠ k →
                ∃ m' : Fin 4, m' ≠ m₀ ∧ (k.succAbove m₀).succAbove m = k.succAbove m' := by decide
            exact hdec k_a m₀ m hka
          obtain ⟨m', hm', heq⟩ := hex
          rw [heq, hpa_other m' hm']
          exact paFace_ne_zero ha_ne _
      · have hnot_j0 : ∀ s : Fin 6, faceW2Edge j₀ s ≠ e₀ := by
          have hdec : ∀ (k : Fin 5) (m : Fin 4) (s : Fin 6),
              faceW2Edge (k.succAbove m) s ≠ edge5Of (k.succAbove m) (dIdx (k.succAbove m) k) := by decide
          exact hdec k_a m₀
        have hL_eq : aeval sub (∑ s : Fin 6, MvPolynomial.C (CL {s} ∅) * X (faceW2Edge j₀ s)) =
            ∑ s : Fin 6, MvPolynomial.C (CL {s} ∅) * X (faceW2Edge j₀ s) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp [sub, hnot_j0 s]
        rw [hL_eq]
        obtain ⟨s₀, hs₀⟩ := hCLw2
        intro h0
        have hev := congrArg (MvPolynomial.eval (fun e : Edge5 ↦ if e = faceW2Edge j₀ s₀ then (1 : K) else 0)) h0
        simp only [map_sum, map_mul, eval_C, eval_X, map_zero, mul_ite, mul_one, mul_zero] at hev
        have hinj : ∀ s : Fin 6, faceW2Edge j₀ s = faceW2Edge j₀ s₀ ↔ s = s₀ := fun s ↦
          ⟨fun h ↦ faceW2Edge_injective j₀ h, fun h ↦ h ▸ rfl⟩
        simp only [hinj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev
        exact hs₀ hev
    exact ⟨hpa0, hw2_eq, hpa_other, hqb_other, hqb0_ne, hCLj0_ne⟩
  -- Now for EVERY `m₀ : Fin 4`, apply `hsolve_pa m₀` to `hcross k_a (k_a.succAbove m₀)`!
  have hkill_m₀ (m₀ : Fin 4) :
      (∀ m' : Fin 4, m' ≠ m₀ → CQ ∅ {m₀, m'} = 0) ∧ (∀ s : Fin 6, CQ {s} {m₀} = 0) := by
    obtain ⟨hpa0, hw2_eq, hpa_other, hqb_other, hqb0_ne, hCLj0_ne⟩ := hsolve_pa m₀
    set j₀ : Fin 5 := k_a.succAbove m₀
    set q₀ : Fin 4 := dIdx j₀ k_a
    set e₀ : Edge5 := edge5Of j₀ q₀
    set sub : Edge5 → MvPolynomial Edge5 K := fun e ↦
      if e = e₀ then
        MvPolynomial.C (-(a q₀)⁻¹) * ∑ q ∈ Finset.univ.erase q₀, MvPolynomial.C (a q) * X (edge5Of j₀ q)
      else X e
    have hcr := congrArg (aeval sub) (hcross k_a j₀)
    rw [map_mul, map_mul, hCL_eq k_a, map_mul, map_prod] at hcr
    have hka_0 : (∏ m : Fin 4, aeval sub (paFace a (k_a.succAbove m))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ m₀) hpa0
    rw [hka_0, zero_mul, mul_zero] at hcr
    have hCQ_sub0 : aeval sub (clearedFaceG 2 CQ a p₁ p₂ k_a) = 0 :=
      (mul_eq_zero.mp hcr).resolve_right hCLj0_ne
    -- Expand `aeval sub (clearedFaceG 2 CQ a p₁ p₂ k_a)`: ONLY terms with `m₀ ∈ M` survive!
    have hCQ_exp : aeval sub (clearedFaceG 2 CQ a p₁ p₂ k_a) =
        (-aeval sub (qbFace p₁ p₂ j₀)) *
          ((∑ m' ∈ Finset.univ.erase m₀, MvPolynomial.C (CQ ∅ {m₀, m'}) * (-qbFace p₁ p₂ (k_a.succAbove m')) *
              ∏ m'' ∈ (Finset.univ.erase m₀).erase m', paFace a (k_a.succAbove m'')) +
           (∑ s : Fin 6, MvPolynomial.C (CQ {s} {m₀}) * X (faceW2Edge k_a s)) *
              ∏ m' ∈ Finset.univ.erase m₀, paFace a (k_a.succAbove m')) := by
      unfold clearedFaceG
      rw [map_sum]
      have hterm_eq (W : Finset (Fin 6)) (M : Finset (Fin 4)) :
          aeval sub (if W.card + M.card = 2 then
              MvPolynomial.C (CQ W M) * (∏ s ∈ W, X (faceW2Edge k_a s)) *
                ∏ m : Fin 4, if m ∈ M then -qbFace p₁ p₂ (k_a.succAbove m) else paFace a (k_a.succAbove m)
            else 0) =
          if W.card + M.card = 2 ∧ m₀ ∈ M then
            (-aeval sub (qbFace p₁ p₂ j₀)) *
              (MvPolynomial.C (CQ W M) * (∏ s ∈ W, X (faceW2Edge k_a s)) *
                ∏ m ∈ Finset.univ.erase m₀, if m ∈ M then -qbFace p₁ p₂ (k_a.succAbove m) else paFace a (k_a.succAbove m))
          else 0 := by
        by_cases hd : W.card + M.card = 2
        · rw [ite_eq_left hd, map_mul, map_mul, aeval_C, algebraMap_eq, map_prod, map_prod]
          have hW_id : (∏ s ∈ W, aeval sub (X (faceW2Edge k_a s))) = ∏ s ∈ W, X (faceW2Edge k_a s) :=
            Finset.prod_congr rfl fun s _ ↦ hw2_eq s
          rw [hW_id, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
          by_cases hm0 : m₀ ∈ M
          · rw [ite_eq_left hm0, ite_eq_left ⟨hd, hm0⟩, map_neg]
            have hrest : (∏ m ∈ Finset.univ.erase m₀, aeval sub
                (if m ∈ M then -qbFace p₁ p₂ (k_a.succAbove m) else paFace a (k_a.succAbove m))) =
                ∏ m ∈ Finset.univ.erase m₀, if m ∈ M then -qbFace p₁ p₂ (k_a.succAbove m) else paFace a (k_a.succAbove m) := by
              refine Finset.prod_congr rfl fun m hm ↦ ?_
              have hne := (Finset.mem_erase.mp hm).1
              split_ifs
              · rw [map_neg, hqb_other m hne]
              · exact hpa_other m hne
            rw [hrest]; ring
          · rw [ite_eq_right hm0, ite_eq_right (fun h ↦ hm0 h.2), hpa0, zero_mul, mul_zero]
        · rw [ite_eq_right hd, map_zero, ite_eq_right (fun h ↦ hd h.1)]
      simp_rw [map_sum, hterm_eq]
      -- Split `W` into `W = ∅` (`M = {m₀, m'}`) and `W = {s}` (`M = {m₀}`)!
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin 6)))]
      have hpart_empty : (∑ M : Finset (Fin 4),
          if (∅ : Finset (Fin 6)).card + M.card = 2 ∧ m₀ ∈ M then
            (-aeval sub (qbFace p₁ p₂ j₀)) *
              (MvPolynomial.C (CQ ∅ M) * (∏ s ∈ (∅ : Finset (Fin 6)), X (faceW2Edge k_a s)) *
                ∏ m ∈ Finset.univ.erase m₀, if m ∈ M then -qbFace p₁ p₂ (k_a.succAbove m) else paFace a (k_a.succAbove m))
          else 0) =
          (-aeval sub (qbFace p₁ p₂ j₀)) *
            ∑ m' ∈ Finset.univ.erase m₀, MvPolynomial.C (CQ ∅ {m₀, m'}) * (-qbFace p₁ p₂ (k_a.succAbove m')) *
              ∏ m'' ∈ (Finset.univ.erase m₀).erase m', paFace a (k_a.succAbove m'') := by
        have hMsub : ((Finset.univ.erase m₀).image (fun m' : Fin 4 ↦ ({m₀, m'} : Finset (Fin 4)))) ⊆ Finset.univ :=
          Finset.subset_univ _
        rw [← Finset.sum_subset hMsub]
        · rw [Finset.sum_image (fun x hx y hy hxy ↦ by
              have hne_x : x ≠ m₀ := (Finset.mem_erase.mp hx).1
              have hmem : x ∈ ({m₀, y} : Finset (Fin 4)) := hxy ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              exact hmem.resolve_left hne_x), Finset.mul_sum]
          refine Finset.sum_congr rfl fun m' hm' ↦ ?_
          have hne : m₀ ≠ m' := (Finset.mem_erase.mp hm').1.symm
          rw [ite_eq_left ⟨by simp [Finset.card_pair hne], by simp⟩, Finset.prod_empty, mul_one,
            ← Finset.mul_prod_erase (Finset.univ.erase m₀) _ hm']
          simp only [Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte]
          have hrest : (∏ m'' ∈ (Finset.univ.erase m₀).erase m',
              if m'' = m₀ ∨ m'' = m' then -qbFace p₁ p₂ (k_a.succAbove m'') else paFace a (k_a.succAbove m'')) =
              ∏ m'' ∈ (Finset.univ.erase m₀).erase m', paFace a (k_a.succAbove m'') :=
            Finset.prod_congr rfl fun m'' hm'' ↦ by
              have h1 : m'' ≠ m' := (Finset.mem_erase.mp hm'').1
              have h2 : m'' ≠ m₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm'').2).1
              simp [h1, h2]
          rw [hrest]; ring
        · intro M _ hnot
          by_cases hc : M.card = 2 ∧ m₀ ∈ M
          · exfalso; apply hnot
            have h1 : (M.erase m₀).card = 1 := by rw [Finset.card_erase_of_mem hc.2, hc.1]
            obtain ⟨m', hm'⟩ := Finset.card_eq_one.mp h1
            have hm'M : m' ∈ M.erase m₀ := by rw [hm']; simp
            have hne : m' ≠ m₀ := (Finset.mem_erase.mp hm'M).1
            refine Finset.mem_image.mpr ⟨m', Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩
            rw [← Finset.insert_erase hc.2, hm']
          · rw [ite_eq_right (fun h ↦ hc ⟨by simpa using h.1, h.2⟩)]
      have hpart_sing : (∑ W ∈ Finset.univ.erase (∅ : Finset (Fin 6)), ∑ M : Finset (Fin 4),
          if W.card + M.card = 2 ∧ m₀ ∈ M then
            (-aeval sub (qbFace p₁ p₂ j₀)) *
              (MvPolynomial.C (CQ W M) * (∏ s ∈ W, X (faceW2Edge k_a s)) *
                ∏ m ∈ Finset.univ.erase m₀, if m ∈ M then -qbFace p₁ p₂ (k_a.succAbove m) else paFace a (k_a.succAbove m))
          else 0) =
          (-aeval sub (qbFace p₁ p₂ j₀)) *
            ((∑ s : Fin 6, MvPolynomial.C (CQ {s} {m₀}) * X (faceW2Edge k_a s)) *
              ∏ m' ∈ Finset.univ.erase m₀, paFace a (k_a.succAbove m')) := by
        have hWsub : (Finset.univ.image (fun s : Fin 6 ↦ ({s} : Finset (Fin 6)))) ⊆ Finset.univ.erase ∅ := fun W hW ↦ by
          obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hW
          exact Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty s, Finset.mem_univ _⟩
        rw [← Finset.sum_subset hWsub]
        · rw [Finset.sum_image (fun x _ y _ h ↦ Finset.singleton_injective h), Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_eq_single ({m₀} : Finset (Fin 4))]
          · simp only [Finset.card_singleton, show (1 : ℕ) + 1 = 2 by decide, Finset.mem_singleton,
              and_self, ↓reduceIte, Finset.prod_singleton]
            have hrest : (∏ m ∈ Finset.univ.erase m₀,
                if m = m₀ then -qbFace p₁ p₂ (k_a.succAbove m) else paFace a (k_a.succAbove m)) =
                ∏ m ∈ Finset.univ.erase m₀, paFace a (k_a.succAbove m) :=
              Finset.prod_congr rfl fun m hm ↦ by simp [(Finset.mem_erase.mp hm).1]
            rw [hrest]
          · intro M _ hM
            by_cases hc : 1 + M.card = 2 ∧ m₀ ∈ M
            · exfalso; apply hM
              have hM1 : M.card = 1 := by omega
              obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM1
              have : m₀ = m := Finset.mem_singleton.mp hc.2
              subst this; rfl
            · rw [ite_eq_right (fun h ↦ hc ⟨by simpa using h.1, h.2⟩)]
          · intro h; exact absurd (Finset.mem_univ {m₀}) h
        · intro W hW hnot
          refine Finset.sum_eq_zero fun M _ ↦ ?_
          by_cases hc : W.card + M.card = 2 ∧ m₀ ∈ M
          · exfalso
            have hWpos : 0 < W.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hW).1)
            have hMpos : 0 < M.card := Finset.card_pos.mpr ⟨m₀, hc.2⟩
            obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp (show W.card = 1 by omega)
            exact hnot (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)
          · rw [ite_eq_right hc]
      rw [hpart_empty, hpart_sing, mul_add]
    rw [hCQ_exp] at hCQ_sub0
    have hinner0 :
        (∑ m' ∈ Finset.univ.erase m₀, MvPolynomial.C (CQ ∅ {m₀, m'}) * (-qbFace p₁ p₂ (k_a.succAbove m')) *
            ∏ m'' ∈ (Finset.univ.erase m₀).erase m', paFace a (k_a.succAbove m'')) +
        (∑ s : Fin 6, MvPolynomial.C (CQ {s} {m₀}) * X (faceW2Edge k_a s)) *
            ∏ m' ∈ Finset.univ.erase m₀, paFace a (k_a.succAbove m') = 0 :=
      (mul_eq_zero.mp hCQ_sub0).resolve_left (neg_ne_zero.mpr hqb0_ne)
    -- Step A: For each `m₁ ≠ m₀`, apply `hsolve_pa m₁` to `hinner0`!
    -- Every term EXCEPT `m' = m₁` has a factor `paFace a (k_a.succAbove m₁) ↦ 0`!
    have hQ33_m0 (m₁ : Fin 4) (hm₁ : m₁ ≠ m₀) : CQ ∅ {m₀, m₁} = 0 := by
      obtain ⟨hpa1, _, hpa_other1, _, hqb1_ne, _⟩ := hsolve_pa m₁
      set j₁ : Fin 5 := k_a.succAbove m₁
      set q₁ : Fin 4 := dIdx j₁ k_a
      set e₁ : Edge5 := edge5Of j₁ q₁
      set sub₁ : Edge5 → MvPolynomial Edge5 K := fun e ↦
        if e = e₁ then
          MvPolynomial.C (-(a q₁)⁻¹) * ∑ q ∈ Finset.univ.erase q₁, MvPolynomial.C (a q) * X (edge5Of j₁ q)
        else X e
      have h1 := congrArg (aeval sub₁) hinner0
      rw [map_add, map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hm₁, Finset.mem_univ _⟩) hpa1,
        mul_zero, add_zero, map_sum, map_zero] at h1
      rw [Finset.sum_eq_single m₁] at h1
      · simp only [map_mul, aeval_C, algebraMap_eq, map_neg, map_prod] at h1
        have hpr_ne : (∏ m'' ∈ (Finset.univ.erase m₀).erase m₁, aeval sub₁ (paFace a (k_a.succAbove m''))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun m'' hm'' ↦ by
            rw [hpa_other1 m'' (Finset.mem_erase.mp hm'').1]
            exact paFace_ne_zero ha_ne _
        have hC0 : (MvPolynomial.C (CQ ∅ {m₀, m₁}) : MvPolynomial Edge5 K) = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hpr_ne)).resolve_right (neg_ne_zero.mpr hqb1_ne)
        exact MvPolynomial.C_injective Edge5 K (by simpa using hC0)
      · intro m' hm' hne
        rw [map_mul, map_prod, Finset.prod_eq_zero
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_erase.mpr ⟨hm₁, Finset.mem_univ _⟩⟩) hpa1, mul_zero]
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hm₁, Finset.mem_univ _⟩) h
    -- Step B: Now `hinner0` collapses to `(∑ s, C (CQ {s} {m₀}) * X (faceW2Edge k_a s)) * ∏ pa = 0`!
    have hsum33_0 : (∑ m' ∈ Finset.univ.erase m₀, MvPolynomial.C (CQ ∅ {m₀, m'}) * (-qbFace p₁ p₂ (k_a.succAbove m')) *
        ∏ m'' ∈ (Finset.univ.erase m₀).erase m', paFace a (k_a.succAbove m'')) = 0 :=
      Finset.sum_eq_zero fun m' hm' ↦ by rw [hQ33_m0 m' (Finset.mem_erase.mp hm').1, map_zero, zero_mul, zero_mul]
    rw [hsum33_0, zero_add] at hinner0
    have hpa_prod_ne : (∏ m' ∈ Finset.univ.erase m₀, paFace a (k_a.succAbove m')) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m' _ ↦ paFace_ne_zero ha_ne _
    have hlin0 : (∑ s : Fin 6, MvPolynomial.C (CQ {s} {m₀}) * X (faceW2Edge k_a s)) = 0 :=
      (mul_eq_zero.mp hinner0).resolve_right hpa_prod_ne
    refine ⟨hQ33_m0, fun s ↦ ?_⟩
    have hev := congrArg (MvPolynomial.eval (fun e : Edge5 ↦ if e = faceW2Edge k_a s then (1 : K) else 0)) hlin0
    simp only [map_sum, map_mul, eval_C, eval_X, map_zero, mul_ite, mul_one, mul_zero] at hev
    have hinj : ∀ t : Fin 6, faceW2Edge k_a t = faceW2Edge k_a s ↔ t = s := fun t ↦
      ⟨fun h ↦ faceW2Edge_injective k_a h, fun h ↦ h ▸ rfl⟩
    simp only [hinj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev
    exact hev
  refine ⟨fun M hM ↦ ?_, fun s m ↦ (hkill_m₀ m).2 s⟩
  have hc : M = {0, 1} ∨ M = {0, 2} ∨ M = {0, 3} ∨ M = {1, 2} ∨ M = {1, 3} ∨ M = {2, 3} := by
    revert M hM; decide
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hkill_m₀ 0).1 1 (by decide)
  · exact (hkill_m₀ 0).1 2 (by decide)
  · exact (hkill_m₀ 0).1 3 (by decide)
  · exact (hkill_m₀ 1).1 2 (by decide)
  · exact (hkill_m₀ 1).1 3 (by decide)
  · exact (hkill_m₀ 2).1 3 (by decide)

set_option maxHeartbeats 600000 in
/-- **Branch 1 Killer for Z2/Z3a Degree 3 (Next-Order `coeff 3` Cubic Killer)**:
Given `Q` vanishing at `|W|+|M| ≤ 1`, `Q₃₃ = 0`, `Q₂₃ = 0`, and `B` vanishing at `|W|+|M| = 0`
and `∅ {m}` with nonzero weight-2 linear form `L(u_k) = ∑ s, CB {s} ∅ * u_{k,s}`,
if `zeroFacePoly Q` and `zeroFacePoly B` satisfy the cross-equation for ALL `u` with `∀ j, pa(j) ≠ 0`,
then ALL FOUR cubic weight-3 coefficients `CQ ∅ M` (`M.card = 3`) vanish! -/
private noncomputable def deg3Lpoly (CB : Finset (Fin 6) → Finset (Fin 4) → K) (k : Fin 5) :
    MvPolynomial Edge5 K :=
  ∑ s : Fin 6, MvPolynomial.C (CB {s} ∅) * X (faceW2Edge k s)

private noncomputable def deg3Q2poly (CQ : Finset (Fin 6) → Finset (Fin 4) → K) (k : Fin 5) :
    MvPolynomial Edge5 K :=
  ∑ W : Finset (Fin 6),
    if W.card = 2 then MvPolynomial.C (CQ W ∅) * ∏ s ∈ W, X (faceW2Edge k s) else 0

omit [CharZero K] in
private theorem deg3_finish (CQ : Finset (Fin 6) → Finset (Fin 4) → K)
    (h0 : CQ ∅ {0, 1, 2} = 0) (h1 : CQ ∅ {0, 1, 3} = 0)
    (h2 : CQ ∅ {0, 2, 3} = 0) (h3 : CQ ∅ {1, 2, 3} = 0) :
    ∀ M : Finset (Fin 4), M.card = 3 → CQ ∅ M = 0 := by
  intro M hM
  have hc : M = {0, 1, 2} ∨ M = {0, 1, 3} ∨ M = {0, 2, 3} ∨ M = {1, 2, 3} := by
    revert M hM; decide
  rcases hc with rfl | rfl | rfl | rfl <;> assumption

private theorem deg3_next_poly
    {a : Fin 4 → K} (ha_ne : ∃ m : Fin 4, a m ≠ 0) {p₁ p₂ : K}
    {Q B : MvPolynomial (Vertex 4) K} (x₁ x₂ x₃ : K)
    (hQ_le1 : ∀ W M, W.card + M.card ≤ 1 → zeroTopCoeff Q x₁ x₂ x₃ W M = 0)
    (hQ33 : ∀ M : Finset (Fin 4), M.card = 2 → zeroTopCoeff Q x₁ x₂ x₃ ∅ M = 0)
    (hQ23 : ∀ (s : Fin 6) (m : Fin 4), zeroTopCoeff Q x₁ x₂ x₃ {s} {m} = 0)
    (hB0 : zeroTopCoeff B x₁ x₂ x₃ ∅ ∅ = 0)
    (hB1m : ∀ m : Fin 4, zeroTopCoeff B x₁ x₂ x₃ ∅ {m} = 0)
    (hBw2 : ∃ s : Fin 6, zeroTopCoeff B x₁ x₂ x₃ {s} ∅ ≠ 0)
    (hpoly : ∀ u : Edge5 → K, (∀ j : Fin 5, eval u (paFace a j) ≠ 0) →
      ∃ qA : Fin 5 → Polynomial K,
        (∀ j : Fin 5, (qA j).eval 0 = eval u (paFace a j)) ∧
        ∀ k₁ k₂ : Fin 5,
          let qB : Fin 5 → Polynomial K := fun j ↦ Polynomial.C (eval u (qbFace p₁ p₂ j)) * Polynomial.X
          zeroFacePoly Q x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₁ s)) (fun m ↦ qA (k₁.succAbove m)) (fun m ↦ qB (k₁.succAbove m)) *
          zeroFacePoly B x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₂ s)) (fun m ↦ qA (k₂.succAbove m)) (fun m ↦ qB (k₂.succAbove m)) =
          zeroFacePoly Q x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₂ s)) (fun m ↦ qA (k₂.succAbove m)) (fun m ↦ qB (k₂.succAbove m)) *
          zeroFacePoly B x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₁ s)) (fun m ↦ qA (k₁.succAbove m)) (fun m ↦ qB (k₁.succAbove m)))
    (k₀ k₁ k₂ : Fin 5) :
    (deg3Lpoly (zeroTopCoeff B x₁ x₂ x₃) k₀ * clearedFaceG 3 (zeroTopCoeff Q x₁ x₂ x₃) a p₁ p₂ k₁ -
      deg3Q2poly (zeroTopCoeff Q x₁ x₂ x₃) k₀ * clearedFaceG 2 (zeroTopCoeff B x₁ x₂ x₃) a p₁ p₂ k₁) *
      clearedFaceG 1 (zeroTopCoeff B x₁ x₂ x₃) a p₁ p₂ k₂ =
    (deg3Lpoly (zeroTopCoeff B x₁ x₂ x₃) k₀ * clearedFaceG 3 (zeroTopCoeff Q x₁ x₂ x₃) a p₁ p₂ k₂ -
      deg3Q2poly (zeroTopCoeff Q x₁ x₂ x₃) k₀ * clearedFaceG 2 (zeroTopCoeff B x₁ x₂ x₃) a p₁ p₂ k₂) *
      clearedFaceG 1 (zeroTopCoeff B x₁ x₂ x₃) a p₁ p₂ k₁ := by
  let CQ := zeroTopCoeff Q x₁ x₂ x₃
  let CB := zeroTopCoeff B x₁ x₂ x₃
  have hQ2_eq (k : Fin 5) (u : Edge5 → K) (r : Fin 4 → K) :
      faceG 2 CQ (fun s ↦ u (faceW2Edge k s)) r = eval u (deg3Q2poly CQ k) := by
    unfold faceG deg3Q2poly
    rw [map_sum]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [Finset.sum_eq_single (∅ : Finset (Fin 4))]
    · by_cases hW2 : W.card = 2
      · simp [hW2]
      · simp [hW2]
    · intro M _ hM
      by_cases h2 : W.card + M.card = 2
      · rw [ite_eq_left h2]
        have hMpos : 0 < M.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hM)
        by_cases hM1 : M.card = 1
        · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM1
          obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp (show W.card = 1 by omega)
          simp [CQ, hQ23 s m]
        · have hM2 : M.card = 2 := by omega
          have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
          subst hW0; simp [CQ, hQ33 M hM2]
      · rw [ite_eq_right h2]
    · intro h; exact absurd (Finset.mem_univ ∅) h
  have hL_eq (k : Fin 5) (u : Edge5 → K) (r : Fin 4 → K) :
      faceG 1 CB (fun s ↦ u (faceW2Edge k s)) r = eval u (deg3Lpoly CB k) := by
    unfold faceG deg3Lpoly
    rw [map_sum]
    have hWsub : (Finset.univ.image (fun s : Fin 6 ↦ ({s} : Finset (Fin 6)))) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hWsub]
    · rw [Finset.sum_image (fun x _ y _ h ↦ Finset.singleton_injective h)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single (∅ : Finset (Fin 4))]
      · simp
      · intro M _ hM
        have hMpos : 0 < M.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hM)
        rw [ite_eq_right (by simp; omega)]
      · intro h; exact absurd (Finset.mem_univ ∅) h
    · intro W _ hnot
      refine Finset.sum_eq_zero fun M _ ↦ ?_
      by_cases h1 : W.card + M.card = 1
      · rw [ite_eq_left h1]
        have hW0 : W.card = 0 := by
          by_contra hne
          obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp (show W.card = 1 by omega)
          exact hnot (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)
        have hWe : W = ∅ := Finset.card_eq_zero.mp hW0
        obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp (show M.card = 1 by omega)
        subst hWe; simp [CB, hB1m m]
      · rw [ite_eq_right h1]
  let D : MvPolynomial Edge5 K :=
    (deg3Lpoly CB k₀ * clearedFaceG 3 CQ a p₁ p₂ k₁ - deg3Q2poly CQ k₀ * clearedFaceG 2 CB a p₁ p₂ k₁) *
      clearedFaceG 1 CB a p₁ p₂ k₂ -
    (deg3Lpoly CB k₀ * clearedFaceG 3 CQ a p₁ p₂ k₂ - deg3Q2poly CQ k₀ * clearedFaceG 2 CB a p₁ p₂ k₂) *
      clearedFaceG 1 CB a p₁ p₂ k₁
  suffices hD0 : D = 0 from sub_eq_zero.mp hD0
  let G : MvPolynomial Edge5 K := deg3Lpoly CB k₀ * ∏ j : Fin 5, paFace a j
  have hL0_ne : deg3Lpoly CB k₀ ≠ 0 := by
    obtain ⟨s₀, hs₀⟩ := hBw2
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun e : Edge5 ↦ if e = faceW2Edge k₀ s₀ then (1 : K) else 0)) h0
    simp only [deg3Lpoly, map_sum, map_mul, eval_C, eval_X, map_zero, mul_ite, mul_one, mul_zero] at hev
    have hinj : ∀ s : Fin 6, faceW2Edge k₀ s = faceW2Edge k₀ s₀ ↔ s = s₀ := fun s ↦
      ⟨fun h ↦ faceW2Edge_injective k₀ h, fun h ↦ h ▸ rfl⟩
    simp only [hinj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev
    exact hs₀ hev
  have hG_ne : G ≠ 0 := mul_ne_zero hL0_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ paFace_ne_zero ha_ne j)
  have hmul0 : D * G = 0 := by
    apply MvPolynomial.funext; intro u; rw [map_mul, map_zero]
    by_cases hG : eval u G = 0
    · rw [hG, mul_zero]
    · simp only [G, map_mul, map_prod] at hG
      have hLk0 : eval u (deg3Lpoly CB k₀) ≠ 0 := left_ne_zero_of_mul hG
      have hα : ∀ j : Fin 5, eval u (paFace a j) ≠ 0 := fun j ↦
        Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hG) j (Finset.mem_univ j)
      obtain ⟨qA, hqA0, hcr⟩ := hpoly u hα
      let qB : Fin 5 → Polynomial K := fun j ↦ Polynomial.C (eval u (qbFace p₁ p₂ j)) * Polynomial.X
      set fQ : Fin 5 → Polynomial K := fun k ↦
        zeroFacePoly Q x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k s)) (fun m ↦ qA (k.succAbove m)) (fun m ↦ qB (k.succAbove m))
      set fB : Fin 5 → Polynomial K := fun k ↦
        zeroFacePoly B x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k s)) (fun m ↦ qA (k.succAbove m)) (fun m ↦ qB (k.succAbove m))
      have hfQ_le_eq (k : Fin 5) :=
        zeroFacePoly_coeff_le (Q := Q) x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k s))
          (fun m ↦ qA (k.succAbove m)) (fun m ↦ qB (k.succAbove m))
          (fun m ↦ eval u (paFace a (k.succAbove m)))
          (fun m ↦ eval u (qbFace p₁ p₂ (k.succAbove m)))
          (fun m ↦ hα _) (fun m ↦ hqA0 _)
          (fun m ↦ by simp [qB]) (fun m ↦ by simp [qB])
          2 (fun W M hlt ↦ hQ_le1 W M (by omega))
      have hfB_le_eq (k : Fin 5) :=
        zeroFacePoly_coeff_le (Q := B) x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k s))
          (fun m ↦ qA (k.succAbove m)) (fun m ↦ qB (k.succAbove m))
          (fun m ↦ eval u (paFace a (k.succAbove m)))
          (fun m ↦ eval u (qbFace p₁ p₂ (k.succAbove m)))
          (fun m ↦ hα _) (fun m ↦ hqA0 _)
          (fun m ↦ by simp [qB]) (fun m ↦ by simp [qB])
          1 (fun W M hlt ↦ by
            have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
            have hM0 : M = ∅ := Finset.card_eq_zero.mp (by omega)
            subst hW0; subst hM0; exact hB0)
      have hfQ_le (k : Fin 5) : ∀ i < 2, (fQ k).coeff i = 0 := by
        dsimp only [fQ]; exact (hfQ_le_eq k).1
      have hfB_le (k : Fin 5) : ∀ i < 1, (fB k).coeff i = 0 := by
        dsimp only [fB]; exact (hfB_le_eq k).1
      have hcr' (k₁ k₂ : Fin 5) : fQ k₁ * fB k₂ = fQ k₂ * fB k₁ := by
        simpa only [fQ, fB, qB] using hcr k₁ k₂
      have hfQ_2 (k : Fin 5) : (fQ k).coeff 2 =
          (∏ m : Fin 4, eval u (paFace a (k.succAbove m))) * eval u (deg3Q2poly CQ k) := by
        simpa only [fQ, qB, CQ, hQ2_eq] using (hfQ_le_eq k).2
      have hfB_1 (k : Fin 5) : (fB k).coeff 1 =
          (∏ m : Fin 4, eval u (paFace a (k.succAbove m))) * eval u (deg3Lpoly CB k) := by
        simpa only [fB, qB, CB, hL_eq] using (hfB_le_eq k).2
      have hfQ_3 (k : Fin 5) : (fQ k).coeff 3 =
          eval u (clearedFaceG 3 CQ a p₁ p₂ k) +
            (∏ m : Fin 4, qA (k.succAbove m)).coeff 1 * eval u (deg3Q2poly CQ k) := by
        have h3 := zeroFacePoly_coeff_three_of_vanish_le1_Q33 (Q := Q) x₁ x₂ x₃
          (fun s ↦ u (faceW2Edge k s)) (fun m ↦ qA (k.succAbove m))
          (fun m ↦ eval u (paFace a (k.succAbove m))) (fun m ↦ eval u (qbFace p₁ p₂ (k.succAbove m)))
          (fun m ↦ hα _) (fun m ↦ hqA0 _) hQ_le1 hQ33
        have hsum0 : (∑ s : Fin 6, ∑ m : Fin 4,
            zeroTopCoeff Q x₁ x₂ x₃ {s} {m} * u (faceW2Edge k s) *
              (-eval u (qbFace p₁ p₂ (k.succAbove m)) / eval u (paFace a (k.succAbove m))) *
              ((qA (k.succAbove m)).coeff 1 / eval u (paFace a (k.succAbove m)))) = 0 :=
          Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun m _ ↦ by simp [hQ23 s m]
        dsimp only [fQ, qB]
        rw [h3, hsum0, mul_zero, sub_zero, eval_clearedFaceG 3 CQ a p₁ p₂ k u (fun m ↦ hα _), hQ2_eq]
        ring
      have hfB_2 (k : Fin 5) : (fB k).coeff 2 =
          eval u (clearedFaceG 2 CB a p₁ p₂ k) +
            (∏ m : Fin 4, qA (k.succAbove m)).coeff 1 * eval u (deg3Lpoly CB k) := by
        have h2 := zeroFacePoly_coeff_two_of_linear_w2 (A := B) x₁ x₂ x₃
          (fun s ↦ u (faceW2Edge k s)) (fun m ↦ qA (k.succAbove m))
          (fun m ↦ eval u (paFace a (k.succAbove m))) (fun m ↦ eval u (qbFace p₁ p₂ (k.succAbove m)))
          (fun m ↦ hα _) (fun m ↦ hqA0 _) hB0 hB1m
        dsimp only [fB, qB]
        rw [h2, eval_clearedFaceG 2 CB a p₁ p₂ k u (fun m ↦ hα _)]
        have hLs : (∑ s : Fin 6, zeroTopCoeff B x₁ x₂ x₃ {s} ∅ * u (faceW2Edge k s)) = eval u (deg3Lpoly CB k) := by
          simp [deg3Lpoly, CB, map_sum, map_mul, eval_C, eval_X]
        rw [hLs]; ring
      clear hfQ_le_eq hfB_le_eq
      clear_value fQ fB
      let c : K := eval u (deg3Q2poly CQ k₀) / eval u (deg3Lpoly CB k₀)
      have hprop (k : Fin 5) : (fQ k).coeff 2 = c * (fB k).coeff 1 := by
        have h21 := coeff_cross_of_vanish 2 1 (hfQ_le k) (hfQ_le k₀) (hfB_le k) (hfB_le k₀) (hcr' k k₀)
        rw [hfQ_2 k, hfQ_2 k₀, hfB_1 k, hfB_1 k₀] at h21
        rw [hfQ_2 k, hfB_1 k]
        have hp0 : (∏ m : Fin 4, eval u (paFace a (k₀.succAbove m))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun m _ ↦ hα _
        have hqk : eval u (deg3Q2poly CQ k) * eval u (deg3Lpoly CB k₀) =
            eval u (deg3Q2poly CQ k₀) * eval u (deg3Lpoly CB k) := by
          have hpk : (∏ m : Fin 4, eval u (paFace a (k.succAbove m))) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun m _ ↦ hα _
          have hfac : ((∏ m : Fin 4, eval u (paFace a (k.succAbove m))) *
              (∏ m : Fin 4, eval u (paFace a (k₀.succAbove m)))) *
              (eval u (deg3Q2poly CQ k) * eval u (deg3Lpoly CB k₀) -
                eval u (deg3Q2poly CQ k₀) * eval u (deg3Lpoly CB k)) = 0 := by
            linear_combination h21
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hpk hp0))
        dsimp only [c]; field_simp [hLk0]; linear_combination (∏ m : Fin 4, eval u (paFace a (k.succAbove m))) * hqk
      have hnext := coeff_cross_next_of_prop 2 1 c (hfQ_le k₁) (hfQ_le k₂) (hfB_le k₁) (hfB_le k₂)
        (hprop k₁) (hprop k₂) (hcr' k₁ k₂)
      have hdiff (k : Fin 5) :
          (fQ k).coeff 3 - c * (fB k).coeff 2 =
            eval u (clearedFaceG 3 CQ a p₁ p₂ k) - c * eval u (clearedFaceG 2 CB a p₁ p₂ k) := by
        rw [hfQ_3 k, hfB_2 k]
        have hQ2_cL : eval u (deg3Q2poly CQ k) = c * eval u (deg3Lpoly CB k) := by
          have hp := hprop k
          rw [hfQ_2 k, hfB_1 k] at hp
          have hpk : (∏ m : Fin 4, eval u (paFace a (k.succAbove m))) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun m _ ↦ hα _
          have hfac : (∏ m : Fin 4, eval u (paFace a (k.succAbove m))) *
              (eval u (deg3Q2poly CQ k) - c * eval u (deg3Lpoly CB k)) = 0 := by linear_combination hp
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hpk)
        rw [hQ2_cL]; ring
      rw [hdiff k₁, hdiff k₂, hfB_1 k₁, hfB_1 k₂] at hnext
      have hD0 : eval u D = 0 := by
        simp only [D, map_sub, map_mul]
        rw [eval_clearedFaceG 1 CB a p₁ p₂ k₁ u (fun m ↦ hα _),
          eval_clearedFaceG 1 CB a p₁ p₂ k₂ u (fun m ↦ hα _), hL_eq, hL_eq]
        have hm := congrArg (fun z ↦ eval u (deg3Lpoly CB k₀) * z) hnext
        dsimp only [c] at hm
        field_simp [hLk0] at hm
        linear_combination hm
      rw [hD0, zero_mul]
  exact (mul_eq_zero.mp hmul0).resolve_right hG_ne

omit [CharZero K] in
private theorem deg3_lead_eq
    (a : Fin 4 → K) (p₁ p₂ : K) (CQ CB : Finset (Fin 6) → Finset (Fin 4) → K)
    (hB1m : ∀ m : Fin 4, CB ∅ {m} = 0)
    (hnext_poly : ∀ k₀ k₁ k₂ : Fin 5,
      (deg3Lpoly CB k₀ * clearedFaceG 3 CQ a p₁ p₂ k₁ - deg3Q2poly CQ k₀ * clearedFaceG 2 CB a p₁ p₂ k₁) *
        clearedFaceG 1 CB a p₁ p₂ k₂ =
      (deg3Lpoly CB k₀ * clearedFaceG 3 CQ a p₁ p₂ k₂ - deg3Q2poly CQ k₀ * clearedFaceG 2 CB a p₁ p₂ k₂) *
        clearedFaceG 1 CB a p₁ p₂ k₁)
    (k₀ k₁ k₂ : Fin 5) (u₀ v : Edge5 → K) (hLk0 : eval u₀ (deg3Lpoly CB k₀) ≠ 0)
    (S₁ S₂ : Finset (Fin 4)) (hS₁3 : 3 ≤ S₁.card) (hS₂3 : 3 ≤ S₂.card)
    (hS₁0 : ∀ m ∈ S₁, eval u₀ (paFace a (k₁.succAbove m)) = 0)
    (hS₂0 : ∀ m ∈ S₂, eval u₀ (paFace a (k₂.succAbove m)) = 0) :
    (linePoly u₀ v (clearedFaceG 3 CQ a p₁ p₂ k₁)).coeff (S₁.card - 3) *
      (linePoly u₀ v (clearedFaceG 1 CB a p₁ p₂ k₂)).coeff S₂.card =
    (linePoly u₀ v (clearedFaceG 3 CQ a p₁ p₂ k₂)).coeff (S₂.card - 3) *
      (linePoly u₀ v (clearedFaceG 1 CB a p₁ p₂ k₁)).coeff S₁.card := by
  have hvanQ3 : ∀ W M, W.card + M.card = 3 → 3 < M.card → CQ W M = 0 := fun W M hd hgt ↦ by omega
  have hvanB2 : ∀ W M, W.card + M.card = 2 → 2 < M.card → CB W M = 0 := fun W M hd hgt ↦ by omega
  have hvanB1 : ∀ W M, W.card + M.card = 1 → 0 < M.card → CB W M = 0 := fun W M hd hgt ↦ by
    have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp (show M.card = 1 by omega)
    subst hW0; exact hB1m m
  have hlp := congrArg (linePoly u₀ v) (hnext_poly k₀ k₁ k₂)
  simp only [map_mul, map_sub] at hlp
  have hF (k : Fin 5) (S : Finset (Fin 4)) (hS3 : 3 ≤ S.card)
      (hS0 : ∀ m ∈ S, eval u₀ (paFace a (k.succAbove m)) = 0) :
      let F := linePoly u₀ v (deg3Lpoly CB k₀) * linePoly u₀ v (clearedFaceG 3 CQ a p₁ p₂ k) -
        linePoly u₀ v (deg3Q2poly CQ k₀) * linePoly u₀ v (clearedFaceG 2 CB a p₁ p₂ k)
      (∀ j < S.card - 3, F.coeff j = 0) ∧
      F.coeff (S.card - 3) = eval u₀ (deg3Lpoly CB k₀) * (linePoly u₀ v (clearedFaceG 3 CQ a p₁ p₂ k)).coeff (S.card - 3) := by
    have hQ3 := linePoly_clearedFaceG_coeff 3 CQ a p₁ p₂ k u₀ v S hS0 3 hS3 hvanQ3
    have hB2 := linePoly_clearedFaceG_coeff 2 CB a p₁ p₂ k u₀ v S hS0 2 (by omega) hvanB2
    have hmul_van (A B : Polynomial K) (d : ℕ) (hB : ∀ j < d, B.coeff j = 0) (j : ℕ) (hj : j < d) :
        (A * B).coeff j = 0 := by
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      rw [hB x.2 (by omega), mul_zero]
    have hmul_lead (A B : Polynomial K) (d : ℕ) (hB : ∀ j < d, B.coeff j = 0) :
        (A * B).coeff d = A.eval 0 * B.coeff d := by
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (0, d)]
      · rw [Polynomial.coeff_zero_eq_eval_zero]
      · intro x hx hne; rw [Finset.mem_antidiagonal] at hx
        have hlt : x.2 < d := by by_contra hge; apply hne; ext <;> omega
        rw [hB x.2 hlt, mul_zero]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [Polynomial.coeff_sub, hmul_van _ _ (S.card - 3) hQ3.1 j hj,
        hmul_van _ _ (S.card - 2) hB2.1 j (by omega), sub_zero]
    · rw [Polynomial.coeff_sub, hmul_lead _ _ (S.card - 3) hQ3.1, eval_zero_linePoly,
        hmul_van _ _ (S.card - 2) hB2.1 (S.card - 3) (by omega), sub_zero]
  have hL (k : Fin 5) (S : Finset (Fin 4)) (hS0 : ∀ m ∈ S, eval u₀ (paFace a (k.succAbove m)) = 0) :
      ∀ j < S.card, (linePoly u₀ v (clearedFaceG 1 CB a p₁ p₂ k)).coeff j = 0 := by
    have h := linePoly_clearedFaceG_coeff 1 CB a p₁ p₂ k u₀ v S hS0 0 (Nat.zero_le _) hvanB1
    simpa using h.1
  have hF1 := hF k₁ S₁ hS₁3 hS₁0
  have hF2 := hF k₂ S₂ hS₂3 hS₂0
  have hL1 := hL k₁ S₁ hS₁0
  have hL2 := hL k₂ S₂ hS₂0
  have hmul_coeff (A B : Polynomial K) (a₁ a₂ : ℕ)
      (hA : ∀ j < a₁, A.coeff j = 0) (hB : ∀ j < a₂, B.coeff j = 0) :
      (A * B).coeff (a₁ + a₂) = A.coeff a₁ * B.coeff a₂ := by
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (a₁, a₂)]
    · intro x hx hne; rw [Finset.mem_antidiagonal] at hx
      by_cases hlt : x.1 < a₁
      · rw [hA x.1 hlt, zero_mul]
      · rw [hB x.2 (by by_contra hge; apply hne; ext <;> omega), mul_zero]
    · intro h; exact absurd (by simp : (a₁, a₂) ∈ Finset.antidiagonal (a₁ + a₂)) h
  have hextr := congrArg (fun p : Polynomial K ↦ p.coeff ((S₁.card - 3) + S₂.card)) hlp
  have hdeg : (S₁.card - 3) + S₂.card = (S₂.card - 3) + S₁.card := by omega
  rw [hmul_coeff _ _ _ _ hF1.1 hL2, hdeg, hmul_coeff _ _ _ _ hF2.1 hL1, hF1.2, hF2.2] at hextr
  have hfac : eval u₀ (deg3Lpoly CB k₀) *
      ((linePoly u₀ v (clearedFaceG 3 CQ a p₁ p₂ k₁)).coeff (S₁.card - 3) *
        (linePoly u₀ v (clearedFaceG 1 CB a p₁ p₂ k₂)).coeff S₂.card -
       (linePoly u₀ v (clearedFaceG 3 CQ a p₁ p₂ k₂)).coeff (S₂.card - 3) *
        (linePoly u₀ v (clearedFaceG 1 CB a p₁ p₂ k₁)).coeff S₁.card) = 0 := by
    linear_combination hextr
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hLk0)

omit [CharZero K] in
private theorem deg3_lead_univ
    (a : Fin 4 → K) (p₁ p₂ : K) (CQ CB : Finset (Fin 6) → Finset (Fin 4) → K)
    (hB1m : ∀ m : Fin 4, CB ∅ {m} = 0)
    (hlead_eq : ∀ (k₀ k₁ k₂ : Fin 5) (u₀ v : Edge5 → K), eval u₀ (deg3Lpoly CB k₀) ≠ 0 →
      ∀ (S₁ S₂ : Finset (Fin 4)), 3 ≤ S₁.card → 3 ≤ S₂.card →
      (∀ m ∈ S₁, eval u₀ (paFace a (k₁.succAbove m)) = 0) →
      (∀ m ∈ S₂, eval u₀ (paFace a (k₂.succAbove m)) = 0) →
      (linePoly u₀ v (clearedFaceG 3 CQ a p₁ p₂ k₁)).coeff (S₁.card - 3) *
        (linePoly u₀ v (clearedFaceG 1 CB a p₁ p₂ k₂)).coeff S₂.card =
      (linePoly u₀ v (clearedFaceG 3 CQ a p₁ p₂ k₂)).coeff (S₂.card - 3) *
        (linePoly u₀ v (clearedFaceG 1 CB a p₁ p₂ k₁)).coeff S₁.card)
    (k₀ k₁ k₂ : Fin 5) (u₀ v : Edge5 → K) (hLk0 : eval u₀ (deg3Lpoly CB k₀) ≠ 0)
    (hpa0 : ∀ j : Fin 5, eval u₀ (paFace a j) = 0)
    (hpa_v : ∀ j : Fin 5, eval v (paFace a j) ≠ 0) :
    let r : Fin 5 → K := fun j ↦ -eval u₀ (qbFace p₁ p₂ j) / eval v (paFace a j)
    q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
      (fun m ↦ r (k₁.succAbove m)) * eval u₀ (deg3Lpoly CB k₂) =
    q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
      (fun m ↦ r (k₂.succAbove m)) * eval u₀ (deg3Lpoly CB k₁) := by
  intro r
  have hvanQ3 : ∀ W M, W.card + M.card = 3 → 3 < M.card → CQ W M = 0 := fun W M hd hgt ↦ by omega
  have hvanB1 : ∀ W M, W.card + M.card = 1 → 0 < M.card → CB W M = 0 := fun W M hd hgt ↦ by
    have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp (show M.card = 1 by omega)
    subst hW0; exact hB1m m
  have hl := hlead_eq k₀ k₁ k₂ u₀ v hLk0 Finset.univ Finset.univ (by simp) (by simp)
    (fun m _ ↦ hpa0 _) (fun m _ ↦ hpa0 _)
  have hQ (k : Fin 5) :
      (linePoly u₀ v (clearedFaceG 3 CQ a p₁ p₂ k)).coeff ((Finset.univ : Finset (Fin 4)).card - 3) =
        (∏ m : Fin 4, eval v (paFace a (k.succAbove m))) *
          q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
            (fun m ↦ r (k.succAbove m)) := by
    have hlc := (linePoly_clearedFaceG_coeff 3 CQ a p₁ p₂ k u₀ v Finset.univ
      (fun m _ ↦ hpa0 _) 3 (by simp) hvanQ3).2
    rw [hlc]
    have hcs := coeff_sum_d3_m3 CQ (fun m ↦ eval u₀ (qbFace p₁ p₂ (k.succAbove m)))
      (fun m ↦ eval v (paFace a (k.succAbove m))) (fun m ↦ hpa_v _) Finset.univ 1
    simp only [one_mul, Finset.sdiff_self, Finset.prod_empty, mul_one, Finset.mem_univ, ↓reduceIte] at hcs ⊢
    rw [← hcs]
    refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
    by_cases hcond : W.card + M.card = 3 ∧ M.card = 3
    · have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hW0; simp [hcond]
    · simp [hcond]
  have hL (k : Fin 5) :
      (linePoly u₀ v (clearedFaceG 1 CB a p₁ p₂ k)).coeff (Finset.univ : Finset (Fin 4)).card =
        (∏ m : Fin 4, eval v (paFace a (k.succAbove m))) * eval u₀ (deg3Lpoly CB k) := by
    have hlc := (linePoly_clearedFaceG_coeff 1 CB a p₁ p₂ k u₀ v Finset.univ
      (fun m _ ↦ hpa0 _) 0 (Nat.zero_le _) hvanB1).2
    simp only [Nat.sub_zero, Finset.sdiff_self, Finset.prod_empty, mul_one] at hlc
    rw [hlc]
    have hcs := coeff_sum_d1_m0 CB (fun s ↦ u₀ (faceW2Edge k s))
      (fun m ↦ eval v (paFace a (k.succAbove m))) Finset.univ 1
    simp only [one_mul, mul_one, Finset.prod_const_one] at hcs
    simp only [deg3Lpoly, map_sum, map_mul, eval_C, eval_X]
    rw [← hcs]
    refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
    by_cases hcond : W.card + M.card = 1 ∧ M = ∅
    · rcases hcond with ⟨h1, rfl⟩; simp
    · simp [hcond]
  rw [hQ k₁, hQ k₂, hL k₁, hL k₂] at hl
  have hne : (∏ m : Fin 4, eval v (paFace a (k₁.succAbove m))) *
      (∏ m : Fin 4, eval v (paFace a (k₂.succAbove m))) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hpa_v _)
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hpa_v _)
  have hfac : ((∏ m : Fin 4, eval v (paFace a (k₁.succAbove m))) *
      (∏ m : Fin 4, eval v (paFace a (k₂.succAbove m)))) *
      (q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ r (k₁.succAbove m)) * eval u₀ (deg3Lpoly CB k₂) -
       q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ r (k₂.succAbove m)) * eval u₀ (deg3Lpoly CB k₁)) = 0 := by
    linear_combination hl
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)

private theorem deg3_kill_R4
    (a : Fin 4 → K) (p₁ p₂ : K) (CQ CB : Finset (Fin 6) → Finset (Fin 4) → K)
    (hBw2 : ∃ s : Fin 6, CB {s} ∅ ≠ 0)
    (hlead_univ : ∀ (k₀ k₁ k₂ : Fin 5) (u₀ v : Edge5 → K), eval u₀ (deg3Lpoly CB k₀) ≠ 0 →
      (∀ j : Fin 5, eval u₀ (paFace a j) = 0) → (∀ j : Fin 5, eval v (paFace a j) ≠ 0) →
      let r : Fin 5 → K := fun j ↦ -eval u₀ (qbFace p₁ p₂ j) / eval v (paFace a j)
      q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ r (k₁.succAbove m)) * eval u₀ (deg3Lpoly CB k₂) =
      q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ r (k₂.succAbove m)) * eval u₀ (deg3Lpoly CB k₁))
    (cfg : Fin 3) (c : K) (hpR : R4Active cfg p₁ p₂)
    (ha_cfg : (cfg = 0 ∧ a 0 = c ∧ a 0 ≠ 0 ∧ a 1 = -a 0 ∧ a 2 = 0 ∧ a 3 = 0) ∨
              (cfg = 1 ∧ a 1 = c ∧ a 0 = 0 ∧ a 1 ≠ 0 ∧ a 2 = -a 1 ∧ a 3 = 0) ∨
              (cfg = 2 ∧ a 2 = c ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 2 ≠ 0 ∧ a 3 = -a 2)) :
    ∀ M : Finset (Fin 4), M.card = 3 → CQ ∅ M = 0 := by
  let kr : Fin 5 := match cfg with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4
  have hLkr_ne := aeval_paramR4Poly_w2Linear_ne_zero (K := K) cfg hBw2
  obtain ⟨t, hqb, hLt⟩ := exists_t_R4 cfg c hpR hLkr_ne
  let u₀ := paramR4 cfg c t 0 0 0 0
  have hLkr : eval u₀ (deg3Lpoly CB kr) ≠ 0 := by
    rw [eval_aeval_paramR4Poly cfg c] at hLt
    rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;> exact hLt
  have hpa_eval (t' : Fin 6 → K) (al be ga de : K) (j : Fin 5) :
      eval (paramR4 cfg c t' al be ga de) (paFace a j) = r4Vec cfg al be (be - al) ga de j := by
    rcases ha_cfg with ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩ | ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩ | ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩
    · exact paramR4_paFace_0 ha0 ha1 ha2 ha3 t' al be ga de j
    · exact paramR4_paFace_1 ha0 ha1 ha2 ha3 t' al be ga de j
    · exact paramR4_paFace_2 ha0 ha1 ha2 ha3 t' al be ga de j
  have hpa_u0 (j : Fin 5) : eval u₀ (paFace a j) = 0 := by
    rw [hpa_eval]
    rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;>
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
      simp [r4Vec]
  let q0 : K := -eval u₀ (qbFace p₁ p₂ (match cfg with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2))
  let q1 : K := -eval u₀ (qbFace p₁ p₂ (match cfg with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3))
  let q2 : K := -eval u₀ (qbFace p₁ p₂ (match cfg with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4))
  let q3 : K := -eval u₀ (qbFace p₁ p₂ (match cfg with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0))
  let q4 : K := -eval u₀ (qbFace p₁ p₂ (match cfg with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 1))
  have hq0 : q0 ≠ 0 := by rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;> exact neg_ne_zero.mpr (hqb _)
  have hq1 : q1 ≠ 0 := by rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;> exact neg_ne_zero.mpr (hqb _)
  have hq2 : q2 ≠ 0 := by rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;> exact neg_ne_zero.mpr (hqb _)
  have hq3 : q3 ≠ 0 := by rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;> exact neg_ne_zero.mpr (hqb _)
  have hq4 : q4 ≠ 0 := by rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;> exact neg_ne_zero.mpr (hqb _)
  have hdiv_r4 (x y : K) (hx : x ≠ 0) : x / (x / y) = y := by
    rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ y hx]
  have hall (al be y₃ y₄ : K) (hal : al ≠ 0) (hbe : be ≠ 0) (hab : be ≠ al) (k₁ k₂ : Fin 5) :
      let r := r4Vec cfg (q0 / al) (q1 / be) (q2 / (be - al)) y₃ y₄
      q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ r (k₁.succAbove m)) * eval u₀ (deg3Lpoly CB k₂) =
      q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ r (k₂.succAbove m)) * eval u₀ (deg3Lpoly CB k₁) := by
    have hnz (z₃ z₄ : K) (hz3 : z₃ ≠ 0) (hz4 : z₄ ≠ 0) :
        let r := r4Vec cfg (q0 / al) (q1 / be) (q2 / (be - al)) z₃ z₄
        q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
          (fun m ↦ r (k₁.succAbove m)) * eval u₀ (deg3Lpoly CB k₂) =
        q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
          (fun m ↦ r (k₂.succAbove m)) * eval u₀ (deg3Lpoly CB k₁) := by
      let ga := q3 / z₃; let de := q4 / z₄
      let v : Edge5 → K := paramR4 cfg c 0 al be ga de
      have hba : be - al ≠ 0 := sub_ne_zero.mpr hab
      have hga : ga ≠ 0 := div_ne_zero hq3 hz3
      have hde : de ≠ 0 := div_ne_zero hq4 hz4
      have hpa_v_ne (j : Fin 5) : eval v (paFace a j) ≠ 0 := by
        rw [hpa_eval]
        rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;>
          rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
          simp [r4Vec, hal, hbe, hba, hga, hde]
      have hl := hlead_univ kr k₁ k₂ u₀ v hLkr hpa_u0 hpa_v_ne
      have hrat : (fun j : Fin 5 ↦ -eval u₀ (qbFace p₁ p₂ j) / eval v (paFace a j)) =
          r4Vec cfg (q0 / al) (q1 / be) (q2 / (be - al)) z₃ z₄ := by
        funext j; rw [hpa_eval]
        rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;>
          rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
          dsimp only [r4Vec, q0, q1, q2, q3, q4, ga, de, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
          exact hdiv_r4 _ _ (neg_ne_zero.mpr (hqb _))
      have hrat' (j : Fin 5) := congrFun hrat j
      simpa only [hrat'] using hl
    let Rpoly (j : Fin 5) : MvPolynomial (Fin 2) K :=
      match cfg with
      | ⟨0, _⟩ => match j with
        | ⟨0, _⟩ => MvPolynomial.C (q0 / al) | ⟨1, _⟩ => MvPolynomial.C (q1 / be)
        | ⟨2, _⟩ => MvPolynomial.C (q2 / (be - al)) | ⟨3, _⟩ => X 0 | ⟨4, _⟩ => X 1
      | ⟨1, _⟩ => match j with
        | ⟨0, _⟩ => X 0 | ⟨1, _⟩ => MvPolynomial.C (q0 / al)
        | ⟨2, _⟩ => MvPolynomial.C (q1 / be) | ⟨3, _⟩ => MvPolynomial.C (q2 / (be - al)) | ⟨4, _⟩ => X 1
      | ⟨2, _⟩ => match j with
        | ⟨0, _⟩ => X 0 | ⟨1, _⟩ => X 1 | ⟨2, _⟩ => MvPolynomial.C (q0 / al)
        | ⟨3, _⟩ => MvPolynomial.C (q1 / be) | ⟨4, _⟩ => MvPolynomial.C (q2 / (be - al))
    let D : MvPolynomial (Fin 2) K :=
      q3EvalMv (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ Rpoly (k₁.succAbove m)) * MvPolynomial.C (eval u₀ (deg3Lpoly CB k₂)) -
      q3EvalMv (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ Rpoly (k₂.succAbove m)) * MvPolynomial.C (eval u₀ (deg3Lpoly CB k₁))
    have hev_D (y : Fin 2 → K) : eval y D =
        q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
          (fun m ↦ r4Vec cfg (q0 / al) (q1 / be) (q2 / (be - al)) (y 0) (y 1) (k₁.succAbove m)) * eval u₀ (deg3Lpoly CB k₂) -
        q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
          (fun m ↦ r4Vec cfg (q0 / al) (q1 / be) (q2 / (be - al)) (y 0) (y 1) (k₂.succAbove m)) * eval u₀ (deg3Lpoly CB k₁) := by
      simp only [D, map_sub, map_mul, eval_C, eval_q3EvalMv]
      have hr (j : Fin 5) : eval y (Rpoly j) = r4Vec cfg (q0 / al) (q1 / be) (q2 / (be - al)) (y 0) (y 1) j := by
        rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;>
          rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
          simp only [Rpoly, r4Vec, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [hr]
    have hmul : D * (X 0 * X 1) = 0 := by
      apply MvPolynomial.funext; intro y; rw [map_mul, map_zero]
      by_cases hy : y 0 ≠ 0 ∧ y 1 ≠ 0
      · rw [hev_D, sub_eq_zero.mpr (hnz (y 0) (y 1) hy.1 hy.2), zero_mul]
      · have hX0 : eval y (X 0 * X 1 : MvPolynomial (Fin 2) K) = 0 := by
          simp only [map_mul, eval_X]; by_contra hne
          exact hy ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩
        rw [hX0, mul_zero]
    have hD0 : D = 0 := (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))
    have h := congrArg (MvPolynomial.eval ![y₃, y₄]) hD0
    rw [hev_D, map_zero] at h
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using sub_eq_zero.mp h
  obtain ⟨h0, h1, h2, h3⟩ := kill_deg3_R4_const cfg hq0 hq1 hq2
    (c := fun k ↦ eval u₀ (deg3Lpoly CB k))
    (by rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;> exact hLkr)
    hall
  exact deg3_finish CQ h0 h1 h2 h3

private theorem deg3_kill_omit0
    {a : Fin 4 → K} (ha_sum : ∑ m : Fin 4, a m = 0)
    (ha0 : a 0 ≠ 0) (h23 : a 2 ≠ 0 ∨ a 3 ≠ 0)
    (hnalt : ¬ (a 0 + a 1 = 0 ∧ a 1 + a 2 = 0))
    {p₁ p₂ : K} (hact : ∀ q : Fin 4, IsActiveSlot a p₁ p₂ q)
    (CQ CB : Finset (Fin 6) → Finset (Fin 4) → K)
    (hB1m : ∀ m : Fin 4, CB ∅ {m} = 0)
    (hBw2 : ∃ s : Fin 6, CB {s} ∅ ≠ 0)
    (hlead_eq : ∀ (k₀ k₁ k₂ : Fin 5) (u₀ v : Edge5 → K), eval u₀ (deg3Lpoly CB k₀) ≠ 0 →
      ∀ (S₁ S₂ : Finset (Fin 4)), 3 ≤ S₁.card → 3 ≤ S₂.card →
      (∀ m ∈ S₁, eval u₀ (paFace a (k₁.succAbove m)) = 0) →
      (∀ m ∈ S₂, eval u₀ (paFace a (k₂.succAbove m)) = 0) →
      (linePoly u₀ v (clearedFaceG 3 CQ a p₁ p₂ k₁)).coeff (S₁.card - 3) *
        (linePoly u₀ v (clearedFaceG 1 CB a p₁ p₂ k₂)).coeff S₂.card =
      (linePoly u₀ v (clearedFaceG 3 CQ a p₁ p₂ k₂)).coeff (S₂.card - 3) *
        (linePoly u₀ v (clearedFaceG 1 CB a p₁ p₂ k₁)).coeff S₁.card) :
    ∀ M : Finset (Fin 4), M.card = 3 → CQ ∅ M = 0 := by
  have hvanQ3 : ∀ W M, W.card + M.card = 3 → 3 < M.card → CQ W M = 0 := fun W M hd hgt ↦ by omega
  have hvanB1 : ∀ W M, W.card + M.card = 1 → 0 < M.card → CB W M = 0 := fun W M hd hgt ↦ by
    have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp (show M.card = 1 by omega)
    subst hW0; exact hB1m m
  obtain ⟨j, hj, hLj_ne⟩ := exists_w2Linear_ne_zero_paramOmit0 ha0 h23 hBw2
  obtain ⟨t, hpa0, hqb, hLt⟩ := exists_t_omit0 ha_sum ha0 h23 hnalt hact hLj_ne
  let u₀ := paramOmit0 a t 0
  have hLj : eval u₀ (deg3Lpoly CB j) ≠ 0 := by simpa only [u₀, deg3Lpoly, eval_aeval_paramOmit0Poly] using hLt
  have hnz (r₁ r₂ r₃ r₄ : K) (hr1 : r₁ ≠ 0) (hr2 : r₂ ≠ 0) (hr3 : r₃ ≠ 0) (hr4 : r₄ ≠ 0) :
      q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) ((0 : Fin 5).succAbove m)) * eval u₀ (deg3Lpoly CB j) =
      q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) (j.succAbove m)) * eval u₀ (deg3Lpoly CB 0) := by
    let qv : Fin 4 → K := fun i ↦ eval u₀ (qbFace p₁ p₂ ((0 : Fin 5).succAbove i))
    let w : Fin 4 → K := ![(-qv 0) / r₁, (-qv 1) / r₂, (-qv 2) / r₃, (-qv 3) / r₄]
    have hw : ∀ i : Fin 4, w i ≠ 0 := fun i ↦ by
      fin_cases i
      · exact div_ne_zero (neg_ne_zero.mpr (hqb 0)) hr1
      · exact div_ne_zero (neg_ne_zero.mpr (hqb 1)) hr2
      · exact div_ne_zero (neg_ne_zero.mpr (hqb 2)) hr3
      · exact div_ne_zero (neg_ne_zero.mpr (hqb 3)) hr4
    let v : Edge5 → K := paramOmit0 a 0 w
    have hpa_u0 (i : Fin 4) : eval u₀ (paFace a ((0 : Fin 5).succAbove i)) = 0 := paramOmit0_paFace ha0 t 0 i
    have hpa_v (i : Fin 4) : eval v (paFace a ((0 : Fin 5).succAbove i)) = w i := paramOmit0_paFace ha0 0 w i
    have hS0 : ∀ m ∈ (Finset.univ : Finset (Fin 4)), eval u₀ (paFace a ((0 : Fin 5).succAbove m)) = 0 :=
      fun m _ ↦ hpa_u0 m
    have hSj : ∀ m ∈ (Finset.univ.erase (0 : Fin 4)), eval u₀ (paFace a (j.succAbove m)) = 0 := fun m hm ↦ by
      have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
      have hex : ∃ i : Fin 4, j.succAbove m = (0 : Fin 5).succAbove i := by
        rcases hj with rfl | rfl | rfl <;> fin_cases m <;>
          first | exact absurd rfl hm0 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
      obtain ⟨i, hi⟩ := hex; rw [hi]; exact hpa_u0 i
    have hl := hlead_eq j 0 j u₀ v hLj Finset.univ (Finset.univ.erase 0) (by simp) (by simp) hS0 hSj
    have hdiv0 (x y : K) (hx : x ≠ 0) : -x / (-x / y) = y := by
      rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ y (neg_ne_zero.mpr hx)]
    have hrat (i : Fin 4) : -qv i / w i = (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) ((0 : Fin 5).succAbove i) := by
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact hdiv0 (qv 0) r₁ (hqb 0)
      · exact hdiv0 (qv 1) r₂ (hqb 1)
      · exact hdiv0 (qv 2) r₃ (hqb 2)
      · exact hdiv0 (qv 3) r₄ (hqb 3)
    have hQ0 : (linePoly u₀ v (clearedFaceG 3 CQ a p₁ p₂ 0)).coeff ((Finset.univ : Finset (Fin 4)).card - 3) =
        (∏ m : Fin 4, w m) *
          q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
            (fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) ((0 : Fin 5).succAbove m)) := by
      have hlc := (linePoly_clearedFaceG_coeff 3 CQ a p₁ p₂ 0 u₀ v Finset.univ hS0 3 (by simp) hvanQ3).2
      rw [hlc]
      have hcs := coeff_sum_d3_m3 CQ qv w hw Finset.univ 1
      simp only [one_mul, Finset.sdiff_self, Finset.prod_empty, mul_one, Finset.mem_univ, ↓reduceIte, hrat] at hcs ⊢
      rw [← hcs]
      refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
      by_cases hc : W.card + M.card = 3 ∧ M.card = 3
      · have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hW0
        simp only [hc, Finset.prod_empty, mul_one, qv, hpa_v]
      · simp [hc]
    have hL0 : (linePoly u₀ v (clearedFaceG 1 CB a p₁ p₂ 0)).coeff (Finset.univ : Finset (Fin 4)).card =
        (∏ m : Fin 4, w m) * eval u₀ (deg3Lpoly CB 0) := by
      have hlc := (linePoly_clearedFaceG_coeff 1 CB a p₁ p₂ 0 u₀ v Finset.univ hS0 0 (Nat.zero_le _) hvanB1).2
      simp only [Nat.sub_zero, Finset.sdiff_self, Finset.prod_empty, mul_one] at hlc
      rw [hlc]
      have hcs := coeff_sum_d1_m0 CB (fun s ↦ u₀ (faceW2Edge 0 s)) w Finset.univ 1
      simp only [one_mul, mul_one, Finset.prod_const_one] at hcs
      have hL_ev : eval u₀ (deg3Lpoly CB 0) = ∑ s : Fin 6, CB {s} ∅ * u₀ (faceW2Edge 0 s) := by
        simp [deg3Lpoly]
      rw [hL_ev, ← hcs]
      refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
      by_cases hc : W.card + M.card = 1 ∧ M = ∅
      · rcases hc with ⟨h1, rfl⟩
        simp only [Finset.card_empty, add_zero, Finset.empty_subset, and_self,
          Finset.prod_empty, mul_one, Finset.sdiff_empty, hpa_v]
      · simp [hc]
    have hjsa0 : j.succAbove 0 = 0 := by rcases hj with rfl | rfl | rfl <;> rfl
    have hdiff_j : Finset.univ \ (Finset.univ.erase (0 : Fin 4)) = {0} := by decide
    have hpa_v_j (m : Fin 4) (hm : m ∈ Finset.univ.erase (0 : Fin 4)) :
        eval v (paFace a (j.succAbove m)) ≠ 0 := by
      have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
      have hex : ∃ i : Fin 4, j.succAbove m = (0 : Fin 5).succAbove i := by
        rcases hj with rfl | rfl | rfl <;> fin_cases m <;>
          first | exact absurd rfl hm0 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
      obtain ⟨i, hi⟩ := hex; rw [hi, hpa_v i]; exact hw i
    have hrat_j (m : Fin 4) :
        (if m ∈ Finset.univ.erase (0 : Fin 4) then
          -eval u₀ (qbFace p₁ p₂ (j.succAbove m)) / eval v (paFace a (j.succAbove m)) else 0) =
        (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) (j.succAbove m) := by
      by_cases hm : m = 0
      · subst hm; simp [hjsa0]
      · rw [ite_eq_left (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩)]
        have hex : ∃ i : Fin 4, j.succAbove m = (0 : Fin 5).succAbove i := by
          rcases hj with rfl | rfl | rfl <;> fin_cases m <;>
            first | exact absurd rfl hm | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
        obtain ⟨i, hi⟩ := hex; rw [hi, hpa_v i]; exact hrat i
    have hQj : (linePoly u₀ v (clearedFaceG 3 CQ a p₁ p₂ j)).coeff ((Finset.univ.erase (0 : Fin 4)).card - 3) =
        eval u₀ (paFace a 0) * (∏ m ∈ Finset.univ.erase (0 : Fin 4), eval v (paFace a (j.succAbove m))) *
          q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
            (fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) (j.succAbove m)) := by
      have hlc := (linePoly_clearedFaceG_coeff 3 CQ a p₁ p₂ j u₀ v (Finset.univ.erase 0) hSj 3 (by simp) hvanQ3).2
      rw [hlc, hdiff_j, Finset.prod_singleton, hjsa0]
      let wj : Fin 4 → K := fun m ↦ if m = 0 then 1 else eval v (paFace a (j.succAbove m))
      have hwj : ∀ m : Fin 4, wj m ≠ 0 := fun m ↦ by
        by_cases hm : m = 0
        · simp [wj, hm]
        · simp only [wj, hm, ↓reduceIte]; exact hpa_v_j m (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩)
      have hcs := coeff_sum_d3_m3 CQ (fun m ↦ eval u₀ (qbFace p₁ p₂ (j.succAbove m))) wj hwj
        (Finset.univ.erase 0) (eval u₀ (paFace a 0))
      have hpr_eq : (∏ m ∈ Finset.univ.erase (0 : Fin 4), wj m) =
          ∏ m ∈ Finset.univ.erase (0 : Fin 4), eval v (paFace a (j.succAbove m)) :=
        Finset.prod_congr rfl fun m hm ↦ by simp [wj, (Finset.mem_erase.mp hm).1]
      have harg_eq : (fun m : Fin 4 ↦ if m ∈ Finset.univ.erase (0 : Fin 4) then
          -eval u₀ (qbFace p₁ p₂ (j.succAbove m)) / wj m else 0) =
          fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) (j.succAbove m) := by
        funext m; rw [← hrat_j m]
        by_cases hm : m = 0
        · subst hm; simp
        · simp [wj, hm]
      rw [hpr_eq, harg_eq] at hcs
      rw [← hcs]
      refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
      by_cases hc : W.card + M.card = 3 ∧ M.card = 3 ∧ M ⊆ Finset.univ.erase 0
      · have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hW0; simp only [hc, Finset.prod_empty, mul_one]
        have hpr_sdiff : (∏ m ∈ Finset.univ.erase (0 : Fin 4) \ M, eval v (paFace a (j.succAbove m))) =
            ∏ m ∈ Finset.univ.erase (0 : Fin 4) \ M, wj m :=
          Finset.prod_congr rfl fun m hm ↦ by simp [wj, (Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).1]
        rw [hpr_sdiff]
      · simp [hc]
    have hLj_eq : (linePoly u₀ v (clearedFaceG 1 CB a p₁ p₂ j)).coeff (Finset.univ.erase (0 : Fin 4)).card =
        eval u₀ (paFace a 0) * (∏ m ∈ Finset.univ.erase (0 : Fin 4), eval v (paFace a (j.succAbove m))) *
          eval u₀ (deg3Lpoly CB j) := by
      have hlc := (linePoly_clearedFaceG_coeff 1 CB a p₁ p₂ j u₀ v (Finset.univ.erase 0) hSj 0 (Nat.zero_le _) hvanB1).2
      simp only [Nat.sub_zero, hdiff_j, Finset.prod_singleton, hjsa0] at hlc
      rw [hlc]
      have hcs := coeff_sum_d1_m0 CB (fun s ↦ u₀ (faceW2Edge j s))
        (fun m ↦ eval v (paFace a (j.succAbove m))) (Finset.univ.erase 0) (eval u₀ (paFace a 0))
      have hL_ev : eval u₀ (deg3Lpoly CB j) = ∑ s : Fin 6, CB {s} ∅ * u₀ (faceW2Edge j s) := by simp [deg3Lpoly]
      rw [hL_ev, ← hcs]
      refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
      by_cases hc : W.card + M.card = 1 ∧ M = ∅
      · rcases hc with ⟨h1, rfl⟩; simp
      · split_ifs with h
        · exact absurd ⟨h.1, Finset.card_eq_zero.mp h.2.1⟩ hc
        · rfl
    rw [hQ0, hQj, hL0, hLj_eq] at hl
    have hne : (∏ m : Fin 4, w m) * (eval u₀ (paFace a 0) *
        ∏ m ∈ Finset.univ.erase (0 : Fin 4), eval v (paFace a (j.succAbove m))) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hw m)
        (mul_ne_zero hpa0 (Finset.prod_ne_zero_iff.mpr fun m hm ↦ hpa_v_j m hm))
    have hfac : ((∏ m : Fin 4, w m) * (eval u₀ (paFace a 0) *
        ∏ m ∈ Finset.univ.erase (0 : Fin 4), eval v (paFace a (j.succAbove m)))) *
        (q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
          (fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) ((0 : Fin 5).succAbove m)) * eval u₀ (deg3Lpoly CB j) -
         q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
          (fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) (j.succAbove m)) * eval u₀ (deg3Lpoly CB 0)) = 0 := by
      linear_combination hl
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)
  have hall (r₁ r₂ r₃ r₄ : K) :
      q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) ((0 : Fin 5).succAbove m)) * eval u₀ (deg3Lpoly CB j) =
      q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) (j.succAbove m)) * eval u₀ (deg3Lpoly CB 0) := by
    let Rpoly (i : Fin 5) : MvPolynomial (Fin 4) K :=
      match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => X 0 | ⟨2, _⟩ => X 1 | ⟨3, _⟩ => X 2 | ⟨4, _⟩ => X 3
    let D : MvPolynomial (Fin 4) K :=
      q3EvalMv (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ Rpoly ((0 : Fin 5).succAbove m)) * MvPolynomial.C (eval u₀ (deg3Lpoly CB j)) -
      q3EvalMv (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ Rpoly (j.succAbove m)) * MvPolynomial.C (eval u₀ (deg3Lpoly CB 0))
    have hev_D (y : Fin 4 → K) : eval y D =
        q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
          (fun m ↦ (![0, y 0, y 1, y 2, y 3] : Fin 5 → K) ((0 : Fin 5).succAbove m)) * eval u₀ (deg3Lpoly CB j) -
        q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
          (fun m ↦ (![0, y 0, y 1, y 2, y 3] : Fin 5 → K) (j.succAbove m)) * eval u₀ (deg3Lpoly CB 0) := by
      simp only [D, map_sub, map_mul, eval_C, eval_q3EvalMv]
      have hr (i : Fin 5) : eval y (Rpoly i) = (![0, y 0, y 1, y 2, y 3] : Fin 5 → K) i := by
        fin_cases i <;> simp [Rpoly]
      simp only [hr]
    have hmul : D * (X 0 * X 1 * X 2 * X 3) = 0 := by
      apply MvPolynomial.funext; intro y; rw [map_mul, map_zero]
      by_cases hy : y 0 ≠ 0 ∧ y 1 ≠ 0 ∧ y 2 ≠ 0 ∧ y 3 ≠ 0
      · rw [hev_D, sub_eq_zero.mpr (hnz (y 0) (y 1) (y 2) (y 3) hy.1 hy.2.1 hy.2.2.1 hy.2.2.2), zero_mul]
      · have hX0 : eval y (X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) K) = 0 := by
          simp only [map_mul, eval_X]; by_contra hne
          exact hy ⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne)),
            right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne)),
            right_ne_zero_of_mul (left_ne_zero_of_mul hne), right_ne_zero_of_mul hne⟩
        rw [hX0, mul_zero]
    have hD0 : D = 0 := (mul_eq_zero.mp hmul).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (X_ne_zero 2)) (X_ne_zero 3))
    have h := congrArg (MvPolynomial.eval ![r₁, r₂, r₃, r₄]) hD0
    rw [hev_D, map_zero] at h
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using sub_eq_zero.mp h
  obtain ⟨h0, h1, h2, h3⟩ := kill_deg3_omit0_const hLj hj hall
  exact deg3_finish CQ h0 h1 h2 h3

private theorem deg3_kill_alt
    {a : Fin 4 → K} (ha_sum : ∑ m : Fin 4, a m = 0)
    (ha0 : a 0 ≠ 0) (ha1 : a 1 = -a 0) (ha2 : a 2 = a 0) (ha3 : a 3 = -a 0)
    {p₁ p₂ : K} (hact : ∀ q : Fin 4, IsActiveSlot a p₁ p₂ q)
    (CQ CB : Finset (Fin 6) → Finset (Fin 4) → K)
    (hBw2 : ∃ s : Fin 6, CB {s} ∅ ≠ 0)
    (hlead_univ : ∀ (k₀ k₁ k₂ : Fin 5) (u₀ v : Edge5 → K), eval u₀ (deg3Lpoly CB k₀) ≠ 0 →
      (∀ j : Fin 5, eval u₀ (paFace a j) = 0) → (∀ j : Fin 5, eval v (paFace a j) ≠ 0) →
      let r : Fin 5 → K := fun j ↦ -eval u₀ (qbFace p₁ p₂ j) / eval v (paFace a j)
      q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ r (k₁.succAbove m)) * eval u₀ (deg3Lpoly CB k₂) =
      q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ r (k₂.succAbove m)) * eval u₀ (deg3Lpoly CB k₁)) :
    ∀ M : Finset (Fin 4), M.card = 3 → CQ ∅ M = 0 := by
  have hL0_ne := aeval_paramOmit0Poly_w2Linear_zero_ne_zero a hBw2
  have hL4_ne := aeval_paramOmit0Poly_w2Linear_four_ne_zero_of_alt ha0 ha1 ha2 ha3 hBw2
  obtain ⟨t, hqb, hprod⟩ := exists_t_alt ha0 ha1 ha2 ha3 hact (mul_ne_zero hL0_ne hL4_ne)
  let u₀ := paramOmit0 a t 0
  have hL0 : eval u₀ (deg3Lpoly CB 0) ≠ 0 := by
    have := left_ne_zero_of_mul (by simpa only [map_mul] using hprod)
    simpa only [u₀, deg3Lpoly, eval_aeval_paramOmit0Poly] using this
  have hL4 : eval u₀ (deg3Lpoly CB 4) ≠ 0 := by
    have := right_ne_zero_of_mul (by simpa only [map_mul] using hprod)
    simpa only [u₀, deg3Lpoly, eval_aeval_paramOmit0Poly] using this
  have hpa_u0 (j : Fin 5) : eval u₀ (paFace a j) = 0 := by
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · rw [paramOmit0_paFace_zero ha_sum ha0 t 0]; simp [ha1, ha2, ha3]
    · exact paramOmit0_paFace ha0 t 0 0
    · exact paramOmit0_paFace ha0 t 0 1
    · exact paramOmit0_paFace ha0 t 0 2
    · exact paramOmit0_paFace ha0 t 0 3
  have halt_eq (w : Fin 4 → K) (hw_alt : w 0 - w 1 + w 2 - w 3 ≠ 0) (hw : ∀ i : Fin 4, w i ≠ 0) :
      let W5 : Fin 5 → K := ![w 0 - w 1 + w 2 - w 3, w 0, w 1, w 2, w 3]
      let r : Fin 5 → K := fun j ↦ -eval u₀ (qbFace p₁ p₂ j) / W5 j
      q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ r ((0 : Fin 5).succAbove m)) * eval u₀ (deg3Lpoly CB 4) =
      q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ r ((4 : Fin 5).succAbove m)) * eval u₀ (deg3Lpoly CB 0) := by
    intro W5 r
    let v : Edge5 → K := paramOmit0 a 0 w
    have hpa_v (j : Fin 5) : eval v (paFace a j) = W5 j := by
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
      · rw [paramOmit0_paFace_zero ha_sum ha0 0 w]
        simp only [W5, Pi.zero_apply, ha1, ha2, ha3, Matrix.cons_val_zero]; field_simp [ha0]; ring
      · simpa [W5] using paramOmit0_paFace ha0 0 w 0
      · simpa [W5] using paramOmit0_paFace ha0 0 w 1
      · simpa [W5] using paramOmit0_paFace ha0 0 w 2
      · simpa [W5] using paramOmit0_paFace ha0 0 w 3
    have hpa_v_ne (j : Fin 5) : eval v (paFace a j) ≠ 0 := by
      rw [hpa_v]; fin_cases j <;> simp [W5, hw_alt, hw 0, hw 1, hw 2, hw 3]
    have h := hlead_univ 0 0 4 u₀ v hL0 hpa_u0 hpa_v_ne
    simpa only [r, hpa_v] using h
  let q : Fin 5 → K := fun j ↦ -eval u₀ (qbFace p₁ p₂ j)
  have hq : ∀ j : Fin 5, q j ≠ 0 := fun j ↦ neg_ne_zero.mpr (hqb j)
  let t0 := CQ ∅ {0, 1, 2}; let t1 := CQ ∅ {0, 1, 3}; let t2 := CQ ∅ {0, 2, 3}; let t3 := CQ ∅ {1, 2, 3}
  let W0 : MvPolynomial (Fin 4) K := X 0 - X 1 + X 2 - X 3
  let P4 : MvPolynomial (Fin 4) K :=
    (MvPolynomial.C (t0 * q 1 * q 2 * q 3 * eval u₀ (deg3Lpoly CB 4)) * (X 3 * W0) +
     MvPolynomial.C (t1 * q 1 * q 2 * q 4 * eval u₀ (deg3Lpoly CB 4)) * (X 2 * W0) +
     MvPolynomial.C (t2 * q 1 * q 3 * q 4 * eval u₀ (deg3Lpoly CB 4)) * (X 1 * W0) +
     MvPolynomial.C (t3 * q 2 * q 3 * q 4 * eval u₀ (deg3Lpoly CB 4)) * (X 0 * W0)) -
    (MvPolynomial.C (t0 * q 0 * q 1 * q 2 * eval u₀ (deg3Lpoly CB 0)) * (X 2 * X 3) +
     MvPolynomial.C (t1 * q 0 * q 1 * q 3 * eval u₀ (deg3Lpoly CB 0)) * (X 1 * X 3) +
     MvPolynomial.C (t2 * q 0 * q 2 * q 3 * eval u₀ (deg3Lpoly CB 0)) * (X 0 * X 3) +
     MvPolynomial.C (t3 * q 1 * q 2 * q 3 * eval u₀ (deg3Lpoly CB 0)) * (X 3 * W0))
  have hP4_0 : P4 = 0 := by
    let D4 : MvPolynomial (Fin 4) K := X 0 * X 1 * X 2 * X 3 * W0
    have hD4_ne : D4 ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval ![1, 1, 1, 2]) h0
      simp [D4, W0] at hev; norm_num at hev
    have hmul : P4 * D4 = 0 := by
      apply MvPolynomial.funext; intro y; rw [map_mul, map_zero]
      by_cases hy : y 0 ≠ 0 ∧ y 1 ≠ 0 ∧ y 2 ≠ 0 ∧ y 3 ≠ 0 ∧ y 0 - y 1 + y 2 - y 3 ≠ 0
      · have hr := halt_eq y hy.2.2.2.2 (fun i ↦ by fin_cases i <;> [exact hy.1; exact hy.2.1; exact hy.2.2.1; exact hy.2.2.2.1])
        have hP0 : eval y P4 = 0 := by
          simp only [P4, W0, map_sub, map_add, map_mul, eval_C, eval_X]
          simp only [q3Eval, fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03,
            fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hr
          have hm := congrArg (fun z ↦ y 0 * y 1 * y 2 * y 3 * (y 0 - y 1 + y 2 - y 3) * z) hr
          field_simp [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2] at hm
          linear_combination hm
        rw [hP0, zero_mul]
      · have hD0 : eval y D4 = 0 := by
          simp only [D4, W0, map_mul, map_sub, map_add, eval_X]; by_contra hne
          exact hy ⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne))),
            right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne))),
            right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne)),
            right_ne_zero_of_mul (left_ne_zero_of_mul hne), right_ne_zero_of_mul hne⟩
        rw [hD0, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_right hD4_ne
  have e1 := congrArg (MvPolynomial.eval ![0, 0, 1, 0]) hP4_0
  have e2 := congrArg (MvPolynomial.eval ![0, 1, 0, 0]) hP4_0
  have e3 := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) hP4_0
  have e0 := congrArg (MvPolynomial.eval ![0, 0, 0, 1]) hP4_0
  simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, P4, W0] at e0 e1 e2 e3
  have ht1 : t1 = 0 :=
    (mul_eq_zero.mp (by linear_combination e1 : t1 * (q 1 * q 2 * q 4 * eval u₀ (deg3Lpoly CB 4)) = 0)).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (hq 1) (hq 2)) (hq 4)) hL4)
  have ht2 : t2 = 0 :=
    (mul_eq_zero.mp (by linear_combination e2 : t2 * (q 1 * q 3 * q 4 * eval u₀ (deg3Lpoly CB 4)) = 0)).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (hq 1) (hq 3)) (hq 4)) hL4)
  have ht3 : t3 = 0 :=
    (mul_eq_zero.mp (by linear_combination e3 : t3 * (q 2 * q 3 * q 4 * eval u₀ (deg3Lpoly CB 4)) = 0)).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (hq 2) (hq 3)) (hq 4)) hL4)
  simp only [ht3] at e0
  have ht0 : t0 = 0 :=
    (mul_eq_zero.mp (by linear_combination -e0 : t0 * (q 1 * q 2 * q 3 * eval u₀ (deg3Lpoly CB 4)) = 0)).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (hq 1) (hq 2)) (hq 3)) hL4)
  exact deg3_finish CQ ht0 ht1 ht2 ht3

private theorem deg3_kill_omit4
    {a : Fin 4 → K} (ha_sum : ∑ m : Fin 4, a m = 0)
    (ha0 : a 0 = 0) (ha1 : a 1 ≠ 0) (ha3 : a 3 ≠ 0)
    {p₁ p₂ : K} (hact : ∀ q : Fin 4, IsActiveSlot a p₁ p₂ q)
    (CQ CB : Finset (Fin 6) → Finset (Fin 4) → K)
    (hB1m : ∀ m : Fin 4, CB ∅ {m} = 0)
    (hBw2 : ∃ s : Fin 6, CB {s} ∅ ≠ 0)
    (hlead_eq : ∀ (k₀ k₁ k₂ : Fin 5) (u₀ v : Edge5 → K), eval u₀ (deg3Lpoly CB k₀) ≠ 0 →
      ∀ (S₁ S₂ : Finset (Fin 4)), 3 ≤ S₁.card → 3 ≤ S₂.card →
      (∀ m ∈ S₁, eval u₀ (paFace a (k₁.succAbove m)) = 0) →
      (∀ m ∈ S₂, eval u₀ (paFace a (k₂.succAbove m)) = 0) →
      (linePoly u₀ v (clearedFaceG 3 CQ a p₁ p₂ k₁)).coeff (S₁.card - 3) *
        (linePoly u₀ v (clearedFaceG 1 CB a p₁ p₂ k₂)).coeff S₂.card =
      (linePoly u₀ v (clearedFaceG 3 CQ a p₁ p₂ k₂)).coeff (S₂.card - 3) *
        (linePoly u₀ v (clearedFaceG 1 CB a p₁ p₂ k₁)).coeff S₁.card) :
    ∀ M : Finset (Fin 4), M.card = 3 → CQ ∅ M = 0 := by
  have hvanQ3 : ∀ W M, W.card + M.card = 3 → 3 < M.card → CQ W M = 0 := fun W M hd hgt ↦ by omega
  have hvanB1 : ∀ W M, W.card + M.card = 1 → 0 < M.card → CB W M = 0 := fun W M hd hgt ↦ by
    have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp (show M.card = 1 by omega)
    subst hW0; exact hB1m m
  obtain ⟨j, hj, hLj_ne⟩ := exists_w2Linear_ne_zero_paramOmit4 ha0 ha1 ha3 hBw2
  obtain ⟨t, hpa4, hqb, hLt⟩ := exists_t_omit4 ha_sum ha0 ha1 ha3 hact hLj_ne
  let u₀ := paramOmit4 a t 0
  have hLj : eval u₀ (deg3Lpoly CB j) ≠ 0 := by simpa only [u₀, deg3Lpoly, eval_aeval_paramOmit4Poly] using hLt
  have hnz (r₀ r₁ r₂ r₃ : K) (hr0 : r₀ ≠ 0) (hr1 : r₁ ≠ 0) (hr2 : r₂ ≠ 0) (hr3 : r₃ ≠ 0) :
      q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ (![r₀, r₁, r₂, r₃, 0] : Fin 5 → K) ((4 : Fin 5).succAbove m)) * eval u₀ (deg3Lpoly CB j) =
      q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ (![r₀, r₁, r₂, r₃, 0] : Fin 5 → K) (j.succAbove m)) * eval u₀ (deg3Lpoly CB 4) := by
    let qv : Fin 4 → K := fun i ↦ eval u₀ (qbFace p₁ p₂ ((4 : Fin 5).succAbove i))
    let w : Fin 4 → K := ![(-qv 0) / r₀, (-qv 1) / r₁, (-qv 2) / r₂, (-qv 3) / r₃]
    have hw : ∀ i : Fin 4, w i ≠ 0 := fun i ↦ by
      fin_cases i
      · exact div_ne_zero (neg_ne_zero.mpr (hqb 0)) hr0
      · exact div_ne_zero (neg_ne_zero.mpr (hqb 1)) hr1
      · exact div_ne_zero (neg_ne_zero.mpr (hqb 2)) hr2
      · exact div_ne_zero (neg_ne_zero.mpr (hqb 3)) hr3
    let v : Edge5 → K := paramOmit4 a 0 w
    have hpa_u0 (i : Fin 4) : eval u₀ (paFace a ((4 : Fin 5).succAbove i)) = 0 := paramOmit4_paFace ha3 t 0 i
    have hpa_v (i : Fin 4) : eval v (paFace a ((4 : Fin 5).succAbove i)) = w i := paramOmit4_paFace ha3 0 w i
    have hS4 : ∀ m ∈ (Finset.univ : Finset (Fin 4)), eval u₀ (paFace a ((4 : Fin 5).succAbove m)) = 0 :=
      fun m _ ↦ hpa_u0 m
    have hSj : ∀ m ∈ (Finset.univ.erase (3 : Fin 4)), eval u₀ (paFace a (j.succAbove m)) = 0 := fun m hm ↦ by
      have hm3 : m ≠ 3 := (Finset.mem_erase.mp hm).1
      have hex : ∃ i : Fin 4, j.succAbove m = (4 : Fin 5).succAbove i := by
        rcases hj with rfl | rfl | rfl <;> fin_cases m <;>
          first | exact absurd rfl hm3 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
      obtain ⟨i, hi⟩ := hex; rw [hi]; exact hpa_u0 i
    have hl := hlead_eq j 4 j u₀ v hLj Finset.univ (Finset.univ.erase 3) (by simp) (by simp) hS4 hSj
    have hdiv4 (x y : K) (hx : x ≠ 0) : -x / (-x / y) = y := by
      rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ y (neg_ne_zero.mpr hx)]
    have hrat (i : Fin 4) : -qv i / w i = (![r₀, r₁, r₂, r₃, 0] : Fin 5 → K) ((4 : Fin 5).succAbove i) := by
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact hdiv4 (qv 0) r₀ (hqb 0)
      · exact hdiv4 (qv 1) r₁ (hqb 1)
      · exact hdiv4 (qv 2) r₂ (hqb 2)
      · exact hdiv4 (qv 3) r₃ (hqb 3)
    have hQ4 : (linePoly u₀ v (clearedFaceG 3 CQ a p₁ p₂ 4)).coeff ((Finset.univ : Finset (Fin 4)).card - 3) =
        (∏ m : Fin 4, w m) *
          q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
            (fun m ↦ (![r₀, r₁, r₂, r₃, 0] : Fin 5 → K) ((4 : Fin 5).succAbove m)) := by
      have hlc := (linePoly_clearedFaceG_coeff 3 CQ a p₁ p₂ 4 u₀ v Finset.univ hS4 3 (by simp) hvanQ3).2
      rw [hlc]
      have hcs := coeff_sum_d3_m3 CQ qv w hw Finset.univ 1
      simp only [one_mul, Finset.sdiff_self, Finset.prod_empty, mul_one, Finset.mem_univ, ↓reduceIte, hrat] at hcs ⊢
      rw [← hcs]
      refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
      by_cases hc : W.card + M.card = 3 ∧ M.card = 3
      · have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hW0
        simp only [hc, Finset.prod_empty, mul_one, qv, hpa_v]
      · simp [hc]
    have hL4_eq : (linePoly u₀ v (clearedFaceG 1 CB a p₁ p₂ 4)).coeff (Finset.univ : Finset (Fin 4)).card =
        (∏ m : Fin 4, w m) * eval u₀ (deg3Lpoly CB 4) := by
      have hlc := (linePoly_clearedFaceG_coeff 1 CB a p₁ p₂ 4 u₀ v Finset.univ hS4 0 (Nat.zero_le _) hvanB1).2
      simp only [Nat.sub_zero, Finset.sdiff_self, Finset.prod_empty, mul_one] at hlc
      rw [hlc]
      have hcs := coeff_sum_d1_m0 CB (fun s ↦ u₀ (faceW2Edge 4 s)) w Finset.univ 1
      simp only [one_mul, mul_one, Finset.prod_const_one] at hcs
      have hL_ev : eval u₀ (deg3Lpoly CB 4) = ∑ s : Fin 6, CB {s} ∅ * u₀ (faceW2Edge 4 s) := by simp [deg3Lpoly]
      rw [hL_ev, ← hcs]
      refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
      by_cases hc : W.card + M.card = 1 ∧ M = ∅
      · rcases hc with ⟨h1, rfl⟩
        simp only [Finset.card_empty, add_zero, Finset.empty_subset, and_self,
          Finset.prod_empty, mul_one, Finset.sdiff_empty, hpa_v]
      · simp [hc]
    have hjsa3 : j.succAbove 3 = 4 := by rcases hj with rfl | rfl | rfl <;> rfl
    have hdiff_j : Finset.univ \ (Finset.univ.erase (3 : Fin 4)) = {3} := by decide
    have hpa_v_j (m : Fin 4) (hm : m ∈ Finset.univ.erase (3 : Fin 4)) :
        eval v (paFace a (j.succAbove m)) ≠ 0 := by
      have hm3 : m ≠ 3 := (Finset.mem_erase.mp hm).1
      have hex : ∃ i : Fin 4, j.succAbove m = (4 : Fin 5).succAbove i := by
        rcases hj with rfl | rfl | rfl <;> fin_cases m <;>
          first | exact absurd rfl hm3 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
      obtain ⟨i, hi⟩ := hex; rw [hi, hpa_v i]; exact hw i
    have hrat_j (m : Fin 4) :
        (if m ∈ Finset.univ.erase (3 : Fin 4) then
          -eval u₀ (qbFace p₁ p₂ (j.succAbove m)) / eval v (paFace a (j.succAbove m)) else 0) =
        (![r₀, r₁, r₂, r₃, 0] : Fin 5 → K) (j.succAbove m) := by
      by_cases hm : m = 3
      · subst hm; simp [hjsa3]
      · rw [ite_eq_left (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩)]
        have hex : ∃ i : Fin 4, j.succAbove m = (4 : Fin 5).succAbove i := by
          rcases hj with rfl | rfl | rfl <;> fin_cases m <;>
            first | exact absurd rfl hm | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
        obtain ⟨i, hi⟩ := hex; rw [hi, hpa_v i]; exact hrat i
    have hQj : (linePoly u₀ v (clearedFaceG 3 CQ a p₁ p₂ j)).coeff ((Finset.univ.erase (3 : Fin 4)).card - 3) =
        eval u₀ (paFace a 4) * (∏ m ∈ Finset.univ.erase (3 : Fin 4), eval v (paFace a (j.succAbove m))) *
          q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
            (fun m ↦ (![r₀, r₁, r₂, r₃, 0] : Fin 5 → K) (j.succAbove m)) := by
      have hlc := (linePoly_clearedFaceG_coeff 3 CQ a p₁ p₂ j u₀ v (Finset.univ.erase 3) hSj 3 (by simp) hvanQ3).2
      rw [hlc, hdiff_j, Finset.prod_singleton, hjsa3]
      let wj : Fin 4 → K := fun m ↦ if m = 3 then 1 else eval v (paFace a (j.succAbove m))
      have hwj : ∀ m : Fin 4, wj m ≠ 0 := fun m ↦ by
        by_cases hm : m = 3
        · simp [wj, hm]
        · simp only [wj, hm, ↓reduceIte]; exact hpa_v_j m (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩)
      have hcs := coeff_sum_d3_m3 CQ (fun m ↦ eval u₀ (qbFace p₁ p₂ (j.succAbove m))) wj hwj
        (Finset.univ.erase 3) (eval u₀ (paFace a 4))
      have hpr_eq : (∏ m ∈ Finset.univ.erase (3 : Fin 4), wj m) =
          ∏ m ∈ Finset.univ.erase (3 : Fin 4), eval v (paFace a (j.succAbove m)) :=
        Finset.prod_congr rfl fun m hm ↦ by simp [wj, (Finset.mem_erase.mp hm).1]
      have harg_eq : (fun m : Fin 4 ↦ if m ∈ Finset.univ.erase (3 : Fin 4) then
          -eval u₀ (qbFace p₁ p₂ (j.succAbove m)) / wj m else 0) =
          fun m ↦ (![r₀, r₁, r₂, r₃, 0] : Fin 5 → K) (j.succAbove m) := by
        funext m; rw [← hrat_j m]
        by_cases hm : m = 3
        · subst hm; simp
        · simp [wj, hm]
      rw [hpr_eq, harg_eq] at hcs
      rw [← hcs]
      refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
      by_cases hc : W.card + M.card = 3 ∧ M.card = 3 ∧ M ⊆ Finset.univ.erase 3
      · have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hW0; simp only [hc, Finset.prod_empty, mul_one]
        have hpr_sdiff : (∏ m ∈ Finset.univ.erase (3 : Fin 4) \ M, eval v (paFace a (j.succAbove m))) =
            ∏ m ∈ Finset.univ.erase (3 : Fin 4) \ M, wj m :=
          Finset.prod_congr rfl fun m hm ↦ by simp [wj, (Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).1]
        rw [hpr_sdiff]
      · simp [hc]
    have hLj_eq : (linePoly u₀ v (clearedFaceG 1 CB a p₁ p₂ j)).coeff (Finset.univ.erase (3 : Fin 4)).card =
        eval u₀ (paFace a 4) * (∏ m ∈ Finset.univ.erase (3 : Fin 4), eval v (paFace a (j.succAbove m))) *
          eval u₀ (deg3Lpoly CB j) := by
      have hlc := (linePoly_clearedFaceG_coeff 1 CB a p₁ p₂ j u₀ v (Finset.univ.erase 3) hSj 0 (Nat.zero_le _) hvanB1).2
      simp only [Nat.sub_zero, hdiff_j, Finset.prod_singleton, hjsa3] at hlc
      rw [hlc]
      have hcs := coeff_sum_d1_m0 CB (fun s ↦ u₀ (faceW2Edge j s))
        (fun m ↦ eval v (paFace a (j.succAbove m))) (Finset.univ.erase 3) (eval u₀ (paFace a 4))
      have hL_ev : eval u₀ (deg3Lpoly CB j) = ∑ s : Fin 6, CB {s} ∅ * u₀ (faceW2Edge j s) := by simp [deg3Lpoly]
      rw [hL_ev, ← hcs]
      refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
      by_cases hc : W.card + M.card = 1 ∧ M = ∅
      · rcases hc with ⟨h1, rfl⟩; simp
      · split_ifs with h
        · exact absurd ⟨h.1, Finset.card_eq_zero.mp h.2.1⟩ hc
        · rfl
    rw [hQ4, hQj, hL4_eq, hLj_eq] at hl
    have hne : (∏ m : Fin 4, w m) * (eval u₀ (paFace a 4) *
        ∏ m ∈ Finset.univ.erase (3 : Fin 4), eval v (paFace a (j.succAbove m))) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hw m)
        (mul_ne_zero hpa4 (Finset.prod_ne_zero_iff.mpr fun m hm ↦ hpa_v_j m hm))
    have hfac : ((∏ m : Fin 4, w m) * (eval u₀ (paFace a 4) *
        ∏ m ∈ Finset.univ.erase (3 : Fin 4), eval v (paFace a (j.succAbove m)))) *
        (q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
          (fun m ↦ (![r₀, r₁, r₂, r₃, 0] : Fin 5 → K) ((4 : Fin 5).succAbove m)) * eval u₀ (deg3Lpoly CB j) -
         q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
          (fun m ↦ (![r₀, r₁, r₂, r₃, 0] : Fin 5 → K) (j.succAbove m)) * eval u₀ (deg3Lpoly CB 4)) = 0 := by
      linear_combination hl
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)
  have hall (r₀ r₁ r₂ r₃ : K) :
      q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ (![r₀, r₁, r₂, r₃, 0] : Fin 5 → K) ((4 : Fin 5).succAbove m)) * eval u₀ (deg3Lpoly CB j) =
      q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ (![r₀, r₁, r₂, r₃, 0] : Fin 5 → K) (j.succAbove m)) * eval u₀ (deg3Lpoly CB 4) := by
    let Rpoly (i : Fin 5) : MvPolynomial (Fin 4) K :=
      match i with | ⟨0, _⟩ => X 0 | ⟨1, _⟩ => X 1 | ⟨2, _⟩ => X 2 | ⟨3, _⟩ => X 3 | ⟨4, _⟩ => 0
    let D : MvPolynomial (Fin 4) K :=
      q3EvalMv (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ Rpoly ((4 : Fin 5).succAbove m)) * MvPolynomial.C (eval u₀ (deg3Lpoly CB j)) -
      q3EvalMv (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ Rpoly (j.succAbove m)) * MvPolynomial.C (eval u₀ (deg3Lpoly CB 4))
    have hev_D (y : Fin 4 → K) : eval y D =
        q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
          (fun m ↦ (![y 0, y 1, y 2, y 3, 0] : Fin 5 → K) ((4 : Fin 5).succAbove m)) * eval u₀ (deg3Lpoly CB j) -
        q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
          (fun m ↦ (![y 0, y 1, y 2, y 3, 0] : Fin 5 → K) (j.succAbove m)) * eval u₀ (deg3Lpoly CB 4) := by
      simp only [D, map_sub, map_mul, eval_C, eval_q3EvalMv]
      have hr (i : Fin 5) : eval y (Rpoly i) = (![y 0, y 1, y 2, y 3, 0] : Fin 5 → K) i := by
        fin_cases i <;> simp [Rpoly]
      simp only [hr]
    have hmul : D * (X 0 * X 1 * X 2 * X 3) = 0 := by
      apply MvPolynomial.funext; intro y; rw [map_mul, map_zero]
      by_cases hy : y 0 ≠ 0 ∧ y 1 ≠ 0 ∧ y 2 ≠ 0 ∧ y 3 ≠ 0
      · rw [hev_D, sub_eq_zero.mpr (hnz (y 0) (y 1) (y 2) (y 3) hy.1 hy.2.1 hy.2.2.1 hy.2.2.2), zero_mul]
      · have hX0 : eval y (X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) K) = 0 := by
          simp only [map_mul, eval_X]; by_contra hne
          exact hy ⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne)),
            right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne)),
            right_ne_zero_of_mul (left_ne_zero_of_mul hne), right_ne_zero_of_mul hne⟩
        rw [hX0, mul_zero]
    have hD0 : D = 0 := (mul_eq_zero.mp hmul).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (X_ne_zero 2)) (X_ne_zero 3))
    have h := congrArg (MvPolynomial.eval ![r₀, r₁, r₂, r₃]) hD0
    rw [hev_D, map_zero] at h
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using sub_eq_zero.mp h
  obtain ⟨h0, h1, h2, h3⟩ := kill_deg3_omit4_const hLj hj hall
  exact deg3_finish CQ h0 h1 h2 h3

theorem pa_not_dvd_kill_Z2_deg3
    {a : Fin 4 → K} (ha_sum : ∑ m : Fin 4, a m = 0) (ha_ne : ∃ m : Fin 4, a m ≠ 0)
    {p₁ p₂ : K} (hact : ∀ q : Fin 4, IsActiveSlot a p₁ p₂ q)
    {Q B : MvPolynomial (Vertex 4) K} (x₁ x₂ x₃ : K)
    (hQ_le1 : ∀ W M, W.card + M.card ≤ 1 → zeroTopCoeff Q x₁ x₂ x₃ W M = 0)
    (hQ33 : ∀ M : Finset (Fin 4), M.card = 2 → zeroTopCoeff Q x₁ x₂ x₃ ∅ M = 0)
    (hQ23 : ∀ (s : Fin 6) (m : Fin 4), zeroTopCoeff Q x₁ x₂ x₃ {s} {m} = 0)
    (hB0 : zeroTopCoeff B x₁ x₂ x₃ ∅ ∅ = 0)
    (hB1m : ∀ m : Fin 4, zeroTopCoeff B x₁ x₂ x₃ ∅ {m} = 0)
    (hBw2 : ∃ s : Fin 6, zeroTopCoeff B x₁ x₂ x₃ {s} ∅ ≠ 0)
    (hpoly : ∀ u : Edge5 → K, (∀ j : Fin 5, eval u (paFace a j) ≠ 0) →
      ∃ qA : Fin 5 → Polynomial K,
        (∀ j : Fin 5, (qA j).eval 0 = eval u (paFace a j)) ∧
        ∀ k₁ k₂ : Fin 5,
          let qB : Fin 5 → Polynomial K := fun j ↦ Polynomial.C (eval u (qbFace p₁ p₂ j)) * Polynomial.X
          zeroFacePoly Q x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₁ s)) (fun m ↦ qA (k₁.succAbove m)) (fun m ↦ qB (k₁.succAbove m)) *
          zeroFacePoly B x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₂ s)) (fun m ↦ qA (k₂.succAbove m)) (fun m ↦ qB (k₂.succAbove m)) =
          zeroFacePoly Q x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₂ s)) (fun m ↦ qA (k₂.succAbove m)) (fun m ↦ qB (k₂.succAbove m)) *
          zeroFacePoly B x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₁ s)) (fun m ↦ qA (k₁.succAbove m)) (fun m ↦ qB (k₁.succAbove m))) :
    ∀ M : Finset (Fin 4), M.card = 3 → zeroTopCoeff Q x₁ x₂ x₃ ∅ M = 0 := by
  have hnext := deg3_next_poly ha_ne x₁ x₂ x₃ hQ_le1 hQ33 hQ23 hB0 hB1m hBw2 hpoly
  have hlead := deg3_lead_eq a p₁ p₂ (zeroTopCoeff Q x₁ x₂ x₃) (zeroTopCoeff B x₁ x₂ x₃) hB1m hnext
  have huniv := deg3_lead_univ a p₁ p₂ (zeroTopCoeff Q x₁ x₂ x₃) (zeroTopCoeff B x₁ x₂ x₃) hB1m hlead
  have hr4 := r4Active_of_all_active hact
  rcases zeroSum_four_way_cases ha_sum ha_ne with
    ⟨ha0, h23, hnalt⟩ | ⟨ha0, ha1, ha2, ha3⟩ | ⟨ha0, ha1, ha3⟩ |
    ⟨ha0, ha1, ha2, ha3⟩ | ⟨ha0, ha1, ha2, ha3⟩ | ⟨ha0, ha1, ha2, ha3⟩
  · exact deg3_kill_omit0 ha_sum ha0 h23 hnalt hact _ _ hB1m hBw2 hlead
  · exact deg3_kill_alt ha_sum ha0 ha1 ha2 ha3 hact _ _ hBw2 huniv
  · exact deg3_kill_omit4 ha_sum ha0 ha1 ha3 hact _ _ hB1m hBw2 hlead
  · exact deg3_kill_R4 a p₁ p₂ _ _ hBw2 huniv 0 (a 0) (hr4.1 ⟨ha0, ha1, ha2, ha3⟩) (Or.inl ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩)
  · exact deg3_kill_R4 a p₁ p₂ _ _ hBw2 huniv 1 (a 1) (hr4.2.1 ⟨ha0, ha1, ha2, ha3⟩) (Or.inr (Or.inl ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩))
  · exact deg3_kill_R4 a p₁ p₂ _ _ hBw2 huniv 2 (a 2) (hr4.2.2 ⟨ha0, ha1, ha2, ha3⟩) (Or.inr (Or.inr ⟨rfl, rfl, ha0, ha1, ha2, ha3⟩))

end PaNotDvdKillers

end IntegrableSystems.BHCC.GlobalO1LevelIdeal
