module

public import IntegrableSystems.BHCC.GlobalO1Branch2.FacetCloseAllDeg

/-!
# Complete All-Degree Closure of ALL FOUR `|N| = 3` Strict 3D-Facet Collapse Strata (`d ≤ 16`)

Using the pure-polynomial `truncSolve` / `crossPoly4_trunc_sum_eq` engine from `FacetCloseAllDeg`,
this module unconditionally closes **ALL FOUR** `|N| = 3` strict 3D-facet collapse cases
(`m₀ ∈ {0, 1, 2, 3}`) to `False` for every `AllDegCandidate P` of arbitrary degree `d ≤ 16`
over an infinite field `K`:

1. **Rational-Function Zariski Density (`truncRem_coeff_eq_zero_of_open`):**
   Every coefficient `(truncRem P m₀ x k).coeff m` is a rational function of `x : Fin 4 → K`
   whose denominators are powers of `α(midTriple x)` and `A(x)`. Hence vanishing on any nonempty
   Zariski-open locus upgrades to vanishing for ALL `x` with `α(midTriple x) ≠ 0 ∧ A(x) ≠ 0`.
2. **Closure of `m₀ = 0, N = {1, 2, 3}` & `m₀ = 3, N = {0, 1, 2}` (`not_hFacet_m0_zero_N123`,
   `not_hFacet_m0_three_N012`):**
   Single lexicographic induction on `(mDeg μ, monomBinWt μ, mDeg α)` using lift `j = 1` and
   `U_0 - U_{n+1}` (`n ∈ {1, 2, 3}`), plus `revDirPoly` for `m₀ = 3`.
3. **Closure of `m₀ = 1, N = {0, 2, 3}` & `m₀ = 2, N = {0, 1, 3}` (`not_hFacet_m0_one_N023`,
   `not_hFacet_m0_two_N013`):**
   - Step A (`eval_off_arbitrary_eq_zero_of_m0_one_N023`): 255/255 binary-weight induction on `off1`
     using lift `r₀ = 1` and `U_0 - U_1`, `U_1 - U_3`, `U_1 - U_4`;
   - Step B: lexicographic induction on `(mDeg μ, monomBinWt μ, mDeg α)` using `j = 1` (`U_0 - U_1`)
     and `j = 2` (`U_1 - U_3`, `U_1 - U_4`), plus `revDirPoly` for `m₀ = 2`.
4. **Master `|N| = 3` Closure Theorem (`not_hFacet_of_card_N_eq_three`):**
   For ANY `m₀ : Fin 4`, `AllDegCandidate P → allDegAlpha P ≠ 0 → allDegDisc P = 0 →
   splitRegPoly P ≠ 0 → (∀ v, v m₀ = false → clearedGradY P v = 0) →
   (∀ n ≠ m₀, clearedGradY P (lagW3 n) ≠ 0) → False`!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1

/-! ## 1. Rational-Function Zariski Density for `truncRem` Coefficients -/

section ZariskiDensity

variable {K : Type*} [Field K]

private theorem coeff_add' (p q : MvPolynomial (Vertex 4) K) (m : Vertex 4 →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m :=
  (MvPolynomial.lcoeff K m).map_add p q

/-- Predicate: `f : (Fin 4 → K) → K` is cleared to a polynomial in `x : Fin 4 → K` by
`α(midTriple x)^e₁ * A(x)^e₂`. -/
private def IsClearedRat (P : MvPolynomial (Vertex 4) K) (f : (Fin 4 → K) → K) : Prop :=
  ∃ (e₁ e₂ : ℕ) (N : MvPolynomial (Fin 4) K),
    ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha P) ≠ 0 → eval x (allDegA P) ≠ 0 →
      eval (midTriple x) (allDegAlpha P) ^ e₁ * eval x (allDegA P) ^ e₂ * f x = eval x N

private theorem isClearedRat_const (P : MvPolynomial (Vertex 4) K) (c : K) :
    IsClearedRat P (fun _ ↦ c) :=
  ⟨0, 0, C c, fun _ _ _ ↦ by simp⟩

private theorem isClearedRat_coord (P : MvPolynomial (Vertex 4) K) (i : Fin 4) :
    IsClearedRat P (fun x ↦ x i) :=
  ⟨0, 0, X i, fun _ _ _ ↦ by simp⟩

private theorem isClearedRat_x4Val (P : MvPolynomial (Vertex 4) K) :
    IsClearedRat P (fun x ↦ x4Val P x) :=
  ⟨1, 0, -rename Fin.succ (allDegBeta P), fun x hα _ ↦ by
    have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
    simp only [pow_one, pow_zero, mul_one, map_neg, eval_rename, hmid]
    unfold x4Val; field_simp [hα]⟩

private theorem isClearedRat_splitProfX (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    IsClearedRat P (fun x ↦ splitProfX P x v) := by
  have hwf : ∀ x, splitProfX P x v = ![x 0, x 1, x 2, x 3, x4Val P x] (weightFin5 v) :=
    fun x ↦ congrFun (splitProfX_eq_weightFin5 P x) v
  simp_rw [hwf]
  generalize weightFin5 v = k
  fin_cases k
  · exact isClearedRat_coord P 0
  · exact isClearedRat_coord P 1
  · exact isClearedRat_coord P 2
  · exact isClearedRat_coord P 3
  · exact isClearedRat_x4Val P

private theorem isClearedRat_inv_A (P : MvPolynomial (Vertex 4) K) :
    IsClearedRat P (fun x ↦ (eval x (allDegA P))⁻¹) :=
  ⟨0, 1, 1, fun x _ hA ↦ by simp [mul_inv_cancel₀ hA]⟩

private theorem isClearedRat_add {P : MvPolynomial (Vertex 4) K} {f g : (Fin 4 → K) → K}
    (hf : IsClearedRat P f) (hg : IsClearedRat P g) :
    IsClearedRat P (fun x ↦ f x + g x) := by
  obtain ⟨a₁, a₂, N₁, h₁⟩ := hf
  obtain ⟨b₁, b₂, N₂, h₂⟩ := hg
  refine ⟨a₁ + b₁, a₂ + b₂,
    rename Fin.succ (allDegAlpha P) ^ b₁ * allDegA P ^ b₂ * N₁ +
      rename Fin.succ (allDegAlpha P) ^ a₁ * allDegA P ^ a₂ * N₂,
    fun x hα hA ↦ ?_⟩
  have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
  simp only [map_add, map_mul, map_pow, eval_rename, hmid]
  have e1 := h₁ x hα hA
  have e2 := h₂ x hα hA
  rw [pow_add, pow_add]
  linear_combination
    eval (midTriple x) (allDegAlpha P) ^ b₁ * eval x (allDegA P) ^ b₂ * e1 +
    eval (midTriple x) (allDegAlpha P) ^ a₁ * eval x (allDegA P) ^ a₂ * e2

private theorem isClearedRat_neg {P : MvPolynomial (Vertex 4) K} {f : (Fin 4 → K) → K}
    (hf : IsClearedRat P f) : IsClearedRat P (fun x ↦ -f x) := by
  obtain ⟨a₁, a₂, N, h⟩ := hf
  exact ⟨a₁, a₂, -N, fun x hα hA ↦ by simp only [map_neg]; linear_combination -h x hα hA⟩

private theorem isClearedRat_sub {P : MvPolynomial (Vertex 4) K} {f g : (Fin 4 → K) → K}
    (hf : IsClearedRat P f) (hg : IsClearedRat P g) :
    IsClearedRat P (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using isClearedRat_add hf (isClearedRat_neg hg)

private theorem isClearedRat_mul {P : MvPolynomial (Vertex 4) K} {f g : (Fin 4 → K) → K}
    (hf : IsClearedRat P f) (hg : IsClearedRat P g) :
    IsClearedRat P (fun x ↦ f x * g x) := by
  obtain ⟨a₁, a₂, N₁, h₁⟩ := hf
  obtain ⟨b₁, b₂, N₂, h₂⟩ := hg
  refine ⟨a₁ + b₁, a₂ + b₂, N₁ * N₂, fun x hα hA ↦ ?_⟩
  rw [map_mul, ← h₁ x hα hA, ← h₂ x hα hA, pow_add, pow_add]; ring

private theorem isClearedRat_sum {ι : Type*} {P : MvPolynomial (Vertex 4) K}
    (s : Finset ι) (f : ι → (Fin 4 → K) → K) (hf : ∀ i ∈ s, IsClearedRat P (f i)) :
    IsClearedRat P (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isClearedRat_const P 0
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = (fun x ↦ f a x + ∑ i ∈ s, f i x) := by
      funext x; exact Finset.sum_insert ha
    rw [heq]; exact isClearedRat_add h1 h2

private theorem isClearedRat_aeval_coeff {P : MvPolynomial (Vertex 4) K}
    (Q : MvPolynomial (Vertex 4) K) (f : Vertex 4 → (Fin 4 → K) → MvPolynomial (Vertex 4) K)
    (hf : ∀ v m, IsClearedRat P (fun x ↦ (f v x).coeff m)) :
    ∀ m : Vertex 4 →₀ ℕ, IsClearedRat P (fun x ↦ (aeval (fun v ↦ f v x) Q).coeff m) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    intro m
    have heq : (fun x ↦ (aeval (fun v ↦ f v x) (C a)).coeff m) = fun _ ↦ (C a : MvPolynomial (Vertex 4) K).coeff m := by
      funext x; simp
    rw [heq]; exact isClearedRat_const P _
  | add p q hp hq =>
    intro m
    have heq : (fun x ↦ (aeval (fun v ↦ f v x) (p + q)).coeff m) =
        fun x ↦ (aeval (fun v ↦ f v x) p).coeff m + (aeval (fun v ↦ f v x) q).coeff m := by
      funext x; rw [map_add]; exact (MvPolynomial.lcoeff K m).map_add _ _
    rw [heq]; exact isClearedRat_add (hp m) (hq m)
  | mul_X p v ih =>
    intro m
    have heq : (fun x ↦ (aeval (fun v ↦ f v x) (p * X v)).coeff m) =
        fun x ↦ ∑ e ∈ Finset.antidiagonal m, (aeval (fun w ↦ f w x) p).coeff e.1 * (f v x).coeff e.2 := by
      funext x; rw [map_mul, aeval_X, coeff_mul]
    rw [heq]
    exact isClearedRat_sum _ _ fun e _ ↦ isClearedRat_mul (ih e.1) (hf v e.2)

private theorem isClearedRat_shiftA_coeff (P : MvPolynomial (Vertex 4) K) (m : Vertex 4 →₀ ℕ) :
    IsClearedRat P (fun x ↦ (shiftA P x).coeff m) := by
  refine isClearedRat_aeval_coeff (pderiv top4V P)
    (fun v x ↦ C (splitProfX P x v) + X v) (fun v e ↦ ?_) m
  have heq : (fun x ↦ (C (splitProfX P x v) + X v : MvPolynomial (Vertex 4) K).coeff e) =
      fun x ↦ (if e = 0 then splitProfX P x v else 0) + (X v : MvPolynomial (Vertex 4) K).coeff e := by
    funext x
    rw [coeff_add', coeff_C]
    by_cases h0 : e = 0 <;> simp [h0, eq_comm]
  rw [heq]
  refine isClearedRat_add ?_ (isClearedRat_const P _)
  by_cases h0 : e = 0
  · simp only [h0, ↓reduceIte]; exact isClearedRat_splitProfX P v
  · simp only [h0, ↓reduceIte]; exact isClearedRat_const P 0

private theorem isClearedRat_shiftB_coeff (P : MvPolynomial (Vertex 4) K) (m : Vertex 4 →₀ ℕ) :
    IsClearedRat P (fun x ↦ (shiftB P x).coeff m) := by
  refine isClearedRat_aeval_coeff P
    (fun v x ↦ if v = top4V then C (x4Val P x) else C (splitProfX P x v) + X v) (fun v e ↦ ?_) m
  by_cases hv : v = top4V
  · simp only [hv, ↓reduceIte, coeff_C]
    by_cases h0 : 0 = e
    · simp only [h0, ↓reduceIte]; exact isClearedRat_x4Val P
    · simp only [h0, ↓reduceIte]; exact isClearedRat_const P 0
  · simp only [hv, ↓reduceIte]
    have heq : (fun x ↦ (C (splitProfX P x v) + X v : MvPolynomial (Vertex 4) K).coeff e) =
        fun x ↦ (if e = 0 then splitProfX P x v else 0) + (X v : MvPolynomial (Vertex 4) K).coeff e := by
      funext x
      rw [coeff_add', coeff_C]
      by_cases h0 : e = 0 <;> simp [h0, eq_comm]
    rw [heq]
    refine isClearedRat_add ?_ (isClearedRat_const P _)
    by_cases h0 : e = 0
    · simp only [h0, ↓reduceIte]; exact isClearedRat_splitProfX P v
    · simp only [h0, ↓reduceIte]; exact isClearedRat_const P 0

private theorem isClearedRat_truncSolve_coeff {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (m₀ : Fin 4) :
    ∀ (k : ℕ) (m : Vertex 4 →₀ ℕ), IsClearedRat P (fun x ↦ (truncSolve P m₀ x k).coeff m) := by
  classical
  intro k
  induction k with
  | zero =>
    intro m
    have heq : (fun x ↦ (truncSolve P m₀ x 0).coeff m) = fun _ ↦ 0 := by
      funext x; simp [truncSolve, truncSolveGen]
    rw [heq]; exact isClearedRat_const P 0
  | succ k ih =>
    intro m
    have hrem (e : Vertex 4 →₀ ℕ) : IsClearedRat P (fun x ↦ (truncRem P m₀ x k).coeff e) := by
      have heq : (fun x ↦ (truncRem P m₀ x k).coeff e) =
          fun x ↦ (shiftB P x).coeff e +
            ∑ p ∈ Finset.antidiagonal e, (truncSolve P m₀ x k).coeff p.1 * (shiftA P x).coeff p.2 := by
        funext x; simp only [truncRem, coeff_add', coeff_mul]
      rw [heq]
      exact isClearedRat_add (isClearedRat_shiftB_coeff P e)
        (isClearedRat_sum _ _ fun p _ ↦ isClearedRat_mul (ih p.1) (isClearedRat_shiftA_coeff P p.2))
    have hstep : (fun x ↦ (truncSolve P m₀ x (k + 1)).coeff m) =
        fun x ↦ (truncSolve P m₀ x k).coeff m -
          (eval x (allDegA P))⁻¹ *
            (if isOnNt m₀ m ∧ mDeg m = k + 1 then (truncRem P m₀ x k).coeff m else 0) := by
      funext x
      have hts : truncSolve P m₀ x (k + 1) =
          truncSolve P m₀ x k - C ((shiftA P x).coeff 0)⁻¹ *
            ∑ γ ∈ (truncRem P m₀ x k).support.filter (fun γ ↦ isOnNt m₀ γ ∧ mDeg γ = k + 1),
              monomial γ ((truncRem P m₀ x k).coeff γ) := rfl
      rw [hts, coeff_sub, coeff_C_mul, coeff_zero_shiftA hMA x]
      congr 2
      rw [coeff_sum]; simp_rw [coeff_monomial]
      by_cases hm : isOnNt m₀ m ∧ mDeg m = k + 1
      · simp only [hm]
        by_cases hmem : m ∈ (truncRem P m₀ x k).support
        · rw [Finset.sum_eq_single m]
          · simp
          · intro γ _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmem, hm⟩) h
        · rw [notMem_support_iff.mp hmem]
          refine Finset.sum_eq_zero fun γ hγ ↦ ?_
          have hne : γ ≠ m := fun h ↦ hmem (h ▸ (Finset.mem_filter.mp hγ).1)
          simp [hne]
      · simp only [hm, ↓reduceIte]
        refine Finset.sum_eq_zero fun γ hγ ↦ ?_
        have hne : γ ≠ m := fun h ↦ hm (h ▸ (Finset.mem_filter.mp hγ).2)
        simp [hne]
    rw [hstep]
    refine isClearedRat_sub (ih m) (isClearedRat_mul (isClearedRat_inv_A P) ?_)
    by_cases hm : isOnNt m₀ m ∧ mDeg m = k + 1
    · simp only [hm]; exact hrem m
    · simp only [hm, ↓reduceIte]; exact isClearedRat_const P 0

/-- **Zariski Density Upgrade for `truncRem`:**
if `(truncRem P m₀ x k).coeff m = 0` on a nonempty Zariski-open set `{x : eval x D ≠ 0}`,
then `(truncRem P m₀ x k).coeff m = 0` for EVERY `x` with `α(midTriple x) ≠ 0 ∧ A(x) ≠ 0`! -/
theorem truncRem_coeff_eq_zero_of_open [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hα_ne : allDegAlpha P ≠ 0) (m₀ : Fin 4) (k : ℕ) (m : Vertex 4 →₀ ℕ)
    {D : MvPolynomial (Fin 4) K} (hD : D ≠ 0)
    (hopen : ∀ x : Fin 4 → K, eval x D ≠ 0 →
      eval (midTriple x) (allDegAlpha P) ≠ 0 → eval x (allDegA P) ≠ 0 →
      (truncRem P m₀ x k).coeff m = 0) :
    ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha P) ≠ 0 → eval x (allDegA P) ≠ 0 →
      (truncRem P m₀ x k).coeff m = 0 := by
  have hcr : IsClearedRat P (fun x ↦ (truncRem P m₀ x k).coeff m) := by
    have heq : (fun x ↦ (truncRem P m₀ x k).coeff m) =
        fun x ↦ (shiftB P x).coeff m +
          ∑ p ∈ Finset.antidiagonal m, (truncSolve P m₀ x k).coeff p.1 * (shiftA P x).coeff p.2 := by
      funext x; simp only [truncRem, coeff_add', coeff_mul]
    rw [heq]
    exact isClearedRat_add (isClearedRat_shiftB_coeff P m)
      (isClearedRat_sum _ _ fun p _ ↦
        isClearedRat_mul (isClearedRat_truncSolve_coeff hMA m₀ k p.1) (isClearedRat_shiftA_coeff P p.2))
  obtain ⟨e₁, e₂, N, hN⟩ := hcr
  have hα4_ne : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha P) ≠ 0 := fun h0 ↦
    hα_ne ((MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)) (by simpa using h0))
  have hA_ne : allDegA P ≠ 0 := by
    intro h0
    have hpd := congrArg (pderiv (0 : Fin 4)) h0
    have hnot0 (G : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 4) (rename Fin.succ G) = 0 := by
      induction G using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i ih =>
        simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]; simp
    simp only [allDegA, map_add, Derivation.leibniz, pderiv_X, smul_eq_mul, hnot0,
      Pi.single_eq_same, map_zero, mul_zero, mul_one, add_zero] at hpd
    exact hα4_ne hpd
  have hN0 : N = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (mul_ne_zero (mul_ne_zero hD hα4_ne) hA_ne) fun x hx ↦ ?_
    simp only [map_mul, mul_ne_zero_iff] at hx
    have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
    have hαx : eval (midTriple x) (allDegAlpha P) ≠ 0 := by
      simpa [eval_rename, hmid] using hx.1.2
    rw [← hN x hαx hx.2]
    dsimp only
    rw [hopen x hx.1.1 hαx hx.2, mul_zero]
  intro x hαx hAx
  have h0 := hN x hαx hAx
  rw [hN0, map_zero] at h0
  exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (pow_ne_zero e₁ hαx) (pow_ne_zero e₂ hAx))

end ZariskiDensity

private theorem elim_sum_0_2 {K : Type*} [Field K] (g : Fin 4 → K) (f : Fin 5 → K)
    {a b i0 i1 i2 : Fin 5} (ha : a = 0) (hb : b = 2)
    (hi0 : i0 = 0) (hi1 : i1 = 1) (hi2 : i2 = 2)
    (heq : (∑ q : Fin 4, g q * f (a.succAbove q)) = (∑ q : Fin 4, g q * f (b.succAbove q)))
    (hg0 : g 0 = 0) (hf0 : f i0 = 0) (hf2 : f i2 = 0) :
    g 1 * f i1 = 0 := by
  subst ha hb hi0 hi1 hi2
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at heq
  rw [show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
      show (0 : Fin 5).succAbove 2 = 3 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide,
      show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
      show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
      hg0, hf0, hf2] at heq
  linear_combination -heq

private theorem elim_sum_0_3 {K : Type*} [Field K] (g : Fin 4 → K) (f : Fin 5 → K)
    {a b i0 i1 i2 i3 : Fin 5} (ha : a = 0) (hb : b = 3)
    (hi0 : i0 = 0) (hi1 : i1 = 1) (hi2 : i2 = 2) (hi3 : i3 = 3)
    (heq : (∑ q : Fin 4, g q * f (a.succAbove q)) = (∑ q : Fin 4, g q * f (b.succAbove q)))
    (hg0 : g 0 = 0) (hf0 : f i0 = 0) (hf3 : f i3 = 0) :
    g 1 * f i1 + (g 2 - g 1) * f i2 = 0 := by
  subst ha hb hi0 hi1 hi2 hi3
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at heq
  rw [show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
      show (0 : Fin 5).succAbove 2 = 3 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide,
      show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
      show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
      hg0, hf0, hf3] at heq
  linear_combination -heq

private theorem elim_sum_0_4 {K : Type*} [Field K] (g : Fin 4 → K) (f : Fin 5 → K)
    {a b i0 i1 i2 i3 i4 : Fin 5} (ha : a = 0) (hb : b = 4)
    (hi0 : i0 = 0) (hi1 : i1 = 1) (hi2 : i2 = 2) (hi3 : i3 = 3) (hi4 : i4 = 4)
    (heq : (∑ q : Fin 4, g q * f (a.succAbove q)) = (∑ q : Fin 4, g q * f (b.succAbove q)))
    (hg0 : g 0 = 0) (hf0 : f i0 = 0) (hf4 : f i4 = 0) :
    g 1 * f i1 + (g 2 - g 1) * f i2 + (g 3 - g 2) * f i3 = 0 := by
  subst ha hb hi0 hi1 hi2 hi3 hi4
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at heq
  rw [show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
      show (0 : Fin 5).succAbove 2 = 3 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide,
      show (4 : Fin 5).succAbove 0 = 0 by decide, show (4 : Fin 5).succAbove 1 = 1 by decide,
      show (4 : Fin 5).succAbove 2 = 2 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide,
      hg0, hf0, hf4] at heq
  linear_combination -heq

private theorem elim_sum_0_1 {K : Type*} [Field K] (g : Fin 4 → K) (f : Fin 5 → K)
    {a b i0 i1 : Fin 5} (ha : a = 0) (hb : b = 1) (hi0 : i0 = 0) (hi1 : i1 = 1)
    (heq : (∑ q : Fin 4, g q * f (a.succAbove q)) = (∑ q : Fin 4, g q * f (b.succAbove q)))
    (hf0 : f i0 = 0) :
    g 0 * f i1 = 0 := by
  subst ha hb hi0 hi1
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at heq
  rw [show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
      show (0 : Fin 5).succAbove 2 = 3 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide,
      show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
      show (1 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 3 = 4 by decide,
      hf0] at heq
  linear_combination heq

private theorem elim_sum_1_0 {K : Type*} [Field K] (g : Fin 4 → K) (f : Fin 5 → K)
    {a b i0 i1 : Fin 5} (ha : a = 1) (hb : b = 0) (hi0 : i0 = 0) (hi1 : i1 = 1)
    (heq : (∑ q : Fin 4, g q * f (a.succAbove q)) = (∑ q : Fin 4, g q * f (b.succAbove q)))
    (hf0 : f i0 = 0) :
    g 0 * f i1 = 0 := by
  exact elim_sum_0_1 g f hb ha hi0 hi1 heq.symm hf0

private theorem elim_sum_1_3 {K : Type*} [Field K] (g : Fin 4 → K) (f : Fin 5 → K)
    {a b i2 i3 : Fin 5} (ha : a = 1) (hb : b = 3) (hi2 : i2 = 2) (hi3 : i3 = 3)
    (heq : (∑ q : Fin 4, g q * f (a.succAbove q)) = (∑ q : Fin 4, g q * f (b.succAbove q)))
    (hg1 : g 1 = 0) (hf3 : f i3 = 0) :
    g 2 * f i2 = 0 := by
  subst ha hb hi2 hi3
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at heq
  rw [show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
      show (1 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 3 = 4 by decide,
      show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
      show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
      hg1, hf3] at heq
  linear_combination -heq

private theorem elim_sum_1_4 {K : Type*} [Field K] (g : Fin 4 → K) (f : Fin 5 → K)
    {a b i2 i3 i4 : Fin 5} (ha : a = 1) (hb : b = 4)
    (hi2 : i2 = 2) (hi3 : i3 = 3) (hi4 : i4 = 4)
    (heq : (∑ q : Fin 4, g q * f (a.succAbove q)) = (∑ q : Fin 4, g q * f (b.succAbove q)))
    (hg1 : g 1 = 0) (hf4 : f i4 = 0) :
    g 2 * f i2 + (g 3 - g 2) * f i3 = 0 := by
  subst ha hb hi2 hi3 hi4
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at heq
  rw [show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
      show (1 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 3 = 4 by decide,
      show (4 : Fin 5).succAbove 0 = 0 by decide, show (4 : Fin 5).succAbove 1 = 1 by decide,
      show (4 : Fin 5).succAbove 2 = 2 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide,
      hg1, hf4] at heq
  linear_combination -heq

private theorem telescope2 {K : Type*} [CommRing K] {a b x : K} (h : a * x + (b - a) * x = 0) :
    b * x = 0 := by linear_combination h

private theorem telescope3 {K : Type*} [CommRing K] {a b c x : K}
    (h : a * x + (b - a) * x + (c - b) * x = 0) : c * x = 0 := by linear_combination h

private theorem telescope3_mid {K : Type*} [CommRing K] {a b c x : K}
    (h : a * x + (b - a) * x + (c - b) * 0 = 0) : b * x = 0 := by linear_combination h

private theorem telescope3_first {K : Type*} [CommRing K] {a b c x : K}
    (h : a * x + (b - a) * 0 + (c - b) * 0 = 0) : a * x = 0 := by linear_combination h

/-! ## 2. Unconditional Closure of `m₀ = 0, N = {1, 2, 3}` & `m₀ = 3, N = {0, 1, 2}` (`d ≤ 16`) -/

section CloseM0ZeroAndThree

variable {K : Type*} [Field K]

private theorem drop_on_m0_0_j1 :
    ∀ (r : Fin 5) (v u : Vertex 4), v 0 = true → v ≠ top4V →
      dropMap 1 r v = some u → u 0 = true ∧ u ≠ top4V := by
  intro r v u hv0 _ hd
  have h1 : ∀ (r : Fin 5) (v u : Vertex 4), dropMap 1 r v = some u → v 0 = true → u 0 = true := by decide
  have h2 : ∀ (r : Fin 5) (v u : Vertex 4), dropMap 1 r v = some u → v 0 = true → ∃ i : Fin 4, u i = false := by decide
  refine ⟨h1 r v u hd hv0, fun ht ↦ ?_⟩
  obtain ⟨i, hi⟩ := h2 r v u hd hv0
  rw [ht] at hi; exact Bool.noConfusion hi

private theorem drop_dichot_m0_0_j1 :
    ∀ (r : Fin 5),
      (∀ (v u : Vertex 4), dropMap 1 r v = some u → u 0 = true → v 0 = true) ∨
      (∀ (v u : Vertex 4), dropMap 1 r v = some u → u 0 = true → v 0 = false) := by decide

private theorem i0_no_off_m0_0_j1 :
    ∀ (v u : Vertex 4), directMap 1 0 v = some u → u 0 = true ∧ u ≠ top4V := by decide

private theorem l_off_m0_0_j1 (l : Fin 5) (hl : l = 2 ∨ l = 3 ∨ l = 4) :
    ∀ (v u : Vertex 4), directMap 1 l v = some u → v 0 = false →
      u 0 = false ∧ vBinWt v < vBinWt u := by revert l hl; decide

private theorem l_on_m0_0_j1 (l : Fin 5) (hl : l = 2 ∨ l = 3 ∨ l = 4) :
    ∀ (v u : Vertex 4), directMap 1 l v = some u → v 0 = true →
      u 0 = true ∧ u ≠ top4V := by revert l hl; decide

private theorem l_lag_const_m0_0_j1 (l : Fin 5) (hl : l = 2 ∨ l = 3 ∨ l = 4) :
    ∀ (q : Fin 4), lagW3 q 0 = false → ∀ (v u : Vertex 4), v 0 = true → v ≠ top4V →
      dropMap 1 (l.succAbove q) v ≠ some u := by revert l hl; decide

private theorem ins1_coord0_on0 (u : Vertex 4) (hu : u 0 = true) :
    (Fin.insertNth (α := fun _ ↦ Bool) 1 false u) 0 = true := by revert u hu; decide

private theorem dropMap_1_off0_le (r : Fin 5) (v u : Vertex 4) (hu : u 0 = false)
    (hd : dropMap 1 r v = some u) : v 0 = false ∧ vBinWt v ≤ vBinWt u := by
  revert r v u hu hd; decide

private theorem dropMap_1_2_fixed (u : Vertex 4) (hu : u ≠ top4V) (h1 : u 1 = false) :
    dropMap 1 2 u = some u := by revert u hu h1; decide

private theorem dropMap_1_3_on0_fixed (u : Vertex 4) (hu0 : u 0 = true) (hu : u ≠ top4V)
    (h1 : u 1 = false) (h2 : u 2 = false) :
    dropMap 1 3 u = some u := by revert u hu0 hu h1 h2; decide

private theorem dropMap_1_3_off0_fixed (u : Vertex 4) (hu0 : u 0 = false)
    (h1 : u 1 = false) (h2 : u 2 = false) :
    dropMap 1 3 u = some u := by revert u hu0 h1 h2; decide

private theorem dropMap_1_3_off0_lt_of_bit1 (v u : Vertex 4) (hu0 : u 0 = false)
    (h1 : u 1 = true) (hd : dropMap 1 3 v = some u) :
    vBinWt v < vBinWt u := by revert v u hu0 h1 hd; decide

private theorem ins1_coord_succ (n : Fin 4) (hn : n ≠ 0) (u : Vertex 4) :
    (Fin.insertNth (α := fun _ ↦ Bool) 1 false u) n.succ = u n := by revert n hn u; decide

private theorem ins1_coord2 (u : Vertex 4) :
    (Fin.insertNth (α := fun _ ↦ Bool) 1 false u) 2 = u 1 := by revert u; decide

private theorem ins1_coord3 (u : Vertex 4) :
    (Fin.insertNth (α := fun _ ↦ Bool) 1 false u) 3 = u 2 := by revert u; decide

/-- Helper: splitting `pullMonom (dropMap 1 r) (μ' + α')` into its `off0` and `on0` parts! -/
private theorem pullMonom_dropMap_1_split (r : Fin 5) (μ' α' : Vertex 4 →₀ ℕ)
    (hμ' : isOff 0 μ') (hα' : isOnNt 0 α')
    (hall : ∀ u ∈ (μ' + α').support, (Fin.insertNth (α := fun _ ↦ Bool) 1 false u) r = false) :
    let pμ := pullMonom (dropMap 1 r) μ'
    let pα := pullMonom (dropMap 1 r) α'
    pullMonom (dropMap 1 r) (μ' + α') = pμ + pα ∧
    isOff 0 pμ ∧ mDeg pμ = mDeg μ' ∧ monomBinWt pμ ≤ monomBinWt μ' ∧
    isOnNt 0 pα ∧ mDeg pα = mDeg α' ∧
    (∀ u ∈ μ'.support, (∀ v, dropMap 1 r v = some u → vBinWt v < vBinWt u) → monomBinWt pμ < monomBinWt μ') := by
  intro pμ pα
  have hadd : pullMonom (dropMap 1 r) (μ' + α') = pμ + pα := by
    ext v; simp only [pμ, pα, pullMonom_apply, Finsupp.add_apply]
    cases dropMap 1 r v <;> simp
  have hpμ_off : isOff 0 pμ := fun v hv ↦ by
    have hne := Finsupp.mem_support_iff.mp hv
    rw [pullMonom_apply] at hne
    cases hd : dropMap 1 r v with
    | none => simp [hd] at hne
    | some u =>
      simp only [hd, Option.elim_some] at hne
      exact (dropMap_1_off0_le r v u (hμ' u (Finsupp.mem_support_iff.mpr hne)) hd).1
  have hpα_on : isOnNt 0 pα := fun v hv ↦ by
    have hne := Finsupp.mem_support_iff.mp hv
    rw [pullMonom_apply] at hne
    cases hd : dropMap 1 r v with
    | none => simp [hd] at hne
    | some u =>
      simp only [hd, Option.elim_some] at hne
      have hu := hα' u (Finsupp.mem_support_iff.mpr hne)
      have hv_nt : v ≠ top4V := by intro ht; subst ht; simp [dropMap] at hd
      have hv0 : v 0 = true := by
        rcases drop_dichot_m0_0_j1 r with h1 | h2
        · exact h1 v u hd hu.1
        · exfalso
          have h0f := h2 v u hd hu.1
          have := drop_on_m0_0_j1 r v u
          -- Actually for `j = 1`, `drop_dichot` is ALWAYS `Or.inl` when `u 0 = true`!
          have hcheck : ∀ (r : Fin 5) (v u : Vertex 4), dropMap 1 r v = some u → u 0 = true → v 0 = true := by decide
          have := hcheck r v u hd hu.1
          rw [h0f] at this; exact Bool.noConfusion this
      exact ⟨hv0, hv_nt⟩
  -- For any `m` supported on `{u ≠ top4V : ins 1 0 u r = false}`, `pullMonom` is a bijection on supports!
  have hbij (m : Vertex 4 →₀ ℕ) (hm_nt : ∀ u ∈ m.support, u ≠ top4V)
      (hm_r : ∀ u ∈ m.support, (Fin.insertNth (α := fun _ ↦ Bool) 1 false u) r = false) :
      mDeg (pullMonom (dropMap 1 r) m) = mDeg m ∧
      (∀ (w : Vertex 4 → ℕ),
        (pullMonom (dropMap 1 r) m).sum (fun v c ↦ c * w v) =
          m.sum (fun u c ↦ c * w (Fin.removeNth r (Fin.insertNth (α := fun _ ↦ Bool) 1 false u)))) := by
    let g : Vertex 4 → Vertex 4 := fun u ↦ Fin.removeNth r (Fin.insertNth (α := fun _ ↦ Bool) 1 false u)
    have hsupp_eq : (pullMonom (dropMap 1 r) m).support = m.support.image g := by
      ext v
      simp only [Finsupp.mem_support_iff, pullMonom_apply, Finset.mem_image]
      constructor
      · intro hne
        cases hd : dropMap 1 r v with
        | none => simp [hd] at hne
        | some u =>
          simp only [hd, Option.elim_some] at hne
          exact ⟨u, hne, ((dropMap_some_iff 1 r v u).mp hd).2.2.symm⟩
      · rintro ⟨u, hu, rfl⟩
        have hd : dropMap 1 r (g u) = some u :=
          (dropMap_some_iff 1 r (g u) u).mpr ⟨hm_nt u (Finsupp.mem_support_iff.mpr hu),
            hm_r u (Finsupp.mem_support_iff.mpr hu), rfl⟩
        simp [hd, hu]
    have hg_inj : Set.InjOn g m.support := fun u₁ hu₁ u₂ hu₂ heq ↦ by
      have h1 : dropMap 1 r (g u₁) = some u₁ :=
        (dropMap_some_iff 1 r (g u₁) u₁).mpr ⟨hm_nt u₁ hu₁, hm_r u₁ hu₁, rfl⟩
      have h2 : dropMap 1 r (g u₂) = some u₂ :=
        (dropMap_some_iff 1 r (g u₂) u₂).mpr ⟨hm_nt u₂ hu₂, hm_r u₂ hu₂, rfl⟩
      rw [heq] at h1; exact Option.some.inj (h1.symm.trans h2)
    have hval (u : Vertex 4) (hu : u ∈ m.support) : pullMonom (dropMap 1 r) m (g u) = m u := by
      have hd : dropMap 1 r (g u) = some u :=
        (dropMap_some_iff 1 r (g u) u).mpr ⟨hm_nt u hu, hm_r u hu, rfl⟩
      simp [pullMonom_apply, hd]
    refine ⟨?_, fun w ↦ ?_⟩
    · unfold mDeg; rw [Finsupp.sum, Finsupp.sum, hsupp_eq, Finset.sum_image (fun a ha b hb h ↦ hg_inj ha hb h)]
      exact Finset.sum_congr rfl fun u hu ↦ hval u hu
    · rw [Finsupp.sum, Finsupp.sum, hsupp_eq, Finset.sum_image (fun a ha b hb h ↦ hg_inj ha hb h)]
      exact Finset.sum_congr rfl fun u hu ↦ by rw [hval u hu]
  have hμ'_r : ∀ u ∈ μ'.support, (Fin.insertNth (α := fun _ ↦ Bool) 1 false u) r = false := fun u hu ↦
    hall u (Finsupp.mem_support_iff.mpr (by
      have hne := Finsupp.mem_support_iff.mp hu
      simp only [Finsupp.add_apply]; omega))
  have hα'_r : ∀ u ∈ α'.support, (Fin.insertNth (α := fun _ ↦ Bool) 1 false u) r = false := fun u hu ↦
    hall u (Finsupp.mem_support_iff.mpr (by
      have hne := Finsupp.mem_support_iff.mp hu
      simp only [Finsupp.add_apply]; omega))
  have hμ'_nt : ∀ u ∈ μ'.support, u ≠ top4V := fun u hu ht ↦ by
    have := hμ' u hu; rw [ht] at this; exact Bool.noConfusion this
  have hα'_nt : ∀ u ∈ α'.support, u ≠ top4V := fun u hu ↦ (hα' u hu).2
  obtain ⟨hdeg_μ, hsum_μ⟩ := hbij μ' hμ'_nt hμ'_r
  obtain ⟨hdeg_α, _⟩ := hbij α' hα'_nt hα'_r
  have hbw_le : monomBinWt pμ ≤ monomBinWt μ' := by
    unfold monomBinWt; rw [hsum_μ vBinWt, Finsupp.sum, Finsupp.sum]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    have hd : dropMap 1 r (Fin.removeNth r (Fin.insertNth (α := fun _ ↦ Bool) 1 false u)) = some u :=
      (dropMap_some_iff 1 r _ u).mpr ⟨hμ'_nt u hu, hμ'_r u hu, rfl⟩
    exact Nat.mul_le_mul_left _ (dropMap_1_off0_le r _ u (hμ' u hu) hd).2
  refine ⟨hadd, hpμ_off, hdeg_μ, hbw_le, hpα_on, hdeg_α, fun u₀ hu₀ hlt ↦ ?_⟩
  unfold monomBinWt; rw [hsum_μ vBinWt, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_lt_sum (fun u hu ↦ ?_) ⟨u₀, hu₀, ?_⟩
  · have hd : dropMap 1 r (Fin.removeNth r (Fin.insertNth (α := fun _ ↦ Bool) 1 false u)) = some u :=
      (dropMap_some_iff 1 r _ u).mpr ⟨hμ'_nt u hu, hμ'_r u hu, rfl⟩
    exact Nat.mul_le_mul_left _ (dropMap_1_off0_le r _ u (hμ' u hu) hd).2
  · have hd : dropMap 1 r (Fin.removeNth r (Fin.insertNth (α := fun _ ↦ Bool) 1 false u₀)) = some u₀ :=
      (dropMap_some_iff 1 r _ u₀).mpr ⟨hμ'_nt u₀ hu₀, hμ'_r u₀ hu₀, rfl⟩
    exact Nat.mul_lt_mul_of_pos_left (hlt _ hd) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu₀))

/-- **All-Order Remainder Vanishing for `m₀ = 0, N = {1, 2, 3}` (ALL degrees `d ≤ 16`):**
for EVERY `k`, EVERY off-facet `μ ≠ 0`, EVERY on-facet `α` with `mDeg α ≤ k`, and EVERY `x`
with `α(midTriple x) ≠ 0 ∧ A(x) ≠ 0`, `(truncRem P 0 x k).coeff (μ + α) = 0`! -/
theorem truncRem_coeff_eq_zero_of_m0_zero_N123 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hregPoly : splitRegPoly P ≠ 0)
    (hfac : ∀ v : Vertex 4, v 0 = false → clearedGradY P v = 0)
    (hN123 : ∀ n : Fin 4, n ≠ 0 → clearedGradY P (lagW3 n) ≠ 0) :
    ∀ (d_mu bw_mu d_al : ℕ) (k : ℕ) (μ α : Vertex 4 →₀ ℕ),
      isOff 0 μ → μ ≠ 0 → mDeg μ = d_mu → monomBinWt μ = bw_mu →
      isOnNt 0 α → mDeg α = d_al → d_al ≤ k →
      ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha P) ≠ 0 → eval x (allDegA P) ≠ 0 →
      (truncRem P 0 x k).coeff (μ + α) = 0 := by
  have hα_ne : allDegAlpha P ≠ 0 := by intro h0; apply hregPoly; simp [splitRegPoly, h0]
  have hoff : ∀ x' : Fin 4 → K, eval (midTriple x') (allDegAlpha P) ≠ 0 →
      ∀ u : Vertex 4 → K, (∀ v : Vertex 4, v 0 = true → u v = splitProfX P x' v) → eval u P = 0 :=
    fun _ hα u hu ↦ eval_off_arbitrary_eq_zero_of_m0_zero_N123 hMA hc hΔ hregPoly hfac hN123 hα u hu
  -- Lexicographic strong induction on `d_mu`, then `bw_mu`, then `d_al`!
  intro d_mu
  induction d_mu using Nat.strong_induction_on with
  | ind d_mu ih_deg =>
    intro bw_mu
    induction bw_mu using Nat.strong_induction_on with
    | ind bw_mu ih_bw =>
      intro d_al
      induction d_al using Nat.strong_induction_on with
      | ind d_al ih_al =>
        intro k μ α hμ hμ_ne hd_mu hbw_mu hα hd_al hdk
        -- Check if `α` is supported purely on `{singV 0}` (includes `α = 0`!)
        by_cases hsing : ∀ b ∈ α.support, b = singV 0
        · have hα_eq : α = Finsupp.single (singV 0) (α (singV 0)) := by
            ext v; by_cases hv : v = singV 0
            · subst hv; simp
            · rw [Finsupp.single_eq_of_ne hv]
              by_contra hne; exact hv (hsing v (Finsupp.mem_support_iff.mpr hne))
          have hr_le : α (singV 0) ≤ k := by
            have hdeg : mDeg α = α (singV 0) := by conv_lhs => rw [hα_eq]; exact mDeg_single _ _
            omega
          intro x hαx hAx
          rw [hα_eq]
          exact truncRem_coeff_singV_eq_zero_of_eval_off hMA hΔ 0 hoff hαx hAx k μ hμ _ hr_le
        · -- Otherwise `∃ b ∈ α.support, b ≠ singV 0`, hence `∃ b ∈ α.support, b 1 = true ∨ b 2 = true ∨ b 3 = true`!
          have hex_bit : (∃ b ∈ α.support, b 1 = true) ∨
              ((∀ b ∈ α.support, b 1 = false) ∧ ∃ b ∈ α.support, b 2 = true) ∨
              ((∀ b ∈ α.support, b 1 = false ∧ b 2 = false) ∧ ∃ b ∈ α.support, b 3 = true) := by
            by_cases h1 : ∃ b ∈ α.support, b 1 = true
            · exact Or.inl h1
            · push Not at h1
              have h1f : ∀ b ∈ α.support, b 1 = false := fun b hb ↦ by
                cases h : b 1 <;> [rfl; exact absurd h (h1 b hb)]
              by_cases h2 : ∃ b ∈ α.support, b 2 = true
              · exact Or.inr (Or.inl ⟨h1f, h2⟩)
              · push Not at h2
                have h2f : ∀ b ∈ α.support, b 2 = false := fun b hb ↦ by
                  cases h : b 2 <;> [rfl; exact absurd h (h2 b hb)]
                refine Or.inr (Or.inr ⟨fun b hb ↦ ⟨h1f b hb, h2f b hb⟩, ?_⟩)
                push Not at hsing
                obtain ⟨b, hb, hbs⟩ := hsing
                refine ⟨b, hb, ?_⟩
                have hb0 := (hα b hb).1
                have hb1 := h1f b hb
                have hb2 := h2f b hb
                have hb_cases : b 3 = true := by
                  have hchk : ∀ v : Vertex 4, v 0 = true → v 1 = false → v 2 = false →
                      v ≠ singV 0 → v 3 = true := by decide
                  exact hchk b hb0 hb1 hb2 hbs
                exact hb_cases
          -- Upgrade from the open locus `D ≠ 0` to all `x` with `α(x) ≠ 0 ∧ A(x) ≠ 0`!
          let D : MvPolynomial (Fin 4) K :=
            splitRegPoly P * clearedGradY P (lagW3 1) * clearedGradY P (lagW3 2) * clearedGradY P (lagW3 3)
          have hD_ne : D ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero hregPoly (hN123 1 (by decide)))
              (hN123 2 (by decide))) (hN123 3 (by decide))
          refine truncRem_coeff_eq_zero_of_open hMA hα_ne 0 k (μ + α) hD_ne fun x hDx hαx hAx ↦ ?_
          simp only [D, map_mul, mul_ne_zero_iff] at hDx
          have hsr : IsSplitRegular P x := (eval_splitRegPoly_ne_zero_iff P x).mp hDx.1.1.1
          have hG_ne (n : Fin 4) (hn : n ≠ 0) : eval (splitProfY P x) (pderiv (lagW3 n) P) ≠ 0 := by
            have hcn : eval x (clearedGradY P (lagW3 n)) ≠ 0 := by
              fin_cases n
              · exact absurd rfl hn
              · exact hDx.1.1.2
              · exact hDx.1.2
              · exact hDx.2
            rw [eval_clearedGradY P (lagW3 n) x hsr.1 hsr.2.1] at hcn
            exact right_ne_zero_of_mul hcn
          have hG0_eq : eval (splitProfY P x) (pderiv (lagW3 0) P) = 0 :=
            (clearedGradY_eq_zero_iff_eval_split hregPoly (lagW3 0)).mp (hfac (lagW3 0) rfl) x hsr
          -- Pure off-facet vanishing from Step A at `r = 0`:
          have hoff_pure : ∀ γ_off : Vertex 4 →₀ ℕ, isOff 0 γ_off → (truncRem P 0 x k).coeff γ_off = 0 :=
            fun γ_off hγ ↦ by
              simpa using truncRem_coeff_singV_eq_zero_of_eval_off hMA hΔ 0 hoff hαx hAx k γ_off hγ 0 (Nat.zero_le k)
          -- Verify `hLsub r` for ALL `r : Fin 5` using the lexicographic IH!
          have hLsub (r : Fin 5) : SubZero (μ + α)
              (liftJHom (splitBg5 x) 1 (lowerB4 (polyFn P) r) +
                (C (x4Val P x) + zLower P 0 x k 1 r) * liftJHom (splitBg5 x) 1 (lowerA4 (polyFn P) r)) := by
            intro m' hm' hne'
            have hm'top : m' top4V = 0 := by
              have hle := hm' top4V
              have hμt : μ top4V = 0 := by
                by_contra hne; have := hμ top4V (Finsupp.mem_support_iff.mpr hne); exact Bool.noConfusion this
              have hαt : α top4V = 0 := by
                by_contra hne; exact (hα top4V (Finsupp.mem_support_iff.mpr hne)).2 rfl
              simp [hμt, hαt] at hle; exact hle
            rw [coeff_lowerRem_liftJHom hMA 0 x k 1 r m' hm'top]
            split_ifs with hall
            · let μ' : Vertex 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v ↦ if v 0 = false then m' v else 0
              let α' : Vertex 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v ↦ if v 0 = true then m' v else 0
              have hμ' : isOff 0 μ' := fun v hv ↦ by
                have hne := Finsupp.mem_support_iff.mp hv
                change (if v 0 = false then m' v else 0) ≠ 0 at hne
                cases h : v 0 <;> simp [h] at hne ⊢
              have hα' : isOnNt 0 α' := fun v hv ↦ by
                have hne := Finsupp.mem_support_iff.mp hv
                change (if v 0 = true then m' v else 0) ≠ 0 at hne
                cases h : v 0
                · simp [h] at hne
                · refine ⟨rfl, fun ht ↦ ?_⟩; subst ht; simp [hm'top] at hne
              have hm'_split : m' = μ' + α' := by
                ext v; change m' v = (if v 0 = false then m' v else 0) + (if v 0 = true then m' v else 0)
                cases v 0 <;> simp
              have hμ'_le : μ' ≤ μ := fun v ↦ by
                change (if v 0 = false then m' v else 0) ≤ μ v
                by_cases hv : v 0 = false
                · simp only [hv, ↓reduceIte]
                  have hαv : α v = 0 := by
                    by_contra hne; have := (hα v (Finsupp.mem_support_iff.mpr hne)).1
                    rw [hv] at this; exact Bool.noConfusion this
                  have h1 := hm' v; simpa [hαv] using h1
                · simp [hv]
              have hα'_le : α' ≤ α := fun v ↦ by
                change (if v 0 = true then m' v else 0) ≤ α v
                by_cases hv : v 0 = true
                · simp only [hv, ↓reduceIte]
                  have hμv : μ v = 0 := by
                    by_contra hne; have := hμ v (Finsupp.mem_support_iff.mpr hne)
                    rw [hv] at this; exact Bool.noConfusion this
                  have h1 := hm' v; simpa [hμv] using h1
                · simp [hv]
              rw [hm'_split] at hall ⊢
              obtain ⟨hadd, hpμ_off, hdeg_pμ, hbw_pμ, hpα_on, hdeg_pα, _⟩ :=
                pullMonom_dropMap_1_split r μ' α' hμ' hα' hall
              rw [hadd]
              by_cases hpμ0 : pullMonom (dropMap 1 r) μ' = 0
              · rw [hpμ0, zero_add]
                exact truncRem_coeff_onNt_eq_zero hMA hΔ 0 hαx hAx k hpα_on
                  (by rw [hdeg_pα]; exact (mDeg_le_of_le hα'_le).trans (hd_al ▸ hdk))
              · by_cases hμ'lt : μ' ≠ μ
                · have hdeg_lt : mDeg (pullMonom (dropMap 1 r) μ') < d_mu := by
                    rw [hdeg_pμ, ← hd_mu]; exact mDeg_lt_of_lt hμ'_le hμ'lt
                  exact ih_deg _ hdeg_lt _ _ k _ _ hpμ_off hpμ0 rfl rfl hpα_on rfl
                    (by rw [hdeg_pα]; exact (mDeg_le_of_le hα'_le).trans (hd_al ▸ hdk)) x hαx hAx
                · push Not at hμ'lt; subst hμ'lt
                  have hα'lt : α' ≠ α := fun h ↦ hne' (by rw [hm'_split, h])
                  have hdeg_al_lt : mDeg (pullMonom (dropMap 1 r) α') < d_al := by
                    rw [hdeg_pα, ← hd_al]; exact mDeg_lt_of_lt hα'_le hα'lt
                  by_cases hbw_lt : monomBinWt (pullMonom (dropMap 1 r) μ') < bw_mu
                  · exact ih_bw _ hbw_lt _ k _ _ hpμ_off hpμ0 (hdeg_pμ.trans hd_mu) rfl hpα_on rfl
                      (by omega) x hαx hAx
                  · have hbw_eq : monomBinWt (pullMonom (dropMap 1 r) μ') = bw_mu := by omega
                    exact ih_al _ hdeg_al_lt k _ _ hpμ_off hpμ0 (hdeg_pμ.trans hd_mu) hbw_eq hpα_on rfl
                      (by omega) x hαx hAx
            · rfl
          -- Outer IH on `truncRem P 0 (shift4Val P x) k` below `μ`!
          have hY_ih : ∀ γ_off γ_on : Vertex 4 →₀ ℕ,
              isOff 0 γ_off → γ_off ≠ 0 → isOnNt 0 γ_on → mDeg γ_on ≤ k →
              (mDeg γ_off < mDeg μ ∨ (mDeg γ_off = mDeg μ ∧ monomBinWt γ_off < monomBinWt μ)) →
              (truncRem P 0 (shift4Val P x) k).coeff (γ_off + γ_on) = 0 := by
            intro γ_off γ_on hgo hgo_ne hgon hgon_k hlt
            rcases hlt with hdlt | ⟨hdeq, hbwlt⟩
            · exact ih_deg _ (hd_mu ▸ hdlt) _ _ k _ _ hgo hgo_ne rfl rfl hgon rfl hgon_k
                (shift4Val P x) hsr.2.1 hsr.2.2.2
            · exact ih_bw _ (hbw_mu ▸ hbwlt) _ k _ _ hgo hgo_ne (hdeq.trans hd_mu) rfl hgon rfl hgon_k
                (shift4Val P x) hsr.2.1 hsr.2.2.2
          -- Helper for the value of `L r` at `μ + α`:
          let Lval (r : Fin 5) : K :=
            (liftJHom (splitBg5 x) 1 (lowerB4 (polyFn P) r) +
              (C (x4Val P x) + zLower P 0 x k 1 r) * liftJHom (splitBg5 x) 1 (lowerA4 (polyFn P) r)).coeff (μ + α)
          have hmtop : (μ + α) top4V = 0 := by
            have hμt : μ top4V = 0 := by
              by_contra hne; have := hμ top4V (Finsupp.mem_support_iff.mpr hne); exact Bool.noConfusion this
            have hαt : α top4V = 0 := by
              by_contra hne; exact (hα top4V (Finsupp.mem_support_iff.mpr hne)).2 rfl
            simp [hμt, hαt]
          have hL0 : Lval 0 = 0 := by
            simp only [Lval, coeff_lowerRem_liftJHom hMA 0 x k 1 0 (μ + α) hmtop]
            have hnot : ¬ ∀ u ∈ (μ + α).support, (Fin.insertNth (α := fun _ ↦ Bool) 1 false u) 0 = false := by
              intro hall
              have hα_ne : α ≠ 0 := fun h0 ↦ hsing (fun b hb ↦ by simp [h0] at hb)
              obtain ⟨b, hb⟩ : ∃ b, b ∈ α.support :=
                Finset.nonempty_iff_ne_empty.mpr (fun h0 ↦ hα_ne (Finsupp.support_eq_empty.mp h0))
              have hb_mem : b ∈ (μ + α).support :=
                Finsupp.mem_support_iff.mpr (by have := Finsupp.mem_support_iff.mp hb; simp only [Finsupp.add_apply]; omega)
              have h1 := hall b hb_mem
              have h2 := ins1_coord0_on0 b (hα b hb).1
              rw [h2] at h1; exact Bool.noConfusion h1
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
          have hL1 : Lval 1 = (truncRem P 0 x k).coeff (μ + α) := by
            simp only [Lval, coeff_lowerRem_liftJHom hMA 0 x k 1 1 (μ + α) hmtop]
            have hall : ∀ u ∈ (μ + α).support, (Fin.insertNth (α := fun _ ↦ Bool) 1 false u) 1 = false :=
              fun u _ ↦ by simp
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
            congr 1; ext v; rw [pullMonom_apply]
            by_cases hvt : v = top4V
            · subst hvt; simp [dropMap, hmtop]
            · simp [dropMap_self 1 v hvt]
          have hsum_eq (l : Fin 5) (hl : l = 2 ∨ l = 3 ∨ l = 4) :
              (∑ q : Fin 4, eval (splitProfY P x) (pderiv (lagW3 q) P) * Lval ((0 : Fin 5).succAbove q)) =
              (∑ q : Fin 4, eval (splitProfY P x) (pderiv (lagW3 q) P) * Lval (l.succAbove q)) :=
            crossPoly4_trunc_sum_eq hMA hc hΔ 0 hsr k 1 0 l μ α hμ hμ_ne hα (hd_al ▸ hdk)
              drop_on_m0_0_j1 drop_dichot_m0_0_j1 hoff_pure i0_no_off_m0_0_j1
              (l_off_m0_0_j1 l hl) (l_on_m0_0_j1 l hl) (l_lag_const_m0_0_j1 l hl) hLsub hY_ih
          have hL_zero_of_ex (n : Fin 4) (hn : n ≠ 0) (r : Fin 5) (hr : r = n.succ)
              (hex : ∃ b ∈ α.support, b n = true) :
              Lval r = 0 := by
            simp only [Lval, coeff_lowerRem_liftJHom hMA 0 x k 1 r (μ + α) hmtop]
            obtain ⟨b, hb, hbn⟩ := hex
            have hnot : ¬ ∀ u ∈ (μ + α).support, (Fin.insertNth (α := fun _ ↦ Bool) 1 false u) r = false := by
              intro hall
              have hb_mem : b ∈ (μ + α).support :=
                Finsupp.mem_support_iff.mpr (by have := Finsupp.mem_support_iff.mp hb; simp only [Finsupp.add_apply]; omega)
              have h1 := hall b hb_mem
              rw [hr, ins1_coord_succ n hn b, hbn] at h1; exact Bool.noConfusion h1
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
          -- Case split on `n = 1, 2, 3`!
          rcases hex_bit with hex1 | ⟨h1f, hex2⟩ | ⟨h12f, hex3⟩
          · -- Case `n = 1`: `U_0 - U_2` gives `G_1 * L_1 = 0`!
            have hL2 : Lval 2 = 0 := hL_zero_of_ex 1 (by decide) 2 (by decide) hex1
            have hmul : eval (splitProfY P x) (pderiv (lagW3 1) P) * Lval 1 = 0 :=
              elim_sum_0_2 (fun q ↦ eval (splitProfY P x) (pderiv (lagW3 q) P)) Lval
                rfl rfl rfl rfl rfl (hsum_eq 2 (Or.inl rfl)) hG0_eq hL0 hL2
            rw [← hL1]; exact (mul_eq_zero.mp hmul).resolve_left (hG_ne 1 (by decide))
          · -- Case `n = 2`: `U_0 - U_3` gives `G_1 * L_1 + (G_2 - G_1) * L_2 = 0`!
            have hL3 : Lval 3 = 0 := hL_zero_of_ex 2 (by decide) 3 (by decide) hex2
            have hcomb : eval (splitProfY P x) (pderiv (lagW3 1) P) * Lval 1 +
                (eval (splitProfY P x) (pderiv (lagW3 2) P) - eval (splitProfY P x) (pderiv (lagW3 1) P)) * Lval 2 = 0 :=
              elim_sum_0_3 (fun q ↦ eval (splitProfY P x) (pderiv (lagW3 q) P)) Lval
                rfl rfl rfl rfl rfl rfl (hsum_eq 3 (Or.inr (Or.inl rfl))) hG0_eq hL0 hL3
            by_cases hμ1 : ∀ a ∈ μ.support, a 1 = false
            · -- Then `Lval 2 = Lval 1`, telescoping to `G_2 * L_1 = 0`!
              have hL2_eq : Lval 2 = Lval 1 := by
                rw [hL1]; simp only [Lval, coeff_lowerRem_liftJHom hMA 0 x k 1 2 (μ + α) hmtop]
                have hall : ∀ u ∈ (μ + α).support, (Fin.insertNth (α := fun _ ↦ Bool) 1 false u) 2 = false := by
                  intro u hu
                  rw [ins1_coord2 u]
                  rcases Finset.mem_union.mp (Finsupp.support_add hu) with h | h
                  · exact hμ1 u h
                  · exact h1f u h
                rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
                congr 1; ext v; rw [pullMonom_apply]
                by_cases hv : v ∈ (μ + α).support
                · have hv1 : v 1 = false := by
                    rcases Finset.mem_union.mp (Finsupp.support_add hv) with h | h
                    · exact hμ1 v h
                    · exact h1f v h
                  have hvnt : v ≠ top4V := fun ht ↦ (Finsupp.mem_support_iff.mp hv) (ht ▸ hmtop)
                  simp [dropMap_1_2_fixed v hvnt hv1]
                · cases hd : dropMap 1 2 v with
                  | none => simp [Finsupp.notMem_support_iff.mp hv]
                  | some u =>
                    simp only [Option.elim_some]
                    by_cases hu : u ∈ (μ + α).support
                    · exfalso
                      have hu1 : u 1 = false := by
                        rcases Finset.mem_union.mp (Finsupp.support_add hu) with h | h
                        · exact hμ1 u h
                        · exact h1f u h
                      have hunt : u ≠ top4V := fun ht ↦ (Finsupp.mem_support_iff.mp hu) (ht ▸ hmtop)
                      have hvu : v = u := dropMap_injective 1 2 v u u hd (dropMap_1_2_fixed u hunt hu1)
                      exact hv (hvu ▸ hu)
                    · rw [Finsupp.notMem_support_iff.mp hu, Finsupp.notMem_support_iff.mp hv]
              rw [hL2_eq] at hcomb
              have hmul : eval (splitProfY P x) (pderiv (lagW3 2) P) * Lval 1 = 0 := telescope2 hcomb
              rw [← hL1]; exact (mul_eq_zero.mp hmul).resolve_left (hG_ne 2 (by decide))
            · -- `∃ a ∈ μ.support, a 1 = true`, so `Lval 2 = 0`, leaving `G_1 * L_1 = 0`!
              push Not at hμ1; obtain ⟨a, ha, ha1⟩ := hμ1
              have ha1t : a 1 = true := by cases h : a 1 <;> [exact absurd h ha1; rfl]
              have hL2 : Lval 2 = 0 := by
                simp only [Lval, coeff_lowerRem_liftJHom hMA 0 x k 1 2 (μ + α) hmtop]
                have hnot : ¬ ∀ u ∈ (μ + α).support, (Fin.insertNth (α := fun _ ↦ Bool) 1 false u) 2 = false := by
                  intro hall
                  have ha_mem : a ∈ (μ + α).support :=
                    Finsupp.mem_support_iff.mpr (by have := Finsupp.mem_support_iff.mp ha; simp only [Finsupp.add_apply]; omega)
                  have h1 := hall a ha_mem; rw [ins1_coord2 a, ha1t] at h1; exact Bool.noConfusion h1
                exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
              rw [hL2, mul_zero, add_zero] at hcomb
              rw [← hL1]; exact (mul_eq_zero.mp hcomb).resolve_left (hG_ne 1 (by decide))
          · -- Case `n = 3`: `U_0 - U_4` gives `G_1 * L_1 + (G_2 - G_1) * L_2 + (G_3 - G_2) * L_3 = 0`!
            have hL4 : Lval 4 = 0 := hL_zero_of_ex 3 (by decide) 4 (by decide) hex3
            have hcomb : eval (splitProfY P x) (pderiv (lagW3 1) P) * Lval 1 +
                (eval (splitProfY P x) (pderiv (lagW3 2) P) - eval (splitProfY P x) (pderiv (lagW3 1) P)) * Lval 2 +
                (eval (splitProfY P x) (pderiv (lagW3 3) P) - eval (splitProfY P x) (pderiv (lagW3 2) P)) * Lval 3 = 0 :=
              elim_sum_0_4 (fun q ↦ eval (splitProfY P x) (pderiv (lagW3 q) P)) Lval
                rfl rfl rfl rfl rfl rfl rfl (hsum_eq 4 (Or.inr (Or.inr rfl))) hG0_eq hL0 hL4
            by_cases hμ1 : ∀ a ∈ μ.support, a 1 = false
            · have hL2_eq : Lval 2 = Lval 1 := by
                rw [hL1]; simp only [Lval, coeff_lowerRem_liftJHom hMA 0 x k 1 2 (μ + α) hmtop]
                have hall : ∀ u ∈ (μ + α).support, (Fin.insertNth (α := fun _ ↦ Bool) 1 false u) 2 = false := by
                  intro u hu; rw [ins1_coord2 u]
                  rcases Finset.mem_union.mp (Finsupp.support_add hu) with h | h
                  · exact hμ1 u h
                  · exact (h12f u h).1
                rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]; congr 1; ext v; rw [pullMonom_apply]
                by_cases hv : v ∈ (μ + α).support
                · have hv1 : v 1 = false := by
                    rcases Finset.mem_union.mp (Finsupp.support_add hv) with h | h
                    · exact hμ1 v h
                    · exact (h12f v h).1
                  have hvnt : v ≠ top4V := fun ht ↦ (Finsupp.mem_support_iff.mp hv) (ht ▸ hmtop)
                  simp [dropMap_1_2_fixed v hvnt hv1]
                · cases hd : dropMap 1 2 v with
                  | none => simp [Finsupp.notMem_support_iff.mp hv]
                  | some u =>
                    simp only [Option.elim_some]
                    by_cases hu : u ∈ (μ + α).support
                    · exfalso
                      have hu1 : u 1 = false := by
                        rcases Finset.mem_union.mp (Finsupp.support_add hu) with h | h
                        · exact hμ1 u h
                        · exact (h12f u h).1
                      have hunt : u ≠ top4V := fun ht ↦ (Finsupp.mem_support_iff.mp hu) (ht ▸ hmtop)
                      exact hv ((dropMap_injective 1 2 v u u hd (dropMap_1_2_fixed u hunt hu1)) ▸ hu)
                    · rw [Finsupp.notMem_support_iff.mp hu, Finsupp.notMem_support_iff.mp hv]
              by_cases hμ2 : ∀ a ∈ μ.support, a 2 = false
              · -- `Lval 2 = Lval 3 = Lval 1`, telescoping to `G_3 * L_1 = 0`!
                have hL3_eq : Lval 3 = Lval 1 := by
                  rw [hL1]; simp only [Lval, coeff_lowerRem_liftJHom hMA 0 x k 1 3 (μ + α) hmtop]
                  have hall : ∀ u ∈ (μ + α).support, (Fin.insertNth (α := fun _ ↦ Bool) 1 false u) 3 = false := by
                    intro u hu; rw [ins1_coord3 u]
                    rcases Finset.mem_union.mp (Finsupp.support_add hu) with h | h
                    · exact hμ2 u h
                    · exact (h12f u h).2
                  rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]; congr 1; ext v; rw [pullMonom_apply]
                  have hfix (u : Vertex 4) (hu : u ∈ (μ + α).support) : dropMap 1 3 u = some u := by
                    rcases Finset.mem_union.mp (Finsupp.support_add hu) with h | h
                    · exact dropMap_1_3_off0_fixed u (hμ u h) (hμ1 u h) (hμ2 u h)
                    · exact dropMap_1_3_on0_fixed u (hα u h).1 (hα u h).2 (h12f u h).1 (h12f u h).2
                  by_cases hv : v ∈ (μ + α).support
                  · simp [hfix v hv]
                  · cases hd : dropMap 1 3 v with
                    | none => simp [Finsupp.notMem_support_iff.mp hv]
                    | some u =>
                      simp only [Option.elim_some]
                      by_cases hu : u ∈ (μ + α).support
                      · exfalso; exact hv ((dropMap_injective 1 3 v u u hd (hfix u hu)) ▸ hu)
                      · rw [Finsupp.notMem_support_iff.mp hu, Finsupp.notMem_support_iff.mp hv]
                rw [hL2_eq, hL3_eq] at hcomb
                have hmul : eval (splitProfY P x) (pderiv (lagW3 3) P) * Lval 1 = 0 := telescope3 hcomb
                rw [← hL1]; exact (mul_eq_zero.mp hmul).resolve_left (hG_ne 3 (by decide))
              · -- `∃ a ∈ μ.support, a 2 = true` → `Lval 3 = 0`, `Lval 2 = Lval 1`, giving `G_2 * L_1 = 0`!
                push Not at hμ2; obtain ⟨a, ha, ha2⟩ := hμ2
                have ha2t : a 2 = true := by cases h : a 2 <;> [exact absurd h ha2; rfl]
                have hL3 : Lval 3 = 0 := by
                  simp only [Lval, coeff_lowerRem_liftJHom hMA 0 x k 1 3 (μ + α) hmtop]
                  have hnot : ¬ ∀ u ∈ (μ + α).support, (Fin.insertNth (α := fun _ ↦ Bool) 1 false u) 3 = false := by
                    intro hall
                    have ha_mem : a ∈ (μ + α).support :=
                      Finsupp.mem_support_iff.mpr (by have := Finsupp.mem_support_iff.mp ha; simp only [Finsupp.add_apply]; omega)
                    have h1 := hall a ha_mem; rw [ins1_coord3 a, ha2t] at h1; exact Bool.noConfusion h1
                  exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
                rw [hL2_eq, hL3] at hcomb
                have hmul : eval (splitProfY P x) (pderiv (lagW3 2) P) * Lval 1 = 0 := telescope3_mid hcomb
                rw [← hL1]; exact (mul_eq_zero.mp hmul).resolve_left (hG_ne 2 (by decide))
            · -- `∃ a ∈ μ.support, a 1 = true` → `Lval 2 = 0` AND `Lval 3 = 0` (either inactive or strictly smaller `monomBinWt`)!
              push Not at hμ1; obtain ⟨a, ha, ha1⟩ := hμ1
              have ha1t : a 1 = true := by cases h : a 1 <;> [exact absurd h ha1; rfl]
              have hL2 : Lval 2 = 0 := by
                simp only [Lval, coeff_lowerRem_liftJHom hMA 0 x k 1 2 (μ + α) hmtop]
                have hnot : ¬ ∀ u ∈ (μ + α).support, (Fin.insertNth (α := fun _ ↦ Bool) 1 false u) 2 = false := by
                  intro hall
                  have ha_mem : a ∈ (μ + α).support :=
                    Finsupp.mem_support_iff.mpr (by have := Finsupp.mem_support_iff.mp ha; simp only [Finsupp.add_apply]; omega)
                  have h1 := hall a ha_mem; rw [ins1_coord2 a, ha1t] at h1; exact Bool.noConfusion h1
                exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
              have hL3 : Lval 3 = 0 := by
                simp only [Lval, coeff_lowerRem_liftJHom hMA 0 x k 1 3 (μ + α) hmtop]
                split_ifs with hall
                · obtain ⟨hadd, hpμ_off, hdeg_pμ, _, hpα_on, hdeg_pα, hlt_bw⟩ :=
                    pullMonom_dropMap_1_split 3 μ α hμ hα hall
                  rw [hadd]
                  have hpμ_ne : pullMonom (dropMap 1 3) μ ≠ 0 := fun h0 ↦
                    hμ_ne (mDeg_eq_zero_iff.mp (by rw [← hdeg_pμ, h0, mDeg_zero]))
                  have hbw_lt : monomBinWt (pullMonom (dropMap 1 3) μ) < bw_mu := by
                    rw [← hbw_mu]
                    exact hlt_bw a ha (fun v hd ↦ dropMap_1_3_off0_lt_of_bit1 v a (hμ a ha) ha1t hd)
                  exact ih_bw _ hbw_lt _ k _ _ hpμ_off hpμ_ne (hdeg_pμ.trans hd_mu) rfl hpα_on rfl
                    (by rw [hdeg_pα, hd_al]; exact hdk) x hαx hAx
                · rfl
              rw [hL2, hL3] at hcomb
              have hmul : eval (splitProfY P x) (pderiv (lagW3 1) P) * Lval 1 = 0 := telescope3_first hcomb
              rw [← hL1]; exact (mul_eq_zero.mp hmul).resolve_left (hG_ne 1 (by decide))

/-- **UNCONDITIONAL ALL-DEGREE CLOSURE OF `m₀ = 0, N = {1, 2, 3}` (`d ≤ 16`)**:
NO irreducible, full-support, multiaffine `Consistent5` polynomial `P` of ANY degree `d ≤ 16`
over an infinite field `K` satisfies `allDegDisc P = 0`, `splitRegPoly P ≠ 0`,
`∀ v, v 0 = false → clearedGradY P v = 0`, and `∀ n ≠ 0, clearedGradY P (lagW3 n) ≠ 0`! -/
theorem not_hFacet_m0_zero_N123 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hΔ : allDegDisc P = 0) (hregPoly : splitRegPoly P ≠ 0)
    (hfac : ∀ v : Vertex 4, v 0 = false → clearedGradY P v = 0)
    (hN123 : ∀ n : Fin 4, n ≠ 0 → clearedGradY P (lagW3 n) ≠ 0) :
    False := by
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hregPoly
  have hsr := (eval_splitRegPoly_ne_zero_iff P x).mp hx
  exact not_all_truncRem_zero_of_irreducible h.irreducible h.fullSupport h.multiAffine hΔ 0
    hsr.1 hsr.2.2.1 fun k μ α hμ hμ_ne hα hαk ↦
      truncRem_coeff_eq_zero_of_m0_zero_N123 h.multiAffine h.consistent hΔ hregPoly hfac hN123
        (mDeg μ) (monomBinWt μ) (mDeg α) k μ α hμ hμ_ne rfl rfl hα rfl hαk x hsr.1 hsr.2.2.1

private theorem revVertex_lagW3 (n : Fin 4) : revVertex (lagW3 n) = lagW3 (Fin.rev n) := by
  revert n; decide

private theorem finRev_ne_three_of_ne_zero (n : Fin 4) (hn : n ≠ 0) : Fin.rev n ≠ 3 := by
  revert n hn; decide

private theorem finRev_ne_two_of_ne_one (n : Fin 4) (hn : n ≠ 1) : Fin.rev n ≠ 2 := by
  revert n hn; decide

/-- **UNCONDITIONAL ALL-DEGREE CLOSURE OF `m₀ = 3, N = {0, 1, 2}` (`d ≤ 16`)**:
immediate from `not_hFacet_m0_zero_N123` via coordinate reversal `revDirPoly`! -/
theorem not_hFacet_m0_three_N012 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hΔ : allDegDisc P = 0) (hregPoly : splitRegPoly P ≠ 0)
    (hfac : ∀ v : Vertex 4, v 3 = false → clearedGradY P v = 0)
    (hN012 : ∀ n : Fin 4, n ≠ 3 → clearedGradY P (lagW3 n) ≠ 0) :
    False := by
  refine not_hFacet_m0_zero_N123 (allDegCandidate_revDirPoly h)
    (by rw [allDegDisc_revDirPoly, hΔ]) (by rw [splitRegPoly_revDirPoly]; exact hregPoly)
    (fun v hv ↦ by rw [clearedGradY_revDirPoly]; exact hfac (revVertex v) (by simp [revVertex, hv]))
    (fun n hn ↦ by
      rw [clearedGradY_revDirPoly, revVertex_lagW3 n]
      exact hN012 (Fin.rev n) (finRev_ne_three_of_ne_zero n hn))

end CloseM0ZeroAndThree

/-! ## 3. Unconditional Closure of `m₀ = 1, N = {0, 2, 3}` & `m₀ = 2, N = {0, 1, 3}` (`d ≤ 16`) -/

section CloseM0OneAndTwo

variable {K : Type*} [Field K]

/-- Predicate: `f : (Fin 4 → K) → K` is cleared to a polynomial by `α(midTriple x)^e`. -/
private def IsClearedRatA (P : MvPolynomial (Vertex 4) K) (f : (Fin 4 → K) → K) : Prop :=
  ∃ (e : ℕ) (N : MvPolynomial (Fin 4) K),
    ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha P) ≠ 0 →
      eval (midTriple x) (allDegAlpha P) ^ e * f x = eval x N

private theorem isClearedRatA_const (P : MvPolynomial (Vertex 4) K) (c : K) :
    IsClearedRatA P (fun _ ↦ c) :=
  ⟨0, C c, fun _ _ ↦ by simp⟩

private theorem isClearedRatA_coord (P : MvPolynomial (Vertex 4) K) (i : Fin 4) :
    IsClearedRatA P (fun x ↦ x i) :=
  ⟨0, X i, fun _ _ ↦ by simp⟩

private theorem isClearedRatA_x4Val (P : MvPolynomial (Vertex 4) K) :
    IsClearedRatA P (fun x ↦ x4Val P x) :=
  ⟨1, -rename Fin.succ (allDegBeta P), fun x hα ↦ by
    have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
    simp only [pow_one, map_neg, eval_rename, hmid]
    unfold x4Val; field_simp [hα]⟩

private theorem isClearedRatA_splitProfX (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    IsClearedRatA P (fun x ↦ splitProfX P x v) := by
  have hwf : ∀ x, splitProfX P x v = ![x 0, x 1, x 2, x 3, x4Val P x] (weightFin5 v) :=
    fun x ↦ congrFun (splitProfX_eq_weightFin5 P x) v
  simp_rw [hwf]
  generalize weightFin5 v = k
  fin_cases k
  · exact isClearedRatA_coord P 0
  · exact isClearedRatA_coord P 1
  · exact isClearedRatA_coord P 2
  · exact isClearedRatA_coord P 3
  · exact isClearedRatA_x4Val P

private theorem isClearedRatA_add {P : MvPolynomial (Vertex 4) K} {f g : (Fin 4 → K) → K}
    (hf : IsClearedRatA P f) (hg : IsClearedRatA P g) :
    IsClearedRatA P (fun x ↦ f x + g x) := by
  obtain ⟨a, N₁, h₁⟩ := hf
  obtain ⟨b, N₂, h₂⟩ := hg
  refine ⟨a + b, rename Fin.succ (allDegAlpha P) ^ b * N₁ + rename Fin.succ (allDegAlpha P) ^ a * N₂,
    fun x hα ↦ ?_⟩
  have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
  simp only [map_add, map_mul, map_pow, eval_rename, hmid]
  rw [pow_add]
  linear_combination eval (midTriple x) (allDegAlpha P) ^ b * h₁ x hα +
    eval (midTriple x) (allDegAlpha P) ^ a * h₂ x hα

private theorem isClearedRatA_mul {P : MvPolynomial (Vertex 4) K} {f g : (Fin 4 → K) → K}
    (hf : IsClearedRatA P f) (hg : IsClearedRatA P g) :
    IsClearedRatA P (fun x ↦ f x * g x) := by
  obtain ⟨a, N₁, h₁⟩ := hf
  obtain ⟨b, N₂, h₂⟩ := hg
  refine ⟨a + b, N₁ * N₂, fun x hα ↦ ?_⟩
  rw [map_mul, ← h₁ x hα, ← h₂ x hα, pow_add]; ring

private theorem isClearedRatA_sum {ι : Type*} {P : MvPolynomial (Vertex 4) K}
    (s : Finset ι) (f : ι → (Fin 4 → K) → K) (hf : ∀ i ∈ s, IsClearedRatA P (f i)) :
    IsClearedRatA P (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isClearedRatA_const P 0
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = (fun x ↦ f a x + ∑ i ∈ s, f i x) := by
      funext x; exact Finset.sum_insert ha
    rw [heq]; exact isClearedRatA_add h1 h2

private theorem isClearedRatA_shiftEval_coeff (P : MvPolynomial (Vertex 4) K) :
    ∀ (Q : MvPolynomial (Vertex 4) K) (m : Vertex 4 →₀ ℕ),
      IsClearedRatA P (fun x ↦ (shiftEval (splitProfX P x) Q).coeff m) := by
  intro Q
  induction Q using MvPolynomial.induction_on with
  | C a =>
    intro m
    have heq : (fun x ↦ (shiftEval (splitProfX P x) (C a)).coeff m) =
        fun _ ↦ (C a : MvPolynomial (Vertex 4) K).coeff m := by
      funext x; simp [shiftEval]
    rw [heq]; exact isClearedRatA_const P _
  | add p q hp hq =>
    intro m
    have heq : (fun x ↦ (shiftEval (splitProfX P x) (p + q)).coeff m) =
        fun x ↦ (shiftEval (splitProfX P x) p).coeff m + (shiftEval (splitProfX P x) q).coeff m := by
      funext x; simp only [shiftEval, map_add]; exact (MvPolynomial.lcoeff K m).map_add _ _
    rw [heq]; exact isClearedRatA_add (hp m) (hq m)
  | mul_X p v ih =>
    intro m
    have heq : (fun x ↦ (shiftEval (splitProfX P x) (p * X v)).coeff m) =
        fun x ↦ ∑ e ∈ Finset.antidiagonal m,
          (shiftEval (splitProfX P x) p).coeff e.1 *
            (C (splitProfX P x v) + X v : MvPolynomial (Vertex 4) K).coeff e.2 := by
      funext x; simp only [shiftEval, map_mul, aeval_X, coeff_mul]
    rw [heq]
    refine isClearedRatA_sum _ _ fun e _ ↦ isClearedRatA_mul (ih e.1) ?_
    have hcoeff : (fun x ↦ (C (splitProfX P x v) + X v : MvPolynomial (Vertex 4) K).coeff e.2) =
        fun x ↦ (if e.2 = 0 then splitProfX P x v else 0) + (X v : MvPolynomial (Vertex 4) K).coeff e.2 := by
      funext x; rw [coeff_add', coeff_C]
      by_cases h0 : e.2 = 0 <;> simp [h0, eq_comm]
    rw [hcoeff]
    refine isClearedRatA_add ?_ (isClearedRatA_const P _)
    by_cases h0 : e.2 = 0
    · simp only [h0, ↓reduceIte]; exact isClearedRatA_splitProfX P v
    · simp only [h0, ↓reduceIte]; exact isClearedRatA_const P 0

private theorem shiftEval_coeff_eq_zero_of_open_alpha [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hα_ne : allDegAlpha P ≠ 0) (m : Vertex 4 →₀ ℕ)
    {D : MvPolynomial (Fin 4) K} (hD : D ≠ 0)
    (hopen : ∀ x : Fin 4 → K, eval x D ≠ 0 → eval (midTriple x) (allDegAlpha P) ≠ 0 →
      (shiftEval (splitProfX P x) P).coeff m = 0) :
    ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha P) ≠ 0 →
      (shiftEval (splitProfX P x) P).coeff m = 0 := by
  obtain ⟨e, N, hN⟩ := isClearedRatA_shiftEval_coeff P P m
  have hα4_ne : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha P) ≠ 0 := fun h0 ↦
    hα_ne ((MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)) (by simpa using h0))
  have hN0 : N = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hD hα4_ne) fun x hx ↦ ?_
    simp only [map_mul, mul_ne_zero_iff] at hx
    have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
    have hαx : eval (midTriple x) (allDegAlpha P) ≠ 0 := by simpa [eval_rename, hmid] using hx.2
    rw [← hN x hαx]; dsimp only; rw [hopen x hx.1 hαx, mul_zero]
  intro x hαx
  have h0 := hN x hαx
  rw [hN0, map_zero] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero e hαx)

/-- First-order off-facet gradient vanishing for `m₀ = 1, N = {0, 2, 3}` (`d ≤ 16`). -/
theorem clearedGradX_off_eq_zero_of_m0_one_N023 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hreg : splitRegPoly P ≠ 0)
    (hfac : ∀ v : Vertex 4, v 1 = false → clearedGradY P v = 0)
    (hN023 : ∀ n : Fin 4, n ≠ 1 → clearedGradY P (lagW3 n) ≠ 0) :
    ∀ v : Vertex 4, v 1 = false → clearedGradX P v = 0 := by
  intro v hv1
  by_cases hvbot : v = bot4V
  · subst hvbot
    exact (clearedGradX_eq_zero_iff_eval_split hreg bot4V).mpr
      fun x hx ↦ eval_pderiv_bot4V_splitProfX_eq_zero hMA hx.1
  · have hex : ∃ n : Fin 4, n ≠ 1 ∧ v n = true := by
      by_contra hall; push Not at hall
      apply hvbot; funext i
      by_cases hi : i = 1
      · subst hi; exact hv1
      · cases hvi : v i
        · rfl
        · exact absurd hvi (hall i hi)
    obtain ⟨n, hn1, hvn⟩ := hex
    let u := update v n false
    have hun : u n = false := by simp [u]
    have hu1 : u 1 = false := by simp [u, Ne.symm hn1, hv1]
    have hupd : update u n true = v := by
      funext i; by_cases hi : i = n
      · subst hi; simp [u, hvn]
      · simp [u, hi]
    have huY : clearedGradY P u = 0 := hfac u hu1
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
    exact (mul_eq_zero.mp hprod0).resolve_left (hN023 n hn1)

private def setBinWt (S : Finset (Vertex 4)) : ℕ :=
  ∑ v ∈ S, vBinWt v

private theorem removeNth_inj_of_coord_eq' (r : Fin 5) (b : Bool) {u₁ u₂ : Vertex 5}
    (h1 : u₁ r = b) (h2 : u₂ r = b) (heq : Fin.removeNth r u₁ = Fin.removeNth r u₂) :
    u₁ = u₂ := by
  have h1' := Fin.insertNth_self_removeNth (α := fun _ ↦ Bool) r u₁
  have h2' := Fin.insertNth_self_removeNth (α := fun _ ↦ Bool) r u₂
  rw [← h1', ← h2', h1, h2, heq]

private theorem insertNth_one_false_weight (v : Vertex 4) (hv1 : v 1 = false) :
    weight (Fin.insertNth (α := fun _ ↦ Bool) 1 false v) < 4 := by
  revert v hv1; decide

private theorem dropLower_insert1_off1 (v : Vertex 4) (hv1 : v 1 = false) (r : Fin 5) :
    Fin.removeNth r (Fin.insertNth (α := fun _ ↦ Bool) 1 false v) 1 = false := by
  revert v hv1 r; decide

private theorem dropLower_insert1_binWt_le (v : Vertex 4) (hv1 : v 1 = false) (r : Fin 5) :
    vBinWt (Fin.removeNth r (Fin.insertNth (α := fun _ ↦ Bool) 1 false v)) ≤ vBinWt v := by
  revert v hv1 r; decide

private theorem dropLower_insert1_0_lt (v : Vertex 4) (hv1 : v 1 = false) (hv0 : v 0 = true) :
    vBinWt (Fin.removeNth (0 : Fin 5) (Fin.insertNth (α := fun _ ↦ Bool) 1 false v)) < vBinWt v := by
  revert v hv1 hv0; decide

private theorem dropLower_insert1_3_lt (v : Vertex 4) (hv1 : v 1 = false) (hv2 : v 2 = true) :
    vBinWt (Fin.removeNth (3 : Fin 5) (Fin.insertNth (α := fun _ ↦ Bool) 1 false v)) < vBinWt v := by
  revert v hv1 hv2; decide

private theorem dropLower_insert1_4_lt (v : Vertex 4) (hv1 : v 1 = false) (hv3 : v 3 = true) :
    vBinWt (Fin.removeNth (4 : Fin 5) (Fin.insertNth (α := fun _ ↦ Bool) 1 false v)) < vBinWt v := by
  revert v hv1 hv3; decide

private theorem removeNth_one_insertNth_one (v : Vertex 4) :
    Fin.removeNth (1 : Fin 5) (Fin.insertNth (α := fun _ ↦ Bool) 1 false v) = v := by
  revert v; decide

private theorem removeNth_two_insertNth_one (v : Vertex 4) (hv1 : v 1 = false) :
    Fin.removeNth (2 : Fin 5) (Fin.insertNth (α := fun _ ↦ Bool) 1 false v) = v := by
  revert v hv1; decide

private theorem removeNth_three_insertNth_one (v : Vertex 4) (hv1 : v 1 = false) (hv2 : v 2 = false) :
    Fin.removeNth (3 : Fin 5) (Fin.insertNth (α := fun _ ↦ Bool) 1 false v) = v := by
  revert v hv1 hv2; decide

private theorem insertNth_one_coord0 (v : Vertex 4) :
    (Fin.insertNth (α := fun _ ↦ Bool) 1 false v) 0 = v 0 := by revert v; decide

private theorem insertNth_one_coord2 (v : Vertex 4) :
    (Fin.insertNth (α := fun _ ↦ Bool) 1 false v) 2 = v 1 := by revert v; decide

private theorem insertNth_one_coord3 (v : Vertex 4) :
    (Fin.insertNth (α := fun _ ↦ Bool) 1 false v) 3 = v 2 := by revert v; decide

private theorem insertNth_one_coord4 (v : Vertex 4) :
    (Fin.insertNth (α := fun _ ↦ Bool) 1 false v) 4 = v 3 := by revert v; decide

/-- **Step A for `m₀ = 1, N = {0, 2, 3}` (ALL degrees `d ≤ 16`)**:
for EVERY `S ⊆ {v : v 1 = false}` and EVERY `x : Fin 4 → K` with `α(midTriple x) ≠ 0`,
`(shiftEval (splitProfX P x) P).coeff (indM S) = 0`! -/
theorem shiftEval_coeff_off1_eq_zero_of_m0_one_N023 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hregPoly : splitRegPoly P ≠ 0)
    (hfac : ∀ v : Vertex 4, v 1 = false → clearedGradY P v = 0)
    (hN023 : ∀ n : Fin 4, n ≠ 1 → clearedGradY P (lagW3 n) ≠ 0) :
    ∀ (k : ℕ) (S : Finset (Vertex 4)), S.card = k → (∀ v ∈ S, v 1 = false) →
      ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha P) ≠ 0 →
        (shiftEval (splitProfX P x) P).coeff (indM S) = 0 := by
  classical
  have hα_ne : allDegAlpha P ≠ 0 := by intro h0; apply hregPoly; simp [splitRegPoly, h0]
  let Z : MvPolynomial (Fin 4) K :=
    splitRegPoly P * clearedGradY P (lagW3 0) * clearedGradY P (lagW3 2) * clearedGradY P (lagW3 3)
  have hZ_ne : Z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hregPoly (hN023 0 (by decide))) (hN023 2 (by decide)))
      (hN023 3 (by decide))
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
    by_cases hk0 : k = 0
    · subst hk0
      intro S hSc _ x hα
      have hSe : S = ∅ := Finset.card_eq_zero.mp hSc
      subst hSe
      have hc0 : (shiftEval (splitProfX P x) P).coeff 0 = eval (0 : Vertex 4 → K) (shiftEval (splitProfX P x) P) := by
        rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
      rw [show indM (∅ : Finset (Vertex 4)) = 0 by simp [indM], hc0, shiftEval]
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
      refine shiftEval_coeff_eq_zero_of_open_alpha hα_ne (indM S) hZ_ne fun x hx _ ↦ ?_
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hSc
      have hv1 : v 1 = false := hoff v (Finset.mem_singleton_self v)
      simp only [Z, map_mul, mul_ne_zero_iff] at hx
      have hsr := (eval_splitRegPoly_ne_zero_iff P x).mp hx.1.1.1
      rw [coeff_shiftEval_singleton hMA]
      have hGX0 := clearedGradX_off_eq_zero_of_m0_one_N023 hMA hc hΔ hregPoly hfac hN023 v hv1
      have h0 := congrArg (MvPolynomial.eval x) hGX0
      rw [map_zero, eval_clearedGradX P v x hsr.1] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hsr.1)
    have hk2 : 2 ≤ k := by omega
    suffices hweight : ∀ w : ℕ, ∀ S : Finset (Vertex 4),
        setBinWt S = w → S.card = k → (∀ v ∈ S, v 1 = false) →
        ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha P) ≠ 0 →
          (shiftEval (splitProfX P x) P).coeff (indM S) = 0 by
      exact fun S hSc hoff ↦ hweight (setBinWt S) S rfl hSc hoff
    intro w
    induction w using Nat.strong_induction_on with
    | _ w ihw =>
      intro S hSw hSc hoff
      refine shiftEval_coeff_eq_zero_of_open_alpha hα_ne (indM S) hZ_ne fun x hx _ ↦ ?_
      simp only [Z, map_mul, mul_ne_zero_iff] at hx
      have hsr : IsSplitRegular P x := (eval_splitRegPoly_ne_zero_iff P x).mp hx.1.1.1
      have hG_ne (n : Fin 4) (hn1 : n ≠ 1) :
          eval (splitProfY P x) (pderiv (lagW3 n) P) ≠ 0 := by
        have hY : eval x (clearedGradY P (lagW3 n)) ≠ 0 := by
          fin_cases n
          · exact hx.1.1.2
          · exact absurd rfl hn1
          · exact hx.1.2
          · exact hx.2
        rw [eval_clearedGradY P (lagW3 n) x hsr.1 hsr.2.1] at hY
        exact right_ne_zero_of_mul hY
      have hG1 : eval (splitProfY P x) (pderiv (lagW3 1) P) = 0 :=
        (clearedGradY_eq_zero_iff_eval_split hregPoly (lagW3 1)).mp (hfac (lagW3 1) (by decide)) x hsr
      -- Lift `S ⊆ off1` via `r₀ = 1`: `lift1 v = (v 0, false, false, v 2, v 3)`!
      let lift1 (v : Vertex 4) (hv1 : v 1 = false) : InitialVertex 4 :=
        ⟨Fin.insertNth (α := fun _ ↦ Bool) 1 false v, insertNth_one_false_weight v hv1⟩
      let W : Finset (InitialVertex 4) := S.attach.image fun ⟨v, hv⟩ ↦ lift1 v (hoff v hv)
      have hW_ne : W.Nonempty := by
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        exact ⟨lift1 v (hoff v hv), Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩⟩
      have hW_card : W.card = k := by
        rw [Finset.card_image_of_injective]
        · simpa using hSc
        · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
          have hval : (Fin.insertNth (α := fun _ ↦ Bool) 1 false a) =
              (Fin.insertNth (α := fun _ ↦ Bool) 1 false b) := by
            simpa [lift1] using congrArg Subtype.val h
          exact Subtype.ext (by simpa using congrArg (Fin.removeNth (1 : Fin 5)) hval)
      have hdrop_off (T : Finset (InitialVertex 4)) (hTW : T ⊆ W) (r : Fin 5) :
          ∀ v ∈ dropLower r T, v 1 = false := by
        intro v hv
        obtain ⟨u, huT, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp (hTW huT)
        exact dropLower_insert1_off1 a (hoff a ha) r
      have hLsub : ∀ r : Fin 5, ∀ T ⊂ W, (∀ u ∈ T, u.1 r = false) →
          (shiftEval (splitProfX P x) P).coeff (indM (dropLower r T)) = 0 := by
        intro r T hTW _
        have hcard_lt : (dropLower r T).card < k :=
          (Finset.card_image_le).trans_lt (by rw [← hW_card]; exact Finset.card_lt_card hTW)
        exact ihk (dropLower r T).card hcard_lt (dropLower r T) rfl
          (hdrop_off T hTW.1 r) x hsr.1
      have hU1 : ∀ T ⊆ W, (∀ u ∈ T, u.1 1 = true) →
          (shiftEval (splitProfY P x) P).coeff (indM (dropLower 1 T)) = 0 := by
        intro T hTW hall
        have hTe : T = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun u hu ↦ ?_
          obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp (hTW hu)
          have h1 := hall _ hu
          simp [lift1] at h1
        subst hTe
        have hde : dropLower 1 (∅ : Finset (InitialVertex 4)) = ∅ := by simp [dropLower]
        rw [hde, splitProfY_eq_splitProfX_shift]
        exact ihk 0 (by omega) ∅ Finset.card_empty (fun _ h ↦ absurd h (Finset.notMem_empty _))
          (shift4Val P x) hsr.2.1
      -- Helper for `hUl` on any `r : Fin 5` where `u.1 r = true` strictly decreases `vBinWt`:
      have hU_of_lt (r : Fin 5)
          (hlt : ∀ v ∈ S, (Fin.insertNth (α := fun _ ↦ Bool) 1 false v) r = true →
            vBinWt (Fin.removeNth r (Fin.insertNth (α := fun _ ↦ Bool) 1 false v)) < vBinWt v) :
          ∀ T ⊆ W, (∀ u ∈ T, u.1 r = true) →
            (shiftEval (splitProfY P x) P).coeff (indM (dropLower r T)) = 0 := by
        intro T hTW hall
        rw [splitProfY_eq_splitProfX_shift]
        by_cases hsub : T ⊂ W
        · have hcard_lt : (dropLower r T).card < k :=
            (Finset.card_image_le).trans_lt (by rw [← hW_card]; exact Finset.card_lt_card hsub)
          exact ihk (dropLower r T).card hcard_lt (dropLower r T) rfl
            (hdrop_off T hTW r) (shift4Val P x) hsr.2.1
        · have hTeq : T = W := (Finset.ssubset_iff_subset_ne.not.mp hsub) |> fun h ↦
            by_contra fun hne ↦ h ⟨hTW, hne⟩
          subst hTeq
          have hcard_le : (dropLower r W).card ≤ k :=
            (Finset.card_image_le).trans (le_of_eq hW_card)
          by_cases hcard_eq : (dropLower r W).card = k
          · have hall_S : ∀ v ∈ S, (Fin.insertNth (α := fun _ ↦ Bool) 1 false v) r = true := by
              intro v hv
              exact hall (lift1 v (hoff v hv)) (Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩)
            have hinj_r : Set.InjOn
                (fun a : Vertex 4 ↦ Fin.removeNth r (Fin.insertNth (α := fun _ ↦ Bool) 1 false a)) S := by
              intro a ha b hb heq
              have hval := removeNth_inj_of_coord_eq' r true (hall_S a ha) (hall_S b hb) heq
              simpa [Fin.removeNth_insertNth] using congrArg (Fin.removeNth (1 : Fin 5)) hval
            have hdrop_eq : dropLower r W =
                S.image (fun a ↦ Fin.removeNth r (Fin.insertNth (α := fun _ ↦ Bool) 1 false a)) := by
              ext v; simp only [dropLower, W, Finset.mem_image]
              constructor
              · rintro ⟨_, ⟨⟨a, ha⟩, _, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
              · rintro ⟨a, ha, rfl⟩; exact ⟨lift1 a (hoff a ha), ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
            obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
            have hwt_lt : setBinWt (dropLower r W) < w := by
              rw [← hSw, hdrop_eq, setBinWt, setBinWt, Finset.sum_image hinj_r]
              exact Finset.sum_lt_sum (fun a ha ↦ dropLower_insert1_binWt_le a (hoff a ha) r)
                ⟨v₀, hv₀, hlt v₀ hv₀ (hall_S v₀ hv₀)⟩
            exact ihw (setBinWt (dropLower r W)) hwt_lt (dropLower r W) rfl hcard_eq
              (hdrop_off W (Finset.Subset.refl W) r) (shift4Val P x) hsr.2.1
          · exact ihk (dropLower r W).card (by omega) (dropLower r W) rfl
              (hdrop_off W (Finset.Subset.refl W) r) (shift4Val P x) hsr.2.1
      let Lval (r : Fin 5) : K :=
        if ∀ u ∈ W, u.1 r = false then
          (shiftEval (splitProfX P x) P).coeff (indM (dropLower r W))
        else 0
      have hL1 : Lval 1 = (shiftEval (splitProfX P x) P).coeff (indM S) := by
        have hall1 : ∀ u ∈ W, u.1 1 = false := by
          intro u hu; obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hu; simp [lift1]
        have hdrop1 : dropLower 1 W = S := by
          ext v; simp only [dropLower, Finset.mem_image, W]
          constructor
          · rintro ⟨_, ⟨⟨a, ha⟩, _, rfl⟩, rfl⟩; rw [removeNth_one_insertNth_one]; exact ha
          · intro hv; exact ⟨lift1 v (hoff v hv), ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩, removeNth_one_insertNth_one v⟩
        dsimp only [Lval]; rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hall1 hc), hdrop1]
      have hL2 : Lval 2 = (shiftEval (splitProfX P x) P).coeff (indM S) := by
        have hall2 : ∀ u ∈ W, u.1 2 = false := by
          intro u hu; obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hu
          dsimp only [lift1]; rw [insertNth_one_coord2, hoff a ha]
        have hdrop2 : dropLower 2 W = S := by
          ext v; simp only [dropLower, Finset.mem_image, W]
          constructor
          · rintro ⟨_, ⟨⟨a, ha⟩, _, rfl⟩, rfl⟩; rw [removeNth_two_insertNth_one a (hoff a ha)]; exact ha
          · intro hv; exact ⟨lift1 v (hoff v hv), ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩,
              removeNth_two_insertNth_one v (hoff v hv)⟩
        dsimp only [Lval]; rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hall2 hc), hdrop2]
      have hL_zero_of_ex (r : Fin 5)
          (hex : ∃ v ∈ S, (Fin.insertNth (α := fun _ ↦ Bool) 1 false v) r = true) :
          Lval r = 0 := by
        have hnot : ¬ ∀ u ∈ W, u.1 r = false := by
          intro hall; obtain ⟨v, hvS, hvt⟩ := hex
          have h := hall (lift1 v (hoff v hvS)) (Finset.mem_image.mpr ⟨⟨v, hvS⟩, Finset.mem_attach _ _, rfl⟩)
          dsimp only [lift1] at h; rw [hvt] at h; exact Bool.noConfusion h
        dsimp only [Lval]; rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot)]
      -- Since `S.card ≥ 2`, `S` contains a vertex `v ≠ bot4V`, so `v 0 = true ∨ v 2 = true ∨ v 3 = true`!
      have hex_bit : (∃ v ∈ S, v 0 = true) ∨
          ((∀ v ∈ S, v 0 = false) ∧ ∃ v ∈ S, v 2 = true) ∨
          ((∀ v ∈ S, v 0 = false ∧ v 2 = false) ∧ ∃ v ∈ S, v 3 = true) := by
        by_cases h0 : ∃ v ∈ S, v 0 = true
        · exact Or.inl h0
        · push Not at h0
          have h0f : ∀ v ∈ S, v 0 = false := fun v hv ↦ by cases h : v 0 <;> [rfl; exact absurd h (h0 v hv)]
          by_cases h2 : ∃ v ∈ S, v 2 = true
          · exact Or.inr (Or.inl ⟨h0f, h2⟩)
          · push Not at h2
            have h2f : ∀ v ∈ S, v 2 = false := fun v hv ↦ by cases h : v 2 <;> [rfl; exact absurd h (h2 v hv)]
            refine Or.inr (Or.inr ⟨fun v hv ↦ ⟨h0f v hv, h2f v hv⟩, ?_⟩)
            obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
            by_cases h1t : v₁ 3 = true
            · exact ⟨v₁, hv₁, h1t⟩
            · have h1f : v₁ 3 = false := by cases h : v₁ 3 <;> [rfl; exact absurd h h1t]
              refine ⟨v₂, hv₂, ?_⟩
              cases h23 : v₂ 3
              · exfalso; apply hne; funext c
                fin_cases c
                · exact (h0f v₁ hv₁).trans (h0f v₂ hv₂).symm
                · exact (hoff v₁ hv₁).trans (hoff v₂ hv₂).symm
                · exact (h2f v₁ hv₁).trans (h2f v₂ hv₂).symm
                · exact h1f.trans h23.symm
              · rfl
      rcases hex_bit with ⟨v₀, hv₀S, hv₀⟩ | ⟨_, ⟨v₂, hv₂S, hv₂⟩⟩ | ⟨h02f, ⟨v₃, hv₃S, hv₃⟩⟩
      · -- Case `∃ v ∈ S, v 0 = true`: `U_0 - U_1` gives `G_0 * L_1 = 0`!
        have hU0 := hU_of_lt 0 (fun v hv hvr ↦
          dropLower_insert1_0_lt v (hoff v hv) (by simpa [insertNth_one_coord0] using hvr))
        have hsum := crossPoly4_subZero_split_sum_eq hMA hc hΔ hsr W hW_ne 0 1 hLsub hU0 hU1
        change (∑ q : Fin 4, eval (splitProfY P x) (pderiv (lagW3 q) P) * Lval ((0 : Fin 5).succAbove q)) =
          (∑ q : Fin 4, eval (splitProfY P x) (pderiv (lagW3 q) P) * Lval ((1 : Fin 5).succAbove q)) at hsum
        have hL0 : Lval 0 = 0 := hL_zero_of_ex 0 ⟨v₀, hv₀S, by rw [insertNth_one_coord0, hv₀]⟩
        have hmul : eval (splitProfY P x) (pderiv (lagW3 0) P) * Lval 1 = 0 :=
          elim_sum_0_1 (fun q ↦ eval (splitProfY P x) (pderiv (lagW3 q) P)) Lval rfl rfl rfl rfl hsum hL0
        rw [hL1] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left (hG_ne 0 (by decide))
      · -- Case `∃ v ∈ S, v 2 = true`: `U_1 - U_3` gives `-G_2 * L_2 = 0`!
        have hU3 := hU_of_lt 3 (fun v hv hvr ↦
          dropLower_insert1_3_lt v (hoff v hv) (by simpa [insertNth_one_coord3] using hvr))
        have hsum := crossPoly4_subZero_split_sum_eq hMA hc hΔ hsr W hW_ne 1 3 hLsub hU1 hU3
        change (∑ q : Fin 4, eval (splitProfY P x) (pderiv (lagW3 q) P) * Lval ((1 : Fin 5).succAbove q)) =
          (∑ q : Fin 4, eval (splitProfY P x) (pderiv (lagW3 q) P) * Lval ((3 : Fin 5).succAbove q)) at hsum
        have hL3 : Lval 3 = 0 := hL_zero_of_ex 3 ⟨v₂, hv₂S, by rw [insertNth_one_coord3, hv₂]⟩
        have hmul : eval (splitProfY P x) (pderiv (lagW3 2) P) * Lval 2 = 0 :=
          elim_sum_1_3 (fun q ↦ eval (splitProfY P x) (pderiv (lagW3 q) P)) Lval rfl rfl rfl rfl hsum hG1 hL3
        rw [hL2] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left (hG_ne 2 (by decide))
      · -- Case `∀ v ∈ S, v 2 = false` and `∃ v ∈ S, v 3 = true`: `U_1 - U_4` gives `-G_3 * L_2 = 0`!
        have hU4 := hU_of_lt 4 (fun v hv hvr ↦
          dropLower_insert1_4_lt v (hoff v hv) (by simpa [insertNth_one_coord4] using hvr))
        have hsum := crossPoly4_subZero_split_sum_eq hMA hc hΔ hsr W hW_ne 1 4 hLsub hU1 hU4
        change (∑ q : Fin 4, eval (splitProfY P x) (pderiv (lagW3 q) P) * Lval ((1 : Fin 5).succAbove q)) =
          (∑ q : Fin 4, eval (splitProfY P x) (pderiv (lagW3 q) P) * Lval ((4 : Fin 5).succAbove q)) at hsum
        have hL4 : Lval 4 = 0 := hL_zero_of_ex 4 ⟨v₃, hv₃S, by rw [insertNth_one_coord4, hv₃]⟩
        have hL3 : Lval 3 = (shiftEval (splitProfX P x) P).coeff (indM S) := by
          have hall3 : ∀ u ∈ W, u.1 3 = false := by
            intro u hu; obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hu
            dsimp only [lift1]; rw [insertNth_one_coord3, (h02f a ha).2]
          have hdrop3 : dropLower 3 W = S := by
            ext v; simp only [dropLower, Finset.mem_image, W]
            constructor
            · rintro ⟨_, ⟨⟨a, ha⟩, _, rfl⟩, rfl⟩
              rw [removeNth_three_insertNth_one a (hoff a ha) (h02f a ha).2]; exact ha
            · intro hv
              exact ⟨lift1 v (hoff v hv), ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩,
                removeNth_three_insertNth_one v (hoff v hv) (h02f v hv).2⟩
          dsimp only [Lval]; rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hall3 hc), hdrop3]
        have hcomb : eval (splitProfY P x) (pderiv (lagW3 2) P) * Lval 2 +
            (eval (splitProfY P x) (pderiv (lagW3 3) P) - eval (splitProfY P x) (pderiv (lagW3 2) P)) * Lval 3 = 0 :=
          elim_sum_1_4 (fun q ↦ eval (splitProfY P x) (pderiv (lagW3 q) P)) Lval rfl rfl rfl rfl rfl hsum hG1 hL4
        rw [hL2, hL3] at hcomb
        have hmul : eval (splitProfY P x) (pderiv (lagW3 3) P) *
            (shiftEval (splitProfX P x) P).coeff (indM S) = 0 := telescope2 hcomb
        exact (mul_eq_zero.mp hmul).resolve_left (hG_ne 3 (by decide))

/-- **Global All-Degree Off-Facet Vanishing (`m₀ = 1, N = {0, 2, 3}`, ALL degrees `d ≤ 16`)**:
for EVERY `x : Fin 4 → K` with `α(midTriple x) ≠ 0` and EVERY arbitrary assignment `u : Vertex 4 → K`
agreeing with `splitProfX P x` on `{v : v 1 = true}`, **`eval u P = 0` IDENTICALLY**! -/
theorem eval_off_arbitrary_eq_zero_of_m0_one_N023 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hregPoly : splitRegPoly P ≠ 0)
    (hfac : ∀ v : Vertex 4, v 1 = false → clearedGradY P v = 0)
    (hN023 : ∀ n : Fin 4, n ≠ 1 → clearedGradY P (lagW3 n) ≠ 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha P) ≠ 0)
    (u : Vertex 4 → K) (hu : ∀ v : Vertex 4, v 1 = true → u v = splitProfX P x v) :
    eval u P = 0 := by
  classical
  let off1 : Finset (Vertex 4) := Finset.univ.filter fun v : Vertex 4 ↦ v 1 = false
  refine eval_eq_zero_of_shiftEval_coeff_eq_zero hMA (splitProfX P x) off1 (fun S hS ↦ ?_) u (fun v hv ↦ ?_)
  · exact shiftEval_coeff_off1_eq_zero_of_m0_one_N023 hMA hc hΔ hregPoly hfac hN023
      S.card S rfl (fun v hvS ↦ (Finset.mem_filter.mp (hS hvS)).2) x hα
  · have hv1 : v 1 = true := by
      cases h : v 1
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩) hv
      · rfl
    exact hu v hv1

-- Step B finite combinatorics for `m₀ = 1` with `j = 1` and `j = 2`:
private theorem drop_on_m0_1_j1 :
    ∀ (r : Fin 5) (v u : Vertex 4), v 1 = true → v ≠ top4V →
      dropMap 1 r v = some u → u 1 = true ∧ u ≠ top4V := by
  intro r v u hv1 _ hd
  have h1 : ∀ (r : Fin 5) (v u : Vertex 4), dropMap 1 r v = some u → v 1 = true → u 1 = true := by decide
  have h2 : ∀ (r : Fin 5) (v u : Vertex 4), dropMap 1 r v = some u → v 1 = true → ∃ i : Fin 4, u i = false := by decide
  refine ⟨h1 r v u hd hv1, fun ht ↦ ?_⟩
  obtain ⟨i, hi⟩ := h2 r v u hd hv1
  rw [ht] at hi; exact Bool.noConfusion hi

private theorem drop_dichot_m0_1_j1 :
    ∀ (r : Fin 5),
      (∀ (v u : Vertex 4), dropMap 1 r v = some u → u 1 = true → v 1 = true) ∨
      (∀ (v u : Vertex 4), dropMap 1 r v = some u → u 1 = true → v 1 = false) := by decide

private theorem i0_no_off_m0_1_j1 :
    ∀ (v u : Vertex 4), directMap 1 1 v = some u → u 1 = true ∧ u ≠ top4V := by decide

private theorem l0_off_m0_1_j1 :
    ∀ (v u : Vertex 4), directMap 1 0 v = some u → v 1 = false →
      u 1 = false ∧ vBinWt v < vBinWt u := by decide

private theorem l0_on_m0_1_j1 :
    ∀ (v u : Vertex 4), directMap 1 0 v = some u → v 1 = true →
      u 1 = true ∧ u ≠ top4V := by decide

private theorem l0_lag_const_m0_1_j1 :
    ∀ (q : Fin 4), lagW3 q 1 = false → ∀ (v u : Vertex 4), v 1 = true → v ≠ top4V →
      dropMap 1 ((0 : Fin 5).succAbove q) v ≠ some u := by decide

private theorem drop_on_m0_1_j2 :
    ∀ (r : Fin 5) (v u : Vertex 4), v 1 = true → v ≠ top4V →
      dropMap 2 r v = some u → u 1 = true ∧ u ≠ top4V := by
  intro r v u hv1 _ hd
  have h1 : ∀ (r : Fin 5) (v u : Vertex 4), dropMap 2 r v = some u → v 1 = true → u 1 = true := by decide
  have h2 : ∀ (r : Fin 5) (v u : Vertex 4), dropMap 2 r v = some u → v 1 = true → ∃ i : Fin 4, u i = false := by decide
  refine ⟨h1 r v u hd hv1, fun ht ↦ ?_⟩
  obtain ⟨i, hi⟩ := h2 r v u hd hv1
  rw [ht] at hi; exact Bool.noConfusion hi

private theorem drop_dichot_m0_1_j2 :
    ∀ (r : Fin 5),
      (∀ (v u : Vertex 4), dropMap 2 r v = some u → u 1 = true → v 1 = true) ∨
      (∀ (v u : Vertex 4), dropMap 2 r v = some u → u 1 = true → v 1 = false) := by decide

private theorem i0_no_off_m0_1_j2 :
    ∀ (v u : Vertex 4), directMap 2 1 v = some u → u 1 = true ∧ u ≠ top4V := by decide

private theorem l_off_m0_1_j2 (l : Fin 5) (hl : l = 3 ∨ l = 4) :
    ∀ (v u : Vertex 4), directMap 2 l v = some u → v 1 = false →
      u 1 = false ∧ vBinWt v < vBinWt u := by revert l hl; decide

private theorem l_on_m0_1_j2 (l : Fin 5) (hl : l = 3 ∨ l = 4) :
    ∀ (v u : Vertex 4), directMap 2 l v = some u → v 1 = true →
      u 1 = true ∧ u ≠ top4V := by revert l hl; decide

private theorem l_lag_const_m0_1_j2 (l : Fin 5) (hl : l = 3 ∨ l = 4) :
    ∀ (q : Fin 4), lagW3 q 1 = false → ∀ (v u : Vertex 4), v 1 = true → v ≠ top4V →
      dropMap 2 (l.succAbove q) v ≠ some u := by revert l hl; decide

private theorem dropMap_j12_off1_le (j : Fin 5) (hj : j = 1 ∨ j = 2) (r : Fin 5) (v u : Vertex 4)
    (hu : u 1 = false) (hd : dropMap j r v = some u) :
    v 1 = false ∧ vBinWt v ≤ vBinWt u := by revert j hj r v u hu hd; decide

private theorem dropMap_2_3_fixed (u : Vertex 4) (hu : u ≠ top4V) (h2 : u 2 = false) :
    dropMap 2 3 u = some u := by revert u hu h2; decide

private theorem ins2_coord3 (u : Vertex 4) :
    (Fin.insertNth (α := fun _ ↦ Bool) 2 false u) 3 = u 2 := by revert u; decide

private theorem ins2_coord4 (u : Vertex 4) :
    (Fin.insertNth (α := fun _ ↦ Bool) 2 false u) 4 = u 3 := by revert u; decide

private theorem singV1_bit_cases (v : Vertex 4) (hv1 : v 1 = true) (hv0 : v 0 = false)
    (hv2 : v 2 = false) (hne : v ≠ singV 1) : v 3 = true := by
  revert v hv1 hv0 hv2 hne; decide

/-- Splitting `pullMonom (dropMap j r) (μ' + α')` for `m₀ = 1` and `j ∈ {1, 2}`:
either the entire pullback lies in `isOff 1`, OR it splits into `pμ + pα` preserving `(mDeg, monomBinWt)`! -/
private theorem pullMonom_dropMap_j12_dichot (j : Fin 5) (hj : j = 1 ∨ j = 2) (r : Fin 5)
    (μ' α' : Vertex 4 →₀ ℕ) (hμ' : isOff 1 μ') (hα' : isOnNt 1 α')
    (hall : ∀ u ∈ (μ' + α').support, (Fin.insertNth (α := fun _ ↦ Bool) j false u) r = false) :
    isOff 1 (pullMonom (dropMap j r) (μ' + α')) ∨
    (let pμ := pullMonom (dropMap j r) μ'
     let pα := pullMonom (dropMap j r) α'
     pullMonom (dropMap j r) (μ' + α') = pμ + pα ∧
     isOff 1 pμ ∧ mDeg pμ = mDeg μ' ∧ monomBinWt pμ ≤ monomBinWt μ' ∧
     isOnNt 1 pα ∧ mDeg pα = mDeg α') := by
  have hdich : (∀ v u : Vertex 4, dropMap j r v = some u → u 1 = true → v 1 = true) ∨
      (∀ v u : Vertex 4, dropMap j r v = some u → u 1 = true → v 1 = false) := by
    rcases hj with rfl | rfl
    · exact drop_dichot_m0_1_j1 r
    · exact drop_dichot_m0_1_j2 r
  rcases hdich with h_on_to_on | h_on_to_off
  · right
    let pμ := pullMonom (dropMap j r) μ'
    let pα := pullMonom (dropMap j r) α'
    have hadd : pullMonom (dropMap j r) (μ' + α') = pμ + pα := by
      ext v; simp only [pμ, pα, pullMonom_apply, Finsupp.add_apply]
      cases dropMap j r v <;> simp
    have hpμ_off : isOff 1 pμ := fun v hv ↦ by
      have hne := Finsupp.mem_support_iff.mp hv
      rw [pullMonom_apply] at hne
      cases hd : dropMap j r v with
      | none => simp [hd] at hne
      | some u =>
        simp only [hd, Option.elim_some] at hne
        exact (dropMap_j12_off1_le j hj r v u (hμ' u (Finsupp.mem_support_iff.mpr hne)) hd).1
    have hpα_on : isOnNt 1 pα := fun v hv ↦ by
      have hne := Finsupp.mem_support_iff.mp hv
      rw [pullMonom_apply] at hne
      cases hd : dropMap j r v with
      | none => simp [hd] at hne
      | some u =>
        simp only [hd, Option.elim_some] at hne
        have hu := hα' u (Finsupp.mem_support_iff.mpr hne)
        have hv_nt : v ≠ top4V := by intro ht; subst ht; simp [dropMap] at hd
        exact ⟨h_on_to_on v u hd hu.1, hv_nt⟩
    have hbij (m : Vertex 4 →₀ ℕ) (hm_nt : ∀ u ∈ m.support, u ≠ top4V)
        (hm_r : ∀ u ∈ m.support, (Fin.insertNth (α := fun _ ↦ Bool) j false u) r = false) :
        mDeg (pullMonom (dropMap j r) m) = mDeg m ∧
        (∀ (w : Vertex 4 → ℕ),
          (pullMonom (dropMap j r) m).sum (fun v c ↦ c * w v) =
            m.sum (fun u c ↦ c * w (Fin.removeNth r (Fin.insertNth (α := fun _ ↦ Bool) j false u)))) := by
      let g : Vertex 4 → Vertex 4 := fun u ↦ Fin.removeNth r (Fin.insertNth (α := fun _ ↦ Bool) j false u)
      have hsupp_eq : (pullMonom (dropMap j r) m).support = m.support.image g := by
        ext v; simp only [Finsupp.mem_support_iff, pullMonom_apply, Finset.mem_image]
        constructor
        · intro hne
          cases hd : dropMap j r v with
          | none => simp [hd] at hne
          | some u =>
            simp only [hd, Option.elim_some] at hne
            exact ⟨u, hne, ((dropMap_some_iff j r v u).mp hd).2.2.symm⟩
        · rintro ⟨u, hu, rfl⟩
          have hd : dropMap j r (g u) = some u :=
            (dropMap_some_iff j r (g u) u).mpr ⟨hm_nt u (Finsupp.mem_support_iff.mpr hu),
              hm_r u (Finsupp.mem_support_iff.mpr hu), rfl⟩
          simp [hd, hu]
      have hg_inj : Set.InjOn g m.support := fun u₁ hu₁ u₂ hu₂ heq ↦ by
        have h1 : dropMap j r (g u₁) = some u₁ :=
          (dropMap_some_iff j r (g u₁) u₁).mpr ⟨hm_nt u₁ hu₁, hm_r u₁ hu₁, rfl⟩
        have h2 : dropMap j r (g u₂) = some u₂ :=
          (dropMap_some_iff j r (g u₂) u₂).mpr ⟨hm_nt u₂ hu₂, hm_r u₂ hu₂, rfl⟩
        rw [heq] at h1; exact Option.some.inj (h1.symm.trans h2)
      have hval (u : Vertex 4) (hu : u ∈ m.support) : pullMonom (dropMap j r) m (g u) = m u := by
        have hd : dropMap j r (g u) = some u :=
          (dropMap_some_iff j r (g u) u).mpr ⟨hm_nt u hu, hm_r u hu, rfl⟩
        simp [pullMonom_apply, hd]
      refine ⟨?_, fun w ↦ ?_⟩
      · unfold mDeg; rw [Finsupp.sum, Finsupp.sum, hsupp_eq, Finset.sum_image (fun a ha b hb h ↦ hg_inj ha hb h)]
        exact Finset.sum_congr rfl fun u hu ↦ hval u hu
      · rw [Finsupp.sum, Finsupp.sum, hsupp_eq, Finset.sum_image (fun a ha b hb h ↦ hg_inj ha hb h)]
        exact Finset.sum_congr rfl fun u hu ↦ by rw [hval u hu]
    have hμ'_r : ∀ u ∈ μ'.support, (Fin.insertNth (α := fun _ ↦ Bool) j false u) r = false := fun u hu ↦
      hall u (Finsupp.mem_support_iff.mpr (by have := Finsupp.mem_support_iff.mp hu; simp only [Finsupp.add_apply]; omega))
    have hα'_r : ∀ u ∈ α'.support, (Fin.insertNth (α := fun _ ↦ Bool) j false u) r = false := fun u hu ↦
      hall u (Finsupp.mem_support_iff.mpr (by have := Finsupp.mem_support_iff.mp hu; simp only [Finsupp.add_apply]; omega))
    have hμ'_nt : ∀ u ∈ μ'.support, u ≠ top4V := fun u hu ht ↦ by
      have := hμ' u hu; rw [ht] at this; exact Bool.noConfusion this
    have hα'_nt : ∀ u ∈ α'.support, u ≠ top4V := fun u hu ↦ (hα' u hu).2
    obtain ⟨hdeg_μ, hsum_μ⟩ := hbij μ' hμ'_nt hμ'_r
    obtain ⟨hdeg_α, _⟩ := hbij α' hα'_nt hα'_r
    have hbw_le : monomBinWt pμ ≤ monomBinWt μ' := by
      unfold monomBinWt; rw [hsum_μ vBinWt, Finsupp.sum, Finsupp.sum]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hd : dropMap j r (Fin.removeNth r (Fin.insertNth (α := fun _ ↦ Bool) j false u)) = some u :=
        (dropMap_some_iff j r _ u).mpr ⟨hμ'_nt u hu, hμ'_r u hu, rfl⟩
      exact Nat.mul_le_mul_left _ (dropMap_j12_off1_le j hj r _ u (hμ' u hu) hd).2
    exact ⟨hadd, hpμ_off, hdeg_μ, hbw_le, hpα_on, hdeg_α⟩
  · left
    intro v hv
    have hne := Finsupp.mem_support_iff.mp hv
    rw [pullMonom_apply] at hne
    cases hd : dropMap j r v with
    | none => simp [hd] at hne
    | some u =>
      simp only [hd, Option.elim_some] at hne
      cases hu1 : u 1
      · exact (dropMap_j12_off1_le j hj r v u hu1 hd).1
      · exact h_on_to_off v u hd hu1

/-- **All-Order Remainder Vanishing for `m₀ = 1, N = {0, 2, 3}` (ALL degrees `d ≤ 16`):**
for EVERY `k`, EVERY off-facet `μ ≠ 0`, EVERY on-facet `α` with `mDeg α ≤ k`, and EVERY `x`
with `α(midTriple x) ≠ 0 ∧ A(x) ≠ 0`, `(truncRem P 1 x k).coeff (μ + α) = 0`! -/
theorem truncRem_coeff_eq_zero_of_m0_one_N023 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hregPoly : splitRegPoly P ≠ 0)
    (hfac : ∀ v : Vertex 4, v 1 = false → clearedGradY P v = 0)
    (hN023 : ∀ n : Fin 4, n ≠ 1 → clearedGradY P (lagW3 n) ≠ 0) :
    ∀ (d_mu bw_mu d_al : ℕ) (k : ℕ) (μ α : Vertex 4 →₀ ℕ),
      isOff 1 μ → μ ≠ 0 → mDeg μ = d_mu → monomBinWt μ = bw_mu →
      isOnNt 1 α → mDeg α = d_al → d_al ≤ k →
      ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha P) ≠ 0 → eval x (allDegA P) ≠ 0 →
      (truncRem P 1 x k).coeff (μ + α) = 0 := by
  have hα_ne : allDegAlpha P ≠ 0 := by intro h0; apply hregPoly; simp [splitRegPoly, h0]
  have hoff : ∀ x' : Fin 4 → K, eval (midTriple x') (allDegAlpha P) ≠ 0 →
      ∀ u : Vertex 4 → K, (∀ v : Vertex 4, v 1 = true → u v = splitProfX P x' v) → eval u P = 0 :=
    fun _ hα u hu ↦ eval_off_arbitrary_eq_zero_of_m0_one_N023 hMA hc hΔ hregPoly hfac hN023 hα u hu
  intro d_mu
  induction d_mu using Nat.strong_induction_on with
  | ind d_mu ih_deg =>
    intro bw_mu
    induction bw_mu using Nat.strong_induction_on with
    | ind bw_mu ih_bw =>
      intro d_al
      induction d_al using Nat.strong_induction_on with
      | ind d_al ih_al =>
        intro k μ α hμ hμ_ne hd_mu hbw_mu hα hd_al hdk
        by_cases hsing : ∀ b ∈ α.support, b = singV 1
        · have hα_eq : α = Finsupp.single (singV 1) (α (singV 1)) := by
            ext v; by_cases hv : v = singV 1
            · subst hv; simp
            · rw [Finsupp.single_eq_of_ne hv]
              by_contra hne; exact hv (hsing v (Finsupp.mem_support_iff.mpr hne))
          have hr_le : α (singV 1) ≤ k := by
            have hdeg : mDeg α = α (singV 1) := by conv_lhs => rw [hα_eq]; exact mDeg_single _ _
            omega
          intro x hαx hAx
          rw [hα_eq]
          exact truncRem_coeff_singV_eq_zero_of_eval_off hMA hΔ 1 hoff hαx hAx k μ hμ _ hr_le
        · have hex_bit : (∃ b ∈ α.support, b 0 = true) ∨
              ((∀ b ∈ α.support, b 0 = false) ∧ ∃ b ∈ α.support, b 2 = true) ∨
              ((∀ b ∈ α.support, b 0 = false ∧ b 2 = false) ∧ ∃ b ∈ α.support, b 3 = true) := by
            by_cases h0 : ∃ b ∈ α.support, b 0 = true
            · exact Or.inl h0
            · push Not at h0
              have h0f : ∀ b ∈ α.support, b 0 = false := fun b hb ↦ by
                cases h : b 0 <;> [rfl; exact absurd h (h0 b hb)]
              by_cases h2 : ∃ b ∈ α.support, b 2 = true
              · exact Or.inr (Or.inl ⟨h0f, h2⟩)
              · push Not at h2
                have h2f : ∀ b ∈ α.support, b 2 = false := fun b hb ↦ by
                  cases h : b 2 <;> [rfl; exact absurd h (h2 b hb)]
                refine Or.inr (Or.inr ⟨fun b hb ↦ ⟨h0f b hb, h2f b hb⟩, ?_⟩)
                push Not at hsing; obtain ⟨b, hb, hbs⟩ := hsing
                exact ⟨b, hb, singV1_bit_cases b (hα b hb).1 (h0f b hb) (h2f b hb) hbs⟩
          let D : MvPolynomial (Fin 4) K :=
            splitRegPoly P * clearedGradY P (lagW3 0) * clearedGradY P (lagW3 2) * clearedGradY P (lagW3 3)
          have hD_ne : D ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero hregPoly (hN023 0 (by decide)))
              (hN023 2 (by decide))) (hN023 3 (by decide))
          refine truncRem_coeff_eq_zero_of_open hMA hα_ne 1 k (μ + α) hD_ne fun x hDx hαx hAx ↦ ?_
          simp only [D, map_mul, mul_ne_zero_iff] at hDx
          have hsr : IsSplitRegular P x := (eval_splitRegPoly_ne_zero_iff P x).mp hDx.1.1.1
          have hG_ne (n : Fin 4) (hn : n ≠ 1) : eval (splitProfY P x) (pderiv (lagW3 n) P) ≠ 0 := by
            have hcn : eval x (clearedGradY P (lagW3 n)) ≠ 0 := by
              fin_cases n
              · exact hDx.1.1.2
              · exact absurd rfl hn
              · exact hDx.1.2
              · exact hDx.2
            rw [eval_clearedGradY P (lagW3 n) x hsr.1 hsr.2.1] at hcn
            exact right_ne_zero_of_mul hcn
          have hG1_eq : eval (splitProfY P x) (pderiv (lagW3 1) P) = 0 :=
            (clearedGradY_eq_zero_iff_eval_split hregPoly (lagW3 1)).mp (hfac (lagW3 1) rfl) x hsr
          have hoff_pure : ∀ γ_off : Vertex 4 →₀ ℕ, isOff 1 γ_off → (truncRem P 1 x k).coeff γ_off = 0 :=
            fun γ_off hγ ↦ by
              simpa using truncRem_coeff_singV_eq_zero_of_eval_off hMA hΔ 1 hoff hαx hAx k γ_off hγ 0 (Nat.zero_le k)
          have hmtop : (μ + α) top4V = 0 := by
            have hμt : μ top4V = 0 := by
              by_contra hne; have := hμ top4V (Finsupp.mem_support_iff.mpr hne); exact Bool.noConfusion this
            have hαt : α top4V = 0 := by
              by_contra hne; exact (hα top4V (Finsupp.mem_support_iff.mpr hne)).2 rfl
            simp [hμt, hαt]
          -- Uniform `hLsub` for BOTH `j = 1` and `j = 2`:
          have hLsub_j (j : Fin 5) (hj : j = 1 ∨ j = 2) (r : Fin 5) : SubZero (μ + α)
              (liftJHom (splitBg5 x) j (lowerB4 (polyFn P) r) +
                (C (x4Val P x) + zLower P 1 x k j r) * liftJHom (splitBg5 x) j (lowerA4 (polyFn P) r)) := by
            intro m' hm' hne'
            have hm'top : m' top4V = 0 := Nat.eq_zero_of_le_zero ((hm' top4V).trans (le_of_eq hmtop))
            rw [coeff_lowerRem_liftJHom hMA 1 x k j r m' hm'top]
            split_ifs with hall
            · let μ' : Vertex 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v ↦ if v 1 = false then m' v else 0
              let α' : Vertex 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v ↦ if v 1 = true then m' v else 0
              have hμ' : isOff 1 μ' := fun v hv ↦ by
                have hne := Finsupp.mem_support_iff.mp hv
                change (if v 1 = false then m' v else 0) ≠ 0 at hne
                cases h : v 1 <;> simp [h] at hne ⊢
              have hα' : isOnNt 1 α' := fun v hv ↦ by
                have hne := Finsupp.mem_support_iff.mp hv
                change (if v 1 = true then m' v else 0) ≠ 0 at hne
                cases h : v 1
                · simp [h] at hne
                · refine ⟨rfl, fun ht ↦ ?_⟩; subst ht; simp [hm'top] at hne
              have hm'_split : m' = μ' + α' := by
                ext v; change m' v = (if v 1 = false then m' v else 0) + (if v 1 = true then m' v else 0)
                cases v 1 <;> simp
              have hμ'_le : μ' ≤ μ := fun v ↦ by
                change (if v 1 = false then m' v else 0) ≤ μ v
                by_cases hv : v 1 = false
                · simp only [hv, ↓reduceIte]
                  have hαv : α v = 0 := by
                    by_contra hne; have := (hα v (Finsupp.mem_support_iff.mpr hne)).1
                    rw [hv] at this; exact Bool.noConfusion this
                  have h1 := hm' v; simpa [hαv] using h1
                · simp [hv]
              have hα'_le : α' ≤ α := fun v ↦ by
                change (if v 1 = true then m' v else 0) ≤ α v
                by_cases hv : v 1 = true
                · simp only [hv, ↓reduceIte]
                  have hμv : μ v = 0 := by
                    by_contra hne; have := hμ v (Finsupp.mem_support_iff.mpr hne)
                    rw [hv] at this; exact Bool.noConfusion this
                  have h1 := hm' v; simpa [hμv] using h1
                · simp [hv]
              rw [hm'_split] at hall ⊢
              rcases pullMonom_dropMap_j12_dichot j hj r μ' α' hμ' hα' hall with
                hpull_off | ⟨hadd, hpμ_off, hdeg_pμ, hbw_pμ, hpα_on, hdeg_pα⟩
              · exact hoff_pure _ hpull_off
              · rw [hadd]
                by_cases hpμ0 : pullMonom (dropMap j r) μ' = 0
                · rw [hpμ0, zero_add]
                  exact truncRem_coeff_onNt_eq_zero hMA hΔ 1 hαx hAx k hpα_on
                    (by rw [hdeg_pα]; exact (mDeg_le_of_le hα'_le).trans (hd_al ▸ hdk))
                · by_cases hμ'lt : μ' ≠ μ
                  · have hdeg_lt : mDeg (pullMonom (dropMap j r) μ') < d_mu := by
                      rw [hdeg_pμ, ← hd_mu]; exact mDeg_lt_of_lt hμ'_le hμ'lt
                    exact ih_deg _ hdeg_lt _ _ k _ _ hpμ_off hpμ0 rfl rfl hpα_on rfl
                      (by rw [hdeg_pα]; exact (mDeg_le_of_le hα'_le).trans (hd_al ▸ hdk)) x hαx hAx
                  · push Not at hμ'lt; subst hμ'lt
                    have hα'lt : α' ≠ α := fun h ↦ hne' (by rw [hm'_split, h])
                    have hdeg_al_lt : mDeg (pullMonom (dropMap j r) α') < d_al := by
                      rw [hdeg_pα, ← hd_al]; exact mDeg_lt_of_lt hα'_le hα'lt
                    by_cases hbw_lt : monomBinWt (pullMonom (dropMap j r) μ') < bw_mu
                    · exact ih_bw _ hbw_lt _ k _ _ hpμ_off hpμ0 (hdeg_pμ.trans hd_mu) rfl hpα_on rfl
                        (by omega) x hαx hAx
                    · have hbw_eq : monomBinWt (pullMonom (dropMap j r) μ') = bw_mu := by omega
                      exact ih_al _ hdeg_al_lt k _ _ hpμ_off hpμ0 (hdeg_pμ.trans hd_mu) hbw_eq hpα_on rfl
                        (by omega) x hαx hAx
            · rfl
          have hY_ih : ∀ γ_off γ_on : Vertex 4 →₀ ℕ,
              isOff 1 γ_off → γ_off ≠ 0 → isOnNt 1 γ_on → mDeg γ_on ≤ k →
              (mDeg γ_off < mDeg μ ∨ (mDeg γ_off = mDeg μ ∧ monomBinWt γ_off < monomBinWt μ)) →
              (truncRem P 1 (shift4Val P x) k).coeff (γ_off + γ_on) = 0 := by
            intro γ_off γ_on hgo hgo_ne hgon hgon_k hlt
            rcases hlt with hdlt | ⟨hdeq, hbwlt⟩
            · exact ih_deg _ (hd_mu ▸ hdlt) _ _ k _ _ hgo hgo_ne rfl rfl hgon rfl hgon_k
                (shift4Val P x) hsr.2.1 hsr.2.2.2
            · exact ih_bw _ (hbw_mu ▸ hbwlt) _ k _ _ hgo hgo_ne (hdeq.trans hd_mu) rfl hgon rfl hgon_k
                (shift4Val P x) hsr.2.1 hsr.2.2.2
          rcases hex_bit with ⟨b₀, hb₀, hb₀_t⟩ | ⟨_, ⟨b₂, hb₂, hb₂_t⟩⟩ | ⟨h02f, ⟨b₃, hb₃, hb₃_t⟩⟩
          · -- Case 1 (`∃ b ∈ α.support, b 0 = true`): `j = 1, i₀ = 1, l = 0` (`U_1 = U_0`) → `G_0 * L_1 = 0`!
            let L1 (r : Fin 5) : K :=
              (liftJHom (splitBg5 x) 1 (lowerB4 (polyFn P) r) +
                (C (x4Val P x) + zLower P 1 x k 1 r) * liftJHom (splitBg5 x) 1 (lowerA4 (polyFn P) r)).coeff (μ + α)
            have heq : (∑ q : Fin 4, eval (splitProfY P x) (pderiv (lagW3 q) P) * L1 ((1 : Fin 5).succAbove q)) =
                (∑ q : Fin 4, eval (splitProfY P x) (pderiv (lagW3 q) P) * L1 ((0 : Fin 5).succAbove q)) :=
              crossPoly4_trunc_sum_eq hMA hc hΔ 1 hsr k 1 1 0 μ α hμ hμ_ne hα (hd_al ▸ hdk)
                drop_on_m0_1_j1 drop_dichot_m0_1_j1 hoff_pure i0_no_off_m0_1_j1
                l0_off_m0_1_j1 l0_on_m0_1_j1 l0_lag_const_m0_1_j1 (hLsub_j 1 (Or.inl rfl)) hY_ih
            have hL0 : L1 0 = 0 := by
              simp only [L1, coeff_lowerRem_liftJHom hMA 1 x k 1 0 (μ + α) hmtop]
              have hnot : ¬ ∀ u ∈ (μ + α).support, (Fin.insertNth (α := fun _ ↦ Bool) 1 false u) 0 = false := by
                intro hall
                have hb_mem : b₀ ∈ (μ + α).support :=
                  Finsupp.mem_support_iff.mpr (by have := Finsupp.mem_support_iff.mp hb₀; simp only [Finsupp.add_apply]; omega)
                have h1 := hall b₀ hb_mem; rw [insertNth_one_coord0, hb₀_t] at h1; exact Bool.noConfusion h1
              exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
            have hL1_eq : L1 1 = (truncRem P 1 x k).coeff (μ + α) := by
              simp only [L1, coeff_lowerRem_liftJHom hMA 1 x k 1 1 (μ + α) hmtop]
              have hall : ∀ u ∈ (μ + α).support, (Fin.insertNth (α := fun _ ↦ Bool) 1 false u) 1 = false :=
                fun u _ ↦ by simp
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]; congr 1; ext v; rw [pullMonom_apply]
              by_cases hvt : v = top4V
              · subst hvt; simp [dropMap, hmtop]
              · simp [dropMap_self 1 v hvt]
            have hmul : eval (splitProfY P x) (pderiv (lagW3 0) P) * L1 1 = 0 :=
              elim_sum_1_0 (fun q ↦ eval (splitProfY P x) (pderiv (lagW3 q) P)) L1 rfl rfl rfl rfl heq hL0
            rw [← hL1_eq]; exact (mul_eq_zero.mp hmul).resolve_left (hG_ne 0 (by decide))
          · -- Case 2 (`∃ b ∈ α.support, b 2 = true`): `j = 2, i₀ = 1, l = 3` (`U_1 = U_3`) → `G_2 * L_2 = 0`!
            let L2 (r : Fin 5) : K :=
              (liftJHom (splitBg5 x) 2 (lowerB4 (polyFn P) r) +
                (C (x4Val P x) + zLower P 1 x k 2 r) * liftJHom (splitBg5 x) 2 (lowerA4 (polyFn P) r)).coeff (μ + α)
            have heq : (∑ q : Fin 4, eval (splitProfY P x) (pderiv (lagW3 q) P) * L2 ((1 : Fin 5).succAbove q)) =
                (∑ q : Fin 4, eval (splitProfY P x) (pderiv (lagW3 q) P) * L2 ((3 : Fin 5).succAbove q)) :=
              crossPoly4_trunc_sum_eq hMA hc hΔ 1 hsr k 2 1 3 μ α hμ hμ_ne hα (hd_al ▸ hdk)
                drop_on_m0_1_j2 drop_dichot_m0_1_j2 hoff_pure i0_no_off_m0_1_j2
                (l_off_m0_1_j2 3 (Or.inl rfl)) (l_on_m0_1_j2 3 (Or.inl rfl))
                (l_lag_const_m0_1_j2 3 (Or.inl rfl)) (hLsub_j 2 (Or.inr rfl)) hY_ih
            have hL3 : L2 3 = 0 := by
              simp only [L2, coeff_lowerRem_liftJHom hMA 1 x k 2 3 (μ + α) hmtop]
              have hnot : ¬ ∀ u ∈ (μ + α).support, (Fin.insertNth (α := fun _ ↦ Bool) 2 false u) 3 = false := by
                intro hall
                have hb_mem : b₂ ∈ (μ + α).support :=
                  Finsupp.mem_support_iff.mpr (by have := Finsupp.mem_support_iff.mp hb₂; simp only [Finsupp.add_apply]; omega)
                have h1 := hall b₂ hb_mem; rw [ins2_coord3, hb₂_t] at h1; exact Bool.noConfusion h1
              exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
            have hL2_eq : L2 2 = (truncRem P 1 x k).coeff (μ + α) := by
              simp only [L2, coeff_lowerRem_liftJHom hMA 1 x k 2 2 (μ + α) hmtop]
              have hall : ∀ u ∈ (μ + α).support, (Fin.insertNth (α := fun _ ↦ Bool) 2 false u) 2 = false :=
                fun u _ ↦ by simp
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]; congr 1; ext v; rw [pullMonom_apply]
              by_cases hvt : v = top4V
              · subst hvt; simp [dropMap, hmtop]
              · simp [dropMap_self 2 v hvt]
            have hmul : eval (splitProfY P x) (pderiv (lagW3 2) P) * L2 2 = 0 :=
              elim_sum_1_3 (fun q ↦ eval (splitProfY P x) (pderiv (lagW3 q) P)) L2 rfl rfl rfl rfl heq hG1_eq hL3
            rw [← hL2_eq]; exact (mul_eq_zero.mp hmul).resolve_left (hG_ne 2 (by decide))
          · -- Case 3 (`∀ b ∈ α.support, b 2 = false` and `∃ b, b 3 = true`): `j = 2, i₀ = 1, l = 4` (`U_1 = U_4`)!
            let L2 (r : Fin 5) : K :=
              (liftJHom (splitBg5 x) 2 (lowerB4 (polyFn P) r) +
                (C (x4Val P x) + zLower P 1 x k 2 r) * liftJHom (splitBg5 x) 2 (lowerA4 (polyFn P) r)).coeff (μ + α)
            have heq : (∑ q : Fin 4, eval (splitProfY P x) (pderiv (lagW3 q) P) * L2 ((1 : Fin 5).succAbove q)) =
                (∑ q : Fin 4, eval (splitProfY P x) (pderiv (lagW3 q) P) * L2 ((4 : Fin 5).succAbove q)) :=
              crossPoly4_trunc_sum_eq hMA hc hΔ 1 hsr k 2 1 4 μ α hμ hμ_ne hα (hd_al ▸ hdk)
                drop_on_m0_1_j2 drop_dichot_m0_1_j2 hoff_pure i0_no_off_m0_1_j2
                (l_off_m0_1_j2 4 (Or.inr rfl)) (l_on_m0_1_j2 4 (Or.inr rfl))
                (l_lag_const_m0_1_j2 4 (Or.inr rfl)) (hLsub_j 2 (Or.inr rfl)) hY_ih
            have hL4 : L2 4 = 0 := by
              simp only [L2, coeff_lowerRem_liftJHom hMA 1 x k 2 4 (μ + α) hmtop]
              have hnot : ¬ ∀ u ∈ (μ + α).support, (Fin.insertNth (α := fun _ ↦ Bool) 2 false u) 4 = false := by
                intro hall
                have hb_mem : b₃ ∈ (μ + α).support :=
                  Finsupp.mem_support_iff.mpr (by have := Finsupp.mem_support_iff.mp hb₃; simp only [Finsupp.add_apply]; omega)
                have h1 := hall b₃ hb_mem; rw [ins2_coord4, hb₃_t] at h1; exact Bool.noConfusion h1
              exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
            have hL2_eq : L2 2 = (truncRem P 1 x k).coeff (μ + α) := by
              simp only [L2, coeff_lowerRem_liftJHom hMA 1 x k 2 2 (μ + α) hmtop]
              have hall : ∀ u ∈ (μ + α).support, (Fin.insertNth (α := fun _ ↦ Bool) 2 false u) 2 = false :=
                fun u _ ↦ by simp
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]; congr 1; ext v; rw [pullMonom_apply]
              by_cases hvt : v = top4V
              · subst hvt; simp [dropMap, hmtop]
              · simp [dropMap_self 2 v hvt]
            have hcomb : eval (splitProfY P x) (pderiv (lagW3 2) P) * L2 2 +
                (eval (splitProfY P x) (pderiv (lagW3 3) P) - eval (splitProfY P x) (pderiv (lagW3 2) P)) * L2 3 = 0 :=
              elim_sum_1_4 (fun q ↦ eval (splitProfY P x) (pderiv (lagW3 q) P)) L2 rfl rfl rfl rfl rfl heq hG1_eq hL4
            by_cases hμ2 : ∀ a ∈ μ.support, a 2 = false
            · have hL3_eq : L2 3 = L2 2 := by
                rw [hL2_eq]; simp only [L2, coeff_lowerRem_liftJHom hMA 1 x k 2 3 (μ + α) hmtop]
                have hall : ∀ u ∈ (μ + α).support, (Fin.insertNth (α := fun _ ↦ Bool) 2 false u) 3 = false := by
                  intro u hu; rw [ins2_coord3]
                  rcases Finset.mem_union.mp (Finsupp.support_add hu) with h | h
                  · exact hμ2 u h
                  · exact (h02f u h).2
                rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]; congr 1; ext v; rw [pullMonom_apply]
                have hfix (u : Vertex 4) (hu : u ∈ (μ + α).support) : dropMap 2 3 u = some u := by
                  have hu2 : u 2 = false := by
                    rcases Finset.mem_union.mp (Finsupp.support_add hu) with h | h
                    · exact hμ2 u h
                    · exact (h02f u h).2
                  have hunt : u ≠ top4V := fun ht ↦ (Finsupp.mem_support_iff.mp hu) (ht ▸ hmtop)
                  exact dropMap_2_3_fixed u hunt hu2
                by_cases hv : v ∈ (μ + α).support
                · simp [hfix v hv]
                · cases hd : dropMap 2 3 v with
                  | none => simp [Finsupp.notMem_support_iff.mp hv]
                  | some u =>
                    simp only [Option.elim_some]
                    by_cases hu : u ∈ (μ + α).support
                    · exfalso; exact hv ((dropMap_injective 2 3 v u u hd (hfix u hu)) ▸ hu)
                    · rw [Finsupp.notMem_support_iff.mp hu, Finsupp.notMem_support_iff.mp hv]
              rw [hL3_eq] at hcomb
              have hmul : eval (splitProfY P x) (pderiv (lagW3 3) P) * L2 2 = 0 := telescope2 hcomb
              rw [← hL2_eq]; exact (mul_eq_zero.mp hmul).resolve_left (hG_ne 3 (by decide))
            · push Not at hμ2; obtain ⟨a, ha, ha2⟩ := hμ2
              have ha2t : a 2 = true := by cases h : a 2 <;> [exact absurd h ha2; rfl]
              have hL3 : L2 3 = 0 := by
                simp only [L2, coeff_lowerRem_liftJHom hMA 1 x k 2 3 (μ + α) hmtop]
                have hnot : ¬ ∀ u ∈ (μ + α).support, (Fin.insertNth (α := fun _ ↦ Bool) 2 false u) 3 = false := by
                  intro hall
                  have ha_mem : a ∈ (μ + α).support :=
                    Finsupp.mem_support_iff.mpr (by have := Finsupp.mem_support_iff.mp ha; simp only [Finsupp.add_apply]; omega)
                  have h1 := hall a ha_mem; rw [ins2_coord3, ha2t] at h1; exact Bool.noConfusion h1
                exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
              rw [hL3, mul_zero, add_zero] at hcomb
              rw [← hL2_eq]; exact (mul_eq_zero.mp hcomb).resolve_left (hG_ne 2 (by decide))

/-- **UNCONDITIONAL ALL-DEGREE CLOSURE OF `m₀ = 1, N = {0, 2, 3}` (`d ≤ 16`)**:
NO irreducible, full-support, multiaffine `Consistent5` polynomial `P` of ANY degree `d ≤ 16`
over an infinite field `K` satisfies `allDegDisc P = 0`, `splitRegPoly P ≠ 0`,
`∀ v, v 1 = false → clearedGradY P v = 0`, and `∀ n ≠ 1, clearedGradY P (lagW3 n) ≠ 0`! -/
theorem not_hFacet_m0_one_N023 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hΔ : allDegDisc P = 0) (hregPoly : splitRegPoly P ≠ 0)
    (hfac : ∀ v : Vertex 4, v 1 = false → clearedGradY P v = 0)
    (hN023 : ∀ n : Fin 4, n ≠ 1 → clearedGradY P (lagW3 n) ≠ 0) :
    False := by
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hregPoly
  have hsr := (eval_splitRegPoly_ne_zero_iff P x).mp hx
  exact not_all_truncRem_zero_of_irreducible h.irreducible h.fullSupport h.multiAffine hΔ 1
    hsr.1 hsr.2.2.1 fun k μ α hμ hμ_ne hα hαk ↦
      truncRem_coeff_eq_zero_of_m0_one_N023 h.multiAffine h.consistent hΔ hregPoly hfac hN023
        (mDeg μ) (monomBinWt μ) (mDeg α) k μ α hμ hμ_ne rfl rfl hα rfl hαk x hsr.1 hsr.2.2.1

/-- **UNCONDITIONAL ALL-DEGREE CLOSURE OF `m₀ = 2, N = {0, 1, 3}` (`d ≤ 16`)**:
immediate from `not_hFacet_m0_one_N023` via coordinate reversal `revDirPoly`! -/
theorem not_hFacet_m0_two_N013 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hΔ : allDegDisc P = 0) (hregPoly : splitRegPoly P ≠ 0)
    (hfac : ∀ v : Vertex 4, v 2 = false → clearedGradY P v = 0)
    (hN013 : ∀ n : Fin 4, n ≠ 2 → clearedGradY P (lagW3 n) ≠ 0) :
    False := by
  refine not_hFacet_m0_one_N023 (allDegCandidate_revDirPoly h)
    (by rw [allDegDisc_revDirPoly, hΔ]) (by rw [splitRegPoly_revDirPoly]; exact hregPoly)
    (fun v hv ↦ by rw [clearedGradY_revDirPoly]; exact hfac (revVertex v) (by simp [revVertex, hv]))
    (fun n hn ↦ by
      rw [clearedGradY_revDirPoly, revVertex_lagW3 n]
      exact hN013 (Fin.rev n) (finRev_ne_two_of_ne_one n hn))

/-- **MASTER ALL-DEGREE `|N| = 3` CLOSURE THEOREM (`m₀ ∈ {0, 1, 2, 3}`, ALL degrees `d ≤ 16`)**:
NO irreducible, full-support, multiaffine `Consistent5` polynomial `P` of ANY degree `d ≤ 16`
over an infinite field `K` satisfies `allDegDisc P = 0`, `splitRegPoly P ≠ 0`, and strict
3D-facet collapse with `|N| = 3` (`∀ v, v m₀ = false → clearedGradY P v = 0` and
`∀ n ≠ m₀, clearedGradY P (lagW3 n) ≠ 0`)! -/
theorem not_hFacet_of_card_N_eq_three [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hΔ : allDegDisc P = 0) (hregPoly : splitRegPoly P ≠ 0)
    (m₀ : Fin 4) (hfac : ∀ v : Vertex 4, v m₀ = false → clearedGradY P v = 0)
    (hN3 : ∀ n : Fin 4, n ≠ m₀ → clearedGradY P (lagW3 n) ≠ 0) :
    False := by
  fin_cases m₀
  · exact not_hFacet_m0_zero_N123 h hΔ hregPoly hfac hN3
  · exact not_hFacet_m0_one_N023 h hΔ hregPoly hfac hN3
  · exact not_hFacet_m0_two_N013 h hΔ hregPoly hfac hN3
  · exact not_hFacet_m0_three_N012 h hΔ hregPoly hfac hN3

/-- **Immediate `|N| ≤ 2` Collapse Consequence (`d ≤ 16`)**:
whenever an `AllDegCandidate P` has `allDegDisc P = 0` and `splitRegPoly P ≠ 0`,
AT LEAST TWO distinct weight-3 shifted derivatives vanish (`∃ m₀ ≠ m₁, clearedGradY P (lagW3 m₀) = 0 ∧
clearedGradY P (lagW3 m₁) = 0`), and BOTH opposite 3D facets `{v m₀ = false}` and `{v m₁ = false}`
vanish identically! -/
theorem exists_two_facet_collapse_of_splitReg [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hΔ : allDegDisc P = 0)
    (hregPoly : splitRegPoly P ≠ 0) :
    ∃ m₀ m₁ : Fin 4, m₀ ≠ m₁ ∧
      (∀ v : Vertex 4, v m₀ = false → clearedGradY P v = 0) ∧
      (∀ v : Vertex 4, v m₁ = false → clearedGradY P v = 0) := by
  have hfac_of_lag (m : Fin 4) (hm : clearedGradY P (lagW3 m) = 0) :
      ∀ v : Vertex 4, v m = false → clearedGradY P v = 0 := fun v hvm ↦ by
    refine (clearedGradY_eq_zero_iff_eval_split hregPoly v).mpr fun x hsr ↦ ?_
    have hmix := allDeg_mixed_first_jet_split h.multiAffine h.consistent hΔ hsr v m hvm
    have hlag0 : eval (splitProfY P x) (pderiv (lagW3 m) P) = 0 :=
      (clearedGradY_eq_zero_iff_eval_split hregPoly (lagW3 m)).mp hm x hsr
    rw [hlag0, zero_mul] at hmix
    exact (mul_eq_zero.mp hmix).resolve_left hsr.2.2.1
  obtain ⟨m₀, hm₀_fac⟩ := allDeg_splitLayer_strict_facet_collapse h.multiAffine h.consistent hΔ hregPoly
  have hex_m1 : ∃ m₁ : Fin 4, m₁ ≠ m₀ ∧ clearedGradY P (lagW3 m₁) = 0 := by
    by_contra hall; push Not at hall
    exact not_hFacet_of_card_N_eq_three h hΔ hregPoly m₀ hm₀_fac hall
  obtain ⟨m₁, hne, hm₁_lag⟩ := hex_m1
  exact ⟨m₀, m₁, hne.symm, hm₀_fac, hfac_of_lag m₁ hm₁_lag⟩

end CloseM0OneAndTwo

end IntegrableSystems.BHCC.GlobalO1Branch2
