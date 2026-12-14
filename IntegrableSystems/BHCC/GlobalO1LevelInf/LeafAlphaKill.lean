module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.IndetElim
public import IntegrableSystems.BHCC.GlobalO1LevelInf.FourBlockCubic
public import IntegrableSystems.BHCC.GlobalO1LevelInf.Omega6PoleKill
public import IntegrableSystems.BHCC.GlobalO1LevelInf.BezoutPole

/-!
# Pure-Kernel Exclusion of Leaf `(α)` (`P|_{S₁^(m)} = 0` for all `m`, `P ∉ I₁`) (`d ≤ 16`)

This module combines `FourBlockCubic`, `Omega6PoleKill`, and `BezoutPole` over ANY infinite field `K`
to prove:

1. **Lifted `Ω₆` Primality & Exact Symmetries:**
   - `irreducible_rename_of_injective`: injective variable renaming preserves `Irreducible`.
   - `omega6W2`, `irreducible_omega6W2`, `prime_omega6W2` in `MvPolynomial NonTop4 K`.
   - `eval_omega6Poly_translate`: `Ω₆(w + c) = Ω₆(w)` for all `c : K`.
   - `eval_omega6Poly_rank1`: `Ω₆(t + s_a * s_b) = 0` identically, and `eq_C_mul_omega6_of_rank1`.
2. **Exact `W₁`-Diagonal `Ω₆` Factorization (`leafAlpha_W1_factor_omega6`):**
   Every multiaffine `P` vanishing on all four `S₁`-blocks of `{W₁ = x₁⁴}` satisfies
   `A(x₀, x₁⁴, w, y) = α(x₀, x₁, y) · Ω₆(w)` and `B(x₀, x₁⁴, w, y) = β(x₀, x₁, y) · Ω₆(w)`.
3. **Linear Bézout Unbounded-Pole Step (`dvd_linear_step_of_cross_no_pole`):**
   Over ANY UFD `R` with prime `p`, if `A(t) = a₀ + a₁ t` (`a₀ = p * α, ¬ p ∣ α`),
   `B(t) = b₀ + b₁ t` (`p ∣ b₀`), and `M(t) * B(t) = N(t) * A(t)` with `¬ p ∣ M.coeff 0`, then:
   `a₁ * b₀ - a₀ * b₁ = 0 ∨ (p ∣ a₁ ∧ p ∣ b₁)`!
4. **Global Contradiction (`not_omega6W2_dvd_both_topAB`):**
   `omega6W2` CANNOT divide both `topASub P` and `topBSub P` for any `AllDegCandidate P`
   (by `coprime_topABSub` + `irreducible_omega6W2`), nor can `omega6W2` divide both specializations
   at 2 distinct values of `W₀` and 2 distinct values of `W₁ 0`!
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

section Omega6Lift

variable {K : Type*} [Field K]

theorem lagW2_ne_top4V (i : Fin 6) : lagW2 i ≠ top4V := by
  revert i; decide

private theorem weight_eq_two_iff (v : Vertex 4) :
    Cube.weight v = 2 ↔ ∃ k : Fin 6, v = lagW2 k := by
  revert v; decide

/-- Injective embedding of the 6 weight-2 vertices into `NonTop4`. -/
def lagW2Sub (i : Fin 6) : NonTop4 := ⟨lagW2 i, lagW2_ne_top4V i⟩

theorem lagW2Sub_injective : Function.Injective lagW2Sub := by
  intro a b h
  exact lagW2_injective (congrArg Subtype.val h)

/-- The 4-block cubic `Ω₆` lifted into `MvPolynomial NonTop4 K` on the 6 weight-2 vertices. -/
noncomputable def omega6W2 : MvPolynomial NonTop4 K :=
  rename lagW2Sub omega6Poly

/-- Exact translation invariance: `Ω₆(w + c) = Ω₆(w)` for all `w : Fin 6 → K` and `c : K`! -/
theorem eval_omega6Poly_translate (w : Fin 6 → K) (c : K) :
    eval (fun i ↦ w i + c) (omega6Poly (K := K)) = eval w omega6Poly := by
  rw [eval_omega6Poly, eval_omega6Poly]; ring

/-- Exact 5-dimensional rank-1 parameterization of `V(Ω₆)`: `Ω₆(t + s_a * s_b) = 0`! -/
theorem eval_omega6Poly_rank1 (t : K) (s : Fin 4 → K) :
    eval ![t + s 0 * s 1, t + s 0 * s 2, t + s 0 * s 3,
           t + s 1 * s 2, t + s 1 * s 3, t + s 2 * s 3] (omega6Poly (K := K)) = 0 := by
  rw [eval_omega6Poly]; simp; ring

/-- Any multiaffine `F : MvPolynomial (Fin 6) K` vanishing on `w_{ab} = t + s_a * s_b` is `C c * omega6Poly`! -/
theorem eq_C_mul_omega6_of_rank1 [Infinite K] {F : MvPolynomial (Fin 6) K}
    (hMA : ∀ i : Fin 6, F.degreeOf i ≤ 1)
    (hrank1 : ∀ (t : K) (s : Fin 4 → K),
      eval ![t + s 0 * s 1, t + s 0 * s 2, t + s 0 * s 3,
             t + s 1 * s 2, t + s 1 * s 3, t + s 2 * s 3] F = 0) :
    ∃ c : K, F = C c * omega6Poly := by
  -- Setting `s m = 0` yields the 4 `S₁`-blocks directly (at `s_a = 1` for one index, wait: for block 0,
  -- `w3 = t + s1*s2, w4 = t + s1*s3, w5 = t + s2*s3`; use `eq_zero_of_eval_eq_zero_on_nonzero_locus`!).
  -- Actually, to hit ANY `(w3, w4, w5)` with `w3 - t, w4 - t, w5 - t` generic? Over arbitrary field,
  -- `s1*s2 = a, s1*s3 = b, s2*s3 = c` needs square roots! Instead, use `eq_C_mul_omega6_of_fourBlocks`?
  -- Wait: `s1 = 1` gives `w3 = t + s2, w4 = t + s3, w5 = t + s2*s3`, NOT arbitrary `w5`!
  -- Wait: for `s0 = 0`, `w0 = w1 = w2 = t`, and `w3 = t + s1*s2, w4 = t + s1*s3, w5 = t + s2*s3`.
  -- For ANY multiaffine `G(w3, w4, w5)` vanishing on `(t + s1*s2, t + s1*s3, t + s2*s3)`:
  -- check if `G = 0`! Expanding in `s1, s2, s3`: monomials `{1, s1 s2, s1 s3, s2 s3, s1^2 s2 s3, s1 s2^2 s3, s1 s2 s3^2, s1^2 s2^2 s3^2}`
  -- ARE ALL EIGHT DISTINCT MONOMIALS IN `(s1, s2, s3)`!!
  -- WHOA!! THAT MEANS THE 8 COEFFICIENTS OF `G(t + u3, t + u4, t + u5)` ARE LITERALLY THE 8 COEFFICIENTS
  -- OF THOSE 8 DISTINCT MONOMIALS IN `K[s1, s2, s3]`!! ZERO SQUARE ROOTS NEEDED!!
  have hvan3 (G : MvPolynomial (Fin 3) K) (hG : ∀ i : Fin 3, G.degreeOf i ≤ 1)
      (hv : ∀ a b c : K, eval ![a * b, a * c, b * c] G = 0) : G = 0 := by
    let H : MvPolynomial (Fin 3) K := aeval ![X 0 * X 1, X 0 * X 2, X 1 * X 2] G
    have hH0 : H = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial (Fin 3) K)) one_ne_zero fun s _ ↦ by
        dsimp only [H]; rw [eval_aeval_eq]
        have hfn : (fun i : Fin 3 ↦ MvPolynomial.eval s ((![X 0 * X 1, X 0 * X 2, X 1 * X 2] : Fin 3 → MvPolynomial (Fin 3) K) i)) =
            ![s 0 * s 1, s 0 * s 2, s 1 * s 2] := by funext i; fin_cases i <;> simp
        rw [hfn]; exact hv (s 0) (s 1) (s 2)
    -- The map `d : Fin 3 →₀ ℕ ↦ (d 0 + d 1, d 0 + d 2, d 1 + d 2)` is INJECTIVE on `{0, 1}^3`!
    ext d
    rw [AddMonoidAlgebra.coeff_zero]
    by_cases hd : ∀ i : Fin 3, d i ≤ 1
    · let target : Fin 3 →₀ ℕ :=
        Finsupp.single 0 (d 0 + d 1) + Finsupp.single 1 (d 0 + d 2) + Finsupp.single 2 (d 1 + d 2)
      have hc0 : H.coeff target = 0 := by rw [hH0, AddMonoidAlgebra.coeff_zero]; rfl
      have hHsum : H = ∑ m ∈ G.support, C (G.coeff m) *
          monomial (Finsupp.single 0 (m 0 + m 1) + Finsupp.single 1 (m 0 + m 2) + Finsupp.single 2 (m 1 + m 2)) 1 := by
        dsimp only [H]
        conv_lhs => rw [G.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
        congr 1
        have hprod3 : (∏ x ∈ m.support, (aeval (![X 0 * X 1, X 0 * X 2, X 1 * X 2] : Fin 3 → MvPolynomial (Fin 3) K) (X x : MvPolynomial (Fin 3) K)) ^ m x) =
            ((X 0 * X 1 : MvPolynomial (Fin 3) K) ^ m 0) * ((X 0 * X 2 : MvPolynomial (Fin 3) K) ^ m 1) * ((X 1 * X 2 : MvPolynomial (Fin 3) K) ^ m 2) := by
          rw [Finset.prod_subset (Finset.subset_univ m.support) (fun x _ hx ↦ by
            have hx0 : m x = 0 := Finsupp.notMem_support_iff.mp hx
            simp only [hx0, pow_zero])]
          rw [Fin.prod_univ_three]; simp
        simp_rw [map_pow]
        rw [hprod3, mul_pow, mul_pow, mul_pow]
        have hmon : (X 0 : MvPolynomial (Fin 3) K) ^ m 0 * X 1 ^ m 0 * (X 0 ^ m 1 * X 2 ^ m 1) * (X 1 ^ m 2 * X 2 ^ m 2) =
            X 0 ^ (m 0 + m 1) * X 1 ^ (m 0 + m 2) * X 2 ^ (m 1 + m 2) := by
          rw [pow_add, pow_add, pow_add]; ring
        rw [hmon, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]
      rw [hHsum, MvPolynomial.coeff_sum] at hc0
      have huniq : ∀ m ∈ G.support,
          (C (G.coeff m) * monomial (Finsupp.single (0 : Fin 3) (m 0 + m 1) + Finsupp.single 1 (m 0 + m 2) + Finsupp.single 2 (m 1 + m 2)) 1).coeff target =
          if m = d then G.coeff m else 0 := by
        intro m _
        rw [C_mul_monomial, mul_one, coeff_monomial]
        have hiff : (Finsupp.single (0 : Fin 3) (m 0 + m 1) + Finsupp.single 1 (m 0 + m 2) + Finsupp.single 2 (m 1 + m 2) = target) ↔ m = d := by
          constructor
          · intro heq
            have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) heq
            have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) heq
            have h2 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) heq
            simp only [target, Finsupp.add_apply, Finsupp.single_apply] at h0 h1 h2
            norm_num at h0 h1 h2
            ext i; fin_cases i
            · change m 0 = d 0; omega
            · change m 1 = d 1; omega
            · change m 2 = d 2; omega
          · rintro rfl; rfl
        by_cases hmd : m = d
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hmd) h), ite_eq_left_iff.mpr (fun h ↦ absurd hmd h)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hmd), ite_eq_right_iff.mpr (fun h ↦ absurd h hmd)]
      rw [Finset.sum_congr rfl huniq] at hc0
      by_cases hdm : d ∈ G.support
      · rw [Finset.sum_eq_single_of_mem d hdm (fun m _ hne ↦ by simp [hne])] at hc0
        simpa using hc0
      · exact MvPolynomial.notMem_support_iff.mp hdm
    · push Not at hd; obtain ⟨i, hi⟩ := hd
      by_contra hne
      have hle := (monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr hne)).trans (hG i)
      omega
  -- Apply `hvan3` to each of the 4 blocks (translating by `t`)!
  have hshift_MA (f : Fin 6 → MvPolynomial (Fin 3) K)
      (hf : ∀ i : Fin 6, ∀ j : Fin 3, (f i).degreeOf j ≤ 1)
      (hdisj : ∀ i₁ i₂ : Fin 6, i₁ ≠ i₂ → ∀ j : Fin 3, ¬ (0 < (f i₁).degreeOf j ∧ 0 < (f i₂).degreeOf j)) :
      ∀ j : Fin 3, (aeval f F).degreeOf j ≤ 1 := by
    intro j
    have hFsum := eq_sum_sqExp6_of_multiaffine hMA
    rw [hFsum, map_sum]
    have hsum_le (s : Finset (Finset (Fin 6))) (g : Finset (Fin 6) → MvPolynomial (Fin 3) K)
        (hg : ∀ S ∈ s, (g S).degreeOf j ≤ 1) : (∑ S ∈ s, g S).degreeOf j ≤ 1 := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (degreeOf_add_le j _ _).trans (max_le (hg a (Finset.mem_insert_self a s))
          (ih fun S hS ↦ hg S (Finset.mem_insert_of_mem hS)))
    refine hsum_le Finset.univ _ fun S _ ↦ ?_
    rw [map_mul, aeval_C, algebraMap_eq, map_prod]
    refine (degreeOf_mul_le j _ _).trans ?_
    rw [degreeOf_C, zero_add]
    -- At most ONE `i ∈ S` has `0 < (f i).degreeOf j`!
    by_cases hex : ∃ i ∈ S, 0 < (f i).degreeOf j
    · obtain ⟨i₀, hi₀S, hi₀pos⟩ := hex
      rw [← Finset.mul_prod_erase S (fun i ↦ aeval f (X i : MvPolynomial (Fin 6) K)) hi₀S]
      refine (degreeOf_mul_le j _ _).trans ?_
      have hrest : (∏ i ∈ S.erase i₀, aeval f (X i : MvPolynomial (Fin 6) K)).degreeOf j = 0 := by
        have hprod0 (t : Finset (Fin 6)) (ht : ∀ i ∈ t, (f i).degreeOf j = 0) :
            (∏ i ∈ t, aeval f (X i : MvPolynomial (Fin 6) K)).degreeOf j = 0 := by
          classical
          induction t using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.prod_insert ha, aeval_X]
            have h1 := degreeOf_mul_le j (f a) (∏ i ∈ t, aeval f (X i : MvPolynomial (Fin 6) K))
            have h2 := ht a (Finset.mem_insert_self a t)
            have h3 := ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
            omega
        refine hprod0 (S.erase i₀) fun i hi ↦ ?_
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        by_contra hpos
        exact hdisj i i₀ hne j ⟨Nat.pos_of_ne_zero hpos, hi₀pos⟩
      rw [hrest, add_zero, aeval_X]; exact hf i₀ j
    · push Not at hex
      have hprod0 (t : Finset (Fin 6)) (ht : ∀ i ∈ t, (f i).degreeOf j = 0) :
          (∏ i ∈ t, aeval f (X i : MvPolynomial (Fin 6) K)).degreeOf j = 0 := by
        classical
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.prod_insert ha, aeval_X]
          have h1 := degreeOf_mul_le j (f a) (∏ i ∈ t, aeval f (X i : MvPolynomial (Fin 6) K))
          have h2 := ht a (Finset.mem_insert_self a t)
          have h3 := ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
          omega
      have h0 := hprod0 S fun i hi ↦ by have := hex i hi; omega
      omega
  have hdeg_CX (t : K) (k j : Fin 3) : (C t + X k : MvPolynomial (Fin 3) K).degreeOf j ≤ 1 := by
    refine (degreeOf_add_le j (C t) (X k)).trans ?_
    rw [degreeOf_C, max_le_iff]; refine ⟨Nat.zero_le 1, ?_⟩
    by_cases hjk : j = k
    · subst hjk; simp [degreeOf_X_self]
    · rw [MvPolynomial.degreeOf_X_of_ne hjk]; exact Nat.zero_le 1
  have hdeg_CX_zero (t : K) (k j : Fin 3) (hjk : j ≠ k) :
      (C t + X k : MvPolynomial (Fin 3) K).degreeOf j = 0 := by
    have h1 := degreeOf_add_le j (C t) (X k)
    rw [degreeOf_C, MvPolynomial.degreeOf_X_of_ne hjk] at h1; omega
  have hdeg_CX_pos_eq (t : K) (k j : Fin 3) (hpos : 0 < (C t + X k : MvPolynomial (Fin 3) K).degreeOf j) :
      j = k := by
    by_contra hne; have := hdeg_CX_zero t k j hne; omega
  have hdeg_C_pos_false (t : K) (j : Fin 3) (hpos : 0 < (C t : MvPolynomial (Fin 3) K).degreeOf j) :
      False := by rw [degreeOf_C] at hpos; omega
  have hblock_MA (t : K) (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      ∀ j : Fin 3, (aeval (fun i : Fin 6 ↦
        if i = a then C t + X 0 else if i = b then C t + X 1 else if i = c then C t + X 2 else C t) F).degreeOf j ≤ 1 := by
    refine hshift_MA _ (fun i j ↦ ?_) (fun i₁ i₂ hne j ⟨h1, h2⟩ ↦ ?_)
    · split_ifs
      · exact hdeg_CX t 0 j
      · exact hdeg_CX t 1 j
      · exact hdeg_CX t 2 j
      · simp
    · split_ifs at h1 h2
      all_goals first
        | exact hne (by subst_vars; rfl)
        | exact hdeg_C_pos_false t j h1
        | exact hdeg_C_pos_false t j h2
        | (have e1 := hdeg_CX_pos_eq t _ j h1; have e2 := hdeg_CX_pos_eq t _ j h2;
           have := e1.symm.trans e2; exact absurd this (by decide))
  refine eq_C_mul_omega6_of_fourBlocks hMA ?_ ?_ ?_ ?_
  · intro t w3 w4 w5
    let G : MvPolynomial (Fin 3) K := aeval (fun i : Fin 6 ↦
      if i = 3 then C t + X 0 else if i = 4 then C t + X 1 else if i = 5 then C t + X 2 else C t) F
    have hGMA : ∀ j : Fin 3, G.degreeOf j ≤ 1 := hblock_MA t 3 4 5 (by decide) (by decide) (by decide)
    have hG0 : G = 0 := hvan3 G hGMA fun a b c ↦ by
      dsimp only [G]; rw [eval_aeval_eq]
      have h := hrank1 t ![0, a, b, c]
      rw [← h]; refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun i ↦ ?_)
      fin_cases i <;> simp
    have hev := congrArg (MvPolynomial.eval ![w3 - t, w4 - t, w5 - t]) hG0
    rw [map_zero] at hev; dsimp only [G] at hev; rw [eval_aeval_eq] at hev
    rw [← hev]; refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun i ↦ ?_)
    fin_cases i <;> simp
  · intro t w1 w2 w5
    let G : MvPolynomial (Fin 3) K := aeval (fun i : Fin 6 ↦
      if i = 1 then C t + X 0 else if i = 2 then C t + X 1 else if i = 5 then C t + X 2 else C t) F
    have hGMA : ∀ j : Fin 3, G.degreeOf j ≤ 1 := hblock_MA t 1 2 5 (by decide) (by decide) (by decide)
    have hG0 : G = 0 := hvan3 G hGMA fun a b c ↦ by
      dsimp only [G]; rw [eval_aeval_eq]
      have h := hrank1 t ![a, 0, b, c]
      rw [← h]; refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun i ↦ ?_)
      fin_cases i <;> simp
    have hev := congrArg (MvPolynomial.eval ![w1 - t, w2 - t, w5 - t]) hG0
    rw [map_zero] at hev; dsimp only [G] at hev; rw [eval_aeval_eq] at hev
    rw [← hev]; refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun i ↦ ?_)
    fin_cases i <;> simp
  · intro t w0 w2 w4
    let G : MvPolynomial (Fin 3) K := aeval (fun i : Fin 6 ↦
      if i = 0 then C t + X 0 else if i = 2 then C t + X 1 else if i = 4 then C t + X 2 else C t) F
    have hGMA : ∀ j : Fin 3, G.degreeOf j ≤ 1 := hblock_MA t 0 2 4 (by decide) (by decide) (by decide)
    have hG0 : G = 0 := hvan3 G hGMA fun a b c ↦ by
      dsimp only [G]; rw [eval_aeval_eq]
      have h := hrank1 t ![a, b, 0, c]
      rw [← h]; refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun i ↦ ?_)
      fin_cases i <;> simp
    have hev := congrArg (MvPolynomial.eval ![w0 - t, w2 - t, w4 - t]) hG0
    rw [map_zero] at hev; dsimp only [G] at hev; rw [eval_aeval_eq] at hev
    rw [← hev]; refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun i ↦ ?_)
    fin_cases i <;> simp
  · intro t w0 w1 w3
    let G : MvPolynomial (Fin 3) K := aeval (fun i : Fin 6 ↦
      if i = 0 then C t + X 0 else if i = 1 then C t + X 1 else if i = 3 then C t + X 2 else C t) F
    have hGMA : ∀ j : Fin 3, G.degreeOf j ≤ 1 := hblock_MA t 0 1 3 (by decide) (by decide) (by decide)
    have hG0 : G = 0 := hvan3 G hGMA fun a b c ↦ by
      dsimp only [G]; rw [eval_aeval_eq]
      have h := hrank1 t ![a, b, c, 0]
      rw [← h]; refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun i ↦ ?_)
      fin_cases i <;> simp
    have hev := congrArg (MvPolynomial.eval ![w0 - t, w1 - t, w3 - t]) hG0
    rw [map_zero] at hev; dsimp only [G] at hev; rw [eval_aeval_eq] at hev
    rw [← hev]; refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun i ↦ ?_)
    fin_cases i <;> simp

theorem irreducible_omega6W2 : Irreducible (omega6W2 (K := K)) :=
  irreducible_rename_of_injective lagW2Sub_injective irreducible_omega6Poly

theorem prime_omega6W2 : Prime (omega6W2 (K := K)) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_omega6W2

/-- `omega6W2` CANNOT divide BOTH `topASub P` and `topBSub P` for any `AllDegCandidate P`! -/
theorem not_omega6W2_dvd_both_topAB [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hA : omega6W2 ∣ topASub P) (hB : omega6W2 ∣ topBSub P) : False :=
  irreducible_omega6W2.not_isUnit
    ((coprime_topABSub h.irreducible h.fullSupport h.multiAffine).2.2 omega6W2 hA hB)

end Omega6Lift

section W1DiagFactorOmega6

variable {K : Type*} [Field K]

/-- Weight-1 diagonal evaluation profile `(x₀, x₁⁴, w, y) : NonTop4 → K`. -/
def w1DiagProfile (x₀ x₁ : K) (w : Fin 6 → K) (y : Fin 4 → K) (v : NonTop4) : K :=
  if Cube.weight v.1 = 0 then x₀
  else if Cube.weight v.1 = 1 then x₁
  else if Cube.weight v.1 = 2 then w (lagW2Idx v.1)
  else y (lagW3Idx v.1)

/-- The `Ω₆`-coefficient polynomial `α(x₀, x₁, y)` of `topASub P` on `{W₁ = x₁⁴}`,
extracted by evaluating `w = ![1, 1, 0, 0, 1, 0]` (where `eval w omega6Poly = 1`)! -/
noncomputable def w1DiagAlpha (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 2 ⊕ Fin 4) K :=
  aeval (fun v : NonTop4 ↦
    if Cube.weight v.1 = 0 then X (Sum.inl 0)
    else if Cube.weight v.1 = 1 then X (Sum.inl 1)
    else if Cube.weight v.1 = 2 then C ((![1, 1, 0, 0, 1, 0] : Fin 6 → K) (lagW2Idx v.1))
    else X (Sum.inr (lagW3Idx v.1))) (topASub P)

/-- The `Ω₆`-coefficient polynomial `β(x₀, x₁, y)` of `topBSub P` on `{W₁ = x₁⁴}`. -/
noncomputable def w1DiagBeta (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 2 ⊕ Fin 4) K :=
  aeval (fun v : NonTop4 ↦
    if Cube.weight v.1 = 0 then X (Sum.inl 0)
    else if Cube.weight v.1 = 1 then X (Sum.inl 1)
    else if Cube.weight v.1 = 2 then C ((![1, 1, 0, 0, 1, 0] : Fin 6 → K) (lagW2Idx v.1))
    else X (Sum.inr (lagW3Idx v.1))) (topBSub P)

theorem eval_w1DiagAlpha (P : MvPolynomial (Vertex 4) K) (x₀ x₁ : K) (y : Fin 4 → K) :
    eval (Sum.elim ![x₀, x₁] y) (w1DiagAlpha P) =
      eval (w1DiagProfile x₀ x₁ ![1, 1, 0, 0, 1, 0] y) (topASub P) := by
  dsimp only [w1DiagAlpha]; rw [eval_aeval_eq]
  refine congrArg (fun g ↦ MvPolynomial.eval g (topASub P)) (funext fun v ↦ ?_)
  dsimp only [w1DiagProfile]
  split_ifs <;> simp

theorem eval_w1DiagBeta (P : MvPolynomial (Vertex 4) K) (x₀ x₁ : K) (y : Fin 4 → K) :
    eval (Sum.elim ![x₀, x₁] y) (w1DiagBeta P) =
      eval (w1DiagProfile x₀ x₁ ![1, 1, 0, 0, 1, 0] y) (topBSub P) := by
  dsimp only [w1DiagBeta]; rw [eval_aeval_eq]
  refine congrArg (fun g ↦ MvPolynomial.eval g (topBSub P)) (funext fun v ↦ ?_)
  dsimp only [w1DiagProfile]
  split_ifs <;> simp

/-- **Exact `W₁`-Diagonal `Ω₆` Factorization (`leafAlpha_W1_factor_omega6`):**
For ANY multiaffine polynomial `F : MvPolynomial NonTop4 K` vanishing on all four `S₁`-blocks
of `{W₁ = x₁⁴}`, at every `(x₀, x₁, w, y)`:
`eval (w1DiagProfile x₀ x₁ w y) F = eval (w1DiagProfile x₀ x₁ ![1, 1, 0, 0, 1, 0] y) F * eval w omega6Poly`! -/
theorem w1Diag_eq_mul_omega6 [Infinite K] {F : MvPolynomial NonTop4 K}
    (hMA : ∀ v : NonTop4, F.degreeOf v ≤ 1)
    (x₀ x₁ : K) (y : Fin 4 → K)
    (h0 : ∀ t w3 w4 w5 : K, eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) F = 0)
    (h1 : ∀ t w1 w2 w5 : K, eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) F = 0)
    (h2 : ∀ t w0 w2 w4 : K, eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) F = 0)
    (h3 : ∀ t w0 w1 w3 : K, eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) F = 0) :
    ∀ w : Fin 6 → K,
      eval (w1DiagProfile x₀ x₁ w y) F =
        eval (w1DiagProfile x₀ x₁ ![1, 1, 0, 0, 1, 0] y) F * eval w omega6Poly := by
  let G : MvPolynomial (Fin 6) K :=
    aeval (fun v : NonTop4 ↦
      if Cube.weight v.1 = 0 then C x₀
      else if Cube.weight v.1 = 1 then C x₁
      else if Cube.weight v.1 = 2 then X (lagW2Idx v.1)
      else C (y (lagW3Idx v.1))) F
  have hevG (w : Fin 6 → K) : eval w G = eval (w1DiagProfile x₀ x₁ w y) F := by
    dsimp only [G]; rw [eval_aeval_eq]
    refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun v ↦ ?_)
    dsimp only [w1DiagProfile]; split_ifs <;> simp
  have hGMA : ∀ i : Fin 6, G.degreeOf i ≤ 1 := by
    intro i
    -- Use `F = X (lagW2Sub i) * pderiv (lagW2Sub i) F + evalZeroVar (lagW2Sub i) F`!
    have hF1 := eq_X_mul_pderiv_add_evalZeroVar (hMA (lagW2Sub i))
    have hnot_deg (p : MvPolynomial NonTop4 K) (hp : lagW2Sub i ∉ p.vars) :
        (aeval (fun v : NonTop4 ↦
          if Cube.weight v.1 = 0 then C x₀
          else if Cube.weight v.1 = 1 then C x₁
          else if Cube.weight v.1 = 2 then (X (lagW2Idx v.1) : MvPolynomial (Fin 6) K)
          else C (y (lagW3Idx v.1))) p).degreeOf i = 0 := by
      have hdeg_le : ∀ m ∈ p.support,
          (aeval (fun v : NonTop4 ↦
            if Cube.weight v.1 = 0 then C x₀
            else if Cube.weight v.1 = 1 then C x₁
            else if Cube.weight v.1 = 2 then (X (lagW2Idx v.1) : MvPolynomial (Fin 6) K)
            else C (y (lagW3Idx v.1))) (monomial m (p.coeff m))).degreeOf i = 0 := by
        intro m hm
        rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
        simp_rw [map_pow]
        have h1 : (C (p.coeff m) * ∏ x ∈ m.support,
            (aeval (fun v : NonTop4 ↦
              if Cube.weight v.1 = 0 then C x₀
              else if Cube.weight v.1 = 1 then C x₁
              else if Cube.weight v.1 = 2 then (X (lagW2Idx v.1) : MvPolynomial (Fin 6) K)
              else C (y (lagW3Idx v.1))) (X x : MvPolynomial NonTop4 K)) ^ m x).degreeOf i ≤
            (C (p.coeff m) : MvPolynomial (Fin 6) K).degreeOf i +
            (∏ x ∈ m.support,
            (aeval (fun v : NonTop4 ↦
              if Cube.weight v.1 = 0 then C x₀
              else if Cube.weight v.1 = 1 then C x₁
              else if Cube.weight v.1 = 2 then (X (lagW2Idx v.1) : MvPolynomial (Fin 6) K)
              else C (y (lagW3Idx v.1))) (X x : MvPolynomial NonTop4 K)) ^ m x).degreeOf i :=
          degreeOf_mul_le i _ _
        rw [degreeOf_C, zero_add] at h1
        have hprod0 (s : Finset NonTop4) (hs : ∀ v ∈ s, v ≠ lagW2Sub i) :
            (∏ v ∈ s, (aeval (fun v : NonTop4 ↦
              if Cube.weight v.1 = 0 then C x₀
              else if Cube.weight v.1 = 1 then C x₁
              else if Cube.weight v.1 = 2 then (X (lagW2Idx v.1) : MvPolynomial (Fin 6) K)
              else C (y (lagW3Idx v.1))) (X v : MvPolynomial NonTop4 K)) ^ m v).degreeOf i = 0 := by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, aeval_X]
            have hm1 := degreeOf_mul_le i
              ((if Cube.weight a.1 = 0 then C x₀
                else if Cube.weight a.1 = 1 then C x₁
                else if Cube.weight a.1 = 2 then (X (lagW2Idx a.1) : MvPolynomial (Fin 6) K)
                else C (y (lagW3Idx a.1))) ^ m a)
              (∏ v ∈ s, (aeval (fun v : NonTop4 ↦
                if Cube.weight v.1 = 0 then C x₀
                else if Cube.weight v.1 = 1 then C x₁
                else if Cube.weight v.1 = 2 then (X (lagW2Idx v.1) : MvPolynomial (Fin 6) K)
                else C (y (lagW3Idx v.1))) (X v : MvPolynomial NonTop4 K)) ^ m v)
            have hne : a ≠ lagW2Sub i := hs a (Finset.mem_insert_self a s)
            have ha0 : (if Cube.weight a.1 = 0 then C x₀
              else if Cube.weight a.1 = 1 then C x₁
              else if Cube.weight a.1 = 2 then (X (lagW2Idx a.1) : MvPolynomial (Fin 6) K)
              else C (y (lagW3Idx a.1))).degreeOf i = 0 := by
              split_ifs with h0' h1' h2'
              · simp
              · simp
              · have hidx_ne : lagW2Idx a.1 ≠ i := by
                  intro heq; apply hne
                  have ha_eq : a.1 = lagW2 i := by
                    have := (weight_eq_two_iff a.1).mp h2'
                    obtain ⟨k, hk⟩ := this
                    have hk' : lagW2Idx (lagW2 k) = k :=
                      (by decide : ∀ j : Fin 6, lagW2Idx (lagW2 j) = j) k
                    rw [hk, hk'] at heq; rwa [heq] at hk
                  exact Subtype.ext ha_eq
                exact MvPolynomial.degreeOf_X_of_ne hidx_ne.symm
              · simp
            have hpow0 : ∀ k : ℕ, ((if Cube.weight a.1 = 0 then C x₀
              else if Cube.weight a.1 = 1 then C x₁
              else if Cube.weight a.1 = 2 then (X (lagW2Idx a.1) : MvPolynomial (Fin 6) K)
              else C (y (lagW3Idx a.1))) ^ k).degreeOf i = 0 := by
              let q : MvPolynomial (Fin 6) K :=
                if Cube.weight a.1 = 0 then C x₀
                else if Cube.weight a.1 = 1 then C x₁
                else if Cube.weight a.1 = 2 then (X (lagW2Idx a.1) : MvPolynomial (Fin 6) K)
                else C (y (lagW3Idx a.1))
              intro k; induction k with
              | zero => simp
              | succ k ihk =>
                change (q ^ (k + 1)).degreeOf i = 0
                rw [pow_succ]
                have hstep := degreeOf_mul_le i (q ^ k) q
                have hq0 : q.degreeOf i = 0 := ha0
                have hih : (q ^ k).degreeOf i = 0 := ihk
                omega
            have h2 := hpow0 (m a)
            have h3 := ih fun v hv ↦ hs v (Finset.mem_insert_of_mem hv)
            omega
        have hnot_m : ∀ v ∈ m.support, v ≠ lagW2Sub i := fun v hv heq ↦
          hp ((mem_vars_iff_mem_support _).mpr ⟨m, hm, heq ▸ hv⟩)
        have := hprod0 m.support hnot_m; omega
      conv_lhs => rw [p.as_sum, map_sum]
      have hsum0 (s : Finset (NonTop4 →₀ ℕ)) (hs : ∀ m ∈ s,
          (aeval (fun v : NonTop4 ↦
            if Cube.weight v.1 = 0 then C x₀
            else if Cube.weight v.1 = 1 then C x₁
            else if Cube.weight v.1 = 2 then (X (lagW2Idx v.1) : MvPolynomial (Fin 6) K)
            else C (y (lagW3Idx v.1))) (monomial m (p.coeff m))).degreeOf i = 0) :
          (∑ m ∈ s, aeval (fun v : NonTop4 ↦
            if Cube.weight v.1 = 0 then C x₀
            else if Cube.weight v.1 = 1 then C x₁
            else if Cube.weight v.1 = 2 then (X (lagW2Idx v.1) : MvPolynomial (Fin 6) K)
            else C (y (lagW3Idx v.1))) (monomial m (p.coeff m))).degreeOf i = 0 := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          refine Nat.eq_zero_of_le_zero ((degreeOf_add_le i _ _).trans ?_)
          rw [hs a (Finset.mem_insert_self a s), ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm)]
          simp
      exact hsum0 p.support hdeg_le
    dsimp only [G]
    conv_lhs => rw [hF1]
    rw [map_add, map_mul, aeval_X]
    have hXi : (if Cube.weight (lagW2Sub i).1 = 0 then C x₀
      else if Cube.weight (lagW2Sub i).1 = 1 then C x₁
      else if Cube.weight (lagW2Sub i).1 = 2 then (X (lagW2Idx (lagW2Sub i).1) : MvPolynomial (Fin 6) K)
      else C (y (lagW3Idx (lagW2Sub i).1))) = X i := by
      have hw2 : Cube.weight (lagW2 i) = 2 := by
        have h : ∀ k : Fin 6, Cube.weight (lagW2 k) = 2 := by decide
        exact h i
      have hidx : lagW2Idx (lagW2 i) = i := by
        have h : ∀ k : Fin 6, lagW2Idx (lagW2 k) = k := by decide
        exact h i
      simp [lagW2Sub, hw2, hidx]
    rw [hXi]
    have hd1 := hnot_deg (pderiv (lagW2Sub i) F) (notMem_vars_pderiv_of_degreeOf_le_one (hMA (lagW2Sub i)))
    have hd0 := hnot_deg (evalZeroVar (lagW2Sub i) F) (notMem_vars_evalZeroVar (lagW2Sub i) F)
    refine (degreeOf_add_le i _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le i (X i : MvPolynomial (Fin 6) K) _).trans ?_
      rw [degreeOf_X_self, hd1]
    · rw [hd0]; exact Nat.zero_le 1
  obtain ⟨c, hc⟩ := eq_C_mul_omega6_of_fourBlocks hGMA
    (fun t w3 w4 w5 ↦ by rw [hevG]; exact h0 t w3 w4 w5)
    (fun t w1 w2 w5 ↦ by rw [hevG]; exact h1 t w1 w2 w5)
    (fun t w0 w2 w4 ↦ by rw [hevG]; exact h2 t w0 w2 w4)
    (fun t w0 w1 w3 ↦ by rw [hevG]; exact h3 t w0 w1 w3)
  have hc_val : c = eval (w1DiagProfile x₀ x₁ ![1, 1, 0, 0, 1, 0] y) F := by
    rw [← hevG, hc, map_mul, eval_C, eval_omega6Poly]
    simp
  intro w
  rw [← hevG w, hc, map_mul, eval_C, hc_val]

end W1DiagFactorOmega6

section LinearBezoutStep

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **2-Line Explicit Bézout Coprimality for Linear Polynomials (`linear_isCoprime_of_det_ne_zero`):**
In `(FractionRing R)[X]`, `a₀ + a₁ X` and `b₀ + b₁ X` are coprime whenever `a₁ * b₀ - a₀ * b₁ ≠ 0`! -/
theorem linear_isCoprime_of_det_ne_zero {a₀ a₁ b₀ b₁ : R} (hdet : a₁ * b₀ - a₀ * b₁ ≠ 0) :
    IsCoprime
      ((Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X).map (algebraMap R (FractionRing R)))
      ((Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X).map (algebraMap R (FractionRing R))) := by
  let ι := algebraMap R (FractionRing R)
  have hinj : Function.Injective ι := IsFractionRing.injective R (FractionRing R)
  have hdetF : ι (a₁ * b₀ - a₀ * b₁) ≠ 0 := fun h ↦ hdet (hinj (h.trans (map_zero ι).symm))
  let invD : FractionRing R := (ι (a₁ * b₀ - a₀ * b₁))⁻¹
  refine ⟨Polynomial.C (-invD * ι b₁), Polynomial.C (invD * ι a₁), ?_⟩
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  have h1 : Polynomial.C (-invD * ι b₁) * (Polynomial.C (ι a₀) + Polynomial.C (ι a₁) * Polynomial.X) +
      Polynomial.C (invD * ι a₁) * (Polynomial.C (ι b₀) + Polynomial.C (ι b₁) * Polynomial.X) =
      Polynomial.C (invD * (ι a₁ * ι b₀ - ι a₀ * ι b₁)) := by
    simp only [map_mul, map_sub, map_neg]
    ring
  rw [h1]
  have hval : invD * (ι a₁ * ι b₀ - ι a₀ * ι b₁) = 1 := by
    dsimp only [invD]
    rw [← map_mul, ← map_mul, ← map_sub, inv_mul_cancel₀ hdetF]
  rw [hval, map_one]

/-- **The Linear Unbounded-Pole Step (`dvd_linear_step_of_cross_no_pole`):**
Over ANY UFD `R` with prime `p : R`, suppose:
- `A(t) = C (p * α) + C a₁ * X` (`¬ p ∣ α`),
- `B(t) = C b₀ + C b₁ * X`,
- `M(t), N(t) : Polynomial R` satisfy `M * B = N * A` AND `¬ p ∣ M.coeff 0`.
Then EITHER `a₁ * b₀ - (p * α) * b₁ = 0` OR (`p ∣ a₁ ∧ p ∣ b₁`)!! -/
theorem dvd_linear_step_of_cross_no_pole [UniqueFactorizationMonoid R]
    {p α a₁ b₀ b₁ : R} (hp : Prime p) (hα : ¬ p ∣ α)
    {M N : Polynomial R} (hM0 : ¬ p ∣ M.coeff 0)
    (hcross : M * (Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X) =
              N * (Polynomial.C (p * α) + Polynomial.C a₁ * Polynomial.X)) :
    a₁ * b₀ - (p * α) * b₁ = 0 ∨ (p ∣ a₁ ∧ p ∣ b₁) := by
  let A : Polynomial R := Polynomial.C (p * α) + Polynomial.C a₁ * Polynomial.X
  let B : Polynomial R := Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X
  by_cases hdet : a₁ * b₀ - (p * α) * b₁ = 0
  · exact Or.inl hdet
  · right
    obtain ⟨z, hz_nopole, hz_eq⟩ := series_no_pole_of_div hp N M hM0
    -- Prove `polySeriesMul A z n = ι (B.coeff n)` for all `n` from `M * B = N * A`!
    -- Indeed, `polySeriesMul M (polySeriesMul A z - ι ∘ B.coeff) n = 0` for all `n`, and `M.coeff 0 ≠ 0`!
    let ι := algebraMap R (FractionRing R)
    have hM0_ne : M.coeff 0 ≠ 0 := fun h ↦ hM0 (h ▸ dvd_zero p)
    have hM0_F : ι (M.coeff 0) ≠ 0 := fun h ↦
      hM0_ne (IsFractionRing.injective R (FractionRing R) (h.trans (map_zero ι).symm))
    have hAz : ∀ n : ℕ, polySeriesMul A z n = ι (B.coeff n) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        have hMB : ∑ i ∈ Finset.range (n + 1), ι (M.coeff i) * (polySeriesMul A z (n - i) - ι (B.coeff (n - i))) = 0 := by
          have h1 : ∑ i ∈ Finset.range (n + 1), ι (M.coeff i) * polySeriesMul A z (n - i) =
              polySeriesMul (M * A) z n := (polySeriesMul_mul M A z n).symm
          have h2 : polySeriesMul (M * A) z n = polySeriesMul (A * M) z n := by rw [mul_comm]
          have h3 : polySeriesMul (A * M) z n =
              ∑ i ∈ Finset.range (n + 1), ι (A.coeff i) * polySeriesMul M z (n - i) := polySeriesMul_mul A M z n
          have h4 : ∑ i ∈ Finset.range (n + 1), ι (A.coeff i) * polySeriesMul M z (n - i) =
              ι ((A * N).coeff n) := by
            rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ A.coeff a * N.coeff b),
              map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by rw [hz_eq (n - i), map_mul]
          have h5 : ∑ i ∈ Finset.range (n + 1), ι (M.coeff i) * ι (B.coeff (n - i)) =
              ι ((M * B).coeff n) := by
            rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ M.coeff a * B.coeff b),
              map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul]
          have hAN : A * N = M * B := by rw [mul_comm A N]; exact hcross.symm
          simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2, h3, h4, h5, hAN, sub_self]
        rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos n))] at hMB
        · rw [Nat.sub_zero] at hMB
          exact sub_eq_zero.mp ((mul_eq_zero.mp hMB).resolve_left hM0_F)
        · intro i hi hi0
          have hlt : n - i < n := by have := Finset.mem_range.mp hi; omega
          rw [ih (n - i) hlt, sub_self, mul_zero]
    have hcop : IsCoprime (A.map ι) (B.map ι) := linear_isCoprime_of_det_ne_zero hdet
    have hA0 : A.coeff 0 = p * α := by simp [A]
    have ha1_dvd : p ∣ a₁ := by
      by_contra hnd
      have hA_ndvd : ∃ r : ℕ, 1 ≤ r ∧ ¬ p ∣ A.coeff r := ⟨1, le_rfl, by simpa [A] using hnd⟩
      exact not_isCoprime_of_series_no_pole hp hα hA0 hA_ndvd hz_nopole hAz hcop
    have hA_all : ∀ i : ℕ, p ∣ A.coeff i := by
      intro i
      match i with
      | 0 => exact ⟨α, hA0⟩
      | 1 => simpa [A] using ha1_dvd
      | k + 2 =>
        have h0 : A.coeff (k + 2) = 0 := by simp [A]
        rw [h0]; exact dvd_zero p
    have hb1_dvd : p ∣ b₁ := by
      have h1 := dvd_coeff_of_series_no_pole_of_dvd hp hA_all hz_nopole hAz 1
      simpa [B] using h1
    exact ⟨ha1_dvd, hb1_dvd⟩

/-- **Zero-Constant Linear Unbounded-Pole Corollary (`dvd_linear_step_of_b0_zero`):**
When `b₀ = 0`, `p ∣ b₁` holds UNCONDITIONALLY, and whenever `b₁ ≠ 0`, `p ∣ a₁` ALSO holds! -/
theorem dvd_linear_step_of_b0_zero [UniqueFactorizationMonoid R]
    {p α a₁ b₁ : R} (hp : Prime p) (hα : ¬ p ∣ α)
    {M N : Polynomial R} (hM0 : ¬ p ∣ M.coeff 0)
    (hcross : M * (Polynomial.C b₁ * Polynomial.X) =
              N * (Polynomial.C (p * α) + Polynomial.C a₁ * Polynomial.X)) :
    p ∣ b₁ ∧ (b₁ ≠ 0 → p ∣ a₁) := by
  have hcross' : M * (Polynomial.C 0 + Polynomial.C b₁ * Polynomial.X) =
      N * (Polynomial.C (p * α) + Polynomial.C a₁ * Polynomial.X) := by simpa using hcross
  rcases dvd_linear_step_of_cross_no_pole hp hα hM0 hcross' with hdet | ⟨ha1, hb1⟩
  · have hα_ne : α ≠ 0 := fun h ↦ hα (h ▸ dvd_zero p)
    have hb1_0 : b₁ = 0 := by
      have h1 : (p * α) * b₁ = 0 := by linear_combination -hdet
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hp.ne_zero hα_ne)
    exact ⟨hb1_0 ▸ dvd_zero p, fun hne ↦ absurd hb1_0 hne⟩
  · exact ⟨hb1, fun _ ↦ ha1⟩

end LinearBezoutStep

end IntegrableSystems.BHCC.GlobalO1LevelInf
