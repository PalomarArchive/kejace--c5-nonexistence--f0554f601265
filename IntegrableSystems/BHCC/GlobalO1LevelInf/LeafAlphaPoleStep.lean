module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafAlphaBezout
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Pure-Kernel 4-Direction Bézout Pole Engine & Individual `Ω₆`-Nondivisibility (`d ≤ 16`)

This module proves three foundational pure-kernel theorems over ANY infinite field `K` (arbitrary
characteristic, arbitrary degree `d ≤ 16`) for Leaf `(α)`:

1. **`not_omega6W2_dvd_topBSub` & `not_omega6W2_dvd_topASub`:**
   For EVERY `AllDegCandidate P` (not even needing `layerPoly P = 0`!), the irreducible cubic
   `omega6W2` divides NEITHER `topBSub P` NOR `topASub P` individually!
2. **`isCoprime_evalPoly4_lowerAB`:**
   For EVERY `AllDegCandidate P` and EVERY `j₀ : Fin 5` with nonzero `t = 0` leading coefficient,
   under the 4-direction `W₁`-perturbation `W₁(lower j₀) ↦ x₁ + t · v`, the polynomials
   `A_{j₀}(t), B_{j₀}(t) ∈ R[t]` are coprime in `(FractionRing R)[t]`
   (via Gauss's Lemma + scaling `φ_λ` + `coprime_topABSub`).
3. **`omega6_dvd_M0_of_leafAlpha`:**
   For EVERY `AllDegCandidate P` in Leaf `(α)` (`VanishFourS1Blocks`, `w1DiagAlpha P ≠ 0`) and
   EVERY `j₀ ≠ i` in `Fin 5`, `BezoutPole.not_isCoprime_of_series_no_pole` forces
   `rename (lowerInitSub j₀) omega6W2` to divide `aeval (w1DiagLowerSub j₀) (leafAlphaBezoutMPair P j₀ i)`!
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

section IndividualOmega6NonDvd

variable {K : Type*} [Field K]

/-- Parameterized rank-1 substitution on `InitialVertex 4` setting the 3 weight-2 vertices
`lagW2Sub 3, 4, 5` of `lower 0` to `t + s0⁻¹^2 * (w_a - t) * (w_b - t)` (where `w_0, w_1, w_2` are
`lagW2Sub 0, 1, 2` of `lower 0`), keeping all other 23 vertices of `InitialVertex 4` free. -/
noncomputable def rank1Slice0_ts (t s0 : K) (w : InitialVertex 4) : MvPolynomial (InitialVertex 4) K :=
  if w = lowerInitSub 0 (lagW2Sub 3) then
    C t + C (s0⁻¹ ^ 2) * (X (lowerInitSub 0 (lagW2Sub 0)) - C t) * (X (lowerInitSub 0 (lagW2Sub 1)) - C t)
  else if w = lowerInitSub 0 (lagW2Sub 4) then
    C t + C (s0⁻¹ ^ 2) * (X (lowerInitSub 0 (lagW2Sub 0)) - C t) * (X (lowerInitSub 0 (lagW2Sub 2)) - C t)
  else if w = lowerInitSub 0 (lagW2Sub 5) then
    C t + C (s0⁻¹ ^ 2) * (X (lowerInitSub 0 (lagW2Sub 1)) - C t) * (X (lowerInitSub 0 (lagW2Sub 2)) - C t)
  else X w

private theorem eval_rank1Slice0_ts_omega6 (t s0 : K) (hs0 : s0 ≠ 0) (a : InitialData 4 K) :
    eval (fun s : Fin 6 ↦ eval a (rank1Slice0_ts t s0 (lowerInitSub 0 (lagW2Sub s)))) omega6Poly = 0 := by
  let a0 := a (lowerInitSub 0 (lagW2Sub 0))
  let a1 := a (lowerInitSub 0 (lagW2Sub 1))
  let a2 := a (lowerInitSub 0 (lagW2Sub 2))
  let s : Fin 4 → K := ![s0, (a0 - t) / s0, (a1 - t) / s0, (a2 - t) / s0]
  have hfn : (fun k : Fin 6 ↦ eval a (rank1Slice0_ts t s0 (lowerInitSub 0 (lagW2Sub k)))) =
      ![t + s 0 * s 1, t + s 0 * s 2, t + s 0 * s 3,
        t + s 1 * s 2, t + s 1 * s 3, t + s 2 * s 3] := by
    funext k
    have hinj : Function.Injective (fun r : Fin 6 ↦ lowerInitSub 0 (lagW2Sub r)) :=
      (lowerInitSub_injective 0).comp lagW2Sub_injective
    fin_cases k <;> simp [rank1Slice0_ts, hinj.eq_iff, s, a0, a1, a2] <;> field_simp [hs0] <;> ring
  rw [hfn]
  exact eval_omega6Poly_rank1 t s

private theorem lowerInitSub_ne_rank1_of_j1 (v : NonTop4) :
    lowerInitSub 1 v ≠ lowerInitSub 0 (lagW2Sub 3) ∧
    lowerInitSub 1 v ≠ lowerInitSub 0 (lagW2Sub 4) ∧
    lowerInitSub 1 v ≠ lowerInitSub 0 (lagW2Sub 5) := by
  revert v; decide

private theorem upper0_ne_rank1 (v : NonTop4) (hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4) :
    (⟨Fin.insertNth (0 : Fin 5) true v.1, hv⟩ : InitialVertex 4) ≠ lowerInitSub 0 (lagW2Sub 3) ∧
    (⟨Fin.insertNth (0 : Fin 5) true v.1, hv⟩ : InitialVertex 4) ≠ lowerInitSub 0 (lagW2Sub 4) ∧
    (⟨Fin.insertNth (0 : Fin 5) true v.1, hv⟩ : InitialVertex 4) ≠ lowerInitSub 0 (lagW2Sub 5) := by
  revert v hv; decide

private theorem edgeY5_ne_rank1 {j i : Fin 5} (hji : j ≠ i) :
    edgeY5 j i hji ≠ lowerInitSub 0 (lagW2Sub 3) ∧
    edgeY5 j i hji ≠ lowerInitSub 0 (lagW2Sub 4) ∧
    edgeY5 j i hji ≠ lowerInitSub 0 (lagW2Sub 5) := by
  revert j i hji; decide

private theorem rank1_in_lower2_spec :
    lowerInitSub 0 (lagW2Sub 0) = lowerInitSub 2 (lagW2Sub 0) ∧
    lowerInitSub 0 (lagW2Sub 3) = lowerInitSub 2 (lagW2Sub 1) ∧
    lowerInitSub 0 (lagW2Sub 4) = lowerInitSub 2 (lagW2Sub 2) ∧
    (∀ v : NonTop4, lowerInitSub 2 v ≠ lowerInitSub 0 (lagW2Sub 1) ∧
      lowerInitSub 2 v ≠ lowerInitSub 0 (lagW2Sub 2) ∧
      lowerInitSub 2 v ≠ lowerInitSub 0 (lagW2Sub 5)) := by
  decide

private theorem rank1_in_lower3_spec :
    lowerInitSub 0 (lagW2Sub 1) = lowerInitSub 3 (lagW2Sub 0) ∧
    lowerInitSub 0 (lagW2Sub 3) = lowerInitSub 3 (lagW2Sub 1) ∧
    lowerInitSub 0 (lagW2Sub 5) = lowerInitSub 3 (lagW2Sub 2) ∧
    (∀ v : NonTop4, lowerInitSub 3 v ≠ lowerInitSub 0 (lagW2Sub 0) ∧
      lowerInitSub 3 v ≠ lowerInitSub 0 (lagW2Sub 2) ∧
      lowerInitSub 3 v ≠ lowerInitSub 0 (lagW2Sub 4)) := by
  decide

private theorem rank1_in_lower4_spec :
    lowerInitSub 0 (lagW2Sub 2) = lowerInitSub 4 (lagW2Sub 0) ∧
    lowerInitSub 0 (lagW2Sub 4) = lowerInitSub 4 (lagW2Sub 1) ∧
    lowerInitSub 0 (lagW2Sub 5) = lowerInitSub 4 (lagW2Sub 2) ∧
    (∀ v : NonTop4, lowerInitSub 4 v ≠ lowerInitSub 0 (lagW2Sub 0) ∧
      lowerInitSub 4 v ≠ lowerInitSub 0 (lagW2Sub 1) ∧
      lowerInitSub 4 v ≠ lowerInitSub 0 (lagW2Sub 3)) := by
  decide

private theorem X_sub_C_ne_zero {σ : Type*} (v : σ) (t : K) :
    (X v - C t : MvPolynomial σ K) ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun _ : σ ↦ t + 1)) h0
  simp at hev

/-- For `j ∈ {1, 2, 3, 4}` and ANY `t : K`, `s0 ≠ 0`, `rank1Slice0_ts t s0` is dominant onto
`lower j`: any nonzero polynomial on `NonTop4` stays nonzero under `aeval (rank1Slice0_ts t s0) ∘ rename (lowerInitSub j)`! -/
theorem aeval_rank1Slice0_ts_lower_ne_zero [Infinite K] (t s0 : K) (hs0 : s0 ≠ 0)
    {j : Fin 5} (hj : j ≠ 0) {F : MvPolynomial NonTop4 K} (hF : F ≠ 0) :
    aeval (rank1Slice0_ts t s0) (rename (lowerInitSub j) F) ≠ 0 := by
  intro h0
  have hev (a : InitialData 4 K) :
      eval (fun v : NonTop4 ↦ eval a (rank1Slice0_ts t s0 (lowerInitSub j v))) F = 0 := by
    have h1 := congrArg (MvPolynomial.eval a) h0
    rw [map_zero, eval_aeval_eq, eval_rename] at h1
    exact h1
  fin_cases j
  · exact absurd rfl hj
  · -- `j = 1`: `rank1Slice0_ts` is the identity on `lower 1`!
    dsimp only at hev
    apply hF
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun f _ ↦ ?_
    let a : InitialData 4 K := fun w ↦
      if hm : ∃ v : NonTop4, lowerInitSub 1 v = w then f hm.choose else 0
    have h1 := hev a
    have hfn : (fun v : NonTop4 ↦ eval a (rank1Slice0_ts t s0 (lowerInitSub 1 v))) = f := by
      funext v
      have hne := lowerInitSub_ne_rank1_of_j1 v
      simp only [rank1Slice0_ts, hne.1, hne.2.1, hne.2.2, ↓reduceIte, eval_X, a]
      have hex : ∃ u : NonTop4, lowerInitSub 1 u = lowerInitSub 1 v := ⟨v, rfl⟩
      simp only [hex, ↓reduceDIte]
      rw [lowerInitSub_injective 1 hex.choose_spec]
    exact (congrArg (fun g ↦ eval g F) hfn).symm.trans h1
  · -- `j = 2`: hits every `f` with `f (lagW2Sub 0) - t ≠ 0`!
    dsimp only at hev
    apply hF
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (X_sub_C_ne_zero (lagW2Sub 0) t) fun f hf0 ↦ ?_
    rw [map_sub, eval_X, eval_C] at hf0
    let a : InitialData 4 K := fun w ↦
      if w = lowerInitSub 0 (lagW2Sub 1) then t + (f (lagW2Sub 1) - t) * s0 ^ 2 / (f (lagW2Sub 0) - t)
      else if w = lowerInitSub 0 (lagW2Sub 2) then t + (f (lagW2Sub 2) - t) * s0 ^ 2 / (f (lagW2Sub 0) - t)
      else if hm : ∃ v : NonTop4, lowerInitSub 2 v = w then f hm.choose else 0
    have h1 := hev a
    have hfn : (fun v : NonTop4 ↦ eval a (rank1Slice0_ts t s0 (lowerInitSub 2 v))) = f := by
      funext v
      obtain ⟨r0, r3, r4, rne⟩ := rank1_in_lower2_spec
      have ha0 : a (lowerInitSub 0 (lagW2Sub 0)) = f (lagW2Sub 0) := by
        have hn1 : lowerInitSub 0 (lagW2Sub 0) ≠ lowerInitSub 0 (lagW2Sub 1) := by decide
        have hn2 : lowerInitSub 0 (lagW2Sub 0) ≠ lowerInitSub 0 (lagW2Sub 2) := by decide
        have hex : ∃ u : NonTop4, lowerInitSub 2 u = lowerInitSub 0 (lagW2Sub 0) := ⟨lagW2Sub 0, r0.symm⟩
        simp only [a, hn1, hn2, ↓reduceIte, hex, ↓reduceDIte]
        rw [lowerInitSub_injective 2 (hex.choose_spec.trans r0)]
      have ha1 : a (lowerInitSub 0 (lagW2Sub 1)) = t + (f (lagW2Sub 1) - t) * s0 ^ 2 / (f (lagW2Sub 0) - t) := by
        simp [a]
      have ha2 : a (lowerInitSub 0 (lagW2Sub 2)) = t + (f (lagW2Sub 2) - t) * s0 ^ 2 / (f (lagW2Sub 0) - t) := by
        have hn : lowerInitSub 0 (lagW2Sub 2) ≠ lowerInitSub 0 (lagW2Sub 1) := by decide
        simp [a, hn]
      by_cases hv1 : v = lagW2Sub 1
      · subst hv1; rw [← r3]
        simp only [rank1Slice0_ts, ↓reduceIte, map_add, map_mul, map_sub, eval_C, eval_X, ha0, ha1]
        field_simp [hs0, hf0]; ring
      · by_cases hv2 : v = lagW2Sub 2
        · subst hv2; rw [← r4]
          have hn34 : lowerInitSub 0 (lagW2Sub 4) ≠ lowerInitSub 0 (lagW2Sub 3) := by decide
          simp only [rank1Slice0_ts, hn34, ↓reduceIte, map_add, map_mul, map_sub, eval_C, eval_X, ha0, ha2]
          field_simp [hs0, hf0]; ring
        · have hn3 : lowerInitSub 2 v ≠ lowerInitSub 0 (lagW2Sub 3) := fun heq ↦
            hv1 (lowerInitSub_injective 2 (heq.trans r3))
          have hn4 : lowerInitSub 2 v ≠ lowerInitSub 0 (lagW2Sub 4) := fun heq ↦
            hv2 (lowerInitSub_injective 2 (heq.trans r4))
          have hn5 : lowerInitSub 2 v ≠ lowerInitSub 0 (lagW2Sub 5) := (rne v).2.2
          simp only [rank1Slice0_ts, hn3, hn4, hn5, ↓reduceIte, eval_X, a, (rne v).1, (rne v).2.1]
          have hex : ∃ u : NonTop4, lowerInitSub 2 u = lowerInitSub 2 v := ⟨v, rfl⟩
          simp only [hex, ↓reduceDIte]
          rw [lowerInitSub_injective 2 hex.choose_spec]
    exact (congrArg (fun g ↦ eval g F) hfn).symm.trans h1
  · -- `j = 3`: hits every `f` with `f (lagW2Sub 0) - t ≠ 0`!
    dsimp only at hev
    apply hF
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (X_sub_C_ne_zero (lagW2Sub 0) t) fun f hf0 ↦ ?_
    rw [map_sub, eval_X, eval_C] at hf0
    let a : InitialData 4 K := fun w ↦
      if w = lowerInitSub 0 (lagW2Sub 0) then t + (f (lagW2Sub 1) - t) * s0 ^ 2 / (f (lagW2Sub 0) - t)
      else if w = lowerInitSub 0 (lagW2Sub 2) then t + (f (lagW2Sub 2) - t) * s0 ^ 2 / (f (lagW2Sub 0) - t)
      else if hm : ∃ v : NonTop4, lowerInitSub 3 v = w then f hm.choose else 0
    have h1 := hev a
    have hfn : (fun v : NonTop4 ↦ eval a (rank1Slice0_ts t s0 (lowerInitSub 3 v))) = f := by
      funext v
      obtain ⟨r1, r3, r5, rne⟩ := rank1_in_lower3_spec
      have ha1 : a (lowerInitSub 0 (lagW2Sub 1)) = f (lagW2Sub 0) := by
        have hn0 : lowerInitSub 0 (lagW2Sub 1) ≠ lowerInitSub 0 (lagW2Sub 0) := by decide
        have hn2 : lowerInitSub 0 (lagW2Sub 1) ≠ lowerInitSub 0 (lagW2Sub 2) := by decide
        have hex : ∃ u : NonTop4, lowerInitSub 3 u = lowerInitSub 0 (lagW2Sub 1) := ⟨lagW2Sub 0, r1.symm⟩
        simp only [a, hn0, hn2, ↓reduceIte, hex, ↓reduceDIte]
        rw [lowerInitSub_injective 3 (hex.choose_spec.trans r1)]
      have ha0 : a (lowerInitSub 0 (lagW2Sub 0)) = t + (f (lagW2Sub 1) - t) * s0 ^ 2 / (f (lagW2Sub 0) - t) := by
        simp [a]
      have ha2 : a (lowerInitSub 0 (lagW2Sub 2)) = t + (f (lagW2Sub 2) - t) * s0 ^ 2 / (f (lagW2Sub 0) - t) := by
        have hn : lowerInitSub 0 (lagW2Sub 2) ≠ lowerInitSub 0 (lagW2Sub 0) := by decide
        simp [a, hn]
      by_cases hv1 : v = lagW2Sub 1
      · subst hv1; rw [← r3]
        simp only [rank1Slice0_ts, ↓reduceIte, map_add, map_mul, map_sub, eval_C, eval_X, ha0, ha1]
        field_simp [hs0, hf0]; ring
      · by_cases hv2 : v = lagW2Sub 2
        · subst hv2; rw [← r5]
          have hn53 : lowerInitSub 0 (lagW2Sub 5) ≠ lowerInitSub 0 (lagW2Sub 3) := by decide
          have hn54 : lowerInitSub 0 (lagW2Sub 5) ≠ lowerInitSub 0 (lagW2Sub 4) := by decide
          simp only [rank1Slice0_ts, hn53, hn54, ↓reduceIte, map_add, map_mul, map_sub, eval_C, eval_X, ha1, ha2]
          field_simp [hs0, hf0]; ring
        · have hn3 : lowerInitSub 3 v ≠ lowerInitSub 0 (lagW2Sub 3) := fun heq ↦
            hv1 (lowerInitSub_injective 3 (heq.trans r3))
          have hn4 : lowerInitSub 3 v ≠ lowerInitSub 0 (lagW2Sub 4) := (rne v).2.2
          have hn5 : lowerInitSub 3 v ≠ lowerInitSub 0 (lagW2Sub 5) := fun heq ↦
            hv2 (lowerInitSub_injective 3 (heq.trans r5))
          simp only [rank1Slice0_ts, hn3, hn4, hn5, ↓reduceIte, eval_X, a, (rne v).1, (rne v).2.1]
          have hex : ∃ u : NonTop4, lowerInitSub 3 u = lowerInitSub 3 v := ⟨v, rfl⟩
          simp only [hex, ↓reduceDIte]
          rw [lowerInitSub_injective 3 hex.choose_spec]
    exact (congrArg (fun g ↦ eval g F) hfn).symm.trans h1
  · -- `j = 4`: hits every `f` with `f (lagW2Sub 0) - t ≠ 0`!
    dsimp only at hev
    apply hF
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (X_sub_C_ne_zero (lagW2Sub 0) t) fun f hf0 ↦ ?_
    rw [map_sub, eval_X, eval_C] at hf0
    let a : InitialData 4 K := fun w ↦
      if w = lowerInitSub 0 (lagW2Sub 0) then t + (f (lagW2Sub 1) - t) * s0 ^ 2 / (f (lagW2Sub 0) - t)
      else if w = lowerInitSub 0 (lagW2Sub 1) then t + (f (lagW2Sub 2) - t) * s0 ^ 2 / (f (lagW2Sub 0) - t)
      else if hm : ∃ v : NonTop4, lowerInitSub 4 v = w then f hm.choose else 0
    have h1 := hev a
    have hfn : (fun v : NonTop4 ↦ eval a (rank1Slice0_ts t s0 (lowerInitSub 4 v))) = f := by
      funext v
      obtain ⟨r2, r4, r5, rne⟩ := rank1_in_lower4_spec
      have ha2 : a (lowerInitSub 0 (lagW2Sub 2)) = f (lagW2Sub 0) := by
        have hn0 : lowerInitSub 0 (lagW2Sub 2) ≠ lowerInitSub 0 (lagW2Sub 0) := by decide
        have hn1 : lowerInitSub 0 (lagW2Sub 2) ≠ lowerInitSub 0 (lagW2Sub 1) := by decide
        have hex : ∃ u : NonTop4, lowerInitSub 4 u = lowerInitSub 0 (lagW2Sub 2) := ⟨lagW2Sub 0, r2.symm⟩
        simp only [a, hn0, hn1, ↓reduceIte, hex, ↓reduceDIte]
        rw [lowerInitSub_injective 4 (hex.choose_spec.trans r2)]
      have ha0 : a (lowerInitSub 0 (lagW2Sub 0)) = t + (f (lagW2Sub 1) - t) * s0 ^ 2 / (f (lagW2Sub 0) - t) := by
        simp [a]
      have ha1 : a (lowerInitSub 0 (lagW2Sub 1)) = t + (f (lagW2Sub 2) - t) * s0 ^ 2 / (f (lagW2Sub 0) - t) := by
        have hn : lowerInitSub 0 (lagW2Sub 1) ≠ lowerInitSub 0 (lagW2Sub 0) := by decide
        simp [a, hn]
      by_cases hv1 : v = lagW2Sub 1
      · subst hv1; rw [← r4]
        have hn43 : lowerInitSub 0 (lagW2Sub 4) ≠ lowerInitSub 0 (lagW2Sub 3) := by decide
        simp only [rank1Slice0_ts, hn43, ↓reduceIte, map_add, map_mul, map_sub, eval_C, eval_X, ha0, ha2]
        field_simp [hs0, hf0]; ring
      · by_cases hv2 : v = lagW2Sub 2
        · subst hv2; rw [← r5]
          have hn53 : lowerInitSub 0 (lagW2Sub 5) ≠ lowerInitSub 0 (lagW2Sub 3) := by decide
          have hn54 : lowerInitSub 0 (lagW2Sub 5) ≠ lowerInitSub 0 (lagW2Sub 4) := by decide
          simp only [rank1Slice0_ts, hn53, hn54, ↓reduceIte, map_add, map_mul, map_sub, eval_C, eval_X, ha1, ha2]
          field_simp [hs0, hf0]; ring
        · have hn3 : lowerInitSub 4 v ≠ lowerInitSub 0 (lagW2Sub 3) := (rne v).2.2
          have hn4 : lowerInitSub 4 v ≠ lowerInitSub 0 (lagW2Sub 4) := fun heq ↦
            hv1 (lowerInitSub_injective 4 (heq.trans r4))
          have hn5 : lowerInitSub 4 v ≠ lowerInitSub 0 (lagW2Sub 5) := fun heq ↦
            hv2 (lowerInitSub_injective 4 (heq.trans r5))
          simp only [rank1Slice0_ts, hn3, hn4, hn5, ↓reduceIte, eval_X, a, (rne v).1, (rne v).2.1]
          have hex : ∃ u : NonTop4, lowerInitSub 4 u = lowerInitSub 4 v := ⟨v, rfl⟩
          simp only [hex, ↓reduceDIte]
          rw [lowerInitSub_injective 4 hex.choose_spec]
    exact (congrArg (fun g ↦ eval g F) hfn).symm.trans h1

private theorem upper1_rank1_w1_spec :
    (⟨Fin.insertNth (1 : Fin 5) true ![false, false, false, true], by decide⟩ : InitialVertex 4) =
      lowerInitSub 0 (lagW2Sub 3) ∧
    (⟨Fin.insertNth (1 : Fin 5) true ![false, false, true, false], by decide⟩ : InitialVertex 4) =
      lowerInitSub 0 (lagW2Sub 4) ∧
    (⟨Fin.insertNth (1 : Fin 5) true ![false, true, false, false], by decide⟩ : InitialVertex 4) =
      lowerInitSub 0 (lagW2Sub 5) ∧
    (∀ v : NonTop4, ∀ hv : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4,
      (⟨Fin.insertNth (1 : Fin 5) true v.1, hv⟩ : InitialVertex 4) ≠ lowerInitSub 0 (lagW2Sub 0) ∧
      (⟨Fin.insertNth (1 : Fin 5) true v.1, hv⟩ : InitialVertex 4) ≠ lowerInitSub 0 (lagW2Sub 1) ∧
      (⟨Fin.insertNth (1 : Fin 5) true v.1, hv⟩ : InitialVertex 4) ≠ lowerInitSub 0 (lagW2Sub 2)) := by
  decide

private theorem upper1_rank1_injective :
    ∀ u v : NonTop4, ∀ hu : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4,
      ∀ hv : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4,
      (⟨Fin.insertNth (1 : Fin 5) true u.1, hu⟩ : InitialVertex 4) =
        ⟨Fin.insertNth (1 : Fin 5) true v.1, hv⟩ → u = v := by
  decide

private theorem upper0_rank1_injective :
    ∀ u v : NonTop4, ∀ hu : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4,
      ∀ hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4,
      (⟨Fin.insertNth (0 : Fin 5) true u.1, hu⟩ : InitialVertex 4) =
        ⟨Fin.insertNth (0 : Fin 5) true v.1, hv⟩ → u = v := by
  decide

omit [Field K] in
private theorem exists_two_ne [Infinite K] (bad : K) :
    ∃ z0 z1 : K, z0 ≠ bad ∧ z1 ≠ bad ∧ z0 ≠ z1 := by
  have hinf : (Set.univ \ ({bad} : Set K)).Infinite := Set.infinite_univ.sdiff (Set.finite_singleton bad)
  obtain ⟨z0, hz0⟩ := hinf.nonempty
  have hinf2 : (Set.univ \ ({bad, z0} : Set K)).Infinite :=
    Set.infinite_univ.sdiff (Set.toFinite {bad, z0})
  obtain ⟨z1, hz1⟩ := hinf2.nonempty
  refine ⟨z0, z1, fun h ↦ hz0.2 (Set.mem_singleton_iff.mpr h),
    fun h ↦ hz1.2 (by simp [h]), fun h ↦ hz1.2 (by simp [h])⟩

private theorem vanish_of_eval_rank1_triple_ts [Infinite K] (t s0 : K) (hs0 : s0 ≠ 0)
    {G : MvPolynomial (Fin 3) K} (hMA : ∀ i : Fin 3, G.degreeOf i ≤ 1)
    (hvan : ∀ b0 b1 b2 : K,
      eval ![t + s0⁻¹ ^ 2 * b0 * b1, t + s0⁻¹ ^ 2 * b0 * b2, t + s0⁻¹ ^ 2 * b1 * b2] G = 0) :
    G = 0 := by
  set c : K := s0⁻¹ ^ 2
  let G' : MvPolynomial (Fin 3) K := aeval (fun i : Fin 3 ↦ C t + C c * X i) G
  have hG'_MA (i : Fin 3) : G'.degreeOf i ≤ 1 := by
    have hnot (R0 : MvPolynomial (Fin 3) K) (hr : i ∉ R0.vars) :
        (aeval (fun j : Fin 3 ↦ C t + C c * X j) R0).degreeOf i = 0 := by
      conv_lhs => rw [R0.as_sum, map_sum]
      have hsum0 (s : Finset (Fin 3 →₀ ℕ)) (hs : ∀ d ∈ s,
          (aeval (fun j : Fin 3 ↦ C t + C c * X j) (monomial d (R0.coeff d))).degreeOf i = 0) :
          (∑ d ∈ s, aeval (fun j : Fin 3 ↦ C t + C c * X j) (monomial d (R0.coeff d))).degreeOf i = 0 := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          refine Nat.eq_zero_of_le_zero ((degreeOf_add_le i _ _).trans ?_)
          rw [hs a (Finset.mem_insert_self a s), ih fun d hd ↦ hs d (Finset.mem_insert_of_mem hd)]
          simp
      refine hsum0 R0.support fun d hd ↦ ?_
      rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
      simp_rw [map_pow, aeval_X]
      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le i (C (R0.coeff d)) _).trans ?_)
      rw [degreeOf_C, zero_add]
      have hprod0 (s : Finset (Fin 3)) (hs : ∀ j ∈ s, j ≠ i) :
          (∏ j ∈ s, (C t + C c * (X j : MvPolynomial (Fin 3) K)) ^ d j).degreeOf i = 0 := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le i _ _).trans ?_)
          have ha0 : (C t + C c * (X a : MvPolynomial (Fin 3) K)).degreeOf i = 0 := by
            refine Nat.eq_zero_of_le_zero ((degreeOf_add_le i _ _).trans (max_le (by simp) ?_))
            refine (degreeOf_mul_le i _ _).trans ?_
            rw [degreeOf_C, MvPolynomial.degreeOf_X_of_ne (hs a (Finset.mem_insert_self a s)).symm]
          have hpow0 (k : ℕ) : ((C t + C c * (X a : MvPolynomial (Fin 3) K)) ^ k).degreeOf i = 0 := by
            induction k with
            | zero => simp
            | succ k ihk =>
              rw [pow_succ]
              refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le i _ _).trans ?_)
              rw [ihk, ha0]
          rw [hpow0 (d a), ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)]
      exact le_of_eq (hprod0 d.support fun j hj heq ↦ hr ((mem_vars_iff_mem_support _).mpr ⟨d, hd, heq ▸ hj⟩))
    dsimp only [G']
    conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hMA i)]
    rw [map_add, map_mul, aeval_X]
    have hd1 := hnot (pderiv i G) (notMem_vars_pderiv_of_degreeOf_le_one (hMA i))
    have hd0 := hnot (evalZeroVar i G) (notMem_vars_evalZeroVar i G)
    refine (degreeOf_add_le i _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le i _ _).trans ?_
      rw [hd1, add_zero]
      refine (degreeOf_add_le i _ _).trans (max_le (by simp) ?_)
      refine (degreeOf_mul_le i _ _).trans ?_
      rw [degreeOf_C, degreeOf_X_self, zero_add]
    · rw [hd0]; exact Nat.zero_le 1
  have hG'_zero : G' = 0 := vanish_of_eval_rank1_triple hG'_MA fun b0 b1 b2 ↦ by
    dsimp only [G']; rw [eval_aeval_eq]
    have hfn : (fun i : Fin 3 ↦ eval ![b0 * b1, b0 * b2, b1 * b2] (C t + C c * (X i : MvPolynomial (Fin 3) K))) =
        ![t + c * b0 * b1, t + c * b0 * b2, t + c * b1 * b2] := by
      funext i; fin_cases i <;> simp [mul_assoc]
    rw [hfn]; exact hvan b0 b1 b2
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial (Fin 3) K) ≠ 0) fun s _ ↦ ?_
  have hev := congrArg (MvPolynomial.eval (fun i : Fin 3 ↦ (s i - t) * s0 ^ 2)) hG'_zero
  rw [map_zero] at hev; dsimp only [G'] at hev; rw [eval_aeval_eq] at hev
  refine (congrArg (fun g ↦ MvPolynomial.eval g G) (funext fun i ↦ ?_)).symm.trans hev
  simp only [map_add, map_mul, eval_C, eval_X, c]
  calc t + s0⁻¹ ^ 2 * ((s i - t) * s0 ^ 2)
      = t + (s0⁻¹ * s0) ^ 2 * (s i - t) := by rw [mul_pow]; ring
    _ = s i := by rw [inv_mul_cancel₀ hs0, one_pow, one_mul, add_sub_cancel]

/-- Nonvanishing open locus on `rank1Slice0_ts t s0` used in `vanish_Q_of_cross_on_rank1_ts`. -/
private noncomputable def rank1GoodPoly (t s0 : K) (P : MvPolynomial (Vertex 4) K) :
    MvPolynomial (InitialVertex 4) K :=
  aeval (rank1Slice0_ts t s0) (rename (lowerInitSub 1) (wronskianSub P w3_0Sub)) *
  (∏ j ∈ ({2, 3, 4} : Finset (Fin 5)),
    aeval (rank1Slice0_ts t s0) (rename (lowerInitSub j) (wronskianSub P w3_0Sub))) *
  (∏ j ∈ ({2, 3, 4} : Finset (Fin 5)),
    aeval (rank1Slice0_ts t s0) (rename (lowerInitSub j) (wronskianSub P ⟨lagW3 1, lagW3_ne_top4V 1⟩))) *
  (∏ j ∈ ({1, 2, 3, 4} : Finset (Fin 5)),
    aeval (rank1Slice0_ts t s0) (lowerA4 (polyFn P) j))

private theorem rank1GoodPoly_ne_zero [Infinite K] (t s0 : K) (hs0 : s0 ≠ 0)
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    rank1GoodPoly t s0 P ≠ 0 := by
  have hA_ne : topASub P ≠ 0 := fun h0 ↦
    wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine w3_0Sub (by simp [wronskianSub, h0])
  dsimp only [rank1GoodPoly]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
  · exact aeval_rank1Slice0_ts_lower_ne_zero t s0 hs0 (by decide)
      (wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _)
  · refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hj0 : j ≠ 0 := by fin_cases j <;> simp at hj ⊢
    exact aeval_rank1Slice0_ts_lower_ne_zero t s0 hs0 hj0
      (wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _)
  · refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hj0 : j ≠ 0 := by fin_cases j <;> simp at hj ⊢
    exact aeval_rank1Slice0_ts_lower_ne_zero t s0 hs0 hj0
      (wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _)
  · refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hj0 : j ≠ 0 := by fin_cases j <;> simp at hj ⊢
    rw [lowerA4_eq_rename_topASub h.multiAffine j]
    exact aeval_rank1Slice0_ts_lower_ne_zero t s0 hs0 hj0 hA_ne

/-- Cleared polynomial for `wronskianSub P w3_0Sub` on `upper 0`. -/
private noncomputable def clearedW0Upper0 (P : MvPolynomial (Vertex 4) K) :
    MvPolynomial (InitialVertex 4) K :=
  let W0 := wronskianSub P w3_0Sub
  let D := W0.totalDegree
  ∑ m ∈ W0.support, C (W0.coeff m) *
    ((-lowerB4 (polyFn P) 2) ^ (m ⟨lagW3 1, lagW3_ne_top4V 1⟩) *
      (lowerA4 (polyFn P) 2) ^ (D - m ⟨lagW3 1, lagW3_ne_top4V 1⟩)) *
    ((-lowerB4 (polyFn P) 3) ^ (m ⟨lagW3 2, lagW3_ne_top4V 2⟩) *
      (lowerA4 (polyFn P) 3) ^ (D - m ⟨lagW3 2, lagW3_ne_top4V 2⟩)) *
    ((-lowerB4 (polyFn P) 4) ^ (m ⟨lagW3 3, lagW3_ne_top4V 3⟩) *
      (lowerA4 (polyFn P) 4) ^ (D - m ⟨lagW3 3, lagW3_ne_top4V 3⟩)) *
    ∏ v ∈ (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3),
      if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then
        (X ⟨Fin.insertNth (0 : Fin 5) true v.1, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ (m v)
      else 1

private theorem w3_0Sub_notMem_wronskian [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    w3_0Sub ∉ (wronskianSub P w3_0Sub).vars := by
  have hA1 : (topASub P).degreeOf w3_0Sub ≤ 1 :=
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) w3_0Sub
  have hB1 : (topBSub P).degreeOf w3_0Sub ≤ 1 := degreeOf_restrictNonTop_le h.multiAffine w3_0Sub
  have hW_eq : wronskianSub P w3_0Sub = pderiv w3_0Sub (topASub P) * evalZeroVar w3_0Sub (topBSub P) -
      evalZeroVar w3_0Sub (topASub P) * pderiv w3_0Sub (topBSub P) := by
    rw [wronskianSub]
    conv_lhs => arg 1; arg 2; rw [eq_X_mul_pderiv_add_evalZeroVar hB1]
    conv_lhs => arg 2; arg 1; rw [eq_X_mul_pderiv_add_evalZeroVar hA1]
    ring
  rw [hW_eq]; intro hm
  rcases Finset.mem_union.mp (vars_sub_subset _ hm) with h1 | h2
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hb
    · exact notMem_vars_pderiv_of_degreeOf_le_one hA1 ha
    · exact notMem_vars_evalZeroVar w3_0Sub _ hb
  · rcases Finset.mem_union.mp (vars_mul _ _ h2) with ha | hb
    · exact notMem_vars_evalZeroVar w3_0Sub _ ha
    · exact notMem_vars_pderiv_of_degreeOf_le_one hB1 hb

private theorem eval_clearedW0Upper0 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (a : InitialData 4 K)
    (hA2 : eval a (lowerA4 (polyFn P) 2) ≠ 0)
    (hA3 : eval a (lowerA4 (polyFn P) 3) ≠ 0)
    (hA4 : eval a (lowerA4 (polyFn P) 4) ≠ 0) :
    eval a (clearedW0Upper0 P) = (eval a (lowerA4 (polyFn P) 2) * eval a (lowerA4 (polyFn P) 3) *
        eval a (lowerA4 (polyFn P) 4)) ^ (wronskianSub P w3_0Sub).totalDegree *
      eval (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then a ⟨_, hw⟩
        else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1))) /
              eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1))))
        (wronskianSub P w3_0Sub) := by
  let W0 := wronskianSub P w3_0Sub
  let D := W0.totalDegree
  have hW0_not0 := w3_0Sub_notMem_wronskian h
  let prof : NonTop4 → K := fun v ↦
    if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then a ⟨_, hw⟩
    else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1))) /
          eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1)))
  change eval a (clearedW0Upper0 P) = (eval a (lowerA4 (polyFn P) 2) * eval a (lowerA4 (polyFn P) 3) *
    eval a (lowerA4 (polyFn P) 4)) ^ D * eval prof W0
  dsimp only [clearedW0Upper0]
  rw [map_sum]
  conv_rhs => rw [W0.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le (v : NonTop4) : m v ≤ D := by
    by_cases hmv : m v = 0
    · omega
    · exact (Finset.single_le_sum (f := fun u ↦ m u) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hmv)).trans
        (Finset.le_sup (f := fun s : NonTop4 →₀ ℕ ↦ s.sum fun _ e ↦ e) hm)
  have hm0 : m w3_0Sub = 0 := by
    by_contra hne
    exact hW0_not0 ((mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩)
  have hpow_fac (b c_a : K) (hc : c_a ≠ 0) (e : ℕ) (he : e ≤ D) :
      (-b) ^ e * c_a ^ (D - e) = c_a ^ D * (-b / c_a) ^ e := by
    rw [div_pow]; field_simp [hc]; rw [mul_assoc, ← pow_add, Nat.sub_add_cancel he]
  have hprof_k (k : Fin 4) :
      prof ⟨lagW3 k, lagW3_ne_top4V k⟩ =
        -eval a (lowerB4 (polyFn P) ((0 : Fin 5).succAbove k)) /
          eval a (lowerA4 (polyFn P) ((0 : Fin 5).succAbove k)) := by
    dsimp only [prof]
    have hnot : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (lagW3 k)) < 4 := by
      have : ∀ k' : Fin 4, ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (lagW3 k')) < 4 := by decide
      exact this k
    have hmc : missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 k)) = (0 : Fin 5).succAbove k := by
      have : ∀ k' : Fin 4, missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 k')) = (0 : Fin 5).succAbove k' := by decide
      exact this k
    simp only [hnot, ↓reduceDIte, hmc]
  have hprod_eval : eval prof (monomial m (W0.coeff m)) =
      W0.coeff m *
        (prof ⟨lagW3 1, lagW3_ne_top4V 1⟩ ^ m ⟨lagW3 1, lagW3_ne_top4V 1⟩) *
        (prof ⟨lagW3 2, lagW3_ne_top4V 2⟩ ^ m ⟨lagW3 2, lagW3_ne_top4V 2⟩) *
        (prof ⟨lagW3 3, lagW3_ne_top4V 3⟩ ^ m ⟨lagW3 3, lagW3_ne_top4V 3⟩) *
        ∏ v ∈ (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3), (prof v) ^ (m v) := by
    rw [eval_monomial, Finsupp.prod]
    rw [Finset.prod_subset (Finset.subset_univ m.support) (fun v _ hv ↦ by
      rw [Finsupp.notMem_support_iff.mp hv, pow_zero])]
    have hpart : (Finset.univ : Finset NonTop4) =
        (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3) ∪
        {w3_0Sub, ⟨lagW3 1, lagW3_ne_top4V 1⟩, ⟨lagW3 2, lagW3_ne_top4V 2⟩, ⟨lagW3 3, lagW3_ne_top4V 3⟩} := by
      ext v; revert v; decide
    have hdisj : Disjoint (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3)
        {w3_0Sub, ⟨lagW3 1, lagW3_ne_top4V 1⟩, ⟨lagW3 2, lagW3_ne_top4V 2⟩, ⟨lagW3 3, lagW3_ne_top4V 3⟩} := by
      decide
    have h4 : (∏ v ∈ ({w3_0Sub, ⟨lagW3 1, lagW3_ne_top4V 1⟩, ⟨lagW3 2, lagW3_ne_top4V 2⟩,
          ⟨lagW3 3, lagW3_ne_top4V 3⟩} : Finset NonTop4), (prof v) ^ (m v)) =
        (prof ⟨lagW3 1, lagW3_ne_top4V 1⟩ ^ m ⟨lagW3 1, lagW3_ne_top4V 1⟩) *
        (prof ⟨lagW3 2, lagW3_ne_top4V 2⟩ ^ m ⟨lagW3 2, lagW3_ne_top4V 2⟩) *
        (prof ⟨lagW3 3, lagW3_ne_top4V 3⟩ ^ m ⟨lagW3 3, lagW3_ne_top4V 3⟩) := by
      have hn01 : w3_0Sub ≠ ⟨lagW3 1, lagW3_ne_top4V 1⟩ := by decide
      have hn02 : w3_0Sub ≠ ⟨lagW3 2, lagW3_ne_top4V 2⟩ := by decide
      have hn03 : w3_0Sub ≠ ⟨lagW3 3, lagW3_ne_top4V 3⟩ := by decide
      have hn12 : (⟨lagW3 1, lagW3_ne_top4V 1⟩ : NonTop4) ≠ ⟨lagW3 2, lagW3_ne_top4V 2⟩ := by decide
      have hn13 : (⟨lagW3 1, lagW3_ne_top4V 1⟩ : NonTop4) ≠ ⟨lagW3 3, lagW3_ne_top4V 3⟩ := by decide
      have hn23 : (⟨lagW3 2, lagW3_ne_top4V 2⟩ : NonTop4) ≠ ⟨lagW3 3, lagW3_ne_top4V 3⟩ := by decide
      rw [Finset.prod_insert (by simp [hn01, hn02, hn03]),
          Finset.prod_insert (by simp [hn12, hn13]),
          Finset.prod_insert (by simp [hn23]),
          Finset.prod_singleton, hm0, pow_zero, one_mul, mul_assoc]
    conv_lhs => rw [hpart, Finset.prod_union hdisj, h4]
    ring
  have hprod_lt3 : eval a (∏ v ∈ (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3),
        if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then
          (X ⟨Fin.insertNth (0 : Fin 5) true v.1, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ (m v)
        else 1) =
      ∏ v ∈ (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3), (prof v) ^ (m v) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by
      have : ∀ u : NonTop4, Cube.weight u.1 < 3 → Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 := by decide
      exact this v hv
    simp only [hw, ↓reduceDIte, map_pow, eval_X, prof]
  simp only [map_mul, map_pow, map_neg, eval_C]
  rw [hprod_lt3, hprod_eval, hprof_k 1, hprof_k 2, hprof_k 3,
    hpow_fac _ _ hA2 _ (hm_le _), hpow_fac _ _ hA3 _ (hm_le _), hpow_fac _ _ hA4 _ (hm_le _)]
  have hs1 : (0 : Fin 5).succAbove 1 = 2 := by decide
  have hs2 : (0 : Fin 5).succAbove 2 = 3 := by decide
  have hs3 : (0 : Fin 5).succAbove 3 = 4 := by decide
  rw [hs1, hs2, hs3, mul_pow, mul_pow]
  ring

private theorem aeval_rank1Slice0_ts_clearedW0Upper0_ne_zero [Infinite K] (t s0 : K) (hs0 : s0 ≠ 0)
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    aeval (rank1Slice0_ts t s0) (clearedW0Upper0 P) ≠ 0 := by
  intro h0
  let W0 := wronskianSub P w3_0Sub
  have hW0_not0 := w3_0Sub_notMem_wronskian h
  have hG_ne := rank1GoodPoly_ne_zero t s0 hs0 h
  apply wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine w3_0Sub
  have hvan_a (a : InitialData 4 K) (haG : eval a (rank1GoodPoly t s0 P) ≠ 0) :
      ∀ z : Fin 4 → K,
        eval (fun v : NonTop4 ↦
          if Cube.weight v.1 = 3 then z (lagW3Idx v.1)
          else if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then a ⟨_, hw⟩ else 0) W0 = 0 := by
    let a' : InitialData 4 K := fun w ↦ eval a (rank1Slice0_ts t s0 w)
    let e2 := edgeY5 2 0 (by decide)
    let e3 := edgeY5 3 0 (by decide)
    let e4 := edgeY5 4 0 (by decide)
    have hW_j (j : Fin 5) (hj : j ∈ ({2, 3, 4} : Finset (Fin 5))) (hj0 : j ≠ 0) :
        eval (fun v : NonTop4 ↦ lower4 a' j v.1)
          (wronskianSub P ⟨lagW3 (dIdx j 0), lagW3_ne_top4V _⟩) ≠ 0 := by
      dsimp only [rank1GoodPoly] at haG
      simp only [map_mul] at haG
      have hWp : eval a (∏ k ∈ ({2, 3, 4} : Finset (Fin 5)),
          aeval (rank1Slice0_ts t s0) (rename (lowerInitSub k) (wronskianSub P w3_0Sub))) ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
      rw [map_prod, Finset.prod_ne_zero_iff] at hWp
      have h1 := hWp j hj
      rw [eval_aeval_eq, eval_rename_lowerInitSub] at h1
      have hd0 : dIdx j 0 = 0 := by
        have : ∀ k : Fin 5, k ≠ 0 → dIdx k 0 = 0 := by decide
        exact this j hj0
      simpa [hd0, w3_0Sub] using h1
    obtain ⟨bad2, hbad2⟩ := exists_update_edgeY5_ratio h.multiAffine (j := 2) (i := 0) (by decide)
      a' (hW_j 2 (by decide) (by decide))
    obtain ⟨bad3, hbad3⟩ := exists_update_edgeY5_ratio h.multiAffine (j := 3) (i := 0) (by decide)
      a' (hW_j 3 (by decide) (by decide))
    obtain ⟨bad4, hbad4⟩ := exists_update_edgeY5_ratio h.multiAffine (j := 4) (i := 0) (by decide)
      a' (hW_j 4 (by decide) (by decide))
    let Pz : MvPolynomial (Fin 4) K :=
      aeval (fun v : NonTop4 ↦
        if Cube.weight v.1 = 3 then X (lagW3Idx v.1)
        else if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then C (a ⟨_, hw⟩) else 0) W0
    have hPz_eval (z : Fin 4 → K) : eval z Pz =
        eval (fun v : NonTop4 ↦
          if Cube.weight v.1 = 3 then z (lagW3Idx v.1)
          else if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then a ⟨_, hw⟩ else 0) W0 := by
      dsimp only [Pz]; rw [eval_aeval_eq]
      refine congrArg (fun g ↦ eval g W0) (funext fun v ↦ ?_)
      split_ifs <;> simp
    have hbad_ne : ((X 1 - C bad2) * (X 2 - C bad3) * (X 3 - C bad4) : MvPolynomial (Fin 4) K) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero 1 bad2) (X_sub_C_ne_zero 2 bad3)) (X_sub_C_ne_zero 3 bad4)
    have hPz0 : Pz = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hbad_ne fun z hz ↦ by
      simp only [map_mul, map_sub, eval_X, eval_C] at hz
      have hz2 : z 1 ≠ bad2 := sub_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
      have hz3 : z 2 ≠ bad3 := sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hz))
      have hz4 : z 3 ≠ bad4 := sub_ne_zero.mp (right_ne_zero_of_mul hz)
      obtain ⟨t2, htA2, htz2⟩ := hbad2 (z 1) hz2
      obtain ⟨t3, htA3, htz3⟩ := hbad3 (z 2) hz3
      obtain ⟨t4, htA4, htz4⟩ := hbad4 (z 3) hz4
      rw [hPz_eval]
      let a_t : InitialData 4 K := fun w ↦
        if w = e2 then t2 else if w = e3 then t3 else if w = e4 then t4 else a w
      have ha_t_rk : (fun w ↦ eval a_t (rank1Slice0_ts t s0 w)) =
          fun w ↦ if w = e2 then t2 else if w = e3 then t3 else if w = e4 then t4 else a' w := by
        funext w
        have hne_rk2 := edgeY5_ne_rank1 (j := 2) (i := 0) (by decide)
        have hne_rk3 := edgeY5_ne_rank1 (j := 3) (i := 0) (by decide)
        have hne_rk4 := edgeY5_ne_rank1 (j := 4) (i := 0) (by decide)
        have hne_0 : e2 ≠ lowerInitSub 0 (lagW2Sub 0) ∧ e3 ≠ lowerInitSub 0 (lagW2Sub 0) ∧
            e4 ≠ lowerInitSub 0 (lagW2Sub 0) := by decide
        have hne_1 : e2 ≠ lowerInitSub 0 (lagW2Sub 1) ∧ e3 ≠ lowerInitSub 0 (lagW2Sub 1) ∧
            e4 ≠ lowerInitSub 0 (lagW2Sub 1) := by decide
        have hne_2 : e2 ≠ lowerInitSub 0 (lagW2Sub 2) ∧ e3 ≠ lowerInitSub 0 (lagW2Sub 2) ∧
            e4 ≠ lowerInitSub 0 (lagW2Sub 2) := by decide
        have hat0 : a_t (lowerInitSub 0 (lagW2Sub 0)) = a (lowerInitSub 0 (lagW2Sub 0)) := by
          simp [a_t, hne_0.1.symm, hne_0.2.1.symm, hne_0.2.2.symm]
        have hat1 : a_t (lowerInitSub 0 (lagW2Sub 1)) = a (lowerInitSub 0 (lagW2Sub 1)) := by
          simp [a_t, hne_1.1.symm, hne_1.2.1.symm, hne_1.2.2.symm]
        have hat2 : a_t (lowerInitSub 0 (lagW2Sub 2)) = a (lowerInitSub 0 (lagW2Sub 2)) := by
          simp [a_t, hne_2.1.symm, hne_2.2.1.symm, hne_2.2.2.symm]
        by_cases hw2 : w = e2
        · subst hw2; dsimp only [rank1Slice0_ts]
          rw [ite_eq_right hne_rk2.1, ite_eq_right hne_rk2.2.1, ite_eq_right hne_rk2.2.2, eval_X]; simp [a_t]
        · by_cases hw3 : w = e3
          · subst hw3; dsimp only [rank1Slice0_ts]
            rw [ite_eq_right hne_rk3.1, ite_eq_right hne_rk3.2.1, ite_eq_right hne_rk3.2.2, eval_X]; simp [a_t, hw2]
          · by_cases hw4 : w = e4
            · subst hw4; dsimp only [rank1Slice0_ts]
              rw [ite_eq_right hne_rk4.1, ite_eq_right hne_rk4.2.1, ite_eq_right hne_rk4.2.2, eval_X]; simp [a_t, hw2, hw3]
            · simp only [hw2, hw3, hw4, ↓reduceIte, rank1Slice0_ts, a']
              split_ifs <;> simp [hat0, hat1, hat2, a_t, hw2, hw3, hw4]
      have hlow_eq (j : Fin 5) (e_j : InitialVertex 4) (t_j : K)
          (hfn_eq : ∀ v : NonTop4,
            (if lowerInitSub j v = e2 then t2 else if lowerInitSub j v = e3 then t3
             else if lowerInitSub j v = e4 then t4 else a' (lowerInitSub j v)) =
            update a' e_j t_j (lowerInitSub j v)) :
          eval (fun w ↦ eval a_t (rank1Slice0_ts t s0 w)) (lowerA4 (polyFn P) j) =
            eval (update a' e_j t_j) (lowerA4 (polyFn P) j) ∧
          eval (fun w ↦ eval a_t (rank1Slice0_ts t s0 w)) (lowerB4 (polyFn P) j) =
            eval (update a' e_j t_j) (lowerB4 (polyFn P) j) := by
        rw [lowerA4_eq_rename_topASub h.multiAffine j, lowerB4_eq_rename_topBSub h.multiAffine j,
          eval_rename_lowerInitSub, eval_rename_lowerInitSub,
          eval_rename_lowerInitSub, eval_rename_lowerInitSub, ha_t_rk]
        have hfn : (fun v : NonTop4 ↦ lower4 (fun w ↦ if w = e2 then t2 else if w = e3 then t3
            else if w = e4 then t4 else a' w) j v.1) =
            fun v : NonTop4 ↦ lower4 (update a' e_j t_j) j v.1 := by
          funext v; have hlt := lower4_of_ne_top j v.2
          simp only [lower4, ext0, hlt, dite_true]; exact hfn_eq v
        rw [hfn]; exact ⟨rfl, rfl⟩
      have hlow2 := hlow_eq 2 e2 t2 fun v ↦ by
        have hn3 : lowerInitSub 2 v ≠ e3 := edgeY5_not_in_lower (by decide) (by decide) (by decide) v
        have hn4 : lowerInitSub 2 v ≠ e4 := edgeY5_not_in_lower (by decide) (by decide) (by decide) v
        by_cases h2 : lowerInitSub 2 v = e2
        · rw [ite_eq_left h2, h2, update_self]
        · rw [ite_eq_right h2, ite_eq_right hn3, ite_eq_right hn4, update_of_ne h2]
      have hlow3 := hlow_eq 3 e3 t3 fun v ↦ by
        have hn2 : lowerInitSub 3 v ≠ e2 := edgeY5_not_in_lower (by decide) (by decide) (by decide) v
        have hn4 : lowerInitSub 3 v ≠ e4 := edgeY5_not_in_lower (by decide) (by decide) (by decide) v
        by_cases h3 : lowerInitSub 3 v = e3
        · rw [ite_eq_right hn2, ite_eq_left h3, h3, update_self]
        · rw [ite_eq_right hn2, ite_eq_right h3, ite_eq_right hn4, update_of_ne h3]
      have hlow4 := hlow_eq 4 e4 t4 fun v ↦ by
        have hn2 : lowerInitSub 4 v ≠ e2 := edgeY5_not_in_lower (by decide) (by decide) (by decide) v
        have hn3 : lowerInitSub 4 v ≠ e3 := edgeY5_not_in_lower (by decide) (by decide) (by decide) v
        by_cases h4 : lowerInitSub 4 v = e4
        · rw [ite_eq_right hn2, ite_eq_right hn3, ite_eq_left h4, h4, update_self]
        · rw [ite_eq_right hn2, ite_eq_right hn3, ite_eq_right h4, update_of_ne h4]
      have hev0 := congrArg (MvPolynomial.eval a_t) h0
      rw [map_zero, eval_aeval_eq, eval_clearedW0Upper0 h _ (hlow2.1.symm ▸ htA2) (hlow3.1.symm ▸ htA3)
        (hlow4.1.symm ▸ htA4)] at hev0
      have hpow_ne : (eval (fun w ↦ eval a_t (rank1Slice0_ts t s0 w)) (lowerA4 (polyFn P) 2) *
          eval (fun w ↦ eval a_t (rank1Slice0_ts t s0 w)) (lowerA4 (polyFn P) 3) *
          eval (fun w ↦ eval a_t (rank1Slice0_ts t s0 w)) (lowerA4 (polyFn P) 4)) ^ W0.totalDegree ≠ 0 :=
        pow_ne_zero _ (mul_ne_zero (mul_ne_zero (hlow2.1.symm ▸ htA2) (hlow3.1.symm ▸ htA3))
          (hlow4.1.symm ▸ htA4))
      have hW0_at := (mul_eq_zero.mp hev0).resolve_left hpow_ne
      trans (eval (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then eval a_t (rank1Slice0_ts t s0 ⟨_, hw⟩)
        else -eval (fun w ↦ eval a_t (rank1Slice0_ts t s0 w)) (lowerB4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1))) /
              eval (fun w ↦ eval a_t (rank1Slice0_ts t s0 w)) (lowerA4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1)))) W0)
      · refine eval_congr_vars fun v hv ↦ ?_
        by_cases hw3 : Cube.weight v.1 = 3
        · have hnot : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by
            have : ∀ u : NonTop4, Cube.weight u.1 = 3 → ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 := by decide
            exact this v hw3
          have hv_ne0 : v ≠ w3_0Sub := by rintro rfl; exact hW0_not0 hv
          simp only [hw3, ↓reduceIte, hnot, ↓reduceDIte]
          have h3cases : v = ⟨lagW3 1, lagW3_ne_top4V 1⟩ ∨ v = ⟨lagW3 2, lagW3_ne_top4V 2⟩ ∨
              v = ⟨lagW3 3, lagW3_ne_top4V 3⟩ := by
            have : ∀ u : NonTop4, Cube.weight u.1 = 3 → u ≠ w3_0Sub →
                u = ⟨lagW3 1, lagW3_ne_top4V 1⟩ ∨ u = ⟨lagW3 2, lagW3_ne_top4V 2⟩ ∨
                u = ⟨lagW3 3, lagW3_ne_top4V 3⟩ := by decide
            exact this v hw3 hv_ne0
          rcases h3cases with rfl | rfl | rfl
          · have hm : missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 1)) = 2 := by decide
            have hi : lagW3Idx (lagW3 1) = 1 := by decide
            rw [hm, hi, hlow2.1, hlow2.2, htz2]
          · have hm : missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 2)) = 3 := by decide
            have hi : lagW3Idx (lagW3 2) = 2 := by decide
            rw [hm, hi, hlow3.1, hlow3.2, htz3]
          · have hm : missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 3)) = 4 := by decide
            have hi : lagW3Idx (lagW3 3) = 3 := by decide
            rw [hm, hi, hlow4.1, hlow4.2, htz4]
        · have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by
            have : ∀ u : NonTop4, Cube.weight u.1 ≠ 3 → Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 := by decide
            exact this v hw3
          have hne_rk := upper0_ne_rank1 v hlt
          have hne_e : (⟨Fin.insertNth (0 : Fin 5) true v.1, hlt⟩ : InitialVertex 4) ≠ e2 ∧
              (⟨Fin.insertNth (0 : Fin 5) true v.1, hlt⟩ : InitialVertex 4) ≠ e3 ∧
              (⟨Fin.insertNth (0 : Fin 5) true v.1, hlt⟩ : InitialVertex 4) ≠ e4 := by
            have : ∀ u : NonTop4, ∀ hu : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4,
                (⟨Fin.insertNth (0 : Fin 5) true u.1, hu⟩ : InitialVertex 4) ≠ edgeY5 2 0 (by decide) ∧
                (⟨Fin.insertNth (0 : Fin 5) true u.1, hu⟩ : InitialVertex 4) ≠ edgeY5 3 0 (by decide) ∧
                (⟨Fin.insertNth (0 : Fin 5) true u.1, hu⟩ : InitialVertex 4) ≠ edgeY5 4 0 (by decide) := by decide
            exact this v hlt
          simp only [hw3, ↓reduceIte, hlt, ↓reduceDIte, rank1Slice0_ts, hne_rk.1, hne_rk.2.1, hne_rk.2.2,
            eval_X, a_t, hne_e.1, hne_e.2.1, hne_e.2.2]
      · exact hW0_at
    intro z; rw [← hPz_eval z, hPz0, map_zero]
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun f _ ↦ ?_
  let F_z : MvPolynomial (InitialVertex 4) K :=
    aeval (fun v : NonTop4 ↦
      if Cube.weight v.1 = 3 then C (f v)
      else if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then X ⟨_, hw⟩ else 0) W0
  have hFz0 : F_z = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun a haG ↦ by
    dsimp only [F_z]; rw [eval_aeval_eq]
    have hv := hvan_a a haG (fun m ↦ f ⟨lagW3 m, lagW3_ne_top4V m⟩)
    refine (congrArg (fun g ↦ MvPolynomial.eval g W0) (funext fun v ↦ ?_)).trans hv
    by_cases hw3 : Cube.weight v.1 = 3
    · simp only [hw3, ↓reduceIte, eval_C]
      congr 1; apply Subtype.ext
      have : ∀ u : Vertex 4, Cube.weight u = 3 → lagW3 (lagW3Idx u) = u := by decide
      exact (this v.1 hw3).symm
    · simp only [hw3, ↓reduceIte]; split_ifs <;> simp
  let a_f : InitialData 4 K := fun w ↦
    if hm : ∃ v : NonTop4, ∃ hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4,
      (⟨Fin.insertNth (0 : Fin 5) true v.1, hv⟩ : InitialVertex 4) = w
    then f hm.choose else 0
  have hev := congrArg (MvPolynomial.eval a_f) hFz0
  rw [map_zero] at hev; dsimp only [F_z] at hev; rw [eval_aeval_eq] at hev
  refine (congrArg (fun g ↦ MvPolynomial.eval g W0) (funext fun v ↦ ?_)).trans hev
  by_cases hw3 : Cube.weight v.1 = 3
  · simp [hw3]
  · have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by
      have : ∀ u : NonTop4, Cube.weight u.1 ≠ 3 → Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 := by decide
      exact this v hw3
    have hex : ∃ u : NonTop4, ∃ hu : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4,
        (⟨Fin.insertNth (0 : Fin 5) true u.1, hu⟩ : InitialVertex 4) = ⟨Fin.insertNth (0 : Fin 5) true v.1, hlt⟩ :=
      ⟨v, hlt, rfl⟩
    simp only [hw3, ↓reduceIte, hlt, ↓reduceDIte, eval_X, a_f, hex]
    obtain ⟨hu, hspec⟩ := hex.choose_spec
    rw [upper0_rank1_injective hex.choose v hu hlt hspec]

private theorem vanish_Q_of_clearedUpper1_rank1_zero [Infinite K] (t s0 : K) (hs0 : s0 ≠ 0)
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    {Q : MvPolynomial NonTop4 K} (hQMA : ∀ v : NonTop4, Q.degreeOf v ≤ 1)
    (hQnot0 : w3_0Sub ∉ Q.vars)
    (hQ_rk0 : aeval (rank1Slice0_ts t s0) (clearedUpper1 P Q) = 0) :
    Q = 0 := by
  have hG_ne := rank1GoodPoly_ne_zero t s0 hs0 h
  have hQ_van_a (a : InitialData 4 K) (haG : eval a (rank1GoodPoly t s0 P) ≠ 0) :
      ∀ z : Fin 4 → K,
        eval (fun v : NonTop4 ↦
          if Cube.weight v.1 = 3 then z (lagW3Idx v.1)
          else if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then eval a (rank1Slice0_ts t s0 ⟨_, hw⟩) else 0) Q = 0 := by
    let a' : InitialData 4 K := fun w ↦ eval a (rank1Slice0_ts t s0 w)
    let e2 := edgeY5 2 1 (by decide)
    let e3 := edgeY5 3 1 (by decide)
    let e4 := edgeY5 4 1 (by decide)
    have hW_j (j : Fin 5) (hj : j ∈ ({2, 3, 4} : Finset (Fin 5))) :
        eval (fun v : NonTop4 ↦ lower4 a' j v.1)
          (wronskianSub P ⟨lagW3 (dIdx j 1), lagW3_ne_top4V _⟩) ≠ 0 := by
      dsimp only [rank1GoodPoly] at haG
      simp only [map_mul] at haG
      have hWp : eval a (∏ k ∈ ({2, 3, 4} : Finset (Fin 5)),
          aeval (rank1Slice0_ts t s0) (rename (lowerInitSub k) (wronskianSub P ⟨lagW3 1, lagW3_ne_top4V 1⟩))) ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul haG)
      rw [map_prod, Finset.prod_ne_zero_iff] at hWp
      have h1 := hWp j hj
      rw [eval_aeval_eq, eval_rename_lowerInitSub] at h1
      have hd1 : dIdx j 1 = 1 := by
        have : ∀ k : Fin 5, k ∈ ({2, 3, 4} : Finset (Fin 5)) → dIdx k 1 = 1 := by decide
        exact this j hj
      simpa [hd1] using h1
    obtain ⟨bad2, hbad2⟩ := exists_update_edgeY5_ratio h.multiAffine (j := 2) (i := 1) (by decide)
      a' (hW_j 2 (by decide))
    obtain ⟨bad3, hbad3⟩ := exists_update_edgeY5_ratio h.multiAffine (j := 3) (i := 1) (by decide)
      a' (hW_j 3 (by decide))
    obtain ⟨bad4, hbad4⟩ := exists_update_edgeY5_ratio h.multiAffine (j := 4) (i := 1) (by decide)
      a' (hW_j 4 (by decide))
    let Pz : MvPolynomial (Fin 4) K :=
      aeval (fun v : NonTop4 ↦
        if Cube.weight v.1 = 3 then X (lagW3Idx v.1)
        else if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then C (eval a (rank1Slice0_ts t s0 ⟨_, hw⟩)) else 0) Q
    have hPz_eval (z : Fin 4 → K) : eval z Pz =
        eval (fun v : NonTop4 ↦
          if Cube.weight v.1 = 3 then z (lagW3Idx v.1)
          else if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then eval a (rank1Slice0_ts t s0 ⟨_, hw⟩) else 0) Q := by
      dsimp only [Pz]; rw [eval_aeval_eq]
      refine congrArg (fun g ↦ eval g Q) (funext fun v ↦ ?_)
      split_ifs <;> simp
    have hbad_ne : ((X 1 - C bad2) * (X 2 - C bad3) * (X 3 - C bad4) : MvPolynomial (Fin 4) K) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero 1 bad2) (X_sub_C_ne_zero 2 bad3)) (X_sub_C_ne_zero 3 bad4)
    have hPz0 : Pz = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hbad_ne fun z hz ↦ by
      simp only [map_mul, map_sub, eval_X, eval_C] at hz
      obtain ⟨t2, htA2, htz2⟩ := hbad2 (z 1) (sub_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hz)))
      obtain ⟨t3, htA3, htz3⟩ := hbad3 (z 2) (sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hz)))
      obtain ⟨t4, htA4, htz4⟩ := hbad4 (z 3) (sub_ne_zero.mp (right_ne_zero_of_mul hz))
      rw [hPz_eval]
      let a_t : InitialData 4 K := fun w ↦
        if w = e2 then t2 else if w = e3 then t3 else if w = e4 then t4 else a w
      have ha_t_rk : (fun w ↦ eval a_t (rank1Slice0_ts t s0 w)) =
          fun w ↦ if w = e2 then t2 else if w = e3 then t3 else if w = e4 then t4 else a' w := by
        funext w
        have hne_rk2 := edgeY5_ne_rank1 (j := 2) (i := 1) (by decide)
        have hne_rk3 := edgeY5_ne_rank1 (j := 3) (i := 1) (by decide)
        have hne_rk4 := edgeY5_ne_rank1 (j := 4) (i := 1) (by decide)
        have hne_0 : e2 ≠ lowerInitSub 0 (lagW2Sub 0) ∧ e3 ≠ lowerInitSub 0 (lagW2Sub 0) ∧
            e4 ≠ lowerInitSub 0 (lagW2Sub 0) := by decide
        have hne_1 : e2 ≠ lowerInitSub 0 (lagW2Sub 1) ∧ e3 ≠ lowerInitSub 0 (lagW2Sub 1) ∧
            e4 ≠ lowerInitSub 0 (lagW2Sub 1) := by decide
        have hne_2 : e2 ≠ lowerInitSub 0 (lagW2Sub 2) ∧ e3 ≠ lowerInitSub 0 (lagW2Sub 2) ∧
            e4 ≠ lowerInitSub 0 (lagW2Sub 2) := by decide
        have hat0 : a_t (lowerInitSub 0 (lagW2Sub 0)) = a (lowerInitSub 0 (lagW2Sub 0)) := by
          simp [a_t, hne_0.1.symm, hne_0.2.1.symm, hne_0.2.2.symm]
        have hat1 : a_t (lowerInitSub 0 (lagW2Sub 1)) = a (lowerInitSub 0 (lagW2Sub 1)) := by
          simp [a_t, hne_1.1.symm, hne_1.2.1.symm, hne_1.2.2.symm]
        have hat2 : a_t (lowerInitSub 0 (lagW2Sub 2)) = a (lowerInitSub 0 (lagW2Sub 2)) := by
          simp [a_t, hne_2.1.symm, hne_2.2.1.symm, hne_2.2.2.symm]
        by_cases hw2 : w = e2
        · subst hw2; dsimp only [rank1Slice0_ts]
          rw [ite_eq_right hne_rk2.1, ite_eq_right hne_rk2.2.1, ite_eq_right hne_rk2.2.2, eval_X]; simp [a_t]
        · by_cases hw3 : w = e3
          · subst hw3; dsimp only [rank1Slice0_ts]
            rw [ite_eq_right hne_rk3.1, ite_eq_right hne_rk3.2.1, ite_eq_right hne_rk3.2.2, eval_X]; simp [a_t, hw2]
          · by_cases hw4 : w = e4
            · subst hw4; dsimp only [rank1Slice0_ts]
              rw [ite_eq_right hne_rk4.1, ite_eq_right hne_rk4.2.1, ite_eq_right hne_rk4.2.2, eval_X]; simp [a_t, hw2, hw3]
            · simp only [hw2, hw3, hw4, ↓reduceIte, rank1Slice0_ts, a']
              split_ifs <;> simp [hat0, hat1, hat2, a_t, hw2, hw3, hw4]
      have hlow_eq (j : Fin 5) (e_j : InitialVertex 4) (t_j : K)
          (hfn_eq : ∀ v : NonTop4,
            (if lowerInitSub j v = e2 then t2 else if lowerInitSub j v = e3 then t3
             else if lowerInitSub j v = e4 then t4 else a' (lowerInitSub j v)) =
            update a' e_j t_j (lowerInitSub j v)) :
          eval (fun w ↦ eval a_t (rank1Slice0_ts t s0 w)) (lowerA4 (polyFn P) j) =
            eval (update a' e_j t_j) (lowerA4 (polyFn P) j) ∧
          eval (fun w ↦ eval a_t (rank1Slice0_ts t s0 w)) (lowerB4 (polyFn P) j) =
            eval (update a' e_j t_j) (lowerB4 (polyFn P) j) := by
        rw [lowerA4_eq_rename_topASub h.multiAffine j, lowerB4_eq_rename_topBSub h.multiAffine j,
          eval_rename_lowerInitSub, eval_rename_lowerInitSub,
          eval_rename_lowerInitSub, eval_rename_lowerInitSub, ha_t_rk]
        have hfn : (fun v : NonTop4 ↦ lower4 (fun w ↦ if w = e2 then t2 else if w = e3 then t3
            else if w = e4 then t4 else a' w) j v.1) =
            fun v : NonTop4 ↦ lower4 (update a' e_j t_j) j v.1 := by
          funext v; have hlt := lower4_of_ne_top j v.2
          simp only [lower4, ext0, hlt, dite_true]; exact hfn_eq v
        rw [hfn]; exact ⟨rfl, rfl⟩
      have hlow2 := hlow_eq 2 e2 t2 fun v ↦ by
        have hn3 : lowerInitSub 2 v ≠ e3 := edgeY5_not_in_lower (by decide) (by decide) (by decide) v
        have hn4 : lowerInitSub 2 v ≠ e4 := edgeY5_not_in_lower (by decide) (by decide) (by decide) v
        by_cases h2 : lowerInitSub 2 v = e2
        · rw [ite_eq_left h2, h2, update_self]
        · rw [ite_eq_right h2, ite_eq_right hn3, ite_eq_right hn4, update_of_ne h2]
      have hlow3 := hlow_eq 3 e3 t3 fun v ↦ by
        have hn2 : lowerInitSub 3 v ≠ e2 := edgeY5_not_in_lower (by decide) (by decide) (by decide) v
        have hn4 : lowerInitSub 3 v ≠ e4 := edgeY5_not_in_lower (by decide) (by decide) (by decide) v
        by_cases h3 : lowerInitSub 3 v = e3
        · rw [ite_eq_right hn2, ite_eq_left h3, h3, update_self]
        · rw [ite_eq_right hn2, ite_eq_right h3, ite_eq_right hn4, update_of_ne h3]
      have hlow4 := hlow_eq 4 e4 t4 fun v ↦ by
        have hn2 : lowerInitSub 4 v ≠ e2 := edgeY5_not_in_lower (by decide) (by decide) (by decide) v
        have hn3 : lowerInitSub 4 v ≠ e3 := edgeY5_not_in_lower (by decide) (by decide) (by decide) v
        by_cases h4 : lowerInitSub 4 v = e4
        · rw [ite_eq_right hn2, ite_eq_right hn3, ite_eq_left h4, h4, update_self]
        · rw [ite_eq_right hn2, ite_eq_right hn3, ite_eq_right h4, update_of_ne h4]
      have hev0 := congrArg (MvPolynomial.eval a_t) hQ_rk0
      rw [map_zero, eval_aeval_eq, eval_clearedUpper1 hQMA hQnot0 _ (hlow2.1.symm ▸ htA2)
        (hlow3.1.symm ▸ htA3) (hlow4.1.symm ▸ htA4)] at hev0
      have hQ_at := (mul_eq_zero.mp hev0).resolve_left
        (mul_ne_zero (mul_ne_zero (hlow2.1.symm ▸ htA2) (hlow3.1.symm ▸ htA3)) (hlow4.1.symm ▸ htA4))
      trans (eval (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then eval a_t (rank1Slice0_ts t s0 ⟨_, hw⟩)
        else -eval (fun w ↦ eval a_t (rank1Slice0_ts t s0 w)) (lowerB4 (polyFn P) (missCoord (Fin.insertNth (1 : Fin 5) true v.1))) /
              eval (fun w ↦ eval a_t (rank1Slice0_ts t s0 w)) (lowerA4 (polyFn P) (missCoord (Fin.insertNth (1 : Fin 5) true v.1)))) Q)
      · refine eval_congr_vars fun v hv ↦ ?_
        by_cases hw3 : Cube.weight v.1 = 3
        · have hnot : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 := by
            have : ∀ u : NonTop4, Cube.weight u.1 = 3 → ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 := by decide
            exact this v hw3
          have hv_ne0 : v ≠ w3_0Sub := fun h ↦ hQnot0 (h ▸ hv)
          simp only [hw3, ↓reduceIte, hnot, ↓reduceDIte]
          have h3cases : v = ⟨lagW3 1, lagW3_ne_top4V 1⟩ ∨ v = ⟨lagW3 2, lagW3_ne_top4V 2⟩ ∨
              v = ⟨lagW3 3, lagW3_ne_top4V 3⟩ := by
            have : ∀ u : NonTop4, Cube.weight u.1 = 3 → u ≠ w3_0Sub →
                u = ⟨lagW3 1, lagW3_ne_top4V 1⟩ ∨ u = ⟨lagW3 2, lagW3_ne_top4V 2⟩ ∨
                u = ⟨lagW3 3, lagW3_ne_top4V 3⟩ := by decide
            exact this v hw3 hv_ne0
          rcases h3cases with rfl | rfl | rfl
          · have hm : missCoord (Fin.insertNth (1 : Fin 5) true (lagW3 1)) = 2 := by decide
            have hi : lagW3Idx (lagW3 1) = 1 := by decide
            rw [hm, hi, hlow2.1, hlow2.2, htz2]
          · have hm : missCoord (Fin.insertNth (1 : Fin 5) true (lagW3 2)) = 3 := by decide
            have hi : lagW3Idx (lagW3 2) = 2 := by decide
            rw [hm, hi, hlow3.1, hlow3.2, htz3]
          · have hm : missCoord (Fin.insertNth (1 : Fin 5) true (lagW3 3)) = 4 := by decide
            have hi : lagW3Idx (lagW3 3) = 3 := by decide
            rw [hm, hi, hlow4.1, hlow4.2, htz4]
        · have hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 := by
            have : ∀ u : NonTop4, Cube.weight u.1 ≠ 3 → Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 := by decide
            exact this v hw3
          have hne_e : (⟨Fin.insertNth (1 : Fin 5) true v.1, hlt⟩ : InitialVertex 4) ≠ e2 ∧
              (⟨Fin.insertNth (1 : Fin 5) true v.1, hlt⟩ : InitialVertex 4) ≠ e3 ∧
              (⟨Fin.insertNth (1 : Fin 5) true v.1, hlt⟩ : InitialVertex 4) ≠ e4 := by
            have : ∀ u : NonTop4, ∀ hu : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4,
                (⟨Fin.insertNth (1 : Fin 5) true u.1, hu⟩ : InitialVertex 4) ≠ edgeY5 2 1 (by decide) ∧
                (⟨Fin.insertNth (1 : Fin 5) true u.1, hu⟩ : InitialVertex 4) ≠ edgeY5 3 1 (by decide) ∧
                (⟨Fin.insertNth (1 : Fin 5) true u.1, hu⟩ : InitialVertex 4) ≠ edgeY5 4 1 (by decide) := by decide
            exact this v hlt
          simp only [hw3, ↓reduceIte, hlt, ↓reduceDIte]
          have hpt := congrFun ha_t_rk ⟨Fin.insertNth (1 : Fin 5) true v.1, hlt⟩
          rw [hpt]; simp only [hne_e.1, hne_e.2.1, hne_e.2.2, ↓reduceIte, a']
      · exact hQ_at
    intro z; rw [← hPz_eval z, hPz0, map_zero]
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun f _ ↦ ?_
  let u1 : NonTop4 := ⟨![false, false, false, true], by decide⟩
  let u2 : NonTop4 := ⟨![false, false, true, false], by decide⟩
  let u3 : NonTop4 := ⟨![false, true, false, false], by decide⟩
  let G3 : MvPolynomial (Fin 3) K :=
    aeval (fun v : NonTop4 ↦
      if v = u1 then X 0 else if v = u2 then X 1 else if v = u3 then X 2 else C (f v)) Q
  have hG3_eval (s : Fin 3 → K) :
      eval s G3 = eval (fun v : NonTop4 ↦
        if v = u1 then s 0 else if v = u2 then s 1 else if v = u3 then s 2 else f v) Q := by
    dsimp only [G3]; rw [eval_aeval_eq]
    refine congrArg (fun g ↦ MvPolynomial.eval g Q) (funext fun v ↦ ?_)
    split_ifs <;> simp
  have hG3_MA (i : Fin 3) : G3.degreeOf i ≤ 1 := by
    let ui : NonTop4 := ![u1, u2, u3] i
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hQMA ui)
    have hnot (R0 : MvPolynomial NonTop4 K) (hr : ui ∉ R0.vars) :
        (aeval (fun v : NonTop4 ↦
          if v = u1 then (X 0 : MvPolynomial (Fin 3) K) else if v = u2 then X 1
          else if v = u3 then X 2 else C (f v)) R0).degreeOf i = 0 := by
      conv_lhs => rw [R0.as_sum, map_sum]
      have hsum0 (s : Finset (NonTop4 →₀ ℕ)) (hs : ∀ d ∈ s,
          (aeval (fun v : NonTop4 ↦
            if v = u1 then (X 0 : MvPolynomial (Fin 3) K) else if v = u2 then X 1
            else if v = u3 then X 2 else C (f v)) (monomial d (R0.coeff d))).degreeOf i = 0) :
          (∑ d ∈ s, aeval (fun v : NonTop4 ↦
            if v = u1 then (X 0 : MvPolynomial (Fin 3) K) else if v = u2 then X 1
            else if v = u3 then X 2 else C (f v)) (monomial d (R0.coeff d))).degreeOf i = 0 := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          refine Nat.eq_zero_of_le_zero ((degreeOf_add_le i _ _).trans ?_)
          rw [hs a (Finset.mem_insert_self a s), ih fun d hd ↦ hs d (Finset.mem_insert_of_mem hd)]
          simp
      refine hsum0 R0.support fun d hd ↦ ?_
      rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
      simp_rw [map_pow, aeval_X]
      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le i (C (R0.coeff d)) _).trans ?_)
      rw [degreeOf_C, zero_add]
      have hprod0 (s : Finset NonTop4) (hs : ∀ v ∈ s, v ≠ ui) :
          (∏ v ∈ s, (if v = u1 then (X 0 : MvPolynomial (Fin 3) K) else if v = u2 then X 1
            else if v = u3 then X 2 else C (f v)) ^ d v).degreeOf i = 0 := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le i _ _).trans ?_)
          have ha0 : (if a = u1 then (X 0 : MvPolynomial (Fin 3) K) else if a = u2 then X 1
              else if a = u3 then X 2 else C (f a)).degreeOf i = 0 := by
            have hne := hs a (Finset.mem_insert_self a s)
            by_cases h1' : a = u1
            · subst h1'; simp only [↓reduceIte]
              exact MvPolynomial.degreeOf_X_of_ne (fun h0 ↦ hne (by subst h0; rfl))
            · by_cases h2' : a = u2
              · subst h2'; simp only [h1', ↓reduceIte]
                exact MvPolynomial.degreeOf_X_of_ne (fun h1'' ↦ hne (by subst h1''; rfl))
              · by_cases h3' : a = u3
                · subst h3'; simp only [h1', h2', ↓reduceIte]
                  exact MvPolynomial.degreeOf_X_of_ne (fun h2'' ↦ hne (by subst h2''; rfl))
                · simp [h1', h2', h3']
          have hpow0 (k : ℕ) : ((if a = u1 then (X 0 : MvPolynomial (Fin 3) K) else if a = u2 then X 1
              else if a = u3 then X 2 else C (f a)) ^ k).degreeOf i = 0 := by
            induction k with
            | zero => simp
            | succ k ihk =>
              rw [pow_succ]
              refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le i _ _).trans ?_)
              rw [ihk, ha0]
          rw [hpow0 (d a), ih fun v hv ↦ hs v (Finset.mem_insert_of_mem hv)]
      exact (hprod0 d.support fun v hv heq ↦ hr ((mem_vars_iff_mem_support _).mpr ⟨d, hd, heq ▸ hv⟩)).le
    dsimp only [G3]
    conv_lhs => rw [h1]
    rw [map_add, map_mul, aeval_X]
    have hXi : (if ui = u1 then (X 0 : MvPolynomial (Fin 3) K) else if ui = u2 then X 1
        else if ui = u3 then X 2 else C (f ui)) = X i := by
      have h12 : u1 ≠ u2 := by decide
      have h13 : u1 ≠ u3 := by decide
      have h23 : u2 ≠ u3 := by decide
      fin_cases i
      · simp [ui]
      · simp [ui, h12.symm]
      · simp [ui, h13.symm, h23.symm]
    rw [hXi]
    have hd1 := hnot (pderiv ui Q) (notMem_vars_pderiv_of_degreeOf_le_one (hQMA ui))
    have hd0 := hnot (evalZeroVar ui Q) (notMem_vars_evalZeroVar ui Q)
    refine (degreeOf_add_le i _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le i (X i : MvPolynomial (Fin 3) K) _).trans ?_
      rw [degreeOf_X_self, hd1]
    · rw [hd0]; exact Nat.zero_le 1
  have hG3_zero : G3 = 0 := vanish_of_eval_rank1_triple_ts t s0 hs0 hG3_MA fun b0 b1 b2 ↦ by
    rw [hG3_eval]
    let F_z : MvPolynomial (InitialVertex 4) K :=
      aeval (fun v : NonTop4 ↦
        if Cube.weight v.1 = 3 then C (f v)
        else if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then rank1Slice0_ts t s0 ⟨_, hw⟩ else 0) Q
    have hFz0 : F_z = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun a haG ↦ by
      dsimp only [F_z]; rw [eval_aeval_eq]
      have hv := hQ_van_a a haG (fun m ↦ f ⟨lagW3 m, lagW3_ne_top4V m⟩)
      refine (congrArg (fun g ↦ MvPolynomial.eval g Q) (funext fun v ↦ ?_)).trans hv
      by_cases hw3 : Cube.weight v.1 = 3
      · simp only [hw3, ↓reduceIte, eval_C]
        congr 1; apply Subtype.ext
        have : ∀ u : Vertex 4, Cube.weight u = 3 → lagW3 (lagW3Idx u) = u := by decide
        exact (this v.1 hw3).symm
      · simp only [hw3, ↓reduceIte]; split_ifs <;> simp
    let a_f : InitialData 4 K := fun w ↦
      if w = lowerInitSub 0 (lagW2Sub 0) then t + b0
      else if w = lowerInitSub 0 (lagW2Sub 1) then t + b1
      else if w = lowerInitSub 0 (lagW2Sub 2) then t + b2
      else if hm : ∃ v : NonTop4, ∃ hv : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4,
        (⟨Fin.insertNth (1 : Fin 5) true v.1, hv⟩ : InitialVertex 4) = w
      then f hm.choose else 0
    have hev := congrArg (MvPolynomial.eval a_f) hFz0
    rw [map_zero] at hev; dsimp only [F_z] at hev; rw [eval_aeval_eq] at hev
    refine (congrArg (fun g ↦ MvPolynomial.eval g Q) (funext fun v ↦ ?_)).trans hev
    obtain ⟨hu1, hu2, hu3, hne012⟩ := upper1_rank1_w1_spec
    have ha_b0 : a_f (lowerInitSub 0 (lagW2Sub 0)) = t + b0 := by simp [a_f]
    have ha_b1 : a_f (lowerInitSub 0 (lagW2Sub 1)) = t + b1 := by
      have hn : lowerInitSub 0 (lagW2Sub 1) ≠ lowerInitSub 0 (lagW2Sub 0) := by decide
      simp [a_f, hn]
    have ha_b2 : a_f (lowerInitSub 0 (lagW2Sub 2)) = t + b2 := by
      have hn0 : lowerInitSub 0 (lagW2Sub 2) ≠ lowerInitSub 0 (lagW2Sub 0) := by decide
      have hn1 : lowerInitSub 0 (lagW2Sub 2) ≠ lowerInitSub 0 (lagW2Sub 1) := by decide
      simp [a_f, hn0, hn1]
    by_cases hw3 : Cube.weight v.1 = 3
    · have hn1 : v ≠ u1 := fun h ↦ by subst h; revert hw3; decide
      have hn2 : v ≠ u2 := fun h ↦ by subst h; revert hw3; decide
      have hn3 : v ≠ u3 := fun h ↦ by subst h; revert hw3; decide
      simp [hw3, hn1, hn2, hn3]
    · have hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 := by
        have : ∀ u : NonTop4, Cube.weight u.1 ≠ 3 → Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 := by decide
        exact this v hw3
      simp only [hw3, ↓reduceIte, hlt, ↓reduceDIte]
      by_cases hv1 : v = u1
      · subst hv1; simp only [↓reduceIte, Matrix.cons_val_zero]
        have heq : (⟨Fin.insertNth (1 : Fin 5) true u1.1, hlt⟩ : InitialVertex 4) = lowerInitSub 0 (lagW2Sub 3) := hu1
        rw [heq]; simp [rank1Slice0_ts, ha_b0, ha_b1]
      · by_cases hv2 : v = u2
        · subst hv2; simp only [hv1, ↓reduceIte, Matrix.cons_val_one]
          have heq : (⟨Fin.insertNth (1 : Fin 5) true u2.1, hlt⟩ : InitialVertex 4) = lowerInitSub 0 (lagW2Sub 4) := hu2
          have hn43 : lowerInitSub 0 (lagW2Sub 4) ≠ lowerInitSub 0 (lagW2Sub 3) := by decide
          rw [heq]; simp [rank1Slice0_ts, hn43, ha_b0, ha_b2]
        · by_cases hv3 : v = u3
          · subst hv3; simp only [hv1, hv2, ↓reduceIte, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            have heq : (⟨Fin.insertNth (1 : Fin 5) true u3.1, hlt⟩ : InitialVertex 4) = lowerInitSub 0 (lagW2Sub 5) := hu3
            have hn53 : lowerInitSub 0 (lagW2Sub 5) ≠ lowerInitSub 0 (lagW2Sub 3) := by decide
            have hn54 : lowerInitSub 0 (lagW2Sub 5) ≠ lowerInitSub 0 (lagW2Sub 4) := by decide
            rw [heq]; simp [rank1Slice0_ts, hn53, hn54, ha_b1, ha_b2]
          · have hn3 : (⟨Fin.insertNth (1 : Fin 5) true v.1, hlt⟩ : InitialVertex 4) ≠ lowerInitSub 0 (lagW2Sub 3) :=
              fun heq ↦ hv1 (upper1_rank1_injective v u1 hlt (by decide) (heq.trans hu1.symm))
            have hn4 : (⟨Fin.insertNth (1 : Fin 5) true v.1, hlt⟩ : InitialVertex 4) ≠ lowerInitSub 0 (lagW2Sub 4) :=
              fun heq ↦ hv2 (upper1_rank1_injective v u2 hlt (by decide) (heq.trans hu2.symm))
            have hn5 : (⟨Fin.insertNth (1 : Fin 5) true v.1, hlt⟩ : InitialVertex 4) ≠ lowerInitSub 0 (lagW2Sub 5) :=
              fun heq ↦ hv3 (upper1_rank1_injective v u3 hlt (by decide) (heq.trans hu3.symm))
            have h012 := hne012 v hlt
            have hex : ∃ u : NonTop4, ∃ hu : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4,
                (⟨Fin.insertNth (1 : Fin 5) true u.1, hu⟩ : InitialVertex 4) =
                  ⟨Fin.insertNth (1 : Fin 5) true v.1, hlt⟩ := ⟨v, hlt, rfl⟩
            simp only [hv1, hv2, hv3, ↓reduceIte, rank1Slice0_ts, hn3, hn4, hn5, eval_X,
              a_f, h012.1, h012.2.1, h012.2.2, hex, ↓reduceDIte]
            obtain ⟨hu, hspec⟩ := hex.choose_spec
            rw [upper1_rank1_injective hex.choose v hu hlt hspec]
  have hev_f := congrArg (MvPolynomial.eval ![f u1, f u2, f u3]) hG3_zero
  rw [map_zero, hG3_eval] at hev_f
  have hfeq : (fun v : NonTop4 ↦ if v = u1 then (![f u1, f u2, f u3] : Fin 3 → K) 0
      else if v = u2 then (![f u1, f u2, f u3] : Fin 3 → K) 1
      else if v = u3 then (![f u1, f u2, f u3] : Fin 3 → K) 2 else f v) = f := by
    funext v
    by_cases h1 : v = u1
    · subst h1; simp
    · by_cases h2 : v = u2
      · subst h2; simp [h1]
      · by_cases h3 : v = u3
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]
  rwa [hfeq] at hev_f

private noncomputable def rank1ProfOf (t s0 : K) (P : MvPolynomial (Vertex 4) K)
    (a : InitialData 4 K) (l : Fin 5) : NonTop4 → K := fun v ↦
  let a' : InitialData 4 K := fun w ↦ eval a (rank1Slice0_ts t s0 w)
  if hw : Cube.weight (Fin.insertNth l true v.1) < 4 then a' ⟨_, hw⟩
  else -eval a' (lowerB4 (polyFn P) (missCoord (Fin.insertNth l true v.1))) /
        eval a' (lowerA4 (polyFn P) (missCoord (Fin.insertNth l true v.1)))

private theorem rank1_step1_prod_zero [Infinite K] (t s0 : K)
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) {Q_A Q_B : MvPolynomial NonTop4 K}
    (hQA_MA : ∀ v : NonTop4, Q_A.degreeOf v ≤ 1)
    (hQB_MA : ∀ v : NonTop4, Q_B.degreeOf v ≤ 1)
    (hQA_not0 : w3_0Sub ∉ Q_A.vars)
    (hQB_not0 : w3_0Sub ∉ Q_B.vars)
    (hcross : aeval (rank1Slice0_ts t s0)
      (clearedUpper1 P Q_A * upperB4 (polyFn P) 0 - clearedUpper1 P Q_B * upperA4 (polyFn P) 0) = 0)
    (a : InitialData 4 K) (haG : eval a (rank1GoodPoly t s0 P) ≠ 0) :
    eval (rank1ProfOf t s0 P a 0) (wronskianSub P w3_0Sub) * eval (rank1ProfOf t s0 P a 1) Q_A = 0 ∧
    eval (rank1ProfOf t s0 P a 0) (wronskianSub P w3_0Sub) * eval (rank1ProfOf t s0 P a 1) Q_B = 0 := by
  let a' : InitialData 4 K := fun w ↦ eval a (rank1Slice0_ts t s0 w)
  have haG' := haG
  dsimp only [rank1GoodPoly] at haG'
  simp only [map_mul] at haG'
  have hA_ne_j (j : Fin 5) (hj : j ∈ ({1, 2, 3, 4} : Finset (Fin 5))) :
      eval a' (lowerA4 (polyFn P) j) ≠ 0 := by
    have hAp : eval a (∏ k ∈ ({1, 2, 3, 4} : Finset (Fin 5)),
        aeval (rank1Slice0_ts t s0) (lowerA4 (polyFn P) k)) ≠ 0 := right_ne_zero_of_mul haG'
    rw [map_prod, Finset.prod_ne_zero_iff] at hAp
    have h1 := hAp j hj
    rwa [eval_aeval_eq] at h1
  have hW10_ne : eval (fun v : NonTop4 ↦ lower4 a' 1 v.1) (wronskianSub P w3_0Sub) ≠ 0 := by
    have h1 : eval a (aeval (rank1Slice0_ts t s0) (rename (lowerInitSub 1) (wronskianSub P w3_0Sub))) ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG'))
    rw [eval_aeval_eq, eval_rename_lowerInitSub] at h1
    exact h1
  let e := edgeY5 1 0 (by decide)
  have he_ne_rk := edgeY5_ne_rank1 (j := 1) (i := 0) (by decide)
  have ha'_upd (u : K) : (fun w ↦ eval (update a e u) (rank1Slice0_ts t s0 w)) = update a' e u := by
    funext w
    have hn0 : e ≠ lowerInitSub 0 (lagW2Sub 0) := by decide
    have hn1 : e ≠ lowerInitSub 0 (lagW2Sub 1) := by decide
    have hn2 : e ≠ lowerInitSub 0 (lagW2Sub 2) := by decide
    by_cases hw : w = e
    · subst hw
      rw [update_self]
      dsimp only [rank1Slice0_ts]
      rw [ite_eq_right he_ne_rk.1, ite_eq_right he_ne_rk.2.1, ite_eq_right he_ne_rk.2.2, eval_X, update_self]
    · rw [update_of_ne hw]
      dsimp only [rank1Slice0_ts, a']
      split_ifs <;> simp [hn0.symm, hn1.symm, hn2.symm, hw]
  have hm0 : dIdx 1 0 = 0 := by decide
  have hW_dIdx : eval (fun v : NonTop4 ↦ lower4 a' 1 v.1)
      (wronskianSub P ⟨lagW3 (dIdx 1 0), lagW3_ne_top4V _⟩) ≠ 0 := by
    simpa [hm0, w3_0Sub] using hW10_ne
  obtain ⟨bad, hbad⟩ := exists_update_edgeY5_ratio h.multiAffine (j := 1) (i := 0) (by decide) a' hW_dIdx
  have hhit (z : K) (hz : z ≠ bad) :
      eval (update (rank1ProfOf t s0 P a 0) w3_0Sub z) (topBSub P) * eval (rank1ProfOf t s0 P a 1) Q_A =
      eval (update (rank1ProfOf t s0 P a 0) w3_0Sub z) (topASub P) * eval (rank1ProfOf t s0 P a 1) Q_B := by
    obtain ⟨u, huA, huz⟩ := hbad z hz
    have hcr_u := congrArg (MvPolynomial.eval (update a e u)) hcross
    rw [map_zero, eval_aeval_eq, ha'_upd u] at hcr_u
    have hlow_fix (j : Fin 5) (hj : j ∈ ({2, 3, 4} : Finset (Fin 5))) :
        eval (update a' e u) (lowerA4 (polyFn P) j) = eval a' (lowerA4 (polyFn P) j) ∧
        eval (update a' e u) (lowerB4 (polyFn P) j) = eval a' (lowerB4 (polyFn P) j) := by
      have hne1 : j ≠ 1 := by fin_cases j <;> simp at hj ⊢
      have hne0 : j ≠ 0 := by fin_cases j <;> simp at hj ⊢
      rw [lowerA4_eq_rename_topASub h.multiAffine j, lowerB4_eq_rename_topBSub h.multiAffine j,
        eval_rename_lowerInitSub, eval_rename_lowerInitSub,
        eval_rename_lowerInitSub, eval_rename_lowerInitSub]
      have hfn : (fun v : NonTop4 ↦ lower4 (update a' e u) j v.1) =
          fun v : NonTop4 ↦ lower4 a' j v.1 := by
        funext v
        have hlt := lower4_of_ne_top j v.2
        simp only [lower4, ext0, hlt, dite_true]
        exact update_of_ne (edgeY5_not_in_lower (by decide) hne1 hne0 v) u a'
      rw [hfn]; exact ⟨rfl, rfl⟩
    have hAk_u (k : Fin 5) (hk0 : k ≠ 0) : eval (update a' e u) (lowerA4 (polyFn P) k) ≠ 0 := by
      by_cases hk1 : k = 1
      · subst hk1; exact huA
      · have hmem : k ∈ ({2, 3, 4} : Finset (Fin 5)) := by fin_cases k <;> simp_all
        rw [(hlow_fix k hmem).1]; exact hA_ne_j k (by fin_cases k <;> simp_all)
    rw [map_sub, map_mul, map_mul,
      eval_clearedUpper1 hQA_MA hQA_not0 (update a' e u) (hAk_u 2 (by decide)) (hAk_u 3 (by decide)) (hAk_u 4 (by decide)),
      eval_clearedUpper1 hQB_MA hQB_not0 (update a' e u) (hAk_u 2 (by decide)) (hAk_u 3 (by decide)) (hAk_u 4 (by decide)),
      eval_upperB4_of_lowerA4_ne_zero h.multiAffine (update a' e u) 0 hAk_u,
      eval_upperA4_of_lowerA4_ne_zero h.multiAffine (update a' e u) 0 hAk_u] at hcr_u
    have hprof1_u : (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then update a' e u ⟨_, hw⟩
        else -eval (update a' e u) (lowerB4 (polyFn P) (missCoord (Fin.insertNth (1 : Fin 5) true v.1))) /
              eval (update a' e u) (lowerA4 (polyFn P) (missCoord (Fin.insertNth (1 : Fin 5) true v.1)))) =
        update (rank1ProfOf t s0 P a 1) w3_0Sub (-eval (update a' e u) (lowerB4 (polyFn P) 0) /
          eval (update a' e u) (lowerA4 (polyFn P) 0)) := by
      funext v
      by_cases hv : v = w3_0Sub
      · subst hv; rw [update_self]
        have hnot : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true w3_0Sub.1) < 4 := by decide
        have hmc : missCoord (Fin.insertNth (1 : Fin 5) true w3_0Sub.1) = 0 := by decide
        simp only [hnot, ↓reduceDIte, hmc]
      · rw [update_of_ne hv]
        dsimp only [rank1ProfOf]
        by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4
        · simp only [hw, ↓reduceDIte]
          have hne_e : (⟨Fin.insertNth (1 : Fin 5) true v.1, hw⟩ : InitialVertex 4) ≠ e := by
            have : ∀ v' : NonTop4, ∀ hw' : Cube.weight (Fin.insertNth (1 : Fin 5) true v'.1) < 4,
                (⟨Fin.insertNth (1 : Fin 5) true v'.1, hw'⟩ : InitialVertex 4) ≠ edgeY5 1 0 (by decide) := by decide
            exact this v hw
          exact update_of_ne hne_e u a'
        · simp only [hw, ↓reduceDIte]
          have hmem : missCoord (Fin.insertNth (1 : Fin 5) true v.1) ∈ ({2, 3, 4} : Finset (Fin 5)) := by
            have : ∀ v' : NonTop4, v' ≠ w3_0Sub → ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true v'.1) < 4 →
                missCoord (Fin.insertNth (1 : Fin 5) true v'.1) ∈ ({2, 3, 4} : Finset (Fin 5)) := by decide
            exact this v hv hw
          rw [(hlow_fix _ hmem).1, (hlow_fix _ hmem).2]
    have hprof0_u : (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then update a' e u ⟨_, hw⟩
        else -eval (update a' e u) (lowerB4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1))) /
              eval (update a' e u) (lowerA4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1)))) =
        update (rank1ProfOf t s0 P a 0) w3_0Sub z := by
      funext v
      by_cases hv : v = w3_0Sub
      · subst hv; rw [update_self]
        have hnot : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true w3_0Sub.1) < 4 := by decide
        have hmc : missCoord (Fin.insertNth (0 : Fin 5) true w3_0Sub.1) = 1 := by decide
        simp only [hnot, ↓reduceDIte, hmc]
        exact huz
      · rw [update_of_ne hv]
        dsimp only [rank1ProfOf]
        by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4
        · simp only [hw, ↓reduceDIte]
          have hne_e : (⟨Fin.insertNth (0 : Fin 5) true v.1, hw⟩ : InitialVertex 4) ≠ e := by
            have : ∀ v' : NonTop4, ∀ hw' : Cube.weight (Fin.insertNth (0 : Fin 5) true v'.1) < 4,
                (⟨Fin.insertNth (0 : Fin 5) true v'.1, hw'⟩ : InitialVertex 4) ≠ edgeY5 1 0 (by decide) := by decide
            exact this v hw
          exact update_of_ne hne_e u a'
        · simp only [hw, ↓reduceDIte]
          have hmem : missCoord (Fin.insertNth (0 : Fin 5) true v.1) ∈ ({2, 3, 4} : Finset (Fin 5)) := by
            have : ∀ v' : NonTop4, v' ≠ w3_0Sub → ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true v'.1) < 4 →
                missCoord (Fin.insertNth (0 : Fin 5) true v'.1) ∈ ({2, 3, 4} : Finset (Fin 5)) := by decide
            exact this v hv hw
          rw [(hlow_fix _ hmem).1, (hlow_fix _ hmem).2]
    rw [hprof1_u, hprof0_u, eval_update_of_notMem_vars hQA_not0, eval_update_of_notMem_vars hQB_not0] at hcr_u
    have hfac_ne : (eval (update a' e u) (lowerA4 (polyFn P) 2) * eval (update a' e u) (lowerA4 (polyFn P) 3) *
        eval (update a' e u) (lowerA4 (polyFn P) 4)) *
        (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval (update a' e u) (lowerA4 (polyFn P) k)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hAk_u 2 (by decide)) (hAk_u 3 (by decide))) (hAk_u 4 (by decide)))
        (Finset.prod_ne_zero_iff.mpr fun k hk ↦ hAk_u k (Finset.ne_of_mem_erase hk))
    have hmul0 : ((eval (update a' e u) (lowerA4 (polyFn P) 2) * eval (update a' e u) (lowerA4 (polyFn P) 3) *
        eval (update a' e u) (lowerA4 (polyFn P) 4)) *
        (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval (update a' e u) (lowerA4 (polyFn P) k))) *
        (eval (update (rank1ProfOf t s0 P a 0) w3_0Sub z) (topBSub P) * eval (rank1ProfOf t s0 P a 1) Q_A -
         eval (update (rank1ProfOf t s0 P a 0) w3_0Sub z) (topASub P) * eval (rank1ProfOf t s0 P a 1) Q_B) = 0 := by
      linear_combination hcr_u
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hfac_ne)
  have hA1 : (topASub P).degreeOf w3_0Sub ≤ 1 :=
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) w3_0Sub
  have hB1 : (topBSub P).degreeOf w3_0Sub ≤ 1 := degreeOf_restrictNonTop_le h.multiAffine w3_0Sub
  obtain ⟨z0, z1, hz0, hz1, hz01⟩ := exists_two_ne bad
  have h0 := hhit z0 hz0
  have h1 := hhit z1 hz1
  have hA_0 := eval_update_of_degreeOf_le_one hA1 (rank1ProfOf t s0 P a 0) z0
  have hA_1 := eval_update_of_degreeOf_le_one hA1 (rank1ProfOf t s0 P a 0) z1
  have hB_0 := eval_update_of_degreeOf_le_one hB1 (rank1ProfOf t s0 P a 0) z0
  have hB_1 := eval_update_of_degreeOf_le_one hB1 (rank1ProfOf t s0 P a 0) z1
  have hA_self := eval_update_of_degreeOf_le_one hA1 (rank1ProfOf t s0 P a 0) (rank1ProfOf t s0 P a 0 w3_0Sub)
  have hB_self := eval_update_of_degreeOf_le_one hB1 (rank1ProfOf t s0 P a 0) (rank1ProfOf t s0 P a 0 w3_0Sub)
  rw [update_eq_self] at hA_self hB_self
  have hdiff_ne : z1 - z0 ≠ 0 := sub_ne_zero.mpr hz01.symm
  have hderiv_mul : (z1 - z0) *
      (eval (rank1ProfOf t s0 P a 0) (pderiv w3_0Sub (topBSub P)) * eval (rank1ProfOf t s0 P a 1) Q_A -
       eval (rank1ProfOf t s0 P a 0) (pderiv w3_0Sub (topASub P)) * eval (rank1ProfOf t s0 P a 1) Q_B) = 0 := by
    linear_combination (h1 - h0) - (hB_1 - hB_0) * eval (rank1ProfOf t s0 P a 1) Q_A +
      (hA_1 - hA_0) * eval (rank1ProfOf t s0 P a 1) Q_B
  have hderiv : eval (rank1ProfOf t s0 P a 0) (pderiv w3_0Sub (topBSub P)) * eval (rank1ProfOf t s0 P a 1) Q_A =
      eval (rank1ProfOf t s0 P a 0) (pderiv w3_0Sub (topASub P)) * eval (rank1ProfOf t s0 P a 1) Q_B :=
    sub_eq_zero.mp ((mul_eq_zero.mp hderiv_mul).resolve_left hdiff_ne)
  have hval : eval (rank1ProfOf t s0 P a 0) (topBSub P) * eval (rank1ProfOf t s0 P a 1) Q_A =
      eval (rank1ProfOf t s0 P a 0) (topASub P) * eval (rank1ProfOf t s0 P a 1) Q_B := by
    linear_combination h0 + (hB_self - hB_0) * eval (rank1ProfOf t s0 P a 1) Q_A -
      (hA_self - hA_0) * eval (rank1ProfOf t s0 P a 1) Q_B + (rank1ProfOf t s0 P a 0 w3_0Sub - z0) * hderiv
  rw [wronskianSub, map_sub, map_mul, map_mul]
  exact ⟨by linear_combination eval (rank1ProfOf t s0 P a 0) (pderiv w3_0Sub (topASub P)) * hval -
        eval (rank1ProfOf t s0 P a 0) (topASub P) * hderiv,
    by linear_combination eval (rank1ProfOf t s0 P a 0) (pderiv w3_0Sub (topBSub P)) * hval -
        eval (rank1ProfOf t s0 P a 0) (topBSub P) * hderiv⟩

/-- **Master Parameterized Rank-1 Cross-Annihilation Lemma (`vanish_Q_of_cross_on_rank1_ts`):**
For ANY `AllDegCandidate P`, ANY `t : K`, `s0 ≠ 0`, and ANY multiaffine `Q_A, Q_B : MvPolynomial NonTop4 K`
independent of `w3_0Sub`, if `clearedUpper1 P Q_A * upperB4 (polyFn P) 0 = clearedUpper1 P Q_B * upperA4 (polyFn P) 0`
holds on `rank1Slice0_ts t s0`, then `Q_A = 0 ∧ Q_B = 0`! -/
theorem vanish_Q_of_cross_on_rank1_ts [Infinite K] (t s0 : K) (hs0 : s0 ≠ 0)
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) {Q_A Q_B : MvPolynomial NonTop4 K}
    (hQA_MA : ∀ v : NonTop4, Q_A.degreeOf v ≤ 1)
    (hQB_MA : ∀ v : NonTop4, Q_B.degreeOf v ≤ 1)
    (hQA_not0 : w3_0Sub ∉ Q_A.vars)
    (hQB_not0 : w3_0Sub ∉ Q_B.vars)
    (hcross : aeval (rank1Slice0_ts t s0)
      (clearedUpper1 P Q_A * upperB4 (polyFn P) 0 - clearedUpper1 P Q_B * upperA4 (polyFn P) 0) = 0) :
    Q_A = 0 ∧ Q_B = 0 := by
  have hG_ne := rank1GoodPoly_ne_zero t s0 hs0 h
  have hQ_van (Q : MvPolynomial NonTop4 K) (hQMA : ∀ v : NonTop4, Q.degreeOf v ≤ 1)
      (hQnot0 : w3_0Sub ∉ Q.vars)
      (hprod : ∀ a : InitialData 4 K, eval a (rank1GoodPoly t s0 P) ≠ 0 →
        eval (rank1ProfOf t s0 P a 0) (wronskianSub P w3_0Sub) * eval (rank1ProfOf t s0 P a 1) Q = 0) :
      Q = 0 := by
    have hprod_poly : aeval (rank1Slice0_ts t s0) (clearedW0Upper0 P) *
        aeval (rank1Slice0_ts t s0) (clearedUpper1 P Q) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun a haG ↦ ?_
      rw [map_mul, eval_aeval_eq, eval_aeval_eq]
      have haG' := haG; dsimp only [rank1GoodPoly] at haG'; simp only [map_mul] at haG'
      have hA_ne_j (j : Fin 5) (hj : j ∈ ({2, 3, 4} : Finset (Fin 5))) :
          eval (fun w ↦ eval a (rank1Slice0_ts t s0 w)) (lowerA4 (polyFn P) j) ≠ 0 := by
        have hAp : eval a (∏ k ∈ ({1, 2, 3, 4} : Finset (Fin 5)),
            aeval (rank1Slice0_ts t s0) (lowerA4 (polyFn P) k)) ≠ 0 := right_ne_zero_of_mul haG'
        rw [map_prod, Finset.prod_ne_zero_iff] at hAp
        have h1 := hAp j (by fin_cases j <;> simp_all)
        rwa [eval_aeval_eq] at h1
      rw [eval_clearedW0Upper0 h _ (hA_ne_j 2 (by decide)) (hA_ne_j 3 (by decide)) (hA_ne_j 4 (by decide)),
        eval_clearedUpper1 hQMA hQnot0 _ (hA_ne_j 2 (by decide)) (hA_ne_j 3 (by decide)) (hA_ne_j 4 (by decide))]
      have hp := hprod a haG
      set c234 := eval (fun w ↦ eval a (rank1Slice0_ts t s0 w)) (lowerA4 (polyFn P) 2) *
          eval (fun w ↦ eval a (rank1Slice0_ts t s0 w)) (lowerA4 (polyFn P) 3) *
          eval (fun w ↦ eval a (rank1Slice0_ts t s0 w)) (lowerA4 (polyFn P) 4)
      calc c234 ^ (wronskianSub P w3_0Sub).totalDegree *
            eval (rank1ProfOf t s0 P a 0) (wronskianSub P w3_0Sub) * (c234 * eval (rank1ProfOf t s0 P a 1) Q)
          = c234 ^ (wronskianSub P w3_0Sub).totalDegree * c234 *
            (eval (rank1ProfOf t s0 P a 0) (wronskianSub P w3_0Sub) * eval (rank1ProfOf t s0 P a 1) Q) := by ring
        _ = 0 := by rw [hp, mul_zero]
    have hQ_rk0 : aeval (rank1Slice0_ts t s0) (clearedUpper1 P Q) = 0 :=
      (mul_eq_zero.mp hprod_poly).resolve_left (aeval_rank1Slice0_ts_clearedW0Upper0_ne_zero t s0 hs0 h)
    exact vanish_Q_of_clearedUpper1_rank1_zero t s0 hs0 h hQMA hQnot0 hQ_rk0
  exact ⟨hQ_van Q_A hQA_MA hQA_not0 fun a haG ↦ (rank1_step1_prod_zero t s0 h hQA_MA hQB_MA hQA_not0 hQB_not0 hcross a haG).1,
    hQ_van Q_B hQB_MA hQB_not0 fun a haG ↦ (rank1_step1_prod_zero t s0 h hQA_MA hQB_MA hQA_not0 hQB_not0 hcross a haG).2⟩

/-- If a multiaffine `F : MvPolynomial NonTop4 K` is NOT divisible by `omega6W2`, then there exist
`t : K` and `s0 ≠ 0` such that `aeval (rank1Slice0_ts t s0) (rename (lowerInitSub 0) F) ≠ 0`! -/
theorem exists_ts_rank1Slice0_ne_zero_of_not_omega6_dvd [Infinite K]
    {F : MvPolynomial NonTop4 K} (hFMA : ∀ v : NonTop4, F.degreeOf v ≤ 1)
    (hndvd : ¬ omega6W2 (K := K) ∣ F) :
    ∃ t s0 : K, s0 ≠ 0 ∧ aeval (rank1Slice0_ts t s0) (rename (lowerInitSub 0) F) ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hndvd
  have hvan_all (f : NonTop4 → K) (t : K) (s : Fin 4 → K) :
      eval (fun v : NonTop4 ↦ if Cube.weight v.1 = 2 then
        (![t + s 0 * s 1, t + s 0 * s 2, t + s 0 * s 3,
           t + s 1 * s 2, t + s 1 * s 3, t + s 2 * s 3] : Fin 6 → K) (lagW2Idx v.1) else f v) F = 0 := by
    let P_s : MvPolynomial (Fin 4) K :=
      aeval (fun v : NonTop4 ↦
        if Cube.weight v.1 = 2 then
          (![C t + X 0 * X 1, C t + X 0 * X 2, C t + X 0 * X 3,
             C t + X 1 * X 2, C t + X 1 * X 3, C t + X 2 * X 3] : Fin 6 → MvPolynomial (Fin 4) K) (lagW2Idx v.1)
        else C (f v)) F
    have hPs_eval (s' : Fin 4 → K) : eval s' P_s =
        eval (fun v : NonTop4 ↦ if Cube.weight v.1 = 2 then
          (![t + s' 0 * s' 1, t + s' 0 * s' 2, t + s' 0 * s' 3,
             t + s' 1 * s' 2, t + s' 1 * s' 3, t + s' 2 * s' 3] : Fin 6 → K) (lagW2Idx v.1) else f v) F := by
      dsimp only [P_s]; rw [eval_aeval_eq]
      refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun v ↦ ?_)
      by_cases hw2 : Cube.weight v.1 = 2
      · simp only [hw2, ↓reduceIte]
        generalize lagW2Idx v.1 = k
        fin_cases k <;> simp
      · simp [hw2]
    have hPs0 : P_s = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (X_ne_zero (0 : Fin 4) : (X 0 : MvPolynomial (Fin 4) K) ≠ 0) fun s' hs0' ↦ by
        rw [eval_X] at hs0'
        rw [hPs_eval]
        have hrk := hall t (s' 0) hs0'
        let a : InitialData 4 K := fun w ↦
          if hm : ∃ v : NonTop4, lowerInitSub 0 v = w then
            if Cube.weight hm.choose.1 = 2 then
              (![t + s' 0 * s' 1, t + s' 0 * s' 2, t + s' 0 * s' 3,
                 t + s' 1 * s' 2, t + s' 1 * s' 3, t + s' 2 * s' 3] : Fin 6 → K) (lagW2Idx hm.choose.1)
            else f hm.choose
          else 0
        have hev := congrArg (MvPolynomial.eval a) hrk
        rw [map_zero, eval_aeval_eq, eval_rename] at hev
        refine (congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun v ↦ ?_)).symm.trans hev
        have ha_at (u : NonTop4) : a (lowerInitSub 0 u) =
            if Cube.weight u.1 = 2 then
              (![t + s' 0 * s' 1, t + s' 0 * s' 2, t + s' 0 * s' 3,
                 t + s' 1 * s' 2, t + s' 1 * s' 3, t + s' 2 * s' 3] : Fin 6 → K) (lagW2Idx u.1)
            else f u := by
          have hex : ∃ u' : NonTop4, lowerInitSub 0 u' = lowerInitSub 0 u := ⟨u, rfl⟩
          simp only [a, hex, ↓reduceDIte]
          rw [lowerInitSub_injective 0 hex.choose_spec]
        have ha0 := ha_at (lagW2Sub 0); have ha1 := ha_at (lagW2Sub 1); have ha2 := ha_at (lagW2Sub 2)
        have hw0 : Cube.weight (lagW2Sub 0).1 = 2 := by decide
        have hw1 : Cube.weight (lagW2Sub 1).1 = 2 := by decide
        have hw2 : Cube.weight (lagW2Sub 2).1 = 2 := by decide
        have hi0 : lagW2Idx (lagW2Sub 0).1 = 0 := by decide
        have hi1 : lagW2Idx (lagW2Sub 1).1 = 1 := by decide
        have hi2 : lagW2Idx (lagW2Sub 2).1 = 2 := by decide
        simp only [hw0, hw1, hw2, hi0, hi1, hi2, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at ha0 ha1 ha2
        by_cases hv3 : v = lagW2Sub 3
        · subst hv3
          have hw3 : Cube.weight (lagW2Sub 3).1 = 2 := by decide
          have hi3 : lagW2Idx (lagW2Sub 3).1 = 3 := by decide
          simp only [Function.comp_apply, rank1Slice0_ts, ↓reduceIte, map_add, map_mul, map_sub,
            eval_C, eval_X, ha0, ha1, hw3, hi3, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
          field_simp [hs0']; ring
        · by_cases hv4 : v = lagW2Sub 4
          · subst hv4
            have hw4 : Cube.weight (lagW2Sub 4).1 = 2 := by decide
            have hi4 : lagW2Idx (lagW2Sub 4).1 = 4 := by decide
            have hn43 : lowerInitSub 0 (lagW2Sub 4) ≠ lowerInitSub 0 (lagW2Sub 3) := by decide
            simp only [Function.comp_apply, rank1Slice0_ts, hn43, ↓reduceIte, map_add, map_mul, map_sub,
              eval_C, eval_X, ha0, ha2, hw4, hi4, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
            field_simp [hs0']; ring
          · by_cases hv5 : v = lagW2Sub 5
            · subst hv5
              have hw5 : Cube.weight (lagW2Sub 5).1 = 2 := by decide
              have hi5 : lagW2Idx (lagW2Sub 5).1 = 5 := by decide
              have hn53 : lowerInitSub 0 (lagW2Sub 5) ≠ lowerInitSub 0 (lagW2Sub 3) := by decide
              have hn54 : lowerInitSub 0 (lagW2Sub 5) ≠ lowerInitSub 0 (lagW2Sub 4) := by decide
              have hv5_val : (![t + s' 0 * s' 1, t + s' 0 * s' 2, t + s' 0 * s' 3,
                  t + s' 1 * s' 2, t + s' 1 * s' 3, t + s' 2 * s' 3] : Fin 6 → K) 5 = t + s' 2 * s' 3 := rfl
              simp only [Function.comp_apply, rank1Slice0_ts, hn53, hn54, ↓reduceIte, map_add, map_mul, map_sub,
                eval_C, eval_X, ha1, ha2, hw5, hi5, hv5_val]
              field_simp [hs0']; ring
            · have hn3 : lowerInitSub 0 v ≠ lowerInitSub 0 (lagW2Sub 3) := fun h ↦ hv3 (lowerInitSub_injective 0 h)
              have hn4 : lowerInitSub 0 v ≠ lowerInitSub 0 (lagW2Sub 4) := fun h ↦ hv4 (lowerInitSub_injective 0 h)
              have hn5 : lowerInitSub 0 v ≠ lowerInitSub 0 (lagW2Sub 5) := fun h ↦ hv5 (lowerInitSub_injective 0 h)
              simp only [Function.comp_apply, rank1Slice0_ts, hn3, hn4, hn5, ↓reduceIte, eval_X, ha_at v]
    rw [← hPs_eval s, hPs0, map_zero]
  let Q_F : MvPolynomial NonTop4 K :=
    aeval (fun v : NonTop4 ↦
      if Cube.weight v.1 = 2 then C ((![1, 1, 0, 0, 1, 0] : Fin 6 → K) (lagW2Idx v.1)) else X v) F
  refine ⟨Q_F, sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun f _ ↦ ?_)⟩
  let F6 : MvPolynomial (Fin 6) K :=
    aeval (fun v : NonTop4 ↦ if Cube.weight v.1 = 2 then X (lagW2Idx v.1) else C (f v)) F
  have hF6_eval (w : Fin 6 → K) :
      eval w F6 = eval (fun v : NonTop4 ↦ if Cube.weight v.1 = 2 then w (lagW2Idx v.1) else f v) F := by
    dsimp only [F6]; rw [eval_aeval_eq]
    refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun v ↦ ?_)
    split_ifs <;> simp
  have hF6_MA (k : Fin 6) : F6.degreeOf k ≤ 1 := by
    have hnot (R0 : MvPolynomial NonTop4 K) (hr : lagW2Sub k ∉ R0.vars) :
        (aeval (fun v : NonTop4 ↦ if Cube.weight v.1 = 2 then (X (lagW2Idx v.1) : MvPolynomial (Fin 6) K)
          else C (f v)) R0).degreeOf k = 0 := by
      conv_lhs => rw [R0.as_sum, map_sum]
      have hsum0 (s : Finset (NonTop4 →₀ ℕ)) (hs : ∀ d ∈ s,
          (aeval (fun v : NonTop4 ↦ if Cube.weight v.1 = 2 then (X (lagW2Idx v.1) : MvPolynomial (Fin 6) K)
            else C (f v)) (monomial d (R0.coeff d))).degreeOf k = 0) :
          (∑ d ∈ s, aeval (fun v : NonTop4 ↦ if Cube.weight v.1 = 2 then (X (lagW2Idx v.1) : MvPolynomial (Fin 6) K)
            else C (f v)) (monomial d (R0.coeff d))).degreeOf k = 0 := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          refine Nat.eq_zero_of_le_zero ((degreeOf_add_le k _ _).trans ?_)
          rw [hs a (Finset.mem_insert_self a s), ih fun d hd ↦ hs d (Finset.mem_insert_of_mem hd)]
          simp
      refine hsum0 R0.support fun d hd ↦ ?_
      rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
      simp_rw [map_pow, aeval_X]
      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le k (C (R0.coeff d)) _).trans ?_)
      rw [degreeOf_C, zero_add]
      have hprod0 (s : Finset NonTop4) (hs : ∀ v ∈ s, v ≠ lagW2Sub k) :
          (∏ v ∈ s, (if Cube.weight v.1 = 2 then (X (lagW2Idx v.1) : MvPolynomial (Fin 6) K)
            else C (f v)) ^ d v).degreeOf k = 0 := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le k _ _).trans ?_)
          have ha0 : (if Cube.weight a.1 = 2 then (X (lagW2Idx a.1) : MvPolynomial (Fin 6) K)
              else C (f a)).degreeOf k = 0 := by
            by_cases hw2 : Cube.weight a.1 = 2
            · simp only [hw2, ↓reduceIte]
              have hne : lagW2Idx a.1 ≠ k := fun heq ↦ hs a (Finset.mem_insert_self a s) (by
                apply Subtype.ext; rw [← heq]
                have : ∀ u : Vertex 4, Cube.weight u = 2 → u = lagW2 (lagW2Idx u) := by decide
                exact this a.1 hw2)
              exact MvPolynomial.degreeOf_X_of_ne hne.symm
            · simp [hw2]
          have hpow0 (n : ℕ) : ((if Cube.weight a.1 = 2 then (X (lagW2Idx a.1) : MvPolynomial (Fin 6) K)
              else C (f a)) ^ n).degreeOf k = 0 := by
            induction n with
            | zero => simp
            | succ n ihn =>
              rw [pow_succ]
              refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le k _ _).trans ?_)
              rw [ihn, ha0]
          rw [hpow0 (d a), ih fun v hv ↦ hs v (Finset.mem_insert_of_mem hv)]
      exact (hprod0 d.support fun v hv heq ↦ hr ((mem_vars_iff_mem_support _).mpr ⟨d, hd, heq ▸ hv⟩)).le
    dsimp only [F6]
    conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hFMA (lagW2Sub k))]
    rw [map_add, map_mul, aeval_X]
    have hwk : Cube.weight (lagW2Sub k).1 = 2 := by
      have : ∀ k' : Fin 6, Cube.weight (lagW2Sub k').1 = 2 := by decide
      exact this k
    have hik : lagW2Idx (lagW2Sub k).1 = k := by
      have : ∀ k' : Fin 6, lagW2Idx (lagW2Sub k').1 = k' := by decide
      exact this k
    simp only [hwk, hik, ↓reduceIte]
    have hd1 := hnot (pderiv (lagW2Sub k) F) (notMem_vars_pderiv_of_degreeOf_le_one (hFMA (lagW2Sub k)))
    have hd0 := hnot (evalZeroVar (lagW2Sub k) F) (notMem_vars_evalZeroVar (lagW2Sub k) F)
    refine (degreeOf_add_le k _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le k (X k : MvPolynomial (Fin 6) K) _).trans ?_
      rw [degreeOf_X_self, hd1]
    · rw [hd0]; exact Nat.zero_le 1
  obtain ⟨c, hc⟩ := eq_C_mul_omega6_of_rank1 hF6_MA fun t s ↦ by
    rw [hF6_eval]; exact hvan_all f t s
  have hc_val : c = eval f Q_F := by
    have h1 := congrArg (MvPolynomial.eval ![1, 1, 0, 0, 1, 0]) hc
    have hom1 : eval (![1, 1, 0, 0, 1, 0] : Fin 6 → K) omega6Poly = 1 := by
      rw [eval_omega6Poly]; simp
    rw [map_mul, eval_C, hom1, mul_one] at h1
    rw [← h1, hF6_eval]; dsimp only [Q_F]; rw [eval_aeval_eq]
    refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun v ↦ ?_)
    split_ifs <;> simp
  have hf_eq := congrArg (MvPolynomial.eval (fun k : Fin 6 ↦ f (lagW2Sub k))) hc
  rw [hF6_eval, map_mul, eval_C, hc_val] at hf_eq
  have hfn_id : (fun v : NonTop4 ↦ if Cube.weight v.1 = 2 then f (lagW2Sub (lagW2Idx v.1)) else f v) = f := by
    funext v
    by_cases hw2 : Cube.weight v.1 = 2
    · simp only [hw2, ↓reduceIte]; congr 1; apply Subtype.ext
      have : ∀ u : Vertex 4, Cube.weight u = 2 → lagW2 (lagW2Idx u) = u := by decide
      exact this v.1 hw2
    · simp [hw2]
  rw [hfn_id] at hf_eq
  rw [map_sub, map_mul, omega6W2, eval_rename, hf_eq]
  change eval f Q_F * eval (f ∘ lagW2Sub) omega6Poly - eval (f ∘ lagW2Sub) omega6Poly * eval f Q_F = 0
  ring

/-- **Individual `Ω₆`-Nondivisibility of `topBSub P` (`not_omega6W2_dvd_topBSub`):**
For EVERY `AllDegCandidate P` over ANY infinite field `K`, `¬ (omega6W2 ∣ topBSub P)`! -/
theorem not_omega6W2_dvd_topBSub [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : ¬ (omega6W2 (K := K) ∣ topBSub P) := by
  intro hdvdB
  have hndvdA : ¬ omega6W2 ∣ topASub P := fun hdvdA ↦ not_omega6W2_dvd_both_topAB h hdvdA hdvdB
  have hA1 : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) v
  have hB1 : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le h.multiAffine v
  obtain ⟨t, s0, hs0, hA0_ne⟩ := exists_ts_rank1Slice0_ne_zero_of_not_omega6_dvd hA1 hndvdA
  have hA0_rk : aeval (rank1Slice0_ts t s0) (lowerA4 (polyFn P) 0) ≠ 0 := by
    rwa [lowerA4_eq_rename_topASub h.multiAffine 0]
  have hB0_rk : aeval (rank1Slice0_ts t s0) (lowerB4 (polyFn P) 0) = 0 := by
    obtain ⟨q, hq⟩ := hdvdB
    rw [lowerB4_eq_rename_topBSub h.multiAffine 0, hq, map_mul, map_mul]
    have hom0 : aeval (rank1Slice0_ts t s0) (rename (lowerInitSub 0) omega6W2) = 0 :=
      CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial (InitialVertex 4) K) ≠ 0)
        fun a _ ↦ by
          rw [eval_aeval_eq, omega6W2, eval_rename, eval_rename]
          exact eval_rank1Slice0_ts_omega6 t s0 hs0 a
    rw [hom0, zero_mul]
  have hcross_eq : aeval (rank1Slice0_ts t s0) (lowerA4 (polyFn P) 0) *
      aeval (rank1Slice0_ts t s0)
        (clearedUpper1 P (evalZeroVar w3_0Sub (topASub P)) * upperB4 (polyFn P) 0 -
         clearedUpper1 P (evalZeroVar w3_0Sub (topBSub P)) * upperA4 (polyFn P) 0) = 0 := by
    have hcr := congrArg (aeval (rank1Slice0_ts t s0))
      (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent 1 0)
    rw [map_zero, crossPoly4, (upperAB4_one_expand h).1, (upperAB4_one_expand h).2] at hcr
    simp only [map_sub, map_mul, hB0_rk, zero_mul, sub_zero] at hcr ⊢
    linear_combination -hcr
  have hcross0 := (mul_eq_zero.mp hcross_eq).resolve_left hA0_rk
  have hev0_MA (F : MvPolynomial NonTop4 K) (hF1 : ∀ v : NonTop4, F.degreeOf v ≤ 1) (v : NonTop4) :
      (evalZeroVar w3_0Sub F).degreeOf v ≤ 1 := by
    by_cases hv : v = w3_0Sub
    · subst hv
      have h0 : (evalZeroVar w3_0Sub F).degreeOf w3_0Sub = 0 :=
        Classical.byContradiction fun hne ↦ notMem_vars_evalZeroVar w3_0Sub F
          (mem_vars_iff_degreeOf_ne_zero.mpr hne)
      omega
    · have hsub : evalZeroVar w3_0Sub F = F - X w3_0Sub * pderiv w3_0Sub F := by
        linear_combination -(eq_X_mul_pderiv_add_evalZeroVar (hF1 w3_0Sub))
      rw [hsub, sub_eq_add_neg]
      refine (degreeOf_add_le v _ _).trans (max_le (hF1 v) ?_)
      rw [degreeOf_neg]
      refine (degreeOf_mul_le v _ _).trans ?_
      rw [MvPolynomial.degreeOf_X_of_ne hv, zero_add]
      exact (degreeOf_pderiv_le' w3_0Sub v F).trans (hF1 v)
  obtain ⟨hA0, hB0⟩ := vanish_Q_of_cross_on_rank1_ts t s0 hs0 h (hev0_MA _ hA1) (hev0_MA _ hB1)
    (notMem_vars_evalZeroVar w3_0Sub _) (notMem_vars_evalZeroVar w3_0Sub _) hcross0
  have hdvdXA : (X w3_0Sub : MvPolynomial NonTop4 K) ∣ topASub P :=
    ⟨pderiv w3_0Sub (topASub P), by conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hA1 w3_0Sub)]; rw [hA0, add_zero]⟩
  have hdvdXB : (X w3_0Sub : MvPolynomial NonTop4 K) ∣ topBSub P :=
    ⟨pderiv w3_0Sub (topBSub P), by conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hB1 w3_0Sub)]; rw [hB0, add_zero]⟩
  have hXu : IsUnit (X w3_0Sub : MvPolynomial NonTop4 K) :=
    (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).2.2 _ hdvdXA hdvdXB
  have h0 := hXu.map (MvPolynomial.eval (0 : NonTop4 → K))
  simp at h0

/-- **Individual `Ω₆`-Nondivisibility of `topASub P` (`not_omega6W2_dvd_topASub`):**
For EVERY `AllDegCandidate P` over ANY infinite field `K`, `¬ (omega6W2 ∣ topASub P)`! -/
theorem not_omega6W2_dvd_topASub [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : ¬ (omega6W2 (K := K) ∣ topASub P) := by
  intro hdvdA
  have hndvdB : ¬ omega6W2 ∣ topBSub P := not_omega6W2_dvd_topBSub h
  have hA1 : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) v
  have hB1 : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le h.multiAffine v
  obtain ⟨t, s0, hs0, hB0_ne⟩ := exists_ts_rank1Slice0_ne_zero_of_not_omega6_dvd hB1 hndvdB
  have hB0_rk : aeval (rank1Slice0_ts t s0) (lowerB4 (polyFn P) 0) ≠ 0 := by
    rwa [lowerB4_eq_rename_topBSub h.multiAffine 0]
  have hA0_rk : aeval (rank1Slice0_ts t s0) (lowerA4 (polyFn P) 0) = 0 := by
    obtain ⟨q, hq⟩ := hdvdA
    rw [lowerA4_eq_rename_topASub h.multiAffine 0, hq, map_mul, map_mul]
    have hom0 : aeval (rank1Slice0_ts t s0) (rename (lowerInitSub 0) omega6W2) = 0 :=
      CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial (InitialVertex 4) K) ≠ 0)
        fun a _ ↦ by
          rw [eval_aeval_eq, omega6W2, eval_rename, eval_rename]
          exact eval_rank1Slice0_ts_omega6 t s0 hs0 a
    rw [hom0, zero_mul]
  have hcross_eq : aeval (rank1Slice0_ts t s0) (lowerB4 (polyFn P) 0) *
      aeval (rank1Slice0_ts t s0)
        (clearedUpper1 P (pderiv w3_0Sub (topASub P)) * upperB4 (polyFn P) 0 -
         clearedUpper1 P (pderiv w3_0Sub (topBSub P)) * upperA4 (polyFn P) 0) = 0 := by
    have hcr := congrArg (aeval (rank1Slice0_ts t s0))
      (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent 1 0)
    rw [map_zero, crossPoly4, (upperAB4_one_expand h).1, (upperAB4_one_expand h).2] at hcr
    simp only [map_sub, map_mul, hA0_rk, zero_mul, zero_sub] at hcr ⊢
    linear_combination hcr
  have hcross0 := (mul_eq_zero.mp hcross_eq).resolve_left hB0_rk
  obtain ⟨hpdA, hpdB⟩ := vanish_Q_of_cross_on_rank1_ts t s0 hs0 h
    (fun v ↦ (degreeOf_pderiv_le' w3_0Sub v _).trans (hA1 v))
    (fun v ↦ (degreeOf_pderiv_le' w3_0Sub v _).trans (hB1 v))
    (notMem_vars_pderiv_of_degreeOf_le_one (hA1 w3_0Sub))
    (notMem_vars_pderiv_of_degreeOf_le_one (hB1 w3_0Sub)) hcross0
  exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine w3_0Sub
    (by simp [wronskianSub, hpdA, hpdB])

end IndividualOmega6NonDvd

section FourDirBezoutEngine

variable {K : Type*} [Field K]

/-- Weight-1 index `lagW1Idx : Vertex 4 → Fin 4` (inverse to `lagW1`). -/
def lagW1Idx (v : Vertex 4) : Fin 4 :=
  if v 0 then 0 else if v 1 then 1 else if v 2 then 2 else 3

theorem lagW1_ne_top4V (m : Fin 4) : lagW1 m ≠ top4V := by
  revert m; decide

/-- The `m`-th weight-1 vertex of `NonTop4`. -/
def lagW1Sub (m : Fin 4) : NonTop4 := ⟨lagW1 m, lagW1_ne_top4V m⟩

theorem lagW1Idx_lagW1 (m : Fin 4) : lagW1Idx (lagW1 m) = m := by
  revert m; decide

theorem lagW1_lagW1Idx {v : Vertex 4} (hv : Cube.weight v = 1) : lagW1 (lagW1Idx v) = v := by
  revert v hv; decide

/-- The `m`-th weight-3 vertex of `NonTop4`. -/
def w3Sub (m : Fin 4) : NonTop4 := ⟨lagW3 m, lagW3_ne_top4V m⟩

/-- General cleared upper-face substitution for ANY distinct pair `(i, j₀)` in `Fin 5`:
substitutes the 3 weight-3 vertices `w3Sub k` (`k ≠ dIdx i j₀`) of `upper i` by
`-lowerB4 (i.succAbove k) / lowerA4 (i.succAbove k)` cleared by `∏_{k ≠ dIdx i j₀} lowerA4 (i.succAbove k)`. -/
noncomputable def clearedUpperPair (P : MvPolynomial (Vertex 4) K) (i j₀ : Fin 5)
    (Q : MvPolynomial NonTop4 K) : MvPolynomial (InitialVertex 4) K :=
  ∑ m ∈ Q.support, C (Q.coeff m) *
    (∏ k ∈ Finset.univ.erase (dIdx i j₀),
      if m (w3Sub k) = 0 then lowerA4 (polyFn P) (i.succAbove k)
      else -lowerB4 (polyFn P) (i.succAbove k)) *
    ∏ v ∈ (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3),
      if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then
        (X ⟨Fin.insertNth i true v.1, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ (m v)
      else 1

theorem eval_clearedUpperPair {P : MvPolynomial (Vertex 4) K} {i j₀ : Fin 5} (_hij : i ≠ j₀)
    {Q : MvPolynomial NonTop4 K} (hQ1 : ∀ v : NonTop4, Q.degreeOf v ≤ 1)
    (hnot : w3Sub (dIdx i j₀) ∉ Q.vars) (a : InitialData 4 K)
    (hA : ∀ k : Fin 4, k ≠ dIdx i j₀ → eval a (lowerA4 (polyFn P) (i.succAbove k)) ≠ 0) :
    eval a (clearedUpperPair P i j₀ Q) =
      (∏ k ∈ Finset.univ.erase (dIdx i j₀), eval a (lowerA4 (polyFn P) (i.succAbove k))) *
      eval (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then a ⟨_, hw⟩
        else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth i true v.1))) /
              eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))) Q := by
  let prof : NonTop4 → K := fun v ↦
    if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then a ⟨_, hw⟩
    else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth i true v.1))) /
          eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))
  dsimp only [clearedUpperPair]
  rw [map_sum]
  conv_rhs => rw [Q.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm0 : m (w3Sub (dIdx i j₀)) = 0 := by
    by_contra hne
    exact hnot ((mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩)
  have hprof_k (k : Fin 4) :
      prof (w3Sub k) = -eval a (lowerB4 (polyFn P) (i.succAbove k)) / eval a (lowerA4 (polyFn P) (i.succAbove k)) := by
    dsimp only [prof, w3Sub]
    have hnot_lt : ¬ Cube.weight (Fin.insertNth i true (lagW3 k)) < 4 := by
      have : ∀ i' : Fin 5, ∀ k' : Fin 4, ¬ Cube.weight (Fin.insertNth i' true (lagW3 k')) < 4 := by decide
      exact this i k
    have hmc : missCoord (Fin.insertNth i true (lagW3 k)) = i.succAbove k := by
      have : ∀ i' : Fin 5, ∀ k' : Fin 4, missCoord (Fin.insertNth i' true (lagW3 k')) = i'.succAbove k' := by decide
      exact this i k
    simp only [hnot_lt, ↓reduceDIte, hmc]
  have hterm (k : Fin 4) (hk : k ∈ Finset.univ.erase (dIdx i j₀)) :
      eval a (if m (w3Sub k) = 0 then lowerA4 (polyFn P) (i.succAbove k)
              else -lowerB4 (polyFn P) (i.succAbove k)) =
      eval a (lowerA4 (polyFn P) (i.succAbove k)) * (prof (w3Sub k)) ^ (m (w3Sub k)) := by
    have hle : m (w3Sub k) ≤ 1 := (monomial_le_degreeOf (w3Sub k) hm).trans (hQ1 (w3Sub k))
    have hAk := hA k (Finset.ne_of_mem_erase hk)
    rw [hprof_k k]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · simp [h0]
    · simp only [h1, Nat.one_ne_zero, ↓reduceIte, pow_one, map_neg]
      rw [mul_div_cancel₀ _ hAk]
  have hprod_w3 :
      eval a (∏ k ∈ Finset.univ.erase (dIdx i j₀),
        if m (w3Sub k) = 0 then lowerA4 (polyFn P) (i.succAbove k)
        else -lowerB4 (polyFn P) (i.succAbove k)) =
      (∏ k ∈ Finset.univ.erase (dIdx i j₀), eval a (lowerA4 (polyFn P) (i.succAbove k))) *
      (∏ k ∈ Finset.univ.erase (dIdx i j₀), (prof (w3Sub k)) ^ (m (w3Sub k))) := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hterm
  have hprod_eval : eval prof (monomial m (Q.coeff m)) =
      Q.coeff m *
      (∏ k ∈ Finset.univ.erase (dIdx i j₀), (prof (w3Sub k)) ^ (m (w3Sub k))) *
      ∏ v ∈ (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3), (prof v) ^ (m v) := by
    rw [eval_monomial, Finsupp.prod]
    rw [Finset.prod_subset (Finset.subset_univ m.support) (fun v _ hv ↦ by
      rw [Finsupp.notMem_support_iff.mp hv, pow_zero])]
    have hpart : (Finset.univ : Finset NonTop4) =
        (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3) ∪
        Finset.image w3Sub Finset.univ := by
      ext v; revert v; decide
    have hdisj : Disjoint (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3)
        (Finset.image w3Sub Finset.univ) := by decide
    have hinj : Function.Injective w3Sub := fun a b h ↦ by
      revert a b h; decide
    have hw3_eq : (∏ v ∈ Finset.image w3Sub Finset.univ, (prof v) ^ (m v)) =
        ∏ k ∈ Finset.univ.erase (dIdx i j₀), (prof (w3Sub k)) ^ (m (w3Sub k)) := by
      rw [Finset.prod_image (fun a _ b _ h ↦ hinj h)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (dIdx i j₀)), hm0, pow_zero, one_mul]
    conv_lhs => rw [hpart, Finset.prod_union hdisj, hw3_eq]
    ring
  have hprod_lt3 : eval a (∏ v ∈ (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3),
        if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then
          (X ⟨Fin.insertNth i true v.1, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ (m v)
        else 1) =
      ∏ v ∈ (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3), (prof v) ^ (m v) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hw : Cube.weight (Fin.insertNth i true v.1) < 4 := by
      have : ∀ i' : Fin 5, ∀ u : NonTop4, Cube.weight u.1 < 3 → Cube.weight (Fin.insertNth i' true u.1) < 4 := by decide
      exact this i v hv
    simp only [hw, ↓reduceDIte, map_pow, eval_X, prof]
  rw [map_mul, map_mul, eval_C, hprod_w3, hprod_lt3, hprod_eval]
  ring

/-- General linear expansion of `(upperA4 i, upperB4 i)` in `(lowerA4 j₀, lowerB4 j₀)` for ANY `i ≠ j₀`! -/
theorem upperAB4_pair_expand [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {i j₀ : Fin 5} (hij : i ≠ j₀) :
    upperA4 (polyFn P) i =
      lowerA4 (polyFn P) j₀ * clearedUpperPair P i j₀ (evalZeroVar (w3Sub (dIdx i j₀)) (topASub P)) -
      lowerB4 (polyFn P) j₀ * clearedUpperPair P i j₀ (pderiv (w3Sub (dIdx i j₀)) (topASub P)) ∧
    upperB4 (polyFn P) i =
      lowerA4 (polyFn P) j₀ * clearedUpperPair P i j₀ (evalZeroVar (w3Sub (dIdx i j₀)) (topBSub P)) -
      lowerB4 (polyFn P) j₀ * clearedUpperPair P i j₀ (pderiv (w3Sub (dIdx i j₀)) (topBSub P)) := by
  have hA1 : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) v
  have hB1 : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le h.multiAffine v
  have hA_ne : topASub P ≠ 0 := fun h0 ↦
    wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine w3_0Sub (by simp [wronskianSub, h0])
  have hG_ne : (∏ k : Fin 5, lowerA4 (polyFn P) k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
      rw [lowerA4_eq_rename_topASub h.multiAffine k]
      intro h0
      exact hA_ne (rename_injective _ (lowerInitSub_injective k) (by rw [h0, map_zero]))
  have hexpand (Q : MvPolynomial NonTop4 K) (hQ1 : ∀ v : NonTop4, Q.degreeOf v ≤ 1)
      (U : MvPolynomial (InitialVertex 4) K)
      (hU : ∀ a : InitialData 4 K, (∀ k : Fin 5, k ≠ i → eval a (lowerA4 (polyFn P) k) ≠ 0) →
        eval a U = (∏ k ∈ Finset.univ.erase i, eval a (lowerA4 (polyFn P) k)) *
          eval (fun v : NonTop4 ↦
            if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then a ⟨_, hw⟩
            else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth i true v.1))) /
                  eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))) Q) :
      U = lowerA4 (polyFn P) j₀ * clearedUpperPair P i j₀ (evalZeroVar (w3Sub (dIdx i j₀)) Q) -
          lowerB4 (polyFn P) j₀ * clearedUpperPair P i j₀ (pderiv (w3Sub (dIdx i j₀)) Q) := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun a haG ↦ ?_)
    rw [map_prod, Finset.prod_ne_zero_iff] at haG
    have hAk (k : Fin 5) : eval a (lowerA4 (polyFn P) k) ≠ 0 := haG k (Finset.mem_univ k)
    let w3ij := w3Sub (dIdx i j₀)
    have hpd_MA : ∀ v : NonTop4, (pderiv w3ij Q).degreeOf v ≤ 1 := fun v ↦
      (degreeOf_pderiv_le' w3ij v Q).trans (hQ1 v)
    have hev0_MA : ∀ v : NonTop4, (evalZeroVar w3ij Q).degreeOf v ≤ 1 := fun v ↦ by
      by_cases hv : v = w3ij
      · subst hv
        have h0 : (evalZeroVar w3ij Q).degreeOf w3ij = 0 :=
          Classical.byContradiction fun hne ↦ notMem_vars_evalZeroVar w3ij Q
            (mem_vars_iff_degreeOf_ne_zero.mpr hne)
        omega
      · have hsub : evalZeroVar w3ij Q = Q - X w3ij * pderiv w3ij Q := by
          linear_combination -(eq_X_mul_pderiv_add_evalZeroVar (hQ1 w3ij))
        rw [hsub, sub_eq_add_neg]
        refine (degreeOf_add_le v _ _).trans (max_le (hQ1 v) ?_)
        rw [degreeOf_neg]
        refine (degreeOf_mul_le v _ _).trans ?_
        rw [MvPolynomial.degreeOf_X_of_ne hv, zero_add]
        exact hpd_MA v
    rw [map_sub, map_sub, map_mul, map_mul,
      hU a (fun k _ ↦ hAk k),
      eval_clearedUpperPair hij hev0_MA (notMem_vars_evalZeroVar w3ij Q) a (fun k _ ↦ hAk _),
      eval_clearedUpperPair hij hpd_MA (notMem_vars_pderiv_of_degreeOf_le_one (hQ1 w3ij)) a (fun k _ ↦ hAk _)]
    have hprod_eq : (∏ k ∈ Finset.univ.erase i, eval a (lowerA4 (polyFn P) k)) =
        eval a (lowerA4 (polyFn P) j₀) *
        (∏ k ∈ Finset.univ.erase (dIdx i j₀), eval a (lowerA4 (polyFn P) (i.succAbove k))) := by
      have hbi : Finset.univ.erase i = Finset.image i.succAbove Finset.univ := by
        ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
        exact ⟨fun h ↦ Fin.exists_succAbove_eq h, fun ⟨k, hk⟩ ↦ hk ▸ Fin.succAbove_ne i k⟩
      rw [hbi, Finset.prod_image (fun a _ b _ h ↦ Fin.succAbove_right_injective h),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (dIdx i j₀))]
      have hsucc : i.succAbove (dIdx i j₀) = j₀ := by
        have : ∀ i' j' : Fin 5, i' ≠ j' → i'.succAbove (dIdx i' j') = j' := by decide
        exact this i j₀ hij
      rw [hsucc]
    rw [hprod_eq]
    set prof : NonTop4 → K := fun v ↦
      if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then a ⟨_, hw⟩
      else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth i true v.1))) /
            eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))
    have hQeq := congrArg (MvPolynomial.eval prof) (eq_X_mul_pderiv_add_evalZeroVar (hQ1 w3ij))
    rw [map_add, map_mul, eval_X] at hQeq
    have hprof_ij : prof w3ij = -eval a (lowerB4 (polyFn P) j₀) / eval a (lowerA4 (polyFn P) j₀) := by
      dsimp only [prof, w3ij, w3Sub]
      have hnot : ¬ Cube.weight (Fin.insertNth i true (lagW3 (dIdx i j₀))) < 4 := by
        have : ∀ i' j' : Fin 5, i' ≠ j' → ¬ Cube.weight (Fin.insertNth i' true (lagW3 (dIdx i' j'))) < 4 := by decide
        exact this i j₀ hij
      have hmc : missCoord (Fin.insertNth i true (lagW3 (dIdx i j₀))) = j₀ := by
        have : ∀ i' j' : Fin 5, i' ≠ j' → missCoord (Fin.insertNth i' true (lagW3 (dIdx i' j'))) = j' := by decide
        exact this i j₀ hij
      simp only [hnot, ↓reduceDIte, hmc]
    rw [hQeq, hprof_ij]
    have hAj0 := hAk j₀
    field_simp [hAj0]
    ring
  exact ⟨hexpand (topASub P) hA1 (upperA4 (polyFn P) i)
      (fun a ha ↦ eval_upperA4_of_lowerA4_ne_zero h.multiAffine a i ha),
    hexpand (topBSub P) hB1 (upperB4 (polyFn P) i)
      (fun a ha ↦ eval_upperB4_of_lowerA4_ne_zero h.multiAffine a i ha)⟩

/-- General Bézout multipliers `M_{j₀, i}` and `N_{j₀, i}` satisfying `M * lowerB4 j₀ = N * lowerA4 j₀`! -/
noncomputable def leafAlphaBezoutMPair (P : MvPolynomial (Vertex 4) K) (j₀ i : Fin 5) :
    MvPolynomial (InitialVertex 4) K :=
  clearedUpperPair P i j₀ (pderiv (w3Sub (dIdx i j₀)) (topASub P)) * upperB4 (polyFn P) j₀ -
  clearedUpperPair P i j₀ (pderiv (w3Sub (dIdx i j₀)) (topBSub P)) * upperA4 (polyFn P) j₀

noncomputable def leafAlphaBezoutNPair (P : MvPolynomial (Vertex 4) K) (j₀ i : Fin 5) :
    MvPolynomial (InitialVertex 4) K :=
  clearedUpperPair P i j₀ (evalZeroVar (w3Sub (dIdx i j₀)) (topASub P)) * upperB4 (polyFn P) j₀ -
  clearedUpperPair P i j₀ (evalZeroVar (w3Sub (dIdx i j₀)) (topBSub P)) * upperA4 (polyFn P) j₀

theorem leafAlphaBezoutPair_identity [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {j₀ i : Fin 5} (hji : j₀ ≠ i) :
    leafAlphaBezoutMPair P j₀ i * lowerB4 (polyFn P) j₀ =
      leafAlphaBezoutNPair P j₀ i * lowerA4 (polyFn P) j₀ := by
  have hcr := crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent i j₀
  rw [crossPoly4, (upperAB4_pair_expand h hji.symm).1, (upperAB4_pair_expand h hji.symm).2] at hcr
  dsimp only [leafAlphaBezoutMPair, leafAlphaBezoutNPair]
  linear_combination hcr

/-- The 4-direction `W₁`-perturbation on `lower j₀` in `Polynomial (MvPolynomial (InitialVertex 4 ⊕ Fin 4) K)`:
sends `lowerInitSub j₀ (lagW1Sub m)` to `C (X (Sum.inl (lowerInitSub j₀ lagW1_0))) + C (X (Sum.inr m)) * t`,
and leaves every other vertex `w` of `InitialVertex 4` as `C (X (Sum.inl w))`! -/
noncomputable def w1Perturb4Sub (j₀ : Fin 5) (w : InitialVertex 4) :
    Polynomial (MvPolynomial (InitialVertex 4 ⊕ Fin 4) K) :=
  if h : ∃ m : Fin 4, lowerInitSub j₀ (lagW1Sub m) = w then
    Polynomial.C (X (Sum.inl (lowerInitSub j₀ lagW1_0))) + Polynomial.C (X (Sum.inr h.choose)) * Polynomial.X
  else
    Polynomial.C (X (Sum.inl w))

theorem w1Perturb4Sub_lowerInit (j₀ : Fin 5) (v : NonTop4) :
    w1Perturb4Sub (K := K) j₀ (lowerInitSub j₀ v) =
      if Cube.weight v.1 = 1 then
        Polynomial.C (X (Sum.inl (lowerInitSub j₀ lagW1_0))) +
          Polynomial.C (X (Sum.inr (lagW1Idx v.1))) * Polynomial.X
      else Polynomial.C (X (Sum.inl (lowerInitSub j₀ v))) := by
  dsimp only [w1Perturb4Sub]
  by_cases hw1 : Cube.weight v.1 = 1
  · have hex : ∃ m : Fin 4, lowerInitSub j₀ (lagW1Sub m) = lowerInitSub j₀ v :=
      ⟨lagW1Idx v.1, congrArg (lowerInitSub j₀) (Subtype.ext (lagW1_lagW1Idx hw1))⟩
    simp only [hw1, hex, ↓reduceIte, ↓reduceDIte]
    have hch : hex.choose = lagW1Idx v.1 := by
      have h1 := lowerInitSub_injective j₀ hex.choose_spec
      have h2 := congrArg (fun u : NonTop4 ↦ lagW1Idx u.1) h1
      simpa [lagW1Sub, lagW1Idx_lagW1] using h2
    rw [hch]
  · have hnex : ¬ ∃ m : Fin 4, lowerInitSub j₀ (lagW1Sub m) = lowerInitSub j₀ v := by
      rintro ⟨m, hm⟩
      have h1 := lowerInitSub_injective j₀ hm
      have h2 : Cube.weight (lagW1Sub m).1 = 1 := by
        have : ∀ m' : Fin 4, Cube.weight (lagW1Sub m').1 = 1 := by decide
        exact this m
      rw [← h1] at hw1; exact hw1 h2
    simp only [hw1, hnex, ↓reduceIte, ↓reduceDIte]

/-- Coprimality of `rename ι A` and `rename ι B` under ANY injective map `ι : α → β`! -/
theorem coprime_rename_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A B : MvPolynomial α K} (hA0 : A ≠ 0)
    (hcop : ∀ d : MvPolynomial α K, d ∣ A → d ∣ B → IsUnit d)
    {ι : α → β} (hι : Function.Injective ι) :
    ∀ d : MvPolynomial β K, d ∣ rename ι A → d ∣ rename ι B → IsUnit d := by
  classical
  rintro d ⟨qA, hqA⟩ ⟨qB, hqB⟩
  have hvars_sub (p : MvPolynomial β K) (q : MvPolynomial β K)
      (hpq : rename ι A = p * q) : p.vars ⊆ Finset.image ι A.vars := by
    intro b hb
    have hdeg_pos : 0 < p.degreeOf b := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hb)
    have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hb
    have hq0 : q ≠ 0 := fun h ↦ by
      rw [h, mul_zero] at hpq
      exact hA0 (rename_injective ι hι (by rw [hpq, map_zero]))
    have hdeg_mul := degreeOf_mul_eq hp0 hq0 (n := b)
    rw [← hpq] at hdeg_mul
    have hb_mem : b ∈ (rename ι A).vars := mem_vars_iff_degreeOf_ne_zero.mpr (by omega)
    exact vars_rename ι A hb_mem
  have hd_vars := hvars_sub d qA hqA
  let proj : β → MvPolynomial α K := fun b ↦
    if h : ∃ a : α, ι a = b then X h.choose else 0
  have hproj_rename (p : MvPolynomial α K) : aeval proj (rename ι p) = p := by
    rw [aeval_rename]
    have hfn : proj ∘ ι = X := by
      funext a
      have hex : ∃ a' : α, ι a' = ι a := ⟨a, rfl⟩
      simp only [Function.comp_apply, proj, hex, ↓reduceDIte]
      rw [hι hex.choose_spec]
    rw [hfn, aeval_X_left]; rfl
  have hd_eq : d = rename ι (aeval proj d) := by
    conv_lhs => rw [d.as_sum]
    conv_rhs => rw [d.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [monomial_eq, map_mul, map_mul, aeval_C, algebraMap_eq, rename_C, Finsupp.prod, map_prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    rw [map_pow, map_pow]
    have hb_im : b ∈ Finset.image ι A.vars := hd_vars ((mem_vars_iff_mem_support _).mpr ⟨m, hm, hb⟩)
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb_im
    have hex : ∃ a' : α, ι a' = ι a := ⟨a, rfl⟩
    simp only [aeval_X, proj, hex, ↓reduceDIte, rename_X]
    rw [hι hex.choose_spec]
  have hdA : aeval proj d ∣ A := ⟨aeval proj qA, by
    have := congrArg (aeval proj) hqA; rwa [hproj_rename, map_mul] at this⟩
  have hdB : aeval proj d ∣ B := ⟨aeval proj qB, by
    have := congrArg (aeval proj) hqB; rwa [hproj_rename, map_mul] at this⟩
  have hu : IsUnit (aeval proj d) := hcop (aeval proj d) hdA hdB
  rw [hd_eq]
  exact hu.map (rename ι)

/-- **4-Direction `W₁`-Perturbation Coprimality Theorem (`isCoprime_evalPoly4_lowerAB`):**
For EVERY `AllDegCandidate P` over ANY infinite field `K` and EVERY `j₀ : Fin 5`, if the `t = 0`
specialization `aeval (w1Perturb4Sub j₀) (lowerA4 j₀)` has nonzero constant term, then
`A_{j₀}(t), B_{j₀}(t) ∈ R[t]` are coprime in `(FractionRing R)[t]`! -/
theorem isCoprime_evalPoly4_lowerAB [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (j₀ : Fin 5)
    (hA0_ne : (aeval (w1Perturb4Sub (K := K) j₀) (lowerA4 (polyFn P) j₀)).coeff 0 ≠ 0) :
    IsCoprime
      ((aeval (w1Perturb4Sub (K := K) j₀) (lowerA4 (polyFn P) j₀)).map
        (algebraMap (MvPolynomial (InitialVertex 4 ⊕ Fin 4) K)
          (FractionRing (MvPolynomial (InitialVertex 4 ⊕ Fin 4) K))))
      ((aeval (w1Perturb4Sub (K := K) j₀) (lowerB4 (polyFn P) j₀)).map
        (algebraMap (MvPolynomial (InitialVertex 4 ⊕ Fin 4) K)
          (FractionRing (MvPolynomial (InitialVertex 4 ⊕ Fin 4) K)))) := by
  classical
  let R := MvPolynomial (InitialVertex 4 ⊕ Fin 4) K
  let FR := FractionRing R
  let ιR := algebraMap R FR
  let _ : NormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid
  let _ : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  let Ap : Polynomial R := aeval (w1Perturb4Sub (K := K) j₀) (lowerA4 (polyFn P) j₀)
  let Bp : Polynomial R := aeval (w1Perturb4Sub (K := K) j₀) (lowerB4 (polyFn P) j₀)
  -- Step 1: `eval 1 Ap` and `eval 1 Bp` have NO nonunit common divisor in `R`!
  have hcop1 : ∀ d : R, d ∣ Polynomial.eval 1 Ap → d ∣ Polynomial.eval 1 Bp → IsUnit d := by
    let x1Var : InitialVertex 4 ⊕ Fin 4 := Sum.inl (lowerInitSub j₀ lagW1_0)
    let Φ_fwd : R →ₐ[K] R := aeval (fun s : InitialVertex 4 ⊕ Fin 4 ↦
      match s with
      | Sum.inl w => X (Sum.inl w)
      | Sum.inr m => X (Sum.inr m) - X x1Var)
    let Φ_bwd : R →ₐ[K] R := aeval (fun s : InitialVertex 4 ⊕ Fin 4 ↦
      match s with
      | Sum.inl w => X (Sum.inl w)
      | Sum.inr m => X (Sum.inr m) + X x1Var)
    have hΦ_inv : Φ_bwd.comp Φ_fwd = AlgHom.id K R := by
      apply MvPolynomial.algHom_ext; intro s
      cases s with
      | inl w =>
        dsimp only [AlgHom.comp_apply, AlgHom.id_apply, Φ_fwd, Φ_bwd, R]
        rw [aeval_X, aeval_X]
      | inr m =>
        dsimp only [AlgHom.comp_apply, AlgHom.id_apply, Φ_fwd, Φ_bwd, R]
        rw [aeval_X, map_sub, aeval_X, aeval_X]; ring
    let ι₁ : NonTop4 → InitialVertex 4 ⊕ Fin 4 := fun v ↦
      if Cube.weight v.1 = 1 then Sum.inr (lagW1Idx v.1) else Sum.inl (lowerInitSub j₀ v)
    have hι₁_inj : Function.Injective ι₁ := by
      intro u v heq
      dsimp only [ι₁] at heq
      by_cases hu : Cube.weight u.1 = 1 <;> by_cases hv : Cube.weight v.1 = 1
      · simp only [hu, hv, ↓reduceIte] at heq
        apply Subtype.ext
        rw [← lagW1_lagW1Idx hu, ← lagW1_lagW1Idx hv, Sum.inr.inj heq]
      · simp only [hu, hv, ↓reduceIte] at heq; exact absurd heq Sum.inr_ne_inl
      · simp only [hu, hv, ↓reduceIte] at heq; exact absurd heq Sum.inl_ne_inr
      · simp only [hu, hv, ↓reduceIte] at heq; exact lowerInitSub_injective j₀ (Sum.inl.inj heq)
    have hΦ_eval1 (F : MvPolynomial NonTop4 K) :
        Φ_fwd (Polynomial.eval 1 (aeval (w1Perturb4Sub (K := K) j₀) (rename (lowerInitSub j₀) F))) =
          rename ι₁ F := by
      let ev1 : Polynomial R →ₐ[K] R :=
        { toRingHom := Polynomial.evalRingHom 1
          commutes' := fun c ↦ by
            change Polynomial.eval 1 (Polynomial.C (MvPolynomial.C c)) = MvPolynomial.C c
            simp }
      change (Φ_fwd.comp (ev1.comp ((aeval (w1Perturb4Sub (K := K) j₀)).comp (rename (lowerInitSub j₀))))) F =
        rename ι₁ F
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun v ↦ ?_) F
      simp only [AlgHom.comp_apply, rename_X, aeval_X, w1Perturb4Sub_lowerInit]
      dsimp only [ev1, Φ_fwd, ι₁, R]
      rw [rename_X]
      by_cases hw1 : Cube.weight v.1 = 1
      · simp only [hw1, ↓reduceIte]
        change Φ_fwd (Polynomial.eval 1 (Polynomial.C (X x1Var) + Polynomial.C (X (Sum.inr (lagW1Idx v.1))) * Polynomial.X)) =
          X (Sum.inr (lagW1Idx v.1))
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one, map_add]
        dsimp only [Φ_fwd, R]; rw [aeval_X, aeval_X]; dsimp only [x1Var]; ring
      · simp only [hw1, ↓reduceIte]
        change Φ_fwd (Polynomial.eval 1 (Polynomial.C (X (Sum.inl (lowerInitSub j₀ v))))) =
          X (Sum.inl (lowerInitSub j₀ v))
        rw [Polynomial.eval_C]; dsimp only [Φ_fwd, R]; exact aeval_X _ _
    intro d hdA hdB
    have hA_ne : topASub P ≠ 0 := fun h0 ↦
      wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine w3_0Sub (by simp [wronskianSub, h0])
    have hdA' : Φ_fwd d ∣ rename ι₁ (topASub P) := by
      rw [← hΦ_eval1 (topASub P), ← lowerA4_eq_rename_topASub h.multiAffine j₀]
      exact map_dvd Φ_fwd hdA
    have hdB' : Φ_fwd d ∣ rename ι₁ (topBSub P) := by
      rw [← hΦ_eval1 (topBSub P), ← lowerB4_eq_rename_topBSub h.multiAffine j₀]
      exact map_dvd Φ_fwd hdB
    have hu' : IsUnit (Φ_fwd d) :=
      coprime_rename_of_injective hA_ne
        (fun e heA heB ↦ (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).2.2 e heA heB)
        hι₁_inj (Φ_fwd d) hdA' hdB'
    have hu := hu'.map Φ_bwd
    have hid : Φ_bwd (Φ_fwd d) = d := AlgHom.congr_fun hΦ_inv d
    rwa [hid] at hu
  -- Step 2: By Euclidean domain `FR[t]`, `IsCoprime` fails iff `g := gcd (Ap.map ιR) (Bp.map ιR)` has `natDegree ≥ 1`!
  by_contra hncop
  let gFR : Polynomial FR := EuclideanDomain.gcd (Ap.map ιR) (Bp.map ιR)
  have hg_dvdA : gFR ∣ Ap.map ιR := EuclideanDomain.gcd_dvd_left _ _
  have hg_dvdB : gFR ∣ Bp.map ιR := EuclideanDomain.gcd_dvd_right _ _
  have hg_nu : ¬ IsUnit gFR := fun hu ↦ hncop (by
    rw [← EuclideanDomain.gcd_isUnit_iff]; exact hu)
  have hApFR_ne : Ap.map ιR ≠ 0 := by
    intro h0
    have h1 : (Ap.map ιR).coeff 0 = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map] at h1
    exact hA0_ne (IsFractionRing.injective R FR (h1.trans (map_zero ιR).symm))
  have hg_ne : gFR ≠ 0 := fun h0 ↦ hApFR_ne (zero_dvd_iff.mp (h0 ▸ hg_dvdA))
  have hg_deg : 1 ≤ gFR.natDegree := by
    by_contra hlt
    have h0 : gFR.natDegree = 0 := by omega
    rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero] at h0
    have hC := Polynomial.eq_C_of_degree_le_zero h0
    have hc0 : gFR.coeff 0 ≠ 0 := fun hc ↦ hg_ne (by rw [hC, hc, map_zero])
    exact hg_nu (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
  -- Step 3: Clear denominators of `gFR` and take `primPart` to get primitive `q ∈ R[t]` with `q.natDegree ≥ 1` dividing `Ap, Bp`!
  let gInt : Polynomial R := IsLocalization.integerNormalization (nonZeroDivisors R) gFR
  let q : Polynomial R := gInt.primPart
  have hq_prim : q.IsPrimitive := gInt.isPrimitive_primPart
  obtain ⟨c, hc_mem, hc_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) gFR
  have hc_ne : c ≠ 0 := nonZeroDivisors.ne_zero hc_mem
  have hcFR_ne : ιR c ≠ 0 := fun h0 ↦ hc_ne (IsFractionRing.injective R FR (h0.trans (map_zero ιR).symm))
  have hgInt_map : gInt.map ιR = Polynomial.C (ιR c) * gFR := by
    rw [hc_eq, Algebra.smul_def, Polynomial.algebraMap_apply]
  have hgInt_ne : gInt ≠ 0 := by
    intro h0
    have h1 : Polynomial.C (ιR c) * gFR = 0 := by rw [← hgInt_map, h0, Polynomial.map_zero]
    exact hg_ne ((mul_eq_zero.mp h1).resolve_left (by simp [hcFR_ne]))
  have hq_deg : 1 ≤ q.natDegree := by
    have h1 : q.natDegree = gInt.natDegree := gInt.natDegree_primPart
    have h2 : gInt.natDegree = (gInt.map ιR).natDegree :=
      (Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R FR) gInt).symm
    have h3 : (gInt.map ιR).natDegree = gFR.natDegree := by
      rw [hgInt_map, Polynomial.natDegree_C_mul hcFR_ne]
    omega
  have hq_map_dvd_gFR : q.map ιR ∣ gFR := by
    have hcont_ne : gInt.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hgInt_ne
    have hcontFR_ne : ιR gInt.content ≠ 0 := fun h0 ↦ hcont_ne (IsFractionRing.injective R FR (h0.trans (map_zero ιR).symm))
    refine ⟨Polynomial.C ((ιR c)⁻¹ * ιR gInt.content), ?_⟩
    have hmul : gInt.map ιR = Polynomial.C (ιR gInt.content) * q.map ιR := by
      conv_lhs => rw [gInt.eq_C_content_mul_primPart]
      rw [Polynomial.map_mul, Polynomial.map_C]
    calc gFR = Polynomial.C (ιR c)⁻¹ * (Polynomial.C (ιR c) * gFR) := by
          rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hcFR_ne, map_one, one_mul]
      _ = Polynomial.C (ιR c)⁻¹ * (Polynomial.C (ιR gInt.content) * q.map ιR) := by rw [← hgInt_map, hmul]
      _ = q.map ιR * Polynomial.C ((ιR c)⁻¹ * ιR gInt.content) := by rw [Polynomial.C_mul]; ring
  have hq_dvdA : q ∣ Ap :=
    (hq_prim.dvd_iff_fraction_map_dvd_fraction_map FR).mpr (hq_map_dvd_gFR.trans hg_dvdA)
  have hq_dvdB : q ∣ Bp :=
    (hq_prim.dvd_iff_fraction_map_dvd_fraction_map FR).mpr (hq_map_dvd_gFR.trans hg_dvdB)
  -- Step 4: Evaluate `v = 0` (`Sum.inr ↦ 0`): `Ap|_{v=0}` is a nonzero constant in `t`,
  -- so `q.leadingCoeff|_{v=0} = 0`, giving a monomial `m ∈ (q.coeff n).support` with `m ≠ 0`!
  let evV0 : R →ₐ[K] R := aeval (fun s : InitialVertex 4 ⊕ Fin 4 ↦
    match s with
    | Sum.inl w => X (Sum.inl w)
    | Sum.inr _ => 0)
  have hAp_v0 : Ap.map (evV0 : R →+* R) = Polynomial.C (evV0 (Ap.coeff 0)) := by
    have hmap_ev : (Ap.map (evV0 : R →+* R)) =
        aeval (fun w ↦ (w1Perturb4Sub (K := K) j₀ w).map (evV0 : R →+* R)) (lowerA4 (polyFn P) j₀) := by
      let mHom : Polynomial R →ₐ[K] Polynomial R :=
        { toRingHom := Polynomial.mapRingHom (evV0 : R →+* R)
          commutes' := fun c ↦ by
            change (Polynomial.C (MvPolynomial.C c)).map (evV0 : R →+* R) = Polynomial.C (MvPolynomial.C c)
            rw [Polynomial.map_C]; congr 1
            dsimp only [evV0, R]; exact aeval_C _ c }
      change mHom (aeval (w1Perturb4Sub (K := K) j₀) (lowerA4 (polyFn P) j₀)) = _
      rw [← AlgHom.comp_apply]
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun w ↦ ?_) (lowerA4 (polyFn P) j₀)
      simp [mHom]
    have hcoeff0_eq : ∀ w : InitialVertex 4,
        (w1Perturb4Sub (K := K) j₀ w).map (evV0 : R →+* R) =
          Polynomial.C (evV0 ((w1Perturb4Sub (K := K) j₀ w).coeff 0)) := by
      intro w; dsimp only [w1Perturb4Sub]
      split_ifs with hex
      · simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
          Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
          mul_zero, add_zero]
        have h0 : (evV0 : R →+* R) (X (Sum.inr hex.choose)) = 0 := by
          dsimp only [evV0, R]; exact aeval_X _ _
        rw [h0, map_zero, zero_mul, add_zero]; rfl
      · simp only [Polynomial.map_C, Polynomial.coeff_C_zero]; rfl
    rw [hmap_ev]
    let c0Hom : Polynomial R →ₐ[K] Polynomial R :=
      { toRingHom := Polynomial.C.comp ((evV0 : R →+* R).comp (Polynomial.evalRingHom 0))
        commutes' := fun c ↦ by
          change Polynomial.C (evV0 (Polynomial.eval 0 (Polynomial.C (MvPolynomial.C c)))) =
            Polynomial.C (MvPolynomial.C c)
          rw [Polynomial.eval_C]; congr 1
          dsimp only [evV0, R]; exact aeval_C _ c }
    have heq0 : aeval (fun w ↦ (w1Perturb4Sub (K := K) j₀ w).map (evV0 : R →+* R)) (lowerA4 (polyFn P) j₀) =
        c0Hom Ap := by
      dsimp only [Ap]; rw [← AlgHom.comp_apply]
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun w ↦ ?_) (lowerA4 (polyFn P) j₀)
      simp only [AlgHom.comp_apply, aeval_X, hcoeff0_eq w]
      change Polynomial.C (evV0 ((w1Perturb4Sub (K := K) j₀ w).coeff 0)) =
        Polynomial.C (evV0 (Polynomial.eval 0 (w1Perturb4Sub (K := K) j₀ w)))
      rw [Polynomial.coeff_zero_eq_eval_zero]
    rw [heq0]
    change Polynomial.C (evV0 (Polynomial.eval 0 Ap)) = Polynomial.C (evV0 (Ap.coeff 0))
    rw [Polynomial.coeff_zero_eq_eval_zero]
  have hAp0_in_inl : evV0 (Ap.coeff 0) = Ap.coeff 0 := by
    let ev0Hom : Polynomial R →ₐ[K] R :=
      { toRingHom := Polynomial.evalRingHom 0
        commutes' := fun c ↦ by
          change Polynomial.eval 0 (Polynomial.C (MvPolynomial.C c)) = MvPolynomial.C c
          simp }
    have h1 : Ap.coeff 0 = ev0Hom Ap := Polynomial.coeff_zero_eq_eval_zero Ap
    rw [h1]; dsimp only [Ap]
    change ((evV0.comp ev0Hom).comp (aeval (w1Perturb4Sub (K := K) j₀))) (lowerA4 (polyFn P) j₀) =
      (ev0Hom.comp (aeval (w1Perturb4Sub (K := K) j₀))) (lowerA4 (polyFn P) j₀)
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun w ↦ ?_) (lowerA4 (polyFn P) j₀)
    simp only [AlgHom.comp_apply, aeval_X]
    change evV0 (Polynomial.eval 0 (w1Perturb4Sub (K := K) j₀ w)) =
      Polynomial.eval 0 (w1Perturb4Sub (K := K) j₀ w)
    dsimp only [w1Perturb4Sub]
    split_ifs with hex
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        mul_zero, add_zero]
      dsimp only [evV0, R]; exact aeval_X _ _
    · simp only [Polynomial.eval_C]
      dsimp only [evV0, R]; exact aeval_X _ _
  have hqn_v0 : evV0 (q.coeff q.natDegree) = 0 := by
    by_contra hne
    have hq_v0_dvd : q.map (evV0 : R →+* R) ∣ Ap.map (evV0 : R →+* R) :=
      Polynomial.map_dvd (evV0 : R →+* R) hq_dvdA
    rw [hAp_v0, hAp0_in_inl] at hq_v0_dvd
    obtain ⟨r, hr⟩ := hq_v0_dvd
    have hr_ne : r ≠ 0 := fun h0 ↦ hA0_ne (by
      have h1 := congrArg (fun p : Polynomial R ↦ p.coeff 0) hr
      simp [h0] at h1; exact h1)
    have hqv0_ne : q.map (evV0 : R →+* R) ≠ 0 := fun h0 ↦ hne (by
      have h1 := congrArg (fun p : Polynomial R ↦ p.coeff q.natDegree) h0
      simpa using h1)
    have hdeg_ge : q.natDegree ≤ (q.map (evV0 : R →+* R)).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rwa [Polynomial.coeff_map])
    have hdeg_mul := Polynomial.natDegree_mul hqv0_ne hr_ne
    rw [← hr, Polynomial.natDegree_C] at hdeg_mul
    omega
  have hex_m : ∃ m ∈ (q.coeff q.natDegree).support, m ≠ 0 := by
    have hqn_ne : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h0; rw [h0] at hq_deg; simp at hq_deg)
    obtain ⟨m, hm⟩ : (q.coeff q.natDegree).support.Nonempty := by
      rwa [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
    by_cases hm0 : m = 0
    · by_contra hall
      push Not at hall
      have hsupp : (q.coeff q.natDegree).support ⊆ {0} := fun m' hm' ↦
        Finset.mem_singleton.mpr (hall m' hm')
      have hCeq : q.coeff q.natDegree = C ((q.coeff q.natDegree).coeff 0) := by
        ext d
        rw [coeff_C]
        by_cases hd : d = 0
        · subst hd; simp
        · rw [ite_eq_right (Ne.symm hd)]
          by_contra hne
          exact hd (Finset.mem_singleton.mp (hsupp (mem_support_iff.mpr hne)))
      rw [hCeq] at hqn_v0 hqn_ne
      have hevC : evV0 (C ((q.coeff q.natDegree).coeff 0)) = C ((q.coeff q.natDegree).coeff 0) := by
        dsimp only [evV0, R]; exact aeval_C _ _
      rw [hevC] at hqn_v0
      exact hqn_ne hqn_v0
    · exact ⟨m, hm, hm0⟩
  obtain ⟨m, hm_supp, hm_ne0⟩ := hex_m
  -- Step 5: Scaling `scaleVT λ : (v, t) ↦ (λ v, λ⁻¹ t)` fixes `Ap, Bp`, and for some `λ ≠ 0`,
  -- `(Polynomial.eval 1 (scaleVT λ q)).coeff m ≠ 0`, yielding a nonunit common divisor of `eval 1 Ap, eval 1 Bp`!
  let scaleV (lam : K) : R →ₐ[K] R := aeval (fun s : InitialVertex 4 ⊕ Fin 4 ↦
    match s with
    | Sum.inl w => X (Sum.inl w)
    | Sum.inr r => C lam * X (Sum.inr r))
  let scaleVT (lam : K) : Polynomial R →+* Polynomial R :=
    (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (C lam⁻¹) * Polynomial.X)).comp
      (Polynomial.mapRingHom (scaleV lam : R →+* R))
  have hscaleVT_eval1 (lam : K) (p : Polynomial R) :
      Polynomial.eval 1 (scaleVT lam p) =
        ∑ k ∈ Finset.range (p.natDegree + 1), C (lam⁻¹ ^ k) * scaleV lam (p.coeff k) := by
    have hring : (Polynomial.evalRingHom 1).comp (scaleVT lam) =
        Polynomial.eval₂RingHom (scaleV lam : R →+* R) (C lam⁻¹) := by
      apply Polynomial.ringHom_ext
      · intro r; simp [scaleVT]
      · simp [scaleVT]
    have hcomp : Polynomial.eval 1 (scaleVT lam p) =
        Polynomial.eval₂ (scaleV lam : R →+* R) (C lam⁻¹) p :=
      RingHom.congr_fun hring p
    rw [hcomp, Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_pow, mul_comm]; rfl
  have hscaleV_coeff (lam : K) (f : R) (d : (InitialVertex 4 ⊕ Fin 4) →₀ ℕ) :
      (scaleV lam f).coeff d = lam ^ (∑ r : Fin 4, d (Sum.inr r)) * f.coeff d := by
    conv_lhs => rw [f.as_sum, map_sum, MvPolynomial.coeff_sum]
    have hterm (e : (InitialVertex 4 ⊕ Fin 4) →₀ ℕ) :
        scaleV lam (monomial e (f.coeff e)) =
          monomial e (lam ^ (∑ r : Fin 4, e (Sum.inr r)) * f.coeff e) := by
      rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
      simp_rw [map_pow]
      have hprod_eq : (∏ s ∈ e.support, (scaleV lam (X s)) ^ e s) =
          C (lam ^ (∑ r : Fin 4, e (Sum.inr r))) * ∏ s ∈ e.support, (X s : R) ^ e s := by
        have hsub : (∏ s ∈ e.support, (scaleV lam (X s)) ^ e s) =
            (∏ s ∈ e.support, (match s with | Sum.inl _ => (1 : R) | Sum.inr _ => C lam) ^ e s) *
            (∏ s ∈ e.support, (X s : R) ^ e s) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun s _ ↦ ?_
          cases s with
          | inl w =>
            have h1 : scaleV lam (X (Sum.inl w)) = X (Sum.inl w) := by dsimp only [scaleV, R]; exact aeval_X _ _
            rw [h1, one_pow, one_mul]
          | inr r =>
            have h1 : scaleV lam (X (Sum.inr r)) = C lam * X (Sum.inr r) := by dsimp only [scaleV, R]; exact aeval_X _ _
            rw [h1, mul_pow]
        rw [hsub]; congr 1
        have hfull : (∏ s ∈ e.support, (match s with | Sum.inl _ => (1 : R) | Sum.inr _ => C lam) ^ e s) =
            ∏ s : InitialVertex 4 ⊕ Fin 4, (match s with | Sum.inl _ => (1 : R) | Sum.inr _ => C lam) ^ e s :=
          Finset.prod_subset (Finset.subset_univ e.support) (fun s _ hs ↦ by
            rw [Finsupp.notMem_support_iff.mp hs, pow_zero])
        rw [hfull, Fintype.prod_sum_type]
        simp only [one_pow, Finset.prod_const_one, one_mul, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
      rw [hprod_eq, ← mul_assoc, ← map_mul, mul_comm (f.coeff e), ← Finsupp.prod, ← monomial_eq]
    simp_rw [hterm, coeff_monomial]
    by_cases hd : d ∈ f.support
    · rw [Finset.sum_eq_single_of_mem d hd (fun e _ he ↦ ite_eq_right he), ite_eq_left rfl]
    · rw [Finset.sum_eq_zero (fun e he ↦ ite_eq_right (fun h : e = d ↦ hd (h ▸ he))),
        MvPolynomial.notMem_support_iff.mp hd, mul_zero]
  let n := q.natDegree
  let gm : Polynomial K := ∑ k ∈ Finset.range (n + 1), Polynomial.C ((q.coeff k).coeff m) * Polynomial.X ^ k
  have hgm_ne : gm ≠ 0 := by
    intro h0
    have hcn := congrArg (fun p : Polynomial K ↦ p.coeff n) h0
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcn
    simp_rw [Polynomial.coeff_C_mul_X_pow] at hcn
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))
      (fun k _ hk ↦ ite_eq_right hk.symm), ite_eq_left rfl] at hcn
    exact (mem_support_iff.mp hm_supp) hcn
  have hex_u : ∃ u : K, u ≠ 0 ∧ gm.eval u ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinf : (Set.univ \ ({0} : Set K)).Infinite := Set.infinite_univ.sdiff (Set.finite_singleton 0)
    have hsub : Set.univ \ ({0} : Set K) ⊆ {u : K | u ∈ gm.roots} := by
      intro u hu
      have hu0 : u ≠ 0 := fun h ↦ hu.2 (Set.mem_singleton_iff.mpr h)
      exact (Polynomial.mem_roots hgm_ne).mpr (hall u hu0)
    exact hinf (gm.roots.toFinset.finite_toSet.subset fun u hu ↦ by
      simpa using hsub hu)
  obtain ⟨u, hu0, hgm_u⟩ := hex_u
  let lam : K := u⁻¹
  have hlam0 : lam ≠ 0 := inv_ne_zero hu0
  have hscaleVT_fix (F : MvPolynomial (InitialVertex 4) K) :
      scaleVT lam (aeval (w1Perturb4Sub (K := K) j₀) F) = aeval (w1Perturb4Sub (K := K) j₀) F := by
    let sHom : Polynomial R →ₐ[K] Polynomial R :=
      { toRingHom := scaleVT lam
        commutes' := fun c ↦ by
          change Polynomial.eval₂ Polynomial.C (Polynomial.C (C lam⁻¹) * Polynomial.X)
            ((Polynomial.C (MvPolynomial.C c)).map (scaleV lam : R →+* R)) = Polynomial.C (MvPolynomial.C c)
          rw [Polynomial.map_C, Polynomial.eval₂_C]; congr 1
          dsimp only [scaleV, R]; exact aeval_C _ c }
    change sHom (aeval (w1Perturb4Sub (K := K) j₀) F) = aeval (w1Perturb4Sub (K := K) j₀) F
    rw [← AlgHom.comp_apply]
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun w ↦ ?_) F
    simp only [AlgHom.comp_apply, aeval_X]
    change Polynomial.eval₂ Polynomial.C (Polynomial.C (C lam⁻¹) * Polynomial.X)
      ((w1Perturb4Sub (K := K) j₀ w).map (scaleV lam : R →+* R)) = w1Perturb4Sub (K := K) j₀ w
    dsimp only [w1Perturb4Sub]
    split_ifs with hex
    · simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
      have h1 : (scaleV lam : R →+* R) (X (Sum.inl (lowerInitSub j₀ lagW1_0))) = X (Sum.inl (lowerInitSub j₀ lagW1_0)) := by
        dsimp only [scaleV, R]; exact aeval_X _ _
      have h2 : (scaleV lam : R →+* R) (X (Sum.inr hex.choose)) = C lam * X (Sum.inr hex.choose) := by
        dsimp only [scaleV, R]; exact aeval_X _ _
      rw [h1, h2]
      calc Polynomial.C (X (Sum.inl (lowerInitSub j₀ lagW1_0))) +
            Polynomial.C (C lam * X (Sum.inr hex.choose)) * (Polynomial.C (C lam⁻¹) * Polynomial.X)
          = Polynomial.C (X (Sum.inl (lowerInitSub j₀ lagW1_0))) +
            Polynomial.C (C (lam * lam⁻¹) * X (Sum.inr hex.choose)) * Polynomial.X := by
              rw [Polynomial.C_mul, Polynomial.C_mul]
              conv_rhs => rw [map_mul, Polynomial.C_mul]
              ring
        _ = Polynomial.C (X (Sum.inl (lowerInitSub j₀ lagW1_0))) +
            Polynomial.C (X (Sum.inr hex.choose)) * Polynomial.X := by
              rw [mul_inv_cancel₀ hlam0, map_one, one_mul]
    · simp only [Polynomial.map_C, Polynomial.eval₂_C]
      have h1 : (scaleV lam : R →+* R) (X (Sum.inl w)) = X (Sum.inl w) := by
        dsimp only [scaleV, R]; exact aeval_X _ _
      rw [h1]
  have hd_dvdA : Polynomial.eval 1 (scaleVT lam q) ∣ Polynomial.eval 1 Ap := by
    dsimp only [Ap]; rw [← hscaleVT_fix (lowerA4 (polyFn P) j₀)]
    exact map_dvd (Polynomial.evalRingHom 1) (map_dvd (scaleVT lam) hq_dvdA)
  have hd_dvdB : Polynomial.eval 1 (scaleVT lam q) ∣ Polynomial.eval 1 Bp := by
    dsimp only [Bp]; rw [← hscaleVT_fix (lowerB4 (polyFn P) j₀)]
    exact map_dvd (Polynomial.evalRingHom 1) (map_dvd (scaleVT lam) hq_dvdB)
  have hd_unit : IsUnit (Polynomial.eval 1 (scaleVT lam q)) := hcop1 _ hd_dvdA hd_dvdB
  have hcoeff_m : (Polynomial.eval 1 (scaleVT lam q)).coeff m ≠ 0 := by
    rw [hscaleVT_eval1, MvPolynomial.coeff_sum]
    have hsum_eq : (∑ k ∈ Finset.range (n + 1), (C (lam⁻¹ ^ k) * scaleV lam (q.coeff k)).coeff m) =
        lam ^ (∑ r : Fin 4, m (Sum.inr r)) * gm.eval u := by
      have hgm_ev : gm.eval u = ∑ k ∈ Finset.range (n + 1), (q.coeff k).coeff m * u ^ k := by
        dsimp only [gm]; simp [Polynomial.eval_finsetSum]
      rw [hgm_ev, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coeff_C_mul, hscaleV_coeff]
      have hinv : lam⁻¹ = u := inv_inv u
      rw [hinv]; ring
    rw [hsum_eq]
    exact mul_ne_zero (pow_ne_zero _ hlam0) hgm_u
  obtain ⟨w, hw⟩ := hd_unit
  have hdeg0 : ∀ s : InitialVertex 4 ⊕ Fin 4, (Polynomial.eval 1 (scaleVT lam q)).degreeOf s = 0 := by
    intro s
    have hmul : Polynomial.eval 1 (scaleVT lam q) * (w⁻¹ : Rˣ).1 = 1 := by rw [← hw]; exact Units.mul_inv w
    have h1ne : Polynomial.eval 1 (scaleVT lam q) ≠ 0 := by rw [← hw]; exact Units.ne_zero w
    have h2ne : (w⁻¹ : Rˣ).1 ≠ 0 := Units.ne_zero w⁻¹
    have hd := degreeOf_mul_eq h1ne h2ne (n := s)
    rw [hmul, degreeOf_one] at hd; omega
  have hex_s : ∃ s : InitialVertex 4 ⊕ Fin 4, 0 < m s := by
    by_contra hall; push Not at hall
    exact hm_ne0 (Finsupp.ext fun s ↦ Nat.eq_zero_of_le_zero (hall s))
  obtain ⟨s, hs⟩ := hex_s
  have hle := monomial_le_degreeOf s (mem_support_iff.mpr hcoeff_m)
  rw [hdeg0 s] at hle; omega

/-- The `t = 0` specialization of `w1Perturb4Sub j₀` directly on `MvPolynomial (InitialVertex 4) K`:
sets all 4 weight-1 vertices of `lower j₀` to `X (lowerInitSub j₀ lagW1_0)`, leaving all other
vertices of `InitialVertex 4` unchanged! -/
noncomputable def w1DiagLowerSub (j₀ : Fin 5) (w : InitialVertex 4) : MvPolynomial (InitialVertex 4) K :=
  if Cube.weight w.1 = 1 ∧ w.1 j₀ = false then X (lowerInitSub j₀ lagW1_0) else X w

/-- Helper: `M * B = N * A` and `M * z = N` with `M.coeff 0 ≠ 0` implies `A * z = B`! -/
private theorem polySeriesMul_eq_of_mul_eq {R : Type*} [CommRing R] [IsDomain R]
    {A B M N : Polynomial R} {z : ℕ → FractionRing R}
    (hMB : M * B = N * A) (hM0 : M.coeff 0 ≠ 0)
    (hMz : ∀ n : ℕ, polySeriesMul M z n = algebraMap R (FractionRing R) (N.coeff n)) :
    ∀ n : ℕ, polySeriesMul A z n = algebraMap R (FractionRing R) (B.coeff n) := by
  let ι := algebraMap R (FractionRing R)
  have hM0F : ι (M.coeff 0) ≠ 0 := fun h0 ↦
    hM0 (IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero ι).symm))
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hMA : polySeriesMul (M * A) z n = ι ((M * B).coeff n) := by
      rw [mul_comm M A, polySeriesMul_mul]
      have h1 : (∑ i ∈ Finset.range (n + 1), ι (A.coeff i) * polySeriesMul M z (n - i)) =
          ∑ i ∈ Finset.range (n + 1), ι (A.coeff i * N.coeff (n - i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [hMz (n - i), map_mul]
      rw [h1, ← map_sum, hMB, mul_comm N A, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ A.coeff a * N.coeff b)]
    have hMA2 : polySeriesMul (M * A) z n =
        ∑ i ∈ Finset.range (n + 1), ι (M.coeff i) * polySeriesMul A z (n - i) :=
      polySeriesMul_mul M A z n
    have hMB_sum : ι ((M * B).coeff n) =
        ∑ i ∈ Finset.range (n + 1), ι (M.coeff i) * ι (B.coeff (n - i)) := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ M.coeff a * B.coeff b),
        map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ map_mul ι _ _
    have hdiff : ∑ i ∈ Finset.range (n + 1), ι (M.coeff i) * (polySeriesMul A z (n - i) - ι (B.coeff (n - i))) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [← hMA2, ← hMB_sum, hMA, sub_self]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos n)) (fun i hi hi0 ↦ by
      have hlt : n - i < n := by have := Finset.mem_range.mp hi; omega
      rw [ih (n - i) hlt, sub_self, mul_zero]), Nat.sub_zero] at hdiff
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hM0F)

/-- **Master 4-Direction Bézout Pole Divisibility Theorem for Leaf `(α)` (`omega6_dvd_M0_of_leafAlpha`):**
For EVERY `AllDegCandidate P` over ANY infinite field `K` in Leaf `(α)` (`VanishFourS1Blocks` with
`w1DiagAlpha P ≠ 0`) and EVERY distinct pair `j₀ ≠ i` in `Fin 5`:
`rename (lowerInitSub j₀) omega6W2` DIVIDES `aeval (w1DiagLowerSub j₀) (leafAlphaBezoutMPair P j₀ i)`! -/
theorem omega6_dvd_M0_of_leafAlpha [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hS0 : ∀ x₀ x₁ t w3 w4 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topBSub P) = 0)
    (hS1 : ∀ x₀ x₁ t w1 w2 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topBSub P) = 0)
    (hS2 : ∀ x₀ x₁ t w0 w2 w4 y,
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topBSub P) = 0)
    (hS3 : ∀ x₀ x₁ t w0 w1 w3 y,
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topBSub P) = 0)
    (hα_ne : w1DiagAlpha P ≠ 0)
    {j₀ i : Fin 5} (hji : j₀ ≠ i) :
    rename (lowerInitSub j₀) (omega6W2 (K := K)) ∣
      aeval (w1DiagLowerSub j₀) (leafAlphaBezoutMPair P j₀ i) := by
  classical
  let R := MvPolynomial (InitialVertex 4 ⊕ Fin 4) K
  let p0 : MvPolynomial (InitialVertex 4) K := rename (lowerInitSub j₀) omega6W2
  let p : R := rename Sum.inl p0
  have hp_inj : Function.Injective (fun w : InitialVertex 4 ↦ (Sum.inl w : InitialVertex 4 ⊕ Fin 4)) :=
    Sum.inl_injective
  have hp_irr : Irreducible p :=
    irreducible_rename_of_injective hp_inj
      (irreducible_rename_of_injective (lowerInitSub_injective j₀) irreducible_omega6W2)
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hcoeff0_eq (F : MvPolynomial (InitialVertex 4) K) :
      (aeval (w1Perturb4Sub (K := K) j₀) F).coeff 0 = rename Sum.inl (aeval (w1DiagLowerSub j₀) F) := by
    let ev0Hom : Polynomial R →ₐ[K] R :=
      { toRingHom := Polynomial.evalRingHom 0
        commutes' := fun c ↦ by
          change Polynomial.eval 0 (Polynomial.C (MvPolynomial.C c)) = MvPolynomial.C c; simp }
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change (ev0Hom.comp (aeval (w1Perturb4Sub (K := K) j₀))) F =
      ((rename Sum.inl).comp (aeval (w1DiagLowerSub j₀))) F
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun w ↦ ?_) F
    simp only [AlgHom.comp_apply, aeval_X]
    change Polynomial.eval 0 (w1Perturb4Sub (K := K) j₀ w) = rename Sum.inl (w1DiagLowerSub j₀ w)
    dsimp only [w1Perturb4Sub, w1DiagLowerSub]
    have hiff : (∃ m : Fin 4, lowerInitSub j₀ (lagW1Sub m) = w) ↔ (Cube.weight w.1 = 1 ∧ w.1 j₀ = false) := by
      constructor
      · rintro ⟨m, rfl⟩
        have : ∀ j' : Fin 5, ∀ m' : Fin 4, Cube.weight (lowerInitSub j' (lagW1Sub m')).1 = 1 ∧
            (lowerInitSub j' (lagW1Sub m')).1 j' = false := by decide
        exact this j₀ m
      · rintro ⟨hw1, hj0⟩
        have hex : ∃ v : NonTop4, lowerInitSub j₀ v = w := by
          refine ⟨⟨fun k ↦ w.1 (j₀.succAbove k), ?_⟩, ?_⟩
          · intro htop
            have hw4 : Cube.weight w.1 = 4 := by
              have h1 : ∀ j' : Fin 5, ∀ u : Vertex 5, u j' = false →
                  (fun k : Fin 4 ↦ u (j'.succAbove k)) = top4V → Cube.weight u = 4 := by decide
              exact h1 j₀ w.1 hj0 htop
            omega
          · apply Subtype.ext; ext r
            by_cases hr : r = j₀
            · rw [hr]
              exact (Fin.insertNth_apply_same (α := fun _ ↦ Bool) j₀ false _).trans hj0.symm
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hr
              exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) j₀ false _ k
        obtain ⟨v, rfl⟩ := hex
        have hv1 : Cube.weight v.1 = 1 := by
          have : ∀ j' : Fin 5, ∀ u : NonTop4, Cube.weight (lowerInitSub j' u).1 = Cube.weight u.1 := by decide
          have h := this j₀ v; omega
        exact ⟨lagW1Idx v.1, congrArg (lowerInitSub j₀) (Subtype.ext (lagW1_lagW1Idx hv1))⟩
    by_cases hcond : Cube.weight w.1 = 1 ∧ w.1 j₀ = false
    · have hex := hiff.mpr hcond
      rw [dite_eq_left hex, ite_eq_left hcond]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        mul_zero, add_zero, rename_X]
    · have hnex : ¬ ∃ m : Fin 4, lowerInitSub j₀ (lagW1Sub m) = w := fun h' ↦ hcond (hiff.mp h')
      rw [dite_eq_right hnex, ite_eq_right hcond, Polynomial.eval_C, rename_X]
  let Ap : Polynomial R := aeval (w1Perturb4Sub (K := K) j₀) (lowerA4 (polyFn P) j₀)
  let Bp : Polynomial R := aeval (w1Perturb4Sub (K := K) j₀) (lowerB4 (polyFn P) j₀)
  let Mp : Polynomial R := aeval (w1Perturb4Sub (K := K) j₀) (leafAlphaBezoutMPair P j₀ i)
  let Np : Polynomial R := aeval (w1Perturb4Sub (K := K) j₀) (leafAlphaBezoutNPair P j₀ i)
  let αLiftMap : (Fin 2 ⊕ Fin 4) → InitialVertex 4 := fun s ↦
    match s with
    | Sum.inl k => if k = 0 then lowerInitSub j₀ v0Sub else lowerInitSub j₀ lagW1_0
    | Sum.inr m => lowerInitSub j₀ (w3Sub m)
  have hαLift_inj : Function.Injective αLiftMap := by
    intro a b hab
    cases a with
    | inl ka =>
      cases b with
      | inl kb =>
        dsimp only [αLiftMap] at hab
        have hne : lowerInitSub j₀ v0Sub ≠ lowerInitSub j₀ lagW1_0 := by
          have : ∀ j' : Fin 5, lowerInitSub j' v0Sub ≠ lowerInitSub j' lagW1_0 := by decide
          exact this j₀
        fin_cases ka <;> fin_cases kb <;> simp_all
      | inr mb =>
        exfalso; dsimp only [αLiftMap] at hab
        have h1 : ∀ j' : Fin 5, ∀ k : Fin 2, ∀ m : Fin 4,
            (if k = 0 then lowerInitSub j' v0Sub else lowerInitSub j' lagW1_0) ≠ lowerInitSub j' (w3Sub m) := by decide
        exact h1 j₀ ka mb hab
    | inr ma =>
      cases b with
      | inl kb =>
        exfalso; dsimp only [αLiftMap] at hab
        have h1 : ∀ j' : Fin 5, ∀ k : Fin 2, ∀ m : Fin 4,
            lowerInitSub j' (w3Sub m) ≠ (if k = 0 then lowerInitSub j' v0Sub else lowerInitSub j' lagW1_0) := by decide
        exact h1 j₀ kb ma hab
      | inr mb =>
        dsimp only [αLiftMap] at hab
        have h1 := lowerInitSub_injective j₀ hab
        have h2 : Function.Injective w3Sub := fun x y hxy ↦ by revert x y hxy; decide
        exact congrArg Sum.inr (h2 h1)
  let a0_init : MvPolynomial (InitialVertex 4) K := rename αLiftMap (w1DiagAlpha P)
  let a₀ : R := rename Sum.inl a0_init
  have hA1 : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) v
  have hAp0_eq : Ap.coeff 0 = p * a₀ := by
    dsimp only [Ap]; rw [hcoeff0_eq]
    change rename Sum.inl (aeval (w1DiagLowerSub j₀) (lowerA4 (polyFn P) j₀)) =
      rename Sum.inl p0 * rename Sum.inl a0_init
    rw [← map_mul]; congr 1
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (one_ne_zero : (1 : MvPolynomial (InitialVertex 4) K) ≠ 0) fun a _ ↦ ?_)
    rw [map_sub, map_mul, eval_aeval_eq, lowerA4_eq_rename_topASub h.multiAffine j₀, eval_rename]
    let x₀ := a (lowerInitSub j₀ v0Sub)
    let x₁ := a (lowerInitSub j₀ lagW1_0)
    let w : Fin 6 → K := fun k ↦ a (lowerInitSub j₀ (lagW2Sub k))
    let y : Fin 4 → K := fun m ↦ a (lowerInitSub j₀ (w3Sub m))
    have hprof : ((fun w' ↦ eval a (w1DiagLowerSub j₀ w')) ∘ lowerInitSub j₀) =
        w1DiagProfile x₀ x₁ w y := by
      funext v
      have hj0_false : (lowerInitSub j₀ v).1 j₀ = false := by
        have : ∀ j' : Fin 5, ∀ u : NonTop4, (lowerInitSub j' u).1 j' = false := by decide
        exact this j₀ v
      have hwt : Cube.weight (lowerInitSub j₀ v).1 = Cube.weight v.1 := by
        have : ∀ j' : Fin 5, ∀ u : NonTop4, Cube.weight (lowerInitSub j' u).1 = Cube.weight u.1 := by decide
        exact this j₀ v
      dsimp only [Function.comp_apply, w1DiagLowerSub, w1DiagProfile]
      by_cases hw0 : Cube.weight v.1 = 0
      · have hv0 : v = v0Sub := by
          have : ∀ u : NonTop4, Cube.weight u.1 = 0 → u = v0Sub := by decide
          exact this v hw0
        subst hv0
        have hw0' : Cube.weight v0Sub.1 = 0 := by decide
        simp [hw0', hwt, x₀]
      · by_cases hw1 : Cube.weight v.1 = 1
        · simp [hw1, hwt, hj0_false, x₁]
        · by_cases hw2 : Cube.weight v.1 = 2
          · simp only [hw2, hwt, hj0_false, ↓reduceIte, w]
            rw [ite_eq_right (by decide : ¬ (2 = 1 ∧ True)), eval_X]
            congr 1; congr 1; apply Subtype.ext
            have : ∀ u : Vertex 4, Cube.weight u = 2 → u = lagW2 (lagW2Idx u) := by decide
            exact this v.1 hw2
          · have hw3 : Cube.weight v.1 = 3 := by
              have : ∀ u : NonTop4, Cube.weight u.1 ≠ 0 → Cube.weight u.1 ≠ 1 → Cube.weight u.1 ≠ 2 → Cube.weight u.1 = 3 := by decide
              exact this v hw0 hw1 hw2
            simp only [hw0, hw1, hw2, hwt, hj0_false, ↓reduceIte, y]
            rw [ite_eq_right (by decide : ¬ (False ∧ True)), eval_X]
            congr 1; congr 1; apply Subtype.ext
            have : ∀ u : Vertex 4, Cube.weight u = 3 → u = lagW3 (lagW3Idx u) := by decide
            exact this v.1 hw3
    rw [hprof, w1Diag_eq_mul_omega6 hA1 x₀ x₁ y
      (fun t w3 w4 w5 ↦ (hS0 x₀ x₁ t w3 w4 w5 y).1)
      (fun t w1 w2 w5 ↦ (hS1 x₀ x₁ t w1 w2 w5 y).1)
      (fun t w0 w2 w4 ↦ (hS2 x₀ x₁ t w0 w2 w4 y).1)
      (fun t w0 w1 w3 ↦ (hS3 x₀ x₁ t w0 w1 w3 y).1) w, ← eval_w1DiagAlpha]
    have hp0_ev : eval a p0 = eval w omega6Poly := by
      dsimp only [p0, omega6W2]; rw [eval_rename, eval_rename]; rfl
    have ha0_ev : eval a a0_init = eval (Sum.elim ![x₀, x₁] y) (w1DiagAlpha P) := by
      dsimp only [a0_init]; rw [eval_rename]
      refine congrArg (fun g ↦ MvPolynomial.eval g (w1DiagAlpha P)) (funext fun s ↦ ?_)
      cases s with
      | inl k => fin_cases k <;> simp [αLiftMap, x₀, x₁]
      | inr m => simp [αLiftMap, y]
    rw [hp0_ev, ha0_ev]; ring
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0
    have h1 : rename (Sum.inl : InitialVertex 4 → InitialVertex 4 ⊕ Fin 4) a0_init =
        rename (Sum.inl : InitialVertex 4 → InitialVertex 4 ⊕ Fin 4) 0 := by
      rw [map_zero]; exact h0
    have h2 : rename αLiftMap (w1DiagAlpha P) = rename αLiftMap 0 := by
      rw [map_zero]; exact rename_injective _ hp_inj h1
    exact hα_ne (rename_injective _ hαLift_inj h2)
  have ha₀_ndvd : ¬ p ∣ a₀ := by
    rintro ⟨q, hq⟩
    have hq_ne : q ≠ 0 := fun h0 ↦ ha₀_ne (by rw [hq, h0, mul_zero])
    let w2v : InitialVertex 4 ⊕ Fin 4 := Sum.inl (lowerInitSub j₀ (lagW2Sub 0))
    have hdeg_p : 0 < p.degreeOf w2v := by
      by_contra hle0
      have hd0 : p.degreeOf w2v = 0 := by omega
      have hnot : w2v ∉ p.vars := fun hm ↦ (mem_vars_iff_degreeOf_ne_zero.mp hm) hd0
      let evPt (c0 : K) : InitialVertex 4 ⊕ Fin 4 → K := fun s ↦
        if s = Sum.inl (lowerInitSub j₀ (lagW2Sub 0)) then c0
        else if s = Sum.inl (lowerInitSub j₀ (lagW2Sub 1)) then 1
        else if s = Sum.inl (lowerInitSub j₀ (lagW2Sub 4)) then 1
        else 0
      have hev_eq : eval (evPt 1) p = eval (evPt 0) p := by
        have hupd := eval_update_of_notMem_vars hnot (evPt 0) 1
        have hfn : update (evPt 0) w2v 1 = evPt 1 := by
          funext s; by_cases hs : s = w2v
          · subst hs; simp [evPt, w2v]
          · simp [evPt, hs, w2v]
        rwa [hfn] at hupd
      have hev_c (c0 : K) : eval (evPt c0) p = eval ![c0, 1, 0, 0, 1, 0] (omega6Poly (K := K)) := by
        dsimp only [p, p0, omega6W2]; rw [eval_rename, eval_rename, eval_rename]
        refine congrArg (fun g ↦ MvPolynomial.eval g omega6Poly) (funext fun k ↦ ?_)
        have hinj : Function.Injective (fun r : Fin 6 ↦ Sum.inl (lowerInitSub j₀ (lagW2Sub r)) : Fin 6 → InitialVertex 4 ⊕ Fin 4) :=
          hp_inj.comp ((lowerInitSub_injective j₀).comp lagW2Sub_injective)
        fin_cases k <;> simp [evPt, hinj.eq_iff]
      rw [hev_c 1, hev_c 0, eval_omega6Poly, eval_omega6Poly] at hev_eq
      simp at hev_eq
    have hdeg_a0 : a₀.degreeOf w2v = 0 := by
      by_contra hne
      have hmem : w2v ∈ a₀.vars := mem_vars_iff_degreeOf_ne_zero.mpr hne
      have hsub : a₀.vars ⊆ Finset.image (Sum.inl ∘ αLiftMap) (w1DiagAlpha P).vars := by
        dsimp only [a₀, a0_init]; rw [rename_rename]; exact vars_rename _ _
      obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (hsub hmem)
      cases s with
      | inl k =>
        have h1 : ∀ j' : Fin 5, ∀ k' : Fin 2, (if k' = 0 then lowerInitSub j' v0Sub else lowerInitSub j' lagW1_0) ≠
            lowerInitSub j' (lagW2Sub 0) := by decide
        exact h1 j₀ k (Sum.inl.inj hs)
      | inr m =>
        have h1 : ∀ j' : Fin 5, ∀ m' : Fin 4, lowerInitSub j' (w3Sub m') ≠ lowerInitSub j' (lagW2Sub 0) := by decide
        exact h1 j₀ m (Sum.inl.inj hs)
    have hdeg_mul := degreeOf_mul_eq hp_prime.ne_zero hq_ne (n := w2v)
    rw [← hq, hdeg_a0] at hdeg_mul; omega
  have hAp0_ne : Ap.coeff 0 ≠ 0 := by
    rw [hAp0_eq]; exact mul_ne_zero hp_prime.ne_zero ha₀_ne
  have hAp_ndvd : ∃ r : ℕ, 1 ≤ r ∧ ¬ p ∣ Ap.coeff r := by
    by_contra hall; push Not at hall
    have hall' : ∀ k : ℕ, p ∣ Ap.coeff k := fun k ↦ by
      by_cases hk : k = 0
      · subst hk; exact ⟨a₀, hAp0_eq⟩
      · exact hall k (by omega)
    have hp_ev1 : p ∣ Polynomial.eval 1 Ap := by
      rw [Polynomial.eval_eq_sum_range]
      refine Finset.dvd_sum fun k _ ↦ ?_
      rw [one_pow, mul_one]; exact hall' k
    let x1Var : InitialVertex 4 ⊕ Fin 4 := Sum.inl (lowerInitSub j₀ lagW1_0)
    let Φ_fwd : R →ₐ[K] R := aeval (fun s : InitialVertex 4 ⊕ Fin 4 ↦
      match s with | Sum.inl w => X (Sum.inl w) | Sum.inr m => X (Sum.inr m) - X x1Var)
    let ι₁ : NonTop4 → InitialVertex 4 ⊕ Fin 4 := fun v ↦
      if Cube.weight v.1 = 1 then Sum.inr (lagW1Idx v.1) else Sum.inl (lowerInitSub j₀ v)
    have hι₁_inj : Function.Injective ι₁ := by
      intro u v heq; dsimp only [ι₁] at heq
      by_cases hu : Cube.weight u.1 = 1 <;> by_cases hv : Cube.weight v.1 = 1
      · simp only [hu, hv, ↓reduceIte] at heq
        apply Subtype.ext; rw [← lagW1_lagW1Idx hu, ← lagW1_lagW1Idx hv, Sum.inr.inj heq]
      · simp only [hu, hv, ↓reduceIte] at heq; exact absurd heq Sum.inr_ne_inl
      · simp only [hu, hv, ↓reduceIte] at heq; exact absurd heq Sum.inl_ne_inr
      · simp only [hu, hv, ↓reduceIte] at heq; exact lowerInitSub_injective j₀ (Sum.inl.inj heq)
    have hΦ_p : Φ_fwd p = rename ι₁ omega6W2 := by
      dsimp only [p, p0, omega6W2]
      change (Φ_fwd.comp ((rename Sum.inl).comp ((rename (lowerInitSub j₀)).comp (rename lagW2Sub)))) omega6Poly =
        ((rename ι₁).comp (rename lagW2Sub)) omega6Poly
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun k ↦ ?_) omega6Poly
      have hw2 : Cube.weight (lagW2Sub k).1 = 2 := by
        have : ∀ k' : Fin 6, Cube.weight (lagW2Sub k').1 = 2 := by decide
        exact this k
      simp only [AlgHom.comp_apply, rename_X]
      dsimp only [Φ_fwd, ι₁, R]
      rw [aeval_X]; simp [hw2]
    have hΦ_ev1 : Φ_fwd (Polynomial.eval 1 Ap) = rename ι₁ (topASub P) := by
      dsimp only [Ap]; rw [lowerA4_eq_rename_topASub h.multiAffine j₀]
      let ev1 : Polynomial R →ₐ[K] R :=
        { toRingHom := Polynomial.evalRingHom 1
          commutes' := fun c ↦ by
            change Polynomial.eval 1 (Polynomial.C (MvPolynomial.C c)) = MvPolynomial.C c; simp }
      change (Φ_fwd.comp (ev1.comp ((aeval (w1Perturb4Sub (K := K) j₀)).comp (rename (lowerInitSub j₀))))) (topASub P) =
        rename ι₁ (topASub P)
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun v ↦ ?_) (topASub P)
      simp only [AlgHom.comp_apply, rename_X, aeval_X, w1Perturb4Sub_lowerInit]
      dsimp only [ev1, Φ_fwd, ι₁, R]
      rw [rename_X]
      by_cases hw1 : Cube.weight v.1 = 1
      · simp only [hw1, ↓reduceIte]
        change Φ_fwd (Polynomial.eval 1 (Polynomial.C (X x1Var) + Polynomial.C (X (Sum.inr (lagW1Idx v.1))) * Polynomial.X)) =
          X (Sum.inr (lagW1Idx v.1))
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one, map_add]
        dsimp only [Φ_fwd, R]; rw [aeval_X, aeval_X]; dsimp only [x1Var]; ring
      · simp only [hw1, ↓reduceIte]
        change Φ_fwd (Polynomial.eval 1 (Polynomial.C (X (Sum.inl (lowerInitSub j₀ v))))) =
          X (Sum.inl (lowerInitSub j₀ v))
        rw [Polynomial.eval_C]; dsimp only [Φ_fwd, R]; exact aeval_X _ _
    have hdvd_ren : rename ι₁ (omega6W2 (K := K)) ∣ rename ι₁ (topASub P) := by
      rw [← hΦ_p, ← hΦ_ev1]; exact map_dvd Φ_fwd hp_ev1
    have hA_ne : topASub P ≠ 0 := fun h0 ↦
      wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine w3_0Sub (by simp [wronskianSub, h0])
    exact not_dvd_rename_of_not_dvd hι₁_inj hA_ne (not_omega6W2_dvd_topASub h) hdvd_ren
  have hp_dvd_M0 : p ∣ Mp.coeff 0 := by
    by_contra hndvd
    obtain ⟨z, hz, hMz⟩ := series_no_pole_of_div hp_prime Np Mp hndvd
    have hMB : Mp * Bp = Np * Ap := by
      dsimp only [Mp, Bp, Np, Ap]
      rw [← map_mul, ← map_mul, leafAlphaBezoutPair_identity h hji]
    have hM0_ne : Mp.coeff 0 ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero p)
    have hAz := polySeriesMul_eq_of_mul_eq hMB hM0_ne hMz
    exact not_isCoprime_of_series_no_pole hp_prime ha₀_ndvd hAp0_eq hAp_ndvd hz hAz
      (isCoprime_evalPoly4_lowerAB h j₀ hAp0_ne)
  rw [hcoeff0_eq] at hp_dvd_M0
  by_cases hM0z : aeval (w1DiagLowerSub (K := K) j₀) (leafAlphaBezoutMPair P j₀ i) = 0
  · rw [hM0z]; exact dvd_zero _
  · by_contra hndvd0
    dsimp only [p, p0] at hp_dvd_M0
    exact not_dvd_rename_of_not_dvd (K := K) hp_inj hM0z hndvd0 hp_dvd_M0

end FourDirBezoutEngine

end IntegrableSystems.BHCC.GlobalO1LevelInf
