/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing0N01CaseI

/-!
# Theorem N01, Case (ii) Base: 3-Variable `F3`, `Λ*`, `Z₁₂`, and the 5-Slot Reduction

When `F_b = 0` (`fracDeriv 0 (RF / SF) = 0`), this module builds:
1. A general coordinate-reduction engine `evalKeep_cross_eq` that drops any set of variables
   annihilated by `fracDeriv` while preserving nonvanishing at a base point `pt` and multiaffine
   degree bounds (`degreeOf ≤ 1`);
2. The 3-variable reduced function `F3 = RF3 / SF3` in `(s₀, w₀₁, l₀)` and the 14-variable
   specialized reverse root `Λ* = lamStarNum14 / lamStarDen14`, proving `deg_{s₁} ≤ 1` for both
   numerator and denominator and nonvanishing at the layered point `x`;
3. The 23-dimensional irreducible chart `Z₁₂` (`Fin 23`), proving `A₁₅(Ψ₁|Z₁₂) = B₁₅(Ψ₁|Z₁₂) = 0`
   via `face0_param_vanish` and `∂z₀/∂z₁ ≠ 0` on `Z₁₂`;
4. A single strictly lower-triangular `14×14` minor theorem killing all five excluded slots of `Λ*`
   (`w₂₃ = 5`, `s₂ = 3`, `s₃ = 4`, `w₀₂ = 9`, `w₀₃ = 8`), yielding the 9-variable reduction of `Λ*`
   and the diagonal identity `Λ*|_{s₁ = s₀} = l₁`.
-/

@[expose] public section

set_option maxHeartbeats 1600000
noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0N01

open MvPolynomial Matrix Function
open IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap

variable {K : Type*} [Field K]

/-! ## Section 1: General Coordinate-Reduction Engine (`evalKeep`) -/

section CoordReduction

/-- Substitute `X j` for `j ∈ Keep` and `C (pt j)` for `j ∉ Keep`. -/
def evalKeep {n : ℕ} (Keep : Finset (Fin n)) (pt : Fin n → K) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun j : Fin n ↦ if j ∈ Keep then X j else C (pt j)

theorem eval_evalKeep_self {n : ℕ} (Keep : Finset (Fin n)) (pt : Fin n → K)
    (P : MvPolynomial (Fin n) K) :
    eval pt (evalKeep Keep pt P) = eval pt P := by
  change ((aeval (R := K) pt).comp (evalKeep Keep pt)) P = aeval (R := K) pt P
  congr 1; apply MvPolynomial.algHom_ext; intro j
  by_cases hj : j ∈ Keep <;> simp [evalKeep, hj]

theorem evalKeep_degreeOf_zero {n : ℕ} (Keep : Finset (Fin n)) (pt : Fin n → K)
    (P : MvPolynomial (Fin n) K) {j : Fin n} (hj : j ∉ Keep) :
    (evalKeep Keep pt P).degreeOf j = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalKeep]
  | add p q hp hq =>
    rw [map_add]
    exact Nat.le_zero.mp ((degreeOf_add_le j _ _).trans (max_le hp.le hq.le))
  | mul_X p i ih =>
    rw [map_mul]
    have hi : (evalKeep Keep pt (X i)).degreeOf j = 0 := by
      by_cases hk : i ∈ Keep
      · have hne : j ≠ i := fun he ↦ hj (he ▸ hk)
        simp [evalKeep, hk, degreeOf_X_of_ne hne]
      · simp [evalKeep, hk]
    exact Nat.le_zero.mp ((degreeOf_mul_le j _ _).trans (by rw [ih, hi]))

theorem evalKeep_degreeOf_le {n : ℕ} (Keep : Finset (Fin n)) (pt : Fin n → K)
    (P : MvPolynomial (Fin n) K) (j : Fin n) :
    (evalKeep Keep pt P).degreeOf j ≤ P.degreeOf j := by
  have hsum : ∀ (s : Finset (Fin n →₀ ℕ)) (f : (Fin n →₀ ℕ) → MvPolynomial (Fin n) K) (k : ℕ),
      (∀ d ∈ s, (f d).degreeOf j ≤ k) → (∑ d ∈ s, f d).degreeOf j ≤ k := by
    intro s f k hf
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      exact (degreeOf_add_le j _ _).trans (max_le (hf a (Finset.mem_cons_self a s))
        (ih fun d hd ↦ hf d (Finset.mem_cons_of_mem hd)))
  conv_lhs => rw [P.as_sum, map_sum]
  refine hsum P.support _ (P.degreeOf j) fun d hd ↦ ?_
  have hd_le : d j ≤ P.degreeOf j := by
    rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun b : Fin n →₀ ℕ ↦ b j) hd
  simp only [evalKeep, aeval_monomial]
  have hmul : ∀ (s : Finset (Fin n)) (f : Fin n → MvPolynomial (Fin n) K),
      (∏ i ∈ s, f i).degreeOf j ≤ ∑ i ∈ s, (f i).degreeOf j := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ihs =>
      rw [Finset.prod_cons, Finset.sum_cons]
      exact (degreeOf_mul_le j _ _).trans (Nat.add_le_add_left ihs _)
  have hpow : ∀ (k : ℕ) (g : MvPolynomial (Fin n) K), (g ^ k).degreeOf j ≤ k * g.degreeOf j := by
    intro k g
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ, Nat.succ_mul]
      exact (degreeOf_mul_le j _ _).trans (Nat.add_le_add_right ihk _)
  calc (C (P.coeff d) * ∏ i ∈ d.support,
          (if i ∈ Keep then (X i : MvPolynomial (Fin n) K) else C (pt i)) ^ d i).degreeOf j
      ≤ (C (P.coeff d) : MvPolynomial (Fin n) K).degreeOf j +
          (∏ i ∈ d.support, (if i ∈ Keep then (X i : MvPolynomial (Fin n) K) else C (pt i)) ^ d i).degreeOf j :=
        degreeOf_mul_le j _ _
    _ ≤ 0 + ∑ i ∈ d.support,
          ((if i ∈ Keep then (X i : MvPolynomial (Fin n) K) else C (pt i)) ^ d i).degreeOf j := by
        rw [degreeOf_C]; exact Nat.add_le_add_left (hmul _ _) 0
    _ = ∑ i ∈ d.support,
          ((if i ∈ Keep then (X i : MvPolynomial (Fin n) K) else C (pt i)) ^ d i).degreeOf j := zero_add _
    _ ≤ ∑ i ∈ d.support, if i = j then d j else 0 := by
        apply Finset.sum_le_sum; intro i _
        refine (hpow (d i) _).trans ?_
        by_cases hk : i ∈ Keep
        · simp only [hk, ↓reduceIte]
          by_cases hij : j = i
          · subst hij; simp
          · simp [Ne.symm hij, degreeOf_X_of_ne hij]
        · simp [hk]
    _ ≤ d j := by rw [Finset.sum_ite_eq']; split_ifs <;> omega
    _ ≤ P.degreeOf j := hd_le

/-- If `P` has `degreeOf j = 0` for all `j ∉ Keep`, then `aeval f P = aeval g P` whenever `f` and `g`
agree on `Keep`. -/
theorem aeval_eq_of_degreeOf_zero_outside {n : ℕ} {R : Type*} [CommRing R] [Algebra K R]
    (Keep : Finset (Fin n)) (P : MvPolynomial (Fin n) K)
    (hdeg : ∀ j ∉ Keep, P.degreeOf j = 0) {f g : Fin n → R}
    (hfg : ∀ j ∈ Keep, f j = g j) :
    aeval f P = aeval g P := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  simp only [aeval_monomial]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hkeep : j ∈ Keep := by
    by_contra hnot
    have h0 := hdeg j hnot
    have hle : d j ≤ P.degreeOf j := by
      rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun b : Fin n →₀ ℕ ↦ b j) hd
    have hpos : d j ≠ 0 := Finsupp.mem_support_iff.mp hj
    omega
  dsimp only; rw [hfg j hkeep]

/-- **General coordinate-reduction theorem (`evalKeep_cross_eq`):**
in `CharZero K`, if `fracDeriv j (R / S) = 0` for all `j ∉ Keep`, then specializing the dropped
variables to `pt` gives `R * evalKeep Keep pt S = evalKeep Keep pt R * S`, while keeping
`eval pt (evalKeep Keep pt S) = eval pt S`! -/
theorem evalKeep_cross_eq [CharZero K] {n : ℕ} (Keep : Finset (Fin n)) (pt : Fin n → K)
    (R S : MvPolynomial (Fin n) K) (hS : S ≠ 0)
    (hkill : ∀ j : Fin n, j ∉ Keep →
      fracDeriv j
        (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) R /
         algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) S) = 0) :
    R * evalKeep Keep pt S = evalKeep Keep pt R * S := by
  have hmem :
      algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) R /
        algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) S ∈
      coordinateField (K := K) (Keep : Set (Fin n)) :=
    mem_coordinateField_of_fracDeriv_eq_zero _ _ fun j hj ↦ hkill j (by simpa using hj)
  have hrep : ∀ w ∈ coordinateField (K := K) (Keep : Set (Fin n)),
      ∃ P0 Q0 : MvPolynomial (Fin n) K, Q0 ≠ 0 ∧
        evalKeep Keep pt P0 = P0 ∧ evalKeep Keep pt Q0 = Q0 ∧
        w = algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) P0 /
              algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) Q0 := by
    intro w hw
    refine IntermediateField.adjoin_induction (F := K)
      (motive := fun z _ ↦ ∃ P0 Q0 : MvPolynomial (Fin n) K, Q0 ≠ 0 ∧
        evalKeep Keep pt P0 = P0 ∧ evalKeep Keep pt Q0 = Q0 ∧
        z = algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) P0 /
              algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) Q0)
      ?_ ?_ ?_ ?_ ?_ hw
    · rintro z ⟨⟨j, hj⟩, rfl⟩
      refine ⟨X j, 1, one_ne_zero, ?_, map_one _, by simp⟩
      simp [evalKeep, show j ∈ Keep by simpa using hj]
    · intro c
      refine ⟨C c, 1, one_ne_zero, by simp [evalKeep], map_one _, ?_⟩
      rw [map_one, div_one, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)]
    · rintro x y _ _ ⟨P1, Q1, hQ1, hP1k, hQ1k, rfl⟩ ⟨P2, Q2, hQ2, hP2k, hQ2k, rfl⟩
      refine ⟨P1 * Q2 + P2 * Q1, Q1 * Q2, mul_ne_zero hQ1 hQ2,
        by simp [hP1k, hQ1k, hP2k, hQ2k], by simp [hQ1k, hQ2k], ?_⟩
      have hm1 : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) Q1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hQ1)
      have hm2 : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) Q2 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hQ2)
      rw [div_add_div _ _ hm1 hm2, map_add, map_mul, map_mul, map_mul]
      ring
    · rintro x _ ⟨P1, Q1, hQ1, hP1k, hQ1k, rfl⟩
      by_cases hP1 : P1 = 0
      · subst hP1
        refine ⟨0, 1, one_ne_zero, map_zero _, map_one _, by simp⟩
      · refine ⟨Q1, P1, hP1, hQ1k, hP1k, by rw [inv_div]⟩
    · rintro x y _ _ ⟨P1, Q1, hQ1, hP1k, hQ1k, rfl⟩ ⟨P2, Q2, hQ2, hP2k, hQ2k, rfl⟩
      refine ⟨P1 * P2, Q1 * Q2, mul_ne_zero hQ1 hQ2,
        by simp [hP1k, hP2k], by simp [hQ1k, hQ2k], by rw [div_mul_div_comm, map_mul, map_mul]⟩
  obtain ⟨P0, Q0, hQ0, hP0k, hQ0k, hEq⟩ := hrep _ hmem
  have hmS : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) S ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hS)
  have hmQ0 : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) Q0 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hQ0)
  rw [div_eq_div_iff hmS hmQ0, ← map_mul, ← map_mul] at hEq
  have hpoly : R * Q0 = P0 * S :=
    IsFractionRing.injective (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) hEq
  have hpolyK : evalKeep Keep pt R * Q0 = P0 * evalKeep Keep pt S := by
    have h := congrArg (evalKeep Keep pt) hpoly
    simpa only [map_mul, hP0k, hQ0k] using h
  have hmulQ0 : (R * evalKeep Keep pt S) * Q0 = (evalKeep Keep pt R * S) * Q0 := by
    calc (R * evalKeep Keep pt S) * Q0
        = (R * Q0) * evalKeep Keep pt S := by ring
      _ = (P0 * S) * evalKeep Keep pt S := by rw [hpoly]
      _ = (P0 * evalKeep Keep pt S) * S := by ring
      _ = (evalKeep Keep pt R * Q0) * S := by rw [← hpolyK]
      _ = (evalKeep Keep pt R * S) * Q0 := by ring
  exact mul_right_cancel₀ hQ0 hmulQ0

/-- Convert a polynomial in `K[n]` independent of `j ∉ Keep` to a polynomial in `K[k]` along
an injective index map `idx : Fin k → Fin n` whose range is `Keep`. -/
def projectPoly {k n : ℕ} (_idx : Fin k → Fin n) (inv : Fin n → Option (Fin k))
    (pt : Fin n → K) (P : MvPolynomial (Fin n) K) : MvPolynomial (Fin k) K :=
  aeval (fun j : Fin n ↦ match inv j with | some i => X i | none => C (pt j)) P

theorem rename_projectPoly_eq_evalKeep {k n : ℕ} (Keep : Finset (Fin n))
    (idx : Fin k → Fin n) (inv : Fin n → Option (Fin k))
    (hspec : ∀ j : Fin n, (j ∈ Keep ∧ ∃ i : Fin k, inv j = some i ∧ idx i = j) ∨
      (j ∉ Keep ∧ inv j = none))
    (pt : Fin n → K) (P : MvPolynomial (Fin n) K) :
    rename idx (projectPoly idx inv pt P) = evalKeep Keep pt P := by
  change ((rename idx).comp (aeval _)) P = evalKeep Keep pt P
  rw [comp_aeval]
  congr 1; apply MvPolynomial.algHom_ext; intro j
  simp only [aeval_X, evalKeep]
  rcases hspec j with ⟨hj, i, hinv, hidx⟩ | ⟨hj, hinv⟩
  · simp [hj, hinv, hidx]
  · simp [hj, hinv]

end CoordReduction

/-! ## Section 2: 3-Variable `F3` and 14-Variable `Λ*` (`lamStar`) -/

section F3AndLamStar

/-- Evaluate a 3-variable rational function `RF3 / SF3` at `(a, b, c)` in any field `E` over `K`. -/
def evalF3 {E : Type*} [Field E] [Algebra K E] (RF3 SF3 : MvPolynomial (Fin 3) K)
    (a b c : E) : E :=
  aeval ![a, b, c] RF3 / aeval ![a, b, c] SF3

/-- Extract 3-variable `(RF3, SF3)` in `(s₀, w₀₁, l₀)` when `F_b = 0`. -/
theorem exists_F3_of_fracDeriv0_eq_zero [CharZero K]
    {x : Fin 4 → K} {RF SF : MvPolynomial (Fin 4) K} (hSF0 : SF ≠ 0)
    (hSF_eval : eval x SF ≠ 0)
    (hFl0 : fracDeriv 3
      (algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) RF /
       algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) SF) ≠ 0)
    (hFb0 : fracDeriv 0
      (algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) RF /
       algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) SF) = 0) :
    ∃ RF3 SF3 : MvPolynomial (Fin 3) K,
      SF3 ≠ 0 ∧
      eval ![x 1, x 2, x 3] SF3 ≠ 0 ∧
      RF * rename Fin.succ SF3 = rename Fin.succ RF3 * SF ∧
      eval ![x 1, x 2, x 3] RF3 / eval ![x 1, x 2, x 3] SF3 = eval x RF / eval x SF ∧
      fracDeriv 2
        (algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) RF3 /
         algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) SF3) ≠ 0 := by
  let Keep3 : Finset (Fin 4) := {1, 2, 3}
  let inv3 : Fin 4 → Option (Fin 3) := ![none, some 0, some 1, some 2]
  have hspec : ∀ j : Fin 4, (j ∈ Keep3 ∧ ∃ i : Fin 3, inv3 j = some i ∧ Fin.succ i = j) ∨
      (j ∉ Keep3 ∧ inv3 j = none) := by
    intro j; fin_cases j
    · exact Or.inr ⟨by decide, rfl⟩
    · exact Or.inl ⟨by decide, 0, rfl, rfl⟩
    · exact Or.inl ⟨by decide, 1, rfl, rfl⟩
    · exact Or.inl ⟨by decide, 2, rfl, rfl⟩
  let RF3 := projectPoly Fin.succ inv3 x RF
  let SF3 := projectPoly Fin.succ inv3 x SF
  have hR_ren : rename Fin.succ RF3 = evalKeep Keep3 x RF :=
    rename_projectPoly_eq_evalKeep Keep3 Fin.succ inv3 hspec x RF
  have hS_ren : rename Fin.succ SF3 = evalKeep Keep3 x SF :=
    rename_projectPoly_eq_evalKeep Keep3 Fin.succ inv3 hspec x SF
  have hcross3 : RF * rename Fin.succ SF3 = rename Fin.succ RF3 * SF := by
    rw [hR_ren, hS_ren]
    refine evalKeep_cross_eq Keep3 x RF SF hSF0 fun j hj ↦ ?_
    have hj0 : j = 0 := by fin_cases j <;> first | rfl | exact (hj (by decide)).elim
    subst hj0; exact hFb0
  have hx_comp : x ∘ Fin.succ = ![x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
  have hSF3_eval : eval ![x 1, x 2, x 3] SF3 ≠ 0 := by
    rw [← hx_comp, ← eval_rename, hS_ren, eval_evalKeep_self]
    exact hSF_eval
  have hSF3_ne : SF3 ≠ 0 := fun h0 ↦ hSF3_eval (by rw [h0, map_zero])
  have hRF3_eval : eval ![x 1, x 2, x 3] RF3 = eval x RF := by
    rw [← hx_comp, ← eval_rename, hR_ren, eval_evalKeep_self]
  have hSF3_eval_eq : eval ![x 1, x 2, x 3] SF3 = eval x SF := by
    rw [← hx_comp, ← eval_rename, hS_ren, eval_evalKeep_self]
  have hFl3 : fracDeriv 2
      (algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) RF3 /
       algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) SF3) ≠ 0 := by
    intro h0
    have h1 := (fracDeriv_rename_frac_eq_zero_iff Fin.succ (Fin.succ_injective 3) hSF3_ne 2).mpr h0
    have hfrac :
        algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) (rename Fin.succ RF3) /
          algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) (rename Fin.succ SF3) =
        algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) RF /
          algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) SF := by
      have hmS : algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) SF ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hSF0)
      have hmS3 : algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) (rename Fin.succ SF3) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero
          fun hz ↦ hSF3_ne (rename_injective Fin.succ (Fin.succ_injective 3) (hz.trans (map_zero _).symm)))
      rw [div_eq_div_iff hmS3 hmS, ← map_mul, ← map_mul, hcross3]
    rw [hfrac] at h1
    exact hFl0 h1
  exact ⟨RF3, SF3, hSF3_ne, hSF3_eval, hcross3, by rw [hRF3_eval, hSF3_eval_eq], hFl3⟩

/-- `skip11 : Fin 14 → Fin 15` drops slot `11` (`l₀`), matching `X^(m)'` (`0..10 ↦ 0..10`, `11..13 ↦ 12..14`). -/
def skip11 : Fin 14 → Fin 15 := (11 : Fin 15).succAbove

/-- Map `Fin 15 → Option (Fin 14)` inverting `skip11` (sending `11 ↦ none`). -/
def invSkip11 : Fin 15 → Option (Fin 14) :=
  fun r ↦ if hr : r.1 < 11 then some ⟨r.1, by omega⟩
          else if hr11 : r.1 = 11 then none
          else some ⟨r.1 - 1, by omega⟩

/-- The 3 slots `(s₀ = 1, w₀₁ = 10, l₁ = 11)` inside `Fin 14` where `F3` is evaluated for `Λ*`. -/
def f3In14 : Fin 3 → Fin 14 := ![1, 10, 11]

/-- Drop slot `11` from a `Fin 15` polynomial by evaluating `X 11 ↦ 0` into `MvPolynomial (Fin 14) K`. -/
def drop11 (P : MvPolynomial (Fin 15) K) : MvPolynomial (Fin 14) K :=
  aeval (fun r : Fin 15 ↦ match invSkip11 r with | some i => X i | none => (0 : MvPolynomial (Fin 14) K)) P

/-- **Numerator of `Λ*` in `MvPolynomial (Fin 14) K`:** clears `SF3(s₀, w₀₁, l₁)` once from
`revRootNum Q 11(X', RF3 / SF3)`. -/
def lamStarNum14 (Q : MvPolynomial (Vertex 4) K) (RF3 SF3 : MvPolynomial (Fin 3) K) :
    MvPolynomial (Fin 14) K :=
  drop11 (pderiv 11 (revRootNum Q 11)) * rename f3In14 RF3 +
    drop11 (revRootNum Q 11) * rename f3In14 SF3

/-- **Denominator of `Λ*` in `MvPolynomial (Fin 14) K`:** clears `SF3(s₀, w₀₁, l₁)` once from
`revRootDen Q 11(X', RF3 / SF3)`. -/
def lamStarDen14 (Q : MvPolynomial (Vertex 4) K) (RF3 SF3 : MvPolynomial (Fin 3) K) :
    MvPolynomial (Fin 14) K :=
  drop11 (pderiv 11 (revRootDen Q 11)) * rename f3In14 RF3 +
    drop11 (revRootDen Q 11) * rename f3In14 SF3

/-- **`Λ*` as an element of `K(14)` (`FractionRing (MvPolynomial (Fin 14) K)`).** -/
def lamStarFrac (Q : MvPolynomial (Vertex 4) K) (RF3 SF3 : MvPolynomial (Fin 3) K) :
    FractionRing (MvPolynomial (Fin 14) K) :=
  algebraMap (MvPolynomial (Fin 14) K) _ (lamStarNum14 Q RF3 SF3) /
    algebraMap (MvPolynomial (Fin 14) K) _ (lamStarDen14 Q RF3 SF3)

theorem revRootNum_deg11_le_one {Q : MvPolynomial (Vertex 4) K} (_hMA : IsMultiAffine Q) :
    (revRootNum Q 11).degreeOf 11 ≤ 1 := by
  unfold revRootNum
  rw [degreeOf_neg]
  refine (degreeOf_add_le 11 _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le 11 _ _).trans ?_
    rw [degreeOf_X, degreeOf_killVarBT_self]; simp
  · exact (degreeOf_killVarBT_self 11 _).le.trans (by omega)

theorem revRootDen_deg11_le_one {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    (revRootDen Q 11).degreeOf 11 ≤ 1 := by
  unfold revRootDen
  refine (degreeOf_add_le 11 _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le 11 _ _).trans ?_
    have h0 : (pderiv 11 (n01A15 Q)).degreeOf 11 = 0 :=
      degreeOf_pderiv_self_eq_zero_bt (n01A15_degreeOf_le_one hMA 11)
    rw [degreeOf_X, h0]; simp
  · have h0 : (pderiv 11 (n01B15 Q)).degreeOf 11 = 0 :=
      degreeOf_pderiv_self_eq_zero_bt (n01B15_degreeOf_le_one hMA 11)
    rw [h0]; exact Nat.zero_le 1

/-- Key clearing identity: for any `P : MvPolynomial (Fin 15) K` with `P.degreeOf 11 ≤ 1`,
evaluating `drop11 (pderiv 11 P) * rename f3In14 RF3 + drop11 P * rename f3In14 SF3` at `u : Fin 14 → E`
equals `aeval (u ∘ f3In14) SF3 * aeval (update u15 11 (F3(u 1, u 10, u 11))) P`! -/
theorem aeval_lamStar_clear {E : Type*} [Field E] [Algebra K E]
    (P : MvPolynomial (Fin 15) K) (hdeg : P.degreeOf 11 ≤ 1)
    (RF3 SF3 : MvPolynomial (Fin 3) K) (u : Fin 14 → E)
    (hS : aeval ![u 1, u 10, u 11] SF3 ≠ 0) :
    let u15 : Fin 15 → E := fun r ↦
      match invSkip11 r with | some i => u i | none => evalF3 RF3 SF3 (u 1) (u 10) (u 11)
    aeval u (drop11 (pderiv 11 P) * rename f3In14 RF3 + drop11 P * rename f3In14 SF3) =
      aeval ![u 1, u 10, u 11] SF3 * aeval u15 P := by
  intro u15
  have hlin := eq_killVarBT_add_X_mul_pderiv (v := (11 : Fin 15)) hdeg
  have hdrop (G : MvPolynomial (Fin 15) K) (hG0 : G.degreeOf 11 = 0) :
      aeval u (drop11 G) = aeval u15 G := by
    rw [drop11, ← AlgHom.comp_apply, comp_aeval]
    refine eval₂_eq_of_degreeOf_zero_bt (algebraMap K E) hG0 fun r hr ↦ ?_
    have hsome : ∃ i : Fin 14, invSkip11 r = some i := by
      unfold invSkip11
      by_cases hlt : r.1 < 11
      · exact ⟨⟨r.1, by omega⟩, by simp [hlt]⟩
      · have hne : r.1 ≠ 11 := fun h ↦ hr (Fin.ext h)
        exact ⟨⟨r.1 - 1, by omega⟩, by simp [hlt, hne]⟩
    obtain ⟨i, hi⟩ := hsome
    simp [u15, hi]
  have hdropP : aeval u (drop11 P) = aeval u15 (killVarBT 11 P) := by
    have h1 : drop11 P = drop11 (killVarBT 11 P) := by
      conv_lhs => rw [hlin]
      simp [drop11, invSkip11]
    rw [h1, hdrop (killVarBT 11 P) (degreeOf_killVarBT_self 11 P)]
  have hdropPd : aeval u (drop11 (pderiv 11 P)) = aeval u15 (pderiv 11 P) :=
    hdrop (pderiv 11 P) (degreeOf_pderiv_self_eq_zero_bt hdeg)
  have hren (G : MvPolynomial (Fin 3) K) : aeval u (rename f3In14 G) = aeval ![u 1, u 10, u 11] G := by
    rw [aeval_rename]
    congr 2; funext i; fin_cases i <;> rfl
  rw [map_add, map_mul, map_mul, hren RF3, hren SF3, hdropP, hdropPd]
  have hev := congrArg (aeval u15) hlin
  rw [map_add, map_mul, aeval_X] at hev
  have hu11 : u15 11 = aeval ![u 1, u 10, u 11] RF3 / aeval ![u 1, u 10, u 11] SF3 := by
    simp [u15, invSkip11, evalF3]
  rw [hev, hu11, mul_add]
  field_simp [hS]
  ring

theorem aeval_lamStarNum14 {E : Type*} [Field E] [Algebra K E]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (RF3 SF3 : MvPolynomial (Fin 3) K) (u : Fin 14 → E)
    (hS : aeval ![u 1, u 10, u 11] SF3 ≠ 0) :
    let u15 : Fin 15 → E := fun r ↦
      match invSkip11 r with | some i => u i | none => evalF3 RF3 SF3 (u 1) (u 10) (u 11)
    aeval u (lamStarNum14 Q RF3 SF3) =
      aeval ![u 1, u 10, u 11] SF3 * aeval u15 (revRootNum Q 11) :=
  aeval_lamStar_clear (revRootNum Q 11) (revRootNum_deg11_le_one hMA) RF3 SF3 u hS

theorem aeval_lamStarDen14 {E : Type*} [Field E] [Algebra K E]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (RF3 SF3 : MvPolynomial (Fin 3) K) (u : Fin 14 → E)
    (hS : aeval ![u 1, u 10, u 11] SF3 ≠ 0) :
    let u15 : Fin 15 → E := fun r ↦
      match invSkip11 r with | some i => u i | none => evalF3 RF3 SF3 (u 1) (u 10) (u 11)
    aeval u (lamStarDen14 Q RF3 SF3) =
      aeval ![u 1, u 10, u 11] SF3 * aeval u15 (revRootDen Q 11) :=
  aeval_lamStar_clear (revRootDen Q 11) (revRootDen_deg11_le_one hMA) RF3 SF3 u hS

/-- Both `lamStarNum14` and `lamStarDen14` have degree `≤ 1` in `X 2` (`s₁`) — crucial for
fractional-linearity of `H(a, b, w, l)` in `b` (Case ii-b-2)! -/
theorem lamStar_deg_s1_le_one {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (RF3 SF3 : MvPolynomial (Fin 3) K) :
    (lamStarNum14 Q RF3 SF3).degreeOf 2 ≤ 1 ∧ (lamStarDen14 Q RF3 SF3).degreeOf 2 ≤ 1 := by
  have hf3_no2 (G : MvPolynomial (Fin 3) K) : (rename f3In14 G).degreeOf 2 = 0 := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add]; exact Nat.le_zero.mp ((degreeOf_add_le 2 _ _).trans (max_le hp.le hq.le))
    | mul_X p i ih =>
      rw [map_mul, rename_X]
      have hne : (2 : Fin 14) ≠ f3In14 i := by fin_cases i <;> decide
      exact Nat.le_zero.mp ((degreeOf_mul_le 2 _ _).trans (by rw [ih, degreeOf_X_of_ne hne]))
  have hdrop_deg (P : MvPolynomial (Fin 15) K) : (drop11 P).degreeOf 2 ≤ P.degreeOf 2 := by
    have hsum : ∀ (s : Finset (Fin 15 →₀ ℕ)) (f : (Fin 15 →₀ ℕ) → MvPolynomial (Fin 14) K) (k : ℕ),
        (∀ d ∈ s, (f d).degreeOf 2 ≤ k) → (∑ d ∈ s, f d).degreeOf 2 ≤ k := by
      intro s f k hf
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons]
        exact (degreeOf_add_le 2 _ _).trans (max_le (hf a (Finset.mem_cons_self a s))
          (ih fun d hd ↦ hf d (Finset.mem_cons_of_mem hd)))
    conv_lhs => rw [drop11, P.as_sum, map_sum]
    refine hsum P.support _ (P.degreeOf 2) fun d hd ↦ ?_
    have hd_le : d 2 ≤ P.degreeOf 2 := by
      rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun b : Fin 15 →₀ ℕ ↦ b 2) hd
    simp only [aeval_monomial]
    have hmul : ∀ (s : Finset (Fin 15)) (f : Fin 15 → MvPolynomial (Fin 14) K),
        (∏ i ∈ s, f i).degreeOf 2 ≤ ∑ i ∈ s, (f i).degreeOf 2 := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ihs =>
        rw [Finset.prod_cons, Finset.sum_cons]
        exact (degreeOf_mul_le 2 _ _).trans (Nat.add_le_add_left ihs _)
    have hpow : ∀ (k : ℕ) (g : MvPolynomial (Fin 14) K), (g ^ k).degreeOf 2 ≤ k * g.degreeOf 2 := by
      intro k g
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ, Nat.succ_mul]
        exact (degreeOf_mul_le 2 _ _).trans (Nat.add_le_add_right ihk _)
    calc (C (P.coeff d) * ∏ i ∈ d.support,
            (match invSkip11 i with | some k => (X k : MvPolynomial (Fin 14) K) | none => 0) ^ d i).degreeOf 2
        ≤ (C (P.coeff d) : MvPolynomial (Fin 14) K).degreeOf 2 +
            (∏ i ∈ d.support, (match invSkip11 i with | some k => (X k : MvPolynomial (Fin 14) K) | none => 0) ^ d i).degreeOf 2 :=
          degreeOf_mul_le (2 : Fin 14) _ _
      _ ≤ 0 + ∑ i ∈ d.support, ((match invSkip11 i with | some k => (X k : MvPolynomial (Fin 14) K) | none => 0) ^ d i).degreeOf 2 := by
          rw [degreeOf_C]; exact Nat.add_le_add_left (hmul _ _) 0
      _ = ∑ i ∈ d.support, ((match invSkip11 i with | some k => (X k : MvPolynomial (Fin 14) K) | none => 0) ^ d i).degreeOf 2 :=
          zero_add _
      _ ≤ ∑ i ∈ d.support, if i = 2 then d 2 else 0 := by
          apply Finset.sum_le_sum; intro i _
          refine (hpow (d i) _).trans ?_
          fin_cases i <;> simp [invSkip11, degreeOf_X]
      _ ≤ d 2 := by rw [Finset.sum_ite_eq']; split_ifs <;> omega
      _ ≤ P.degreeOf 2 := hd_le
  have hnum2 : (revRootNum Q 11).degreeOf 2 ≤ 1 := by
    unfold revRootNum; rw [degreeOf_neg]
    refine (degreeOf_add_le 2 _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le 2 _ _).trans ?_
      rw [degreeOf_X_of_ne (by decide : (2 : Fin 15) ≠ 11), add_zero]
      exact (GlobalO1Branch2.degreeOf_killVarBT_le 11 2 _).trans (n01A15_degreeOf_le_one hMA 2)
    · exact (GlobalO1Branch2.degreeOf_killVarBT_le 11 2 _).trans (n01B15_degreeOf_le_one hMA 2)
  have hden2 : (revRootDen Q 11).degreeOf 2 ≤ 1 := by
    unfold revRootDen
    refine (degreeOf_add_le 2 _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le 2 _ _).trans ?_
      rw [degreeOf_X_of_ne (by decide : (2 : Fin 15) ≠ 11), add_zero]
      exact (pderiv_degreeOf_le_bt 11 2 _).trans (n01A15_degreeOf_le_one hMA 2)
    · exact (pderiv_degreeOf_le_bt 11 2 _).trans (n01B15_degreeOf_le_one hMA 2)
  refine ⟨?_, ?_⟩
  · unfold lamStarNum14
    refine (degreeOf_add_le 2 _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le 2 _ _).trans ?_
      rw [hf3_no2 RF3, add_zero]
      exact (hdrop_deg _).trans ((pderiv_degreeOf_le_bt 11 2 _).trans hnum2)
    · refine (degreeOf_mul_le 2 _ _).trans ?_
      rw [hf3_no2 SF3, add_zero]
      exact (hdrop_deg _).trans hnum2
  · unfold lamStarDen14
    refine (degreeOf_add_le 2 _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le 2 _ _).trans ?_
      rw [hf3_no2 RF3, add_zero]
      exact (hdrop_deg _).trans ((pderiv_degreeOf_le_bt 11 2 _).trans hden2)
    · refine (degreeOf_mul_le 2 _ _).trans ?_
      rw [hf3_no2 SF3, add_zero]
      exact (hdrop_deg _).trans hden2

/-- The layered base point in `Fin 14` corresponding to `x : Fin 4 → K`. -/
def layered14 (x : Fin 4 → K) : Fin 14 → K :=
  ![x 0, x 1, x 1, x 1, x 1, x 2, x 2, x 2, x 2, x 2, x 2, x 3, x 3, x 3]

theorem layered14_eq_baseInit26 (x : Fin 4 → K) (m : Fin 5) (i : Fin 14) :
    baseInit26 x (low26Col m (skip11 i)) = layered14 x i := by
  rw [baseInit26_eq_wt]
  fin_cases m <;> fin_cases i <;> rfl

/-- At the layered point `layered14 x`, `lamStarDen14` is nonzero and `lamStarNum14 / lamStarDen14 = x 3`! -/
theorem eval_lamStar_layered [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hg0 : normG Q x 0 ≠ 0)
    {RF3 SF3 : MvPolynomial (Fin 3) K}
    (hSF3_eval : eval ![x 1, x 2, x 3] SF3 ≠ 0)
    (hF3_eval : eval ![x 1, x 2, x 3] RF3 / eval ![x 1, x 2, x 3] SF3 = x4Val Q x) :
    eval (layered14 x) (lamStarDen14 Q RF3 SF3) ≠ 0 ∧
    eval (layered14 x) (lamStarNum14 Q RF3 SF3) / eval (layered14 x) (lamStarDen14 Q RF3 SF3) = x 3 := by
  have harg3 : ![layered14 x 1, layered14 x 10, layered14 x 11] = ![x 1, x 2, x 3] := by
    funext i; fin_cases i <;> rfl
  have hS : aeval (R := K) ![layered14 x 1, layered14 x 10, layered14 x 11] SF3 ≠ 0 := by
    rw [harg3]; exact hSF3_eval
  have hu15 : (fun r : Fin 15 ↦
      match invSkip11 r with
      | some i => layered14 x i
      | none => evalF3 RF3 SF3 (layered14 x 1) (layered14 x 10) (layered14 x 11)) =
      update (fun r : Fin 15 ↦ baseInit26 x (low26Col 2 r)) 11 (x4Val Q x) := by
    funext r
    by_cases hr : r = 11
    · subst hr; simp [invSkip11, evalF3, harg3]; exact hF3_eval
    · rw [update_of_ne hr]
      fin_cases r <;> first | exact (hr rfl).elim |
        (simp only [invSkip11, layered14, baseInit26_eq_wt]; rfl)
  have hden := aeval_lamStarDen14 (E := K) hMA RF3 SF3 (layered14 x) hS
  have hnum := aeval_lamStarNum14 (E := K) hMA RF3 SF3 (layered14 x) hS
  rw [hu15, harg3] at hden hnum
  have hden_val : eval (layered14 x) (lamStarDen14 Q RF3 SF3) =
      eval ![x 1, x 2, x 3] SF3 * (-eval x (allDegA Q) * normG Q x 0) := by
    change aeval (R := K) (layered14 x) (lamStarDen14 Q RF3 SF3) = _
    rw [hden]; congr 1
    exact eval_revRootDen11_layered hMA hA 2
  have hden_ne : eval (layered14 x) (lamStarDen14 Q RF3 SF3) ≠ 0 := by
    rw [hden_val]; exact mul_ne_zero hSF3_eval (mul_ne_zero (neg_ne_zero.mpr hA) hg0)
  refine ⟨hden_ne, ?_⟩
  change aeval (R := K) (layered14 x) (lamStarNum14 Q RF3 SF3) /
    aeval (R := K) (layered14 x) (lamStarDen14 Q RF3 SF3) = x 3
  rw [harg3] at hS
  rw [hnum, hden, mul_div_mul_left _ _ hS]
  have hr := eval_revRoot_layered_eq hMA hΔ hα hA hg0 2
  change eval _ (revRootNum Q 11) / eval _ (revRootDen Q 11) = x 3
  rw [hr, baseInit26_eq_wt]; rfl

end F3AndLamStar

/-! ## Section 3: The 23-Dimensional Chart `Z₁₂` (`Fin 23`) and Its Vanishing -/

section Z12Chart

/-- Map each non-private column `c ∈ Fin 26` (`f0PartIdx c < 22`) to its free variable in `Fin 23`
(`0..10 = f0Direct`, `11 = z₁`, `12..22 = f0Fibre`). -/
def z12FreeIdx (c : Fin 26) : Fin 23 :=
  let k := (f0PartIdx c).1
  if hk : k < 11 then ⟨k, by omega⟩
  else if hk2 : k < 22 then ⟨k + 1, by omega⟩
  else 0

theorem z12FreeIdx_f0Direct : ∀ r : Fin 11, z12FreeIdx (f0Direct r) = ⟨r.1, by omega⟩ := by decide
theorem z12FreeIdx_f0Fibre : ∀ r : Fin 11, z12FreeIdx (f0Fibre r) = ⟨r.1 + 12, by omega⟩ := by decide

theorem f0Part_lt22_z12_cases : ∀ c : Fin 26, (f0PartIdx c).1 < 22 →
    (∃ r : Fin 11, c = f0Direct r ∧ z12FreeIdx c = ⟨r.1, by omega⟩) ∨
    (∃ r : Fin 11, c = f0Fibre r ∧ z12FreeIdx c = ⟨r.1 + 12, by omega⟩) := by decide

theorem z12_low_inj : ∀ q : Fin 4,
    Function.Injective (fun r : {r : Fin 15 // r ≠ 11} ↦ z12FreeIdx (low26Col ((0 : Fin 5).succAbove q) r.1)) := by
  decide

theorem z12_low_ne_11 : ∀ (q : Fin 4) (r : Fin 15), r ≠ 11 →
    z12FreeIdx (low26Col ((0 : Fin 5).succAbove q) r) ≠ 11 := by decide

/-- The 14-tuple of free `Z₁₂` variable indices for lower face `m ∈ {2, 3, 4}` (`X^(m)'`). -/
def z12Low14 (m : Fin 5) (i : Fin 14) : Fin 23 :=
  z12FreeIdx (low26Col m (skip11 i))

theorem z12Low14_inj : ∀ q : Fin 3, Function.Injective (z12Low14 ((0 : Fin 5).succAbove q.succ)) := by
  decide

theorem z12Low14_ne_11 : ∀ (q : Fin 3) (i : Fin 14), z12Low14 ((0 : Fin 5).succAbove q.succ) i ≠ 11 := by
  decide

/-- The 4 lower lag targets `(z₁, z₂, z₃, z₄)` on `Z₁₂` (`Fin 23`). -/
def z12LagDef (RF3 SF3 : MvPolynomial (Fin 3) K) (q : Fin 4) :
    FractionRing (MvPolynomial (Fin 23) K) :=
  if hq : q.1 = 0 then Xfrac (K := K) (11 : Fin 23)
  else evalF3 RF3 SF3 (Xfrac (K := K) (0 : Fin 23)) (Xfrac (K := K) (1 : Fin 23))
         (Xfrac (K := K) (⟨q.1 + 4, by omega⟩ : Fin 23))

/-- The 26-tuple of coordinates of `Z₁₂` inside `K(23)`. -/
def z12Coord (Q : MvPolynomial (Vertex 4) K) (RF3 SF3 : MvPolynomial (Fin 3) K)
    (c : Fin 26) : FractionRing (MvPolynomial (Fin 23) K) :=
  if hc : (f0PartIdx c).1 < 22 then Xfrac (K := K) (z12FreeIdx c)
  else
    let q : Fin 4 := ⟨(f0PartIdx c).1 - 22, by omega⟩
    let uq : Fin 15 → FractionRing (MvPolynomial (Fin 23) K) :=
      update (fun r : Fin 15 ↦ Xfrac (K := K) (z12FreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))
        11 (z12LagDef RF3 SF3 q)
    aeval uq (revRootNum Q 11) / aeval uq (revRootDen Q 11)

theorem z12Coord_free (Q : MvPolynomial (Vertex 4) K) (RF3 SF3 : MvPolynomial (Fin 3) K)
    {c : Fin 26} (hc : (f0PartIdx c).1 < 22) :
    z12Coord Q RF3 SF3 c = Xfrac (K := K) (z12FreeIdx c) := by
  simp [z12Coord, hc]

private theorem psi01DeltaCoord_lag_eq (Q : MvPolynomial (Vertex 4) K) (r : Fin 15) (hr : ¬ r.1 < 11)
    (m : Fin 5) (hm : (0 : Fin 5).succAbove ⟨r.1 - 11, by omega⟩ = m) :
    psi01DeltaCoord Q 0 r = delta01Lag Q m := by
  unfold psi01DeltaCoord
  simp only [hr, ↓reduceDIte]
  exact congrArg (delta01Lag Q) hm

/-- `paramV RF SF` vanishes on `n01A15 Q` and `n01B15 Q` (works regardless of whether `F_b = 0`). -/
theorem caseII_paramV_vanish_AB [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    (hvan : deltaMap 0 N = 0 ∧ deltaMap 0 D = 0)
    {RF SF : MvPolynomial (Fin 4) K}
    (hcross : (-sigma01B Q) * rename sigma4To11 SF = rename sigma4To11 RF * sigma01A Q)
    (hSF_eval : eval x SF ≠ 0) :
    paramV RF SF (n01A15 Q) = 0 ∧ paramV RF SF (n01B15 Q) = 0 := by
  let uV : Fin 13 → Delta01Frac K := fun j ↦
    if hj : j.1 < 11 then algebraMap (Delta01Ring K) (Delta01Frac K) (X (upperDelta01Direct 0 ⟨j.1, hj⟩))
    else if j.1 = 11 then algebraMap (Delta01Ring K) (Delta01Frac K) (X 0)
    else delta01Lag Q 1
  have huV_indep : ∀ F : MvPolynomial (Fin 13) K, aeval uV F = 0 → F = 0 := by
    let cols13 : Fin 13 → Fin 19 := fun j ↦
      if hj : j.1 < 11 then upperDelta01Direct 0 ⟨j.1, hj⟩
      else if j.1 = 11 then 0 else 18
    have hcols_inj : Function.Injective cols13 := by decide
    apply algIndep_of_jacobian_det_ne_zero uV cols13
    let J := Matrix.of fun i j : Fin 13 ↦ fracDeriv (cols13 j) (uV i)
    have htri : J.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hlt : i < j := hij
      by_cases hi12 : i.1 < 12
      · have hu : uV i = algebraMap (Delta01Ring K) (Delta01Frac K) (X (cols13 i)) := by
          by_cases hi11 : i.1 < 11
          · simp [uV, cols13, hi11]
          · have hi : i.1 = 11 := by omega
            simp [uV, cols13, hi]
        simp only [J, Matrix.of_apply, hu, fracDeriv_algebraMap, pderiv_X]
        rw [Pi.single_eq_of_ne (hcols_inj.ne (ne_of_lt hlt)), map_zero]
      · omega
    rw [Matrix.det_of_isLowerTriangular J htri]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    by_cases hi12 : i.1 < 12
    · have hu : uV i = algebraMap (Delta01Ring K) (Delta01Frac K) (X (cols13 i)) := by
        by_cases hi11 : i.1 < 11
        · simp [uV, cols13, hi11]
        · have hi : i.1 = 11 := by omega
          simp [uV, cols13, hi]
      simp [J, hu, fracDeriv_algebraMap, pderiv_X]
    · have hi : i = 12 := by ext; omega
      subst hi
      change fracDeriv 18 (delta01Lag Q 1) ≠ 0
      let emb1 := liftAlgHomOfAlgIndep
        (fun r : Fin 15 ↦ algebraMap (Delta01Ring K) (Delta01Frac K) (X (lowDelta01Col 1 r)))
        (fun F hF ↦ by
          have hr : aeval (fun r : Fin 15 ↦ algebraMap (Delta01Ring K) (Delta01Frac K) (X (lowDelta01Col 1 r))) F =
              algebraMap (Delta01Ring K) (Delta01Frac K) (rename (lowDelta01Col 1) F) :=
            (algebraMap_rename_eq_aeval _ F).symm
          rw [hr] at hF
          have h2 := IsFractionRing.injective (Delta01Ring K) _ (hF.trans (map_zero _).symm)
          exact rename_injective (lowDelta01Col 1) (by decide) (by rw [map_zero]; exact h2))
      have h1 : delta01Lag Q 1 = emb1 (n01Tau Q) := by
        dsimp only [emb1]
        rw [delta01Lag_eq_rename_full hMA 1, n01Tau, map_div₀, map_neg, map_neg,
          liftAlgHomOfAlgIndep_algebraMap, liftAlgHomOfAlgIndep_algebraMap,
          map_neg, algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
        rfl
      rw [h1, fracDeriv_lift_eq_of_exclusive _ _ 11 18
        (show (fun r : Fin 15 ↦ algebraMap (Delta01Ring K) (Delta01Frac K) (X (lowDelta01Col 1 r))) 11 =
          algebraMap (Delta01Ring K) (Delta01Frac K) (X 18) by rfl)
        (fun r' hr' ↦ by
          simp only [fracDeriv_algebraMap, pderiv_X]
          have hne : lowDelta01Col 1 r' ≠ 18 := by
            intro h; exact hr' ((show Function.Injective (lowDelta01Col 1) by decide)
              (h.trans (show (18 : Fin 19) = lowDelta01Col 1 11 by decide)))
          rw [Pi.single_eq_of_ne hne, map_zero])]
      intro hz
      exact fracDeriv_n01Tau_ne_zero hMA hI hFull 11
        (emb1.toRingHom.injective (hz.trans (map_zero _).symm))
  let subVFrac := liftAlgHomOfAlgIndep uV huV_indep
  have hsubV_comp : subVFrac.comp (paramV RF SF) = psi01Delta Q 0 := by
    apply MvPolynomial.algHom_ext; intro r
    simp only [AlgHom.comp_apply, paramV, psi01Delta, aeval_X]
    have hX (j : Fin 13) : subVFrac (Xfrac (K := K) j) = uV j := by
      rw [Xfrac, liftAlgHomOfAlgIndep_algebraMap, aeval_X]
    have hF (q : Fin 3) :
        subVFrac (evalF4 RF SF (Xfrac (K := K) (11 : Fin 13)) (Xfrac (K := K) (0 : Fin 13))
          (Xfrac (K := K) (1 : Fin 13)) (Xfrac (K := K) (⟨q.1 + 5, by omega⟩ : Fin 13))) =
          evalF4 RF SF (uV 11) (uV 0) (uV 1) (uV ⟨q.1 + 5, by omega⟩) := by
      have hcomp (P : MvPolynomial (Fin 4) K) :
          subVFrac (aeval ![Xfrac (K := K) (11 : Fin 13), Xfrac (K := K) (0 : Fin 13),
            Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (⟨q.1 + 5, by omega⟩ : Fin 13)] P) =
            aeval ![uV 11, uV 0, uV 1, uV ⟨q.1 + 5, by omega⟩] P := by
        rw [← AlgHom.comp_apply, comp_aeval]
        congr 2; funext i; fin_cases i <;> simp [hX]
      rw [evalF4, map_div₀, hcomp RF, hcomp SF, evalF4]
    by_cases hr : r.1 < 11
    · simp [paramVCoord, psi01DeltaCoord, hr, hX, uV]
    · have hrc : r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
      rcases hrc with rfl | rfl | rfl | rfl
      · have hp : paramVCoord RF SF (11 : Fin 15) = Xfrac (K := K) (12 : Fin 13) := by
          simp [paramVCoord]
        have hu12 : uV (12 : Fin 13) = delta01Lag Q 1 := by simp [uV]
        rw [hp, hX, hu12, psi01DeltaCoord_lag_eq Q 11 (by decide) 1 (by decide)]
      · rw [psi01DeltaCoord_lag_eq Q 12 (by decide) 2 (by decide)]
        have hp : paramVCoord RF SF (12 : Fin 15) =
            evalF4 RF SF (Xfrac (K := K) (11 : Fin 13)) (Xfrac (K := K) (0 : Fin 13))
              (Xfrac (K := K) (1 : Fin 13)) (Xfrac (K := K) (5 : Fin 13)) := by
          simp [paramVCoord]
        rw [hp]
        have hF0 := hF 0
        change subVFrac (evalF4 RF SF (Xfrac 11) (Xfrac 0) (Xfrac 1) (Xfrac 5)) =
          evalF4 RF SF (uV 11) (uV 0) (uV 1) (uV 5) at hF0
        rw [hF0]
        have hd2 := (delta01Lag_eq_evalF4 hMA hA hcross hSF_eval 2 (Or.inl rfl)).1
        have hu0 : uV 0 = algebraMap (Delta01Ring K) (Delta01Frac K) (X 1) := by simp [uV]; rfl
        have hu1 : uV 1 = algebraMap (Delta01Ring K) (Delta01Frac K) (X 5) := by simp [uV]; rfl
        have hu5 : uV 5 = algebraMap (Delta01Ring K) (Delta01Frac K) (X (lowSigma01Col 2 8)) := by simp [uV]; rfl
        have hu11 : uV 11 = algebraMap (Delta01Ring K) (Delta01Frac K) (X 0) := by simp [uV]
        rw [hu11, hu0, hu1, hu5, ← hd2]
      · rw [psi01DeltaCoord_lag_eq Q 13 (by decide) 3 (by decide)]
        have hp : paramVCoord RF SF (13 : Fin 15) =
            evalF4 RF SF (Xfrac (K := K) (11 : Fin 13)) (Xfrac (K := K) (0 : Fin 13))
              (Xfrac (K := K) (1 : Fin 13)) (Xfrac (K := K) (6 : Fin 13)) := by
          simp [paramVCoord]
        rw [hp]
        have hF1 := hF 1
        change subVFrac (evalF4 RF SF (Xfrac 11) (Xfrac 0) (Xfrac 1) (Xfrac 6)) =
          evalF4 RF SF (uV 11) (uV 0) (uV 1) (uV 6) at hF1
        rw [hF1]
        have hd3 := (delta01Lag_eq_evalF4 hMA hA hcross hSF_eval 3 (Or.inr (Or.inl rfl))).1
        have hu0 : uV 0 = algebraMap (Delta01Ring K) (Delta01Frac K) (X 1) := by simp [uV]; rfl
        have hu1 : uV 1 = algebraMap (Delta01Ring K) (Delta01Frac K) (X 5) := by simp [uV]; rfl
        have hu6 : uV 6 = algebraMap (Delta01Ring K) (Delta01Frac K) (X (lowSigma01Col 3 8)) := by simp [uV]; rfl
        have hu11 : uV 11 = algebraMap (Delta01Ring K) (Delta01Frac K) (X 0) := by simp [uV]
        rw [hu11, hu0, hu1, hu6, ← hd3]
      · rw [psi01DeltaCoord_lag_eq Q 14 (by decide) 4 (by decide)]
        have hp : paramVCoord RF SF (14 : Fin 15) =
            evalF4 RF SF (Xfrac (K := K) (11 : Fin 13)) (Xfrac (K := K) (0 : Fin 13))
              (Xfrac (K := K) (1 : Fin 13)) (Xfrac (K := K) (7 : Fin 13)) := by
          simp [paramVCoord]
        rw [hp]
        have hF2 := hF 2
        change subVFrac (evalF4 RF SF (Xfrac 11) (Xfrac 0) (Xfrac 1) (Xfrac 7)) =
          evalF4 RF SF (uV 11) (uV 0) (uV 1) (uV 7) at hF2
        rw [hF2]
        have hd4 := (delta01Lag_eq_evalF4 hMA hA hcross hSF_eval 4 (Or.inr (Or.inr rfl))).1
        have hu0 : uV 0 = algebraMap (Delta01Ring K) (Delta01Frac K) (X 1) := by simp [uV]; rfl
        have hu1 : uV 1 = algebraMap (Delta01Ring K) (Delta01Frac K) (X 5) := by simp [uV]; rfl
        have hu7 : uV 7 = algebraMap (Delta01Ring K) (Delta01Frac K) (X (lowSigma01Col 4 8)) := by simp [uV]; rfl
        have hu11 : uV 11 = algebraMap (Delta01Ring K) (Delta01Frac K) (X 0) := by simp [uV]
        rw [hu11, hu0, hu1, hu7, ← hd4]
  have hvanΔ := psi01Delta_vanish_AB hMA hA hfacA hfacB hvan 0
  have hAV : paramV RF SF (n01A15 Q) = 0 := subVFrac.toRingHom.injective (by
    have := congrArg (fun f : MvPolynomial (Fin 15) K →ₐ[K] Delta01Frac K ↦ f (n01A15 Q)) hsubV_comp
    simpa [hvanΔ.1] using this)
  have hBV : paramV RF SF (n01B15 Q) = 0 := subVFrac.toRingHom.injective (by
    have := congrArg (fun f : MvPolynomial (Fin 15) K →ₐ[K] Delta01Frac K ↦ f (n01B15 Q)) hsubV_comp
    simpa [hvanΔ.2] using this)
  exact ⟨hAV, hBV⟩

/-- Build the 26-tuple of `Z₁₂` inside `LocalHom σ` given local lag targets `zL : Fin 4 → LocalHom σ`. -/
private def buildZ12Local {R : Type*} [Field R] [Algebra K R]
    (Q : MvPolynomial (Vertex 4) K)
    (σ : MvPolynomial (Fin 23) K →ₐ[K] R)
    (zL : Fin 4 → LocalHom σ)
    (hden : ∀ q : Fin 4,
      specHom σ (aeval (update (fun r : Fin 15 ↦
        algebraMap (MvPolynomial (Fin 23) K) (LocalHom σ)
          (X (z12FreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))) 11 (zL q))
        (revRootDen Q 11)) ≠ 0) :
    Fin 26 → LocalHom σ := fun c ↦
  if hc : (f0PartIdx c).1 < 22 then
    algebraMap (MvPolynomial (Fin 23) K) (LocalHom σ) (X (z12FreeIdx c))
  else
    let q : Fin 4 := ⟨(f0PartIdx c).1 - 22, by omega⟩
    let uq : Fin 15 → LocalHom σ :=
      update (fun r : Fin 15 ↦ algebraMap (MvPolynomial (Fin 23) K) (LocalHom σ)
        (X (z12FreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))) 11 (zL q)
    divLocal σ (aeval uq (revRootNum Q 11)) (aeval uq (revRootDen Q 11)) (hden q)

/-- Part 1 of `Z₁₂`: layered specialization via `LocalHom`, `face0_param_vanish`, and `revRootDen`
nonvanishing on lower face 0. -/
private theorem caseII_Z12_vanish [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hg0 : normG Q x 0 ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    (hvan : deltaMap 0 N = 0 ∧ deltaMap 0 D = 0)
    {RF SF : MvPolynomial (Fin 4) K}
    (hcross : (-sigma01B Q) * rename sigma4To11 SF = rename sigma4To11 RF * sigma01A Q)
    (hSF_eval : eval x SF ≠ 0)
    {RF3 SF3 : MvPolynomial (Fin 3) K}
    (hSF3_eval : eval ![x 1, x 2, x 3] SF3 ≠ 0)
    (hcross3 : RF * rename Fin.succ SF3 = rename Fin.succ RF3 * SF) :
    (∀ q : Fin 3, rename (![0, 1, ⟨q.1 + 5, by omega⟩] : Fin 3 → Fin 23) SF3 ≠ 0) ∧
    (∀ q : Fin 4,
      let uq : Fin 15 → FractionRing (MvPolynomial (Fin 23) K) :=
        update (fun r : Fin 15 ↦ Xfrac (K := K) (z12FreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))
          11 (z12LagDef RF3 SF3 q)
      aeval uq (revRootDen Q 11) ≠ 0) ∧
    (∀ m : Fin 5, initPull (K := K) (z12Coord Q RF3 SF3) (lowerA4 (polyFn Q) m) ≠ 0) ∧
    (∀ q : Fin 4,
      upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 0 ⟨q.1 + 11, by omega⟩ = z12LagDef RF3 SF3 q) ∧
    aeval (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1) (n01A15 Q) = 0 ∧
    aeval (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1) (n01B15 Q) = 0 ∧
    (aeval (fun r : Fin 15 ↦ z12Coord Q RF3 SF3 (low26Col 0 r)) (pderiv 11 (n01A15 Q)) *
        upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1 11 +
      aeval (fun r : Fin 15 ↦ z12Coord Q RF3 SF3 (low26Col 0 r)) (pderiv 11 (n01B15 Q)) ≠ 0) := by
  have hF4_eval := eval_F4_layered hMA hΔ hα hA hcross hSF_eval
  have hF3_eval : eval ![x 1, x 2, x 3] RF3 / eval ![x 1, x 2, x 3] SF3 = x4Val Q x := by
    have he := congrArg (MvPolynomial.eval x) hcross3
    have hx_comp : x ∘ Fin.succ = ![x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
    simp only [map_mul, eval_rename, hx_comp] at he
    rw [← hF4_eval, div_eq_div_iff hSF3_eval hSF_eval]; linear_combination -he
  -- Layered specialization `ptZ12 : Fin 23 → K`:
  let ptZ12 : Fin 23 → K := fun j ↦
    if hj : j.1 < 11 then baseInit26 x (f0Direct ⟨j.1, hj⟩)
    else if j.1 = 11 then x4Val Q x
    else baseInit26 x (f0Fibre ⟨j.1 - 12, by omega⟩)
  let σpt : MvPolynomial (Fin 23) K →ₐ[K] K := aeval (R := K) ptZ12
  have hptZ12_free : ∀ c : Fin 26, (f0PartIdx c).1 < 22 → ptZ12 (z12FreeIdx c) = baseInit26 x c := by
    intro c hc
    rcases f0Part_lt22_z12_cases c hc with ⟨r, rfl, hz⟩ | ⟨r, rfl, hz⟩
    · rw [hz]; simp [ptZ12, r.isLt]
    · rw [hz]; simp [ptZ12, show ¬ (r.1 + 12 < 11) by omega, show r.1 + 12 ≠ 11 by omega]
  have hptZ12_F3_arg (q : Fin 3) :
      ptZ12 ∘ ![0, 1, ⟨q.1 + 5, by omega⟩] = ![x 1, x 2, x 3] := by
    funext i; fin_cases i
    · simp [ptZ12, f0Direct, baseInit26_eq_wt]; rfl
    · simp [ptZ12, f0Direct, baseInit26_eq_wt]; rfl
    · fin_cases q <;> (simp [ptZ12, f0Direct, baseInit26_eq_wt]; rfl)
  have hptZ12_SF3 (q : Fin 3) : σpt (rename ![0, 1, ⟨q.1 + 5, by omega⟩] SF3) ≠ 0 := by
    change eval ptZ12 (rename _ SF3) ≠ 0
    rw [eval_rename, hptZ12_F3_arg q]; exact hSF3_eval
  let zL_pt : Fin 4 → LocalHom σpt := fun q ↦
    if hq : q.1 = 0 then algebraMap (MvPolynomial (Fin 23) K) (LocalHom σpt) (X 11)
    else mkLocal σpt (rename ![0, 1, ⟨(⟨q.1 - 1, by omega⟩ : Fin 3).1 + 5, by omega⟩] RF3)
           (rename ![0, 1, ⟨(⟨q.1 - 1, by omega⟩ : Fin 3).1 + 5, by omega⟩] SF3)
           (hptZ12_SF3 ⟨q.1 - 1, by omega⟩)
  have hzL_pt_spec (q : Fin 4) : specHom σpt (zL_pt q) = x4Val Q x := by
    by_cases hq : q.1 = 0
    · simp only [zL_pt, hq, ↓reduceDIte, specHom_algebraMap, σpt, aeval_X]; simp [ptZ12]
    · simp only [zL_pt, hq, ↓reduceDIte, specHom_mkLocal]
      change eval ptZ12 (rename _ RF3) / eval ptZ12 (rename _ SF3) = x4Val Q x
      rw [eval_rename, eval_rename, hptZ12_F3_arg ⟨q.1 - 1, by omega⟩]
      exact hF3_eval
  have hzL_pt_toFrac (q : Fin 4) : toFracHom σpt (zL_pt q) = z12LagDef RF3 SF3 q := by
    by_cases hq : q.1 = 0
    · simp only [zL_pt, hq, ↓reduceDIte, toFracHom_algebraMap, z12LagDef, Xfrac]
    · simp only [zL_pt, hq, ↓reduceDIte, toFracHom_mkLocal, z12LagDef, evalF3]
      have hidx : (⟨(⟨q.1 - 1, by omega⟩ : Fin 3).1 + 5, by omega⟩ : Fin 23) = ⟨q.1 + 4, by omega⟩ := by
        ext; simp; omega
      rw [hidx, algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
      congr 1 <;> (congr 2; funext i; fin_cases i <;> rfl)
  have hptZ12_den (q : Fin 4) :
      specHom σpt (aeval (update (fun r : Fin 15 ↦
        algebraMap (MvPolynomial (Fin 23) K) (LocalHom σpt)
          (X (z12FreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))) 11 (zL_pt q))
        (revRootDen Q 11)) ≠ 0 := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have hvec : (specHom σpt ∘ update (fun r : Fin 15 ↦
          algebraMap (MvPolynomial (Fin 23) K) (LocalHom σpt)
            (X (z12FreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))) 11 (zL_pt q)) =
        update (fun r : Fin 15 ↦ baseInit26 x (low26Col ((0 : Fin 5).succAbove q) r)) 11 (x4Val Q x) := by
      funext r
      by_cases hr : r = 11
      · subst hr; simp [hzL_pt_spec]
      · simp only [Function.comp_apply, update_of_ne hr, specHom_algebraMap]
        dsimp only [σpt]; rw [aeval_X]; exact hptZ12_free _ (zV_low_nonpriv q r hr)
    change aeval (specHom σpt ∘ _) (revRootDen Q 11) ≠ 0
    rw [hvec]
    change eval _ (revRootDen Q 11) ≠ 0
    rw [eval_revRootDen11_layered hMA hA]
    exact mul_ne_zero (neg_ne_zero.mpr hA) hg0
  let yL_pt : Fin 26 → LocalHom σpt := buildZ12Local Q σpt zL_pt hptZ12_den
  have hyL_pt_spec : ∀ c : Fin 26, specHom σpt (yL_pt c) = baseInit26 x c := by
    intro c
    by_cases hc : (f0PartIdx c).1 < 22
    · simp only [yL_pt, buildZ12Local, hc, ↓reduceDIte, specHom_algebraMap, σpt, aeval_X]
      exact hptZ12_free c hc
    · simp only [yL_pt, buildZ12Local, hc, ↓reduceDIte, specHom_divLocal]
      let q : Fin 4 := ⟨(f0PartIdx c).1 - 22, by omega⟩
      have hc_eq : c = low26Col ((0 : Fin 5).succAbove q) 11 := f0Part_ge22_eq_low11 c hc
      have harg_eq (P : MvPolynomial (Fin 15) K) :
          specHom σpt (aeval (update (fun r : Fin 15 ↦
            algebraMap (MvPolynomial (Fin 23) K) (LocalHom σpt)
              (X (z12FreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))) 11 (zL_pt q)) P) =
            eval (update (fun r : Fin 15 ↦ baseInit26 x (low26Col ((0 : Fin 5).succAbove q) r)) 11 (x4Val Q x)) P := by
        rw [← AlgHom.comp_apply, comp_aeval]
        change eval _ P = eval _ P
        congr 2; funext r
        by_cases hr : r = 11
        · subst hr; simp [hzL_pt_spec]
        · simp only [update_of_ne hr, specHom_algebraMap, σpt, aeval_X]
          exact hptZ12_free _ (zV_low_nonpriv q r hr)
      rw [harg_eq (revRootNum Q 11), harg_eq (revRootDen Q 11),
        eval_revRoot_layered_eq hMA hΔ hα hA hg0, ← hc_eq]
  let yZ12 : Fin 26 → FractionRing (MvPolynomial (Fin 23) K) := fun c ↦ toFracHom σpt (yL_pt c)
  have hyZ12_free : ∀ c : Fin 26, (f0PartIdx c).1 < 22 → yZ12 c = Xfrac (K := K) (z12FreeIdx c) := by
    intro c hc
    simp only [yZ12, yL_pt, buildZ12Local, hc, ↓reduceDIte, toFracHom_algebraMap, Xfrac]
  have hyZ12_priv (q : Fin 4) :
      let uq : Fin 15 → FractionRing (MvPolynomial (Fin 23) K) :=
        update (fun r : Fin 15 ↦ Xfrac (K := K) (z12FreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))
          11 (z12LagDef RF3 SF3 q)
      yZ12 (f0Private q) = aeval uq (revRootNum Q 11) / aeval uq (revRootDen Q 11) ∧
      aeval uq (revRootDen Q 11) ≠ 0 := by
    intro uq
    have hnot : ¬ (f0PartIdx (f0Private q)).1 < 22 := f0Part_private_not_lt q
    have hq_eq : (⟨(f0PartIdx (f0Private q)).1 - 22, by omega⟩ : Fin 4) = q := f0Part_private_sub q
    have hu_eq (P : MvPolynomial (Fin 15) K) :
        toFracHom σpt (aeval (update (fun r : Fin 15 ↦
          algebraMap (MvPolynomial (Fin 23) K) (LocalHom σpt)
            (X (z12FreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))) 11 (zL_pt q)) P) = aeval uq P := by
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 2; funext r
      by_cases hr : r = 11
      · subst hr; simp [uq, hzL_pt_toFrac]
      · simp only [update_of_ne hr, uq, toFracHom_algebraMap, Xfrac]
    refine ⟨?_, ?_⟩
    · simp only [yZ12, yL_pt, buildZ12Local, hnot, ↓reduceDIte, hq_eq, toFracHom_divLocal]
      rw [hu_eq, hu_eq]
    · rw [← hu_eq]; exact toFracHom_ne_zero_of_specHom_ne_zero _ (hptZ12_den q)
  have hyZ12_eq : yZ12 = z12Coord Q RF3 SF3 := by
    funext c
    by_cases hc : (f0PartIdx c).1 < 22
    · rw [hyZ12_free c hc]; simp [z12Coord, hc]
    · let q : Fin 4 := ⟨(f0PartIdx c).1 - 22, by omega⟩
      have hc_eq : c = f0Private q := f0Part_ge22_eq_private c hc
      rw [hc_eq, (hyZ12_priv q).1]
      have hnot : ¬ (f0PartIdx (f0Private q)).1 < 22 := f0Part_private_not_lt q
      have hq_eq : (⟨(f0PartIdx (f0Private q)).1 - 22, by omega⟩ : Fin 4) = q := f0Part_private_sub q
      simp only [z12Coord, hnot, ↓reduceDIte, hq_eq]
  -- Lower slopes `lowerA4 m` are nonzero on `yZ12`!
  have hAm_z12 : ∀ m : Fin 5, initPull (K := K) yZ12 (lowerA4 (polyFn Q) m) ≠ 0 := by
    intro m
    have hpull_toFrac : initPull (K := K) yZ12 (lowerA4 (polyFn Q) m) =
        toFracHom σpt (initPull (K := K) yL_pt (lowerA4 (polyFn Q) m)) := by
      change initPull (K := K) yZ12 _ = ((toFracHom _).comp (initPull (K := K) yL_pt)) _
      congr 1; apply MvPolynomial.algHom_ext; intro M; simp [initPull, yZ12]
    rw [hpull_toFrac]
    apply toFracHom_ne_zero_of_specHom_ne_zero
    have hpull_spec : specHom σpt (initPull (K := K) yL_pt (lowerA4 (polyFn Q) m)) =
        eval (baseInit x) (lowerA4 (polyFn Q) m) := by
      rw [eval_baseInit_eq_initPull]
      change ((specHom _).comp (initPull (K := K) yL_pt)) _ = _
      congr 1; apply MvPolynomial.algHom_ext; intro M; simp [initPull, hyL_pt_spec]
    rw [hpull_spec, eval_baseInit_lowerA4 hMA x m]; exact hA
  -- Upper-0 lags equal `z12LagDef`!
  have hpsi0_lag (q : Fin 4) :
      upperFaceCoord (K := K) Q yZ12 0 ⟨q.1 + 11, by omega⟩ = z12LagDef RF3 SF3 q := by
    simp only [upperFaceCoord, show ¬ (q.1 + 11 < 11) by omega, ↓reduceDIte]
    have hqsub : (⟨q.1 + 11 - 11, by omega⟩ : Fin 4) = q := by ext; simp
    rw [hqsub]
    have hmA : initPull (K := K) yZ12 (lowerA4 (polyFn Q) ((0 : Fin 5).succAbove q)) ≠ 0 := hAm_z12 _
    rw [div_eq_iff hmA, initPull_lowerA4 hMA, initPull_lowerB4 hMA]
    have hvec : (fun r' : Fin 15 ↦ yZ12 (low26Col ((0 : Fin 5).succAbove q) r')) =
        update (fun r' : Fin 15 ↦ Xfrac (K := K) (z12FreeIdx (low26Col ((0 : Fin 5).succAbove q) r'))) 11
          (yZ12 (f0Private q)) := by
      funext r'
      by_cases hr' : r' = 11
      · subst hr'; rw [update_self, f0Private_eq_low11]
      · rw [update_of_ne hr', hyZ12_free _ (zV_low_nonpriv q r' hr')]
    rw [hvec]
    obtain ⟨hlam, hden⟩ := hyZ12_priv q
    have hlin := revRoot_linear_eq hMA 11
      (fun r' : Fin 15 ↦ Xfrac (K := K) (z12FreeIdx (low26Col ((0 : Fin 5).succAbove q) r')))
      (z12LagDef RF3 SF3 q) hden
    rw [← hlam] at hlin
    linear_combination -hlin
  have hvan0_z12 :
      aeval (upperFaceCoord (K := K) Q yZ12 0) (n01A15 Q) = 0 ∧
      aeval (upperFaceCoord (K := K) Q yZ12 0) (n01B15 Q) = 0 := by
    let idx13 : Fin 13 → Fin 23 := fun j ↦
      if hj : j.1 < 11 then ⟨j.1, by omega⟩
      else if j.1 = 11 then 12
      else 11
    have hidx13_inj : Function.Injective idx13 := by decide
    let emb13 : FractionRing (MvPolynomial (Fin 13) K) →ₐ[K] FractionRing (MvPolynomial (Fin 23) K) :=
      liftAlgHomOfAlgIndep (fun j : Fin 13 ↦ Xfrac (K := K) (idx13 j)) (fun F hF ↦ by
        rw [← algebraMap_rename_eq_aeval] at hF
        have h2 := IsFractionRing.injective (MvPolynomial (Fin 23) K) _ (hF.trans (map_zero _).symm)
        exact rename_injective idx13 hidx13_inj (by rw [map_zero]; exact h2))
    have hX13 (j : Fin 13) : emb13 (Xfrac (K := K) j) = Xfrac (K := K) (idx13 j) := by
      rw [Xfrac, liftAlgHomOfAlgIndep_algebraMap, aeval_X]
    obtain ⟨hAV, hBV⟩ := caseII_paramV_vanish_AB hMA hI hFull hA hfacA hfacB hvan hcross hSF_eval
    have hpsi0_eq : upperFaceCoord (K := K) Q yZ12 0 = fun r ↦ emb13 (paramVCoord RF SF r) := by
      funext r
      by_cases hr : r.1 < 11
      · simp only [upperFaceCoord, paramVCoord, hr, ↓reduceDIte, hX13]
        rw [← f0Direct_eq_upper0 ⟨r.1, hr⟩, hyZ12_free _ (f0Part_direct_lt _), z12FreeIdx_f0Direct]
        simp [idx13, hr]
      · have hrc : r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
        have hF4_eq_F3 (q3 : Fin 3) :
            emb13 (evalF4 RF SF (Xfrac (K := K) (11 : Fin 13)) (Xfrac (K := K) (0 : Fin 13))
              (Xfrac (K := K) (1 : Fin 13)) (Xfrac (K := K) (⟨q3.1 + 5, by omega⟩ : Fin 13))) =
            evalF3 RF3 SF3 (Xfrac (K := K) (0 : Fin 23)) (Xfrac (K := K) (1 : Fin 23))
              (Xfrac (K := K) (⟨q3.1 + 5, by omega⟩ : Fin 23)) := by
          have hc4 (P : MvPolynomial (Fin 4) K) :
              emb13 (aeval ![Xfrac (K := K) (11 : Fin 13), Xfrac (K := K) (0 : Fin 13),
                Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (⟨q3.1 + 5, by omega⟩ : Fin 13)] P) =
              algebraMap (MvPolynomial (Fin 23) K) _ (rename ![12, 0, 1, ⟨q3.1 + 5, by omega⟩] P) := by
            rw [← AlgHom.comp_apply, comp_aeval, algebraMap_rename_eq_aeval]
            congr 2; funext i; fin_cases i <;> simp [hX13, idx13, show q3.1 + 5 < 11 by omega]
          have hc3 (P : MvPolynomial (Fin 3) K) :
              aeval ![Xfrac (K := K) (0 : Fin 23), Xfrac (K := K) (1 : Fin 23),
                Xfrac (K := K) (⟨q3.1 + 5, by omega⟩ : Fin 23)] P =
              algebraMap (MvPolynomial (Fin 23) K) _ (rename ![0, 1, ⟨q3.1 + 5, by omega⟩] P) := by
            rw [algebraMap_rename_eq_aeval]; congr 2; funext i; fin_cases i <;> rfl
          rw [evalF4, map_div₀, hc4 RF, hc4 SF, evalF3, hc3 RF3, hc3 SF3]
          have hS4_ne : rename (![12, 0, 1, ⟨q3.1 + 5, by omega⟩] : Fin 4 → Fin 23) SF ≠ 0 := by
            have hSF0 : SF ≠ 0 := fun hz ↦ hSF_eval (by rw [hz, map_zero])
            have hinj4 : Function.Injective (![12, 0, 1, ⟨q3.1 + 5, by omega⟩] : Fin 4 → Fin 23) := by
              fin_cases q3
              · exact (by decide : Function.Injective (![12, 0, 1, 5] : Fin 4 → Fin 23))
              · exact (by decide : Function.Injective (![12, 0, 1, 6] : Fin 4 → Fin 23))
              · exact (by decide : Function.Injective (![12, 0, 1, 7] : Fin 4 → Fin 23))
            exact fun hz ↦ hSF0 (rename_injective _ hinj4 (by rw [map_zero]; exact hz))
          have hS3_ne : rename (![0, 1, ⟨q3.1 + 5, by omega⟩] : Fin 3 → Fin 23) SF3 ≠ 0 :=
            fun hz ↦ hptZ12_SF3 q3 (by rw [hz, map_zero])
          have hm4 : algebraMap (MvPolynomial (Fin 23) K) (FractionRing (MvPolynomial (Fin 23) K))
              (rename ![12, 0, 1, ⟨q3.1 + 5, by omega⟩] SF) ≠ 0 :=
            IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hS4_ne)
          have hm3 : algebraMap (MvPolynomial (Fin 23) K) (FractionRing (MvPolynomial (Fin 23) K))
              (rename ![0, 1, ⟨q3.1 + 5, by omega⟩] SF3) ≠ 0 :=
            IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hS3_ne)
          rw [div_eq_div_iff hm4 hm3, ← map_mul, ← map_mul]
          congr 1
          have hcomp3 : (![12, 0, 1, ⟨q3.1 + 5, by omega⟩] : Fin 4 → Fin 23) ∘ Fin.succ =
              ![0, 1, ⟨q3.1 + 5, by omega⟩] := by funext i; fin_cases i <;> rfl
          have hc := congrArg (rename (![12, 0, 1, ⟨q3.1 + 5, by omega⟩] : Fin 4 → Fin 23)) hcross3
          simpa only [map_mul, rename_rename, hcomp3] using hc
        rcases hrc with rfl | rfl | rfl | rfl
        · rw [show (11 : Fin 15) = ⟨(0 : Fin 4).1 + 11, by omega⟩ from rfl, hpsi0_lag 0]
          simp [z12LagDef, paramVCoord, hX13, idx13]
        · rw [show (12 : Fin 15) = ⟨(1 : Fin 4).1 + 11, by omega⟩ from rfl, hpsi0_lag 1]
          simpa [z12LagDef, paramVCoord] using (hF4_eq_F3 0).symm
        · rw [show (13 : Fin 15) = ⟨(2 : Fin 4).1 + 11, by omega⟩ from rfl, hpsi0_lag 2]
          simpa [z12LagDef, paramVCoord] using (hF4_eq_F3 1).symm
        · rw [show (14 : Fin 15) = ⟨(3 : Fin 4).1 + 11, by omega⟩ from rfl, hpsi0_lag 3]
          simpa [z12LagDef, paramVCoord] using (hF4_eq_F3 2).symm
    have hcomp : aeval (upperFaceCoord (K := K) Q yZ12 0) = emb13.comp (paramV RF SF) := by
      apply MvPolynomial.algHom_ext; intro r; simp [paramV, hpsi0_eq]
    rw [hcomp, AlgHom.comp_apply, AlgHom.comp_apply, hAV, hBV, map_zero]
    exact ⟨rfl, rfl⟩
  have hface0_z12 := face0_param_vanish hMA hI hΔ hα hA hg0 hfacA hfacB ptZ12 yL_pt hyL_pt_spec hvan0_z12
  -- Show `aeval u0 (pderiv 11 A15) * z0 + aeval u0 (pderiv 11 B15) ≠ 0` by specializing to `ptZ12`!
  have hden0_ne :
      aeval (fun r : Fin 15 ↦ yZ12 (low26Col 0 r)) (pderiv 11 (n01A15 Q)) *
        upperFaceCoord (K := K) Q yZ12 1 11 +
      aeval (fun r : Fin 15 ↦ yZ12 (low26Col 0 r)) (pderiv 11 (n01B15 Q)) ≠ 0 := by
    let u0 : Fin 15 → FractionRing (MvPolynomial (Fin 23) K) := fun r ↦ yZ12 (low26Col 0 r)
    let z0 := upperFaceCoord (K := K) Q yZ12 1 11
    have hA0_spec : specHom σpt (initPull (K := K) yL_pt (lowerA4 (polyFn Q) 0)) ≠ 0 := by
      have hpull_spec : specHom σpt (initPull (K := K) yL_pt (lowerA4 (polyFn Q) 0)) =
          eval (baseInit x) (lowerA4 (polyFn Q) 0) := by
        rw [eval_baseInit_eq_initPull]
        change ((specHom _).comp (initPull (K := K) yL_pt)) _ = _
        congr 1; apply MvPolynomial.algHom_ext; intro M; simp [initPull, hyL_pt_spec]
      rw [hpull_spec, eval_baseInit_lowerA4 hMA x 0]; exact hA
    let z0L : LocalHom σpt :=
      divLocal σpt (-initPull (K := K) yL_pt (lowerB4 (polyFn Q) 0))
        (initPull (K := K) yL_pt (lowerA4 (polyFn Q) 0)) hA0_spec
    let exprL : LocalHom σpt :=
      aeval (fun r : Fin 15 ↦ yL_pt (low26Col 0 r)) (pderiv 11 (n01A15 Q)) * z0L +
        aeval (fun r : Fin 15 ↦ yL_pt (low26Col 0 r)) (pderiv 11 (n01B15 Q))
    have htoFrac : toFracHom σpt exprL =
        aeval u0 (pderiv 11 (n01A15 Q)) * z0 + aeval u0 (pderiv 11 (n01B15 Q)) := by
      have hpull (P : InitRing K) : toFracHom σpt (initPull (K := K) yL_pt P) = initPull (K := K) yZ12 P := by
        change ((toFracHom _).comp (initPull (K := K) yL_pt)) P = _
        congr 1; apply MvPolynomial.algHom_ext; intro M; simp [initPull, yZ12]
      have haev (P : MvPolynomial (Fin 15) K) :
          toFracHom σpt (aeval (fun r : Fin 15 ↦ yL_pt (low26Col 0 r)) P) = aeval u0 P := by
        rw [← AlgHom.comp_apply, comp_aeval]
      have hz0L : toFracHom σpt z0L = z0 := by
        simp only [z0L, toFracHom_divLocal, map_neg, hpull, z0, upperFaceCoord,
          show ¬ ((11 : Fin 15).1 < 11) by omega, ↓reduceDIte]
        have hm0 : (1 : Fin 5).succAbove ⟨(11 : Fin 15).1 - 11, by omega⟩ = 0 := by decide
        rw [hm0]
      simp only [exprL, map_add, map_mul, haev, hz0L]
    rw [← htoFrac]
    apply toFracHom_ne_zero_of_specHom_ne_zero
    have hpull_spec (P : InitRing K) : specHom σpt (initPull (K := K) yL_pt P) = eval (baseInit x) P := by
      rw [eval_baseInit_eq_initPull]
      change ((specHom _).comp (initPull (K := K) yL_pt)) P = _
      congr 1; apply MvPolynomial.algHom_ext; intro M; simp [initPull, hyL_pt_spec]
    have hz0L_spec : specHom σpt z0L = x4Val Q x := by
      simp only [z0L, specHom_divLocal, map_neg, hpull_spec,
        eval_baseInit_lowerA4 hMA x 0, eval_baseInit_lowerB4 hMA x 0]
      have hroot := eval_splitProfX_eq_zero hMA hΔ hα
      have hexp := congrArg (MvPolynomial.eval (splitProfX Q x))
        (eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V))
      rw [hroot, map_add, map_mul, eval_X,
        show splitProfX Q x top4V = x4Val Q x by rw [splitProfX_eq_weightFin5]; rfl] at hexp
      have h1' : MvPolynomial.eval (splitProfX Q x) (pderiv top4V Q) = MvPolynomial.eval x (allDegA Q) := by
        have hnt : (pderiv top4V Q).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
        have he : MvPolynomial.eval (splitProfX Q x) (pderiv top4V Q) =
            MvPolynomial.eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv top4V Q) :=
          eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hnt fun v hv ↦ by
            obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
            rw [splitProfX_eq_weightFin5]; unfold topProfile; fin_cases r <;> rfl
        have hx : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
        rw [he, ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1, hx]
      have h2' : MvPolynomial.eval (splitProfX Q x) (killVarBT top4V Q) = MvPolynomial.eval x (allDegB Q) := by
        have hnt : (killVarBT top4V Q).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V Q
        have he : MvPolynomial.eval (splitProfX Q x) (killVarBT top4V Q) =
            MvPolynomial.eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (killVarBT top4V Q) :=
          eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hnt fun v hv ↦ by
            obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
            rw [splitProfX_eq_weightFin5]; unfold topProfile; fin_cases r <;> rfl
        have hq0 : MvPolynomial.eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (killVarBT top4V Q) =
            MvPolynomial.eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) Q := by
          have h := congrArg (MvPolynomial.eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0))
            (eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V))
          rw [map_add, map_mul, eval_X, show topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 top4V = 0 by rfl,
            zero_mul, add_zero] at h
          exact h.symm
        have hx : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
        rw [he, hq0, ← eval_topB, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).2, hx]
      apply div_eq_of_eq_mul hA
      linear_combination hexp + x4Val Q x * h1' + h2'
    have haev_spec (P : MvPolynomial (Fin 15) K) :
        specHom σpt (aeval (fun r : Fin 15 ↦ yL_pt (low26Col 0 r)) P) =
          MvPolynomial.eval (fun r : Fin 15 ↦ baseInit26 x (low26Col 0 r)) P := by
      rw [← AlgHom.comp_apply, comp_aeval]
      change MvPolynomial.eval _ P = MvPolynomial.eval _ P; congr 2; funext r; exact hyL_pt_spec _
    simp only [exprL, map_add, map_mul, haev_spec, hz0L_spec]
    have hdrop11 (P : MvPolynomial (Fin 15) K) (h0 : P.degreeOf 11 = 0) :
        MvPolynomial.eval (fun r : Fin 15 ↦ baseInit26 x (low26Col 0 r)) P =
          MvPolynomial.eval (update (fun r : Fin 15 ↦ baseInit26 x (low26Col 0 r)) 11 (x4Val Q x)) P :=
      eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) h0 fun r hr ↦ by rw [Function.update_of_ne hr]
    have hA_dr := hdrop11 (pderiv 11 (n01A15 Q)) (degreeOf_pderiv_self_eq_zero_bt (n01A15_degreeOf_le_one hMA 11))
    have hB_dr := hdrop11 (pderiv 11 (n01B15 Q)) (degreeOf_pderiv_self_eq_zero_bt (n01B15_degreeOf_le_one hMA 11))
    rw [hA_dr, hB_dr]
    have hden_eq : eval (update (fun r : Fin 15 ↦ baseInit26 x (low26Col 0 r)) 11 (x4Val Q x))
        (revRootDen Q 11) = -eval x (allDegA Q) * normG Q x 0 :=
      eval_revRootDen11_layered hMA hA 0
    simp only [revRootDen, map_add, map_mul, eval_X, update_self] at hden_eq
    rw [show eval (update (fun r : Fin 15 ↦ baseInit26 x (low26Col 0 r)) 11 (x4Val Q x))
        (pderiv 11 (n01A15 Q)) * x4Val Q x +
        eval (update (fun r : Fin 15 ↦ baseInit26 x (low26Col 0 r)) 11 (x4Val Q x))
        (pderiv 11 (n01B15 Q)) = -eval x (allDegA Q) * normG Q x 0 by linear_combination hden_eq]
    exact mul_ne_zero (neg_ne_zero.mpr hA) hg0
  refine ⟨fun q hz ↦ hptZ12_SF3 q (by rw [hz, map_zero]),
    fun q ↦ (hyZ12_priv q).2,
    fun m ↦ by rw [← hyZ12_eq]; exact hAm_z12 m,
    fun q ↦ by rw [← hyZ12_eq]; exact hpsi0_lag q,
    by rw [← hyZ12_eq]; exact (hface0_z12.2.2.2 1).1,
    by rw [← hyZ12_eq]; exact (hface0_z12.2.2.2 1).2,
    by rw [← hyZ12_eq]; exact hden0_ne⟩

/-- Part 2 of `Z₁₂`: `z12Coord (f0Private q.succ) = lamStarFrac` lifted along `z12Low14 m`. -/
private theorem caseII_Z12_lam_eq {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {RF3 SF3 : MvPolynomial (Fin 3) K}
    (hSF23 : ∀ q : Fin 3, rename (![0, 1, ⟨q.1 + 5, by omega⟩] : Fin 3 → Fin 23) SF3 ≠ 0)
    (q : Fin 3) :
    let m := (0 : Fin 5).succAbove q.succ
    z12Coord Q RF3 SF3 (f0Private q.succ) =
      algebraMap (MvPolynomial (Fin 23) K) _ (rename (z12Low14 m) (lamStarNum14 Q RF3 SF3)) /
      algebraMap (MvPolynomial (Fin 23) K) _ (rename (z12Low14 m) (lamStarDen14 Q RF3 SF3)) := by
  intro m
  let u14 : Fin 14 → FractionRing (MvPolynomial (Fin 23) K) := fun i ↦ Xfrac (K := K) (z12Low14 m i)
  have harg3 : ![u14 1, u14 10, u14 11] =
      ![Xfrac (K := K) (0 : Fin 23), Xfrac (K := K) (1 : Fin 23),
        Xfrac (K := K) (⟨q.1 + 5, by omega⟩ : Fin 23)] := by
    funext i; fin_cases q <;> fin_cases i <;> rfl
  have hS3 : aeval ![u14 1, u14 10, u14 11] SF3 ≠ 0 := by
    rw [harg3]
    have hr : aeval ![Xfrac (K := K) (0 : Fin 23), Xfrac (K := K) (1 : Fin 23),
        Xfrac (K := K) (⟨q.1 + 5, by omega⟩ : Fin 23)] SF3 =
        algebraMap (MvPolynomial (Fin 23) K) _ (rename ![0, 1, ⟨q.1 + 5, by omega⟩] SF3) := by
      rw [algebraMap_rename_eq_aeval]; congr 2; funext i; fin_cases i <;> rfl
    rw [hr]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (hSF23 q))
  have hnum := aeval_lamStarNum14 hMA RF3 SF3 u14 hS3
  have hden := aeval_lamStarDen14 hMA RF3 SF3 u14 hS3
  have hu15 : (fun r : Fin 15 ↦
      match invSkip11 r with
      | some i => u14 i
      | none => evalF3 RF3 SF3 (u14 1) (u14 10) (u14 11)) =
      update (fun r : Fin 15 ↦ Xfrac (K := K) (z12FreeIdx (low26Col m r))) 11 (z12LagDef RF3 SF3 q.succ) := by
    funext r
    by_cases hr : r = 11
    · subst hr
      rw [show invSkip11 11 = none from rfl]
      simp only [update_self, z12LagDef, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
      have hq5 : (⟨q.1 + 1 + 4, by omega⟩ : Fin 23) = ⟨q.1 + 5, by omega⟩ := by ext; simp
      rw [hq5, evalF3, evalF3, harg3]
    · rw [update_of_ne hr]
      fin_cases r <;> first | exact (hr rfl).elim | rfl
  rw [hu15] at hnum hden
  rw [algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
  change z12Coord Q RF3 SF3 (f0Private q.succ) =
    aeval u14 (lamStarNum14 Q RF3 SF3) / aeval u14 (lamStarDen14 Q RF3 SF3)
  rw [hnum, hden, mul_div_mul_left _ _ hS3]
  have hnot : ¬ (f0PartIdx (f0Private q.succ)).1 < 22 := f0Part_private_not_lt q.succ
  have hq_eq : (⟨(f0PartIdx (f0Private q.succ)).1 - 22, by omega⟩ : Fin 4) = q.succ :=
    f0Part_private_sub q.succ
  simp only [z12Coord, hnot, ↓reduceDIte, hq_eq, m]

/-- Part 3 of `Z₁₂`: `fracDeriv 11 (upperFaceCoord Q (z12Coord Q RF3 SF3) 1 11) ≠ 0` (`∂z₀/∂z₁ ≠ 0`). -/
private theorem caseII_Z12_dz0_dz1 [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {RF3 SF3 : MvPolynomial (Fin 3) K} (hden14 : lamStarDen14 Q RF3 SF3 ≠ 0)
    (hAm : ∀ m : Fin 5, initPull (K := K) (z12Coord Q RF3 SF3) (lowerA4 (polyFn Q) m) ≠ 0)
    (hpsi0_lag0 : upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 0 11 = z12LagDef RF3 SF3 0)
    (hlam_eq : ∀ q : Fin 3,
      let m := (0 : Fin 5).succAbove q.succ
      z12Coord Q RF3 SF3 (f0Private q.succ) =
        algebraMap (MvPolynomial (Fin 23) K) _ (rename (z12Low14 m) (lamStarNum14 Q RF3 SF3)) /
        algebraMap (MvPolynomial (Fin 23) K) _ (rename (z12Low14 m) (lamStarDen14 Q RF3 SF3)))
    (hden0_ne : aeval (fun r : Fin 15 ↦ z12Coord Q RF3 SF3 (low26Col 0 r)) (pderiv 11 (n01A15 Q)) *
        upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1 11 +
      aeval (fun r : Fin 15 ↦ z12Coord Q RF3 SF3 (low26Col 0 r)) (pderiv 11 (n01B15 Q)) ≠ 0) :
    fracDeriv 11 (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1 11) ≠ 0 := by
  let yZ12 := z12Coord Q RF3 SF3
  let u0 : Fin 15 → FractionRing (MvPolynomial (Fin 23) K) := fun r ↦ yZ12 (low26Col 0 r)
  let u1 : Fin 15 → FractionRing (MvPolynomial (Fin 23) K) := fun r ↦ yZ12 (low26Col 1 r)
  let z0 := upperFaceCoord (K := K) Q yZ12 1 11
  have hfree_d11 : ∀ c : Fin 26, c ≠ 25 → fracDeriv 11 (yZ12 c) = 0 := by
    intro c hc25
    by_cases hc : (f0PartIdx c).1 < 22
    · rw [show yZ12 c = Xfrac (K := K) (z12FreeIdx c) from z12Coord_free Q RF3 SF3 hc,
        Xfrac, fracDeriv_algebraMap, pderiv_X]
      have hne : z12FreeIdx c ≠ 11 := by
        rcases f0Part_lt22_z12_cases c hc with ⟨r, rfl, hz⟩ | ⟨r, rfl, hz⟩
        · rw [hz]; intro h; have := congrArg Fin.val h; simp at this; omega
        · rw [hz]; intro h; have := congrArg Fin.val h; simp at this
      rw [Pi.single_eq_of_ne hne, map_zero]
    · let q : Fin 4 := ⟨(f0PartIdx c).1 - 22, by omega⟩
      have hc_eq : c = f0Private q := f0Part_ge22_eq_private c hc
      have hq0 : q ≠ 0 := fun h0 ↦ hc25 (hc_eq.trans (by rw [h0]; rfl))
      let q3 : Fin 3 := ⟨q.1 - 1, by omega⟩
      have hq_succ : q = q3.succ := by ext; simp [q3]; have := Fin.val_ne_of_ne hq0; omega
      rw [hc_eq, hq_succ]
      change fracDeriv 11 (z12Coord Q RF3 SF3 (f0Private q3.succ)) = 0
      rw [hlam_eq q3]
      have hden0 : rename (z12Low14 ((0 : Fin 5).succAbove q3.succ)) (lamStarDen14 Q RF3 SF3) ≠ 0 :=
        fun hz ↦ hden14 (rename_injective _ (z12Low14_inj q3) (by rw [map_zero]; exact hz))
      exact fracDeriv_rename_frac_eq_zero_of_notMem _ hden0 11 (z12Low14_ne_11 q3)
  have hA1_ne : aeval u1 (n01A15 Q) ≠ 0 := by rw [← initPull_lowerA4 hMA yZ12 1]; exact hAm 1
  have hlin1 : aeval u1 (n01A15 Q) * Xfrac (K := K) (11 : Fin 23) + aeval u1 (n01B15 Q) = 0 := by
    have h1 := hpsi0_lag0
    simp only [upperFaceCoord, show ¬ ((11 : Fin 15).1 < 11) by omega, ↓reduceDIte,
      z12LagDef, Fin.val_zero] at h1
    have hm1 : (0 : Fin 5).succAbove ⟨(11 : Fin 15).1 - 11, by omega⟩ = 1 := by decide
    rw [hm1, initPull_lowerA4 hMA, initPull_lowerB4 hMA, div_eq_iff hA1_ne] at h1
    linear_combination -h1
  have hd11_u1 : ∀ r : Fin 15, r ≠ 11 → fracDeriv 11 (u1 r) = 0 := fun r hr ↦
    hfree_d11 (low26Col 1 r) fun h25 ↦
      hr ((show Function.Injective (low26Col 1) by decide)
        (h25.trans (show (25 : Fin 26) = low26Col 1 11 by decide)))
  have hd11_poly1 (P : MvPolynomial (Fin 15) K) :
      fracDeriv 11 (aeval u1 P) = aeval u1 (pderiv 11 P) * fracDeriv 11 (yZ12 25) := by
    rw [fracDeriv_aeval, Finset.sum_eq_single 11]
    · rfl
    · intro r _ hr; rw [hd11_u1 r hr, mul_zero]
    · intro h; exact (h (Finset.mem_univ 11)).elim
  have hdy25_ne : fracDeriv 11 (yZ12 25) ≠ 0 := by
    intro h0
    have hd := congrArg (fracDeriv 11) hlin1
    have hfd0 : fracDeriv (11 : Fin 23) (0 : FractionRing (MvPolynomial (Fin 23) K)) = 0 := by
      rw [← map_zero (algebraMap (MvPolynomial (Fin 23) K) (FractionRing (MvPolynomial (Fin 23) K))),
        fracDeriv_algebraMap, map_zero, map_zero]
    rw [fracDeriv_add, fracDeriv_mul, hd11_poly1 (n01A15 Q), hd11_poly1 (n01B15 Q), h0, mul_zero,
      mul_zero, zero_mul, add_zero, add_zero, Xfrac, fracDeriv_algebraMap, pderiv_X,
      Pi.single_eq_same, map_one, mul_one, hfd0] at hd
    exact hA1_ne hd
  have hA0_ne : aeval u0 (n01A15 Q) ≠ 0 := by rw [← initPull_lowerA4 hMA yZ12 0]; exact hAm 0
  have hlin0 : aeval u0 (n01A15 Q) * z0 + aeval u0 (n01B15 Q) = 0 := by
    have hz0_def : z0 = -aeval u0 (n01B15 Q) / aeval u0 (n01A15 Q) := by
      simp only [z0, upperFaceCoord, show ¬ ((11 : Fin 15).1 < 11) by omega, ↓reduceDIte]
      have hm0 : (1 : Fin 5).succAbove ⟨(11 : Fin 15).1 - 11, by omega⟩ = 0 := by decide
      rw [hm0, initPull_lowerA4 hMA, initPull_lowerB4 hMA]
    rw [hz0_def, mul_div_cancel₀ _ hA0_ne, neg_add_cancel]
  have hd11_u0 : ∀ r : Fin 15, r ≠ 11 → fracDeriv 11 (u0 r) = 0 := fun r hr ↦
    hfree_d11 (low26Col 0 r) fun h25 ↦
      hr ((show Function.Injective (low26Col 0) by decide)
        (h25.trans (show (25 : Fin 26) = low26Col 0 11 by decide)))
  have hd11_poly0 (P : MvPolynomial (Fin 15) K) :
      fracDeriv 11 (aeval u0 P) = aeval u0 (pderiv 11 P) * fracDeriv 11 (yZ12 25) := by
    rw [fracDeriv_aeval, Finset.sum_eq_single 11]
    · rfl
    · intro r _ hr; rw [hd11_u0 r hr, mul_zero]
    · intro h; exact (h (Finset.mem_univ 11)).elim
  intro hdz0
  have hd := congrArg (fracDeriv 11) hlin0
  have hfd0 : fracDeriv (11 : Fin 23) (0 : FractionRing (MvPolynomial (Fin 23) K)) = 0 := by
    rw [← map_zero (algebraMap (MvPolynomial (Fin 23) K) (FractionRing (MvPolynomial (Fin 23) K))),
      fracDeriv_algebraMap, map_zero, map_zero]
  rw [fracDeriv_add, fracDeriv_mul, hd11_poly0 (n01A15 Q), hd11_poly0 (n01B15 Q), hdz0, mul_zero,
    zero_add, hfd0] at hd
  have hfac : (aeval u0 (pderiv 11 (n01A15 Q)) * z0 + aeval u0 (pderiv 11 (n01B15 Q))) *
      fracDeriv 11 (yZ12 25) = 0 := by linear_combination hd
  exact mul_ne_zero hden0_ne hdy25_ne hfac

/-- **`Z₁₂` core properties (combined wrapper).** -/
theorem caseII_Z12_core [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hg0 : normG Q x 0 ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    (hvan : deltaMap 0 N = 0 ∧ deltaMap 0 D = 0)
    {RF SF : MvPolynomial (Fin 4) K}
    (hcross : (-sigma01B Q) * rename sigma4To11 SF = rename sigma4To11 RF * sigma01A Q)
    (hSF_eval : eval x SF ≠ 0)
    {RF3 SF3 : MvPolynomial (Fin 3) K}
    (hSF3_eval : eval ![x 1, x 2, x 3] SF3 ≠ 0)
    (hcross3 : RF * rename Fin.succ SF3 = rename Fin.succ RF3 * SF) :
    (∀ q : Fin 3, rename (![0, 1, ⟨q.1 + 5, by omega⟩] : Fin 3 → Fin 23) SF3 ≠ 0) ∧
    (∀ q : Fin 4,
      let uq : Fin 15 → FractionRing (MvPolynomial (Fin 23) K) :=
        update (fun r : Fin 15 ↦ Xfrac (K := K) (z12FreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))
          11 (z12LagDef RF3 SF3 q)
      aeval uq (revRootDen Q 11) ≠ 0) ∧
    (∀ q : Fin 4,
      upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 0 ⟨q.1 + 11, by omega⟩ = z12LagDef RF3 SF3 q) ∧
    (∀ q : Fin 3,
      let m := (0 : Fin 5).succAbove q.succ
      z12Coord Q RF3 SF3 (f0Private q.succ) =
        algebraMap (MvPolynomial (Fin 23) K) _ (rename (z12Low14 m) (lamStarNum14 Q RF3 SF3)) /
        algebraMap (MvPolynomial (Fin 23) K) _ (rename (z12Low14 m) (lamStarDen14 Q RF3 SF3))) ∧
    aeval (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1) (n01A15 Q) = 0 ∧
    aeval (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1) (n01B15 Q) = 0 ∧
    fracDeriv 11 (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1 11) ≠ 0 := by
  obtain ⟨hSF23, hden23, hAm, hpsi0_lag, hA1, hB1, hden0_ne⟩ :=
    caseII_Z12_vanish hMA hI hFull hΔ hα hA hg0 hfacA hfacB hvan hcross hSF_eval hSF3_eval hcross3
  have hF4_eval := eval_F4_layered hMA hΔ hα hA hcross hSF_eval
  have hF3_eval : eval ![x 1, x 2, x 3] RF3 / eval ![x 1, x 2, x 3] SF3 = x4Val Q x := by
    have he := congrArg (MvPolynomial.eval x) hcross3
    have hx_comp : x ∘ Fin.succ = ![x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
    simp only [map_mul, eval_rename, hx_comp] at he
    rw [← hF4_eval, div_eq_div_iff hSF3_eval hSF_eval]; linear_combination -he
  have hden14 : lamStarDen14 Q RF3 SF3 ≠ 0 := fun h0 ↦
    (eval_lamStar_layered hMA hΔ hα hA hg0 hSF3_eval hF3_eval).1 (by rw [h0, map_zero])
  have hlam_eq := fun q ↦ caseII_Z12_lam_eq (RF3 := RF3) hMA hSF23 q
  have hdz0 := caseII_Z12_dz0_dz1 hMA hden14 hAm (hpsi0_lag 0) hlam_eq hden0_ne
  exact ⟨hSF23, hden23, hpsi0_lag, hlam_eq, hA1, hB1, hdz0⟩

end Z12Chart

/-! ## Section 4: The 5-Slot Kill (`w₂₃, s₂, s₃, w₀₂, w₀₃`) and Diagonal Identity (`Λ*|_{s₁ = s₀} = l₁`) -/

section LamStarReduction

private theorem z12_rows14_inj : ∀ (q1 q2 : Fin 3), q1 ≠ q2 →
    Function.Injective
      (![0, 1, 2, 3, 4, 8, 9, 10, 12, 13, 14, ⟨q1.1 + 5, by omega⟩, ⟨q2.1 + 5, by omega⟩, 11] : Fin 14 → Fin 15) := by
  decide

private theorem z12_psi1_dir8_lt : ∀ i : Fin 8,
    (f0PartIdx (upper26Direct 1 ((![0, 1, 2, 3, 4, 8, 9, 10] : Fin 8 → Fin 11) i))).1 < 22 := by
  decide

private theorem z12_psi1_dir8_col : ∀ i : Fin 8,
    z12FreeIdx (upper26Direct 1 ((![0, 1, 2, 3, 4, 8, 9, 10] : Fin 8 → Fin 11) i)) =
      (![13, 1, 17, 18, 19, 8, 9, 10] : Fin 8 → Fin 23) i := by
  decide

/-- Reusable `14×14` Jacobian contradiction against `A₁₅(u) = B₁₅(u) = 0`:
if 14 rows of `u : Fin 15 → K(n)` have a nonzero `14×14` Jacobian determinant, then
`height(ker(aeval u)) ≤ 1`, contradicting `height ≥ 2` from coprime `n01A15 Q, n01B15 Q ∈ ker`. -/
theorem false_of_jacobian14_vanish_AB [CharZero K] [Infinite K] {n : ℕ}
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1)
    (u : Fin 15 → FractionRing (MvPolynomial (Fin n) K))
    (hA : aeval u (n01A15 Q) = 0) (hB : aeval u (n01B15 Q) = 0)
    (rows14 : Fin 14 → Fin 15) (cols14 : Fin 14 → Fin n)
    (hrows_inj : Function.Injective rows14)
    (hdet : (Matrix.of fun i j : Fin 14 ↦ fracDeriv (cols14 j) (u (rows14 i))).det ≠ 0) :
    False := by
  let p : Ideal (MvPolynomial (Fin 15) K) := RingHom.ker (aeval u).toRingHom
  have : p.IsPrime := RingHom.ker_isPrime _
  have ht : top4V ∈ Q.vars := by rw [mem_vars_iff_degreeOf_ne_zero, hFull top4V]; exact one_ne_zero
  have hge2 : (2 : ℕ∞) ≤ p.height :=
    two_le_height_of_coprime_mem (n01A15_ne_zero hMA ht)
      (isRelPrime_n01A15_n01B15 hMA hI ht) p hA hB
  let S14 : Finset (Fin 15) := Finset.univ.image rows14
  have hS14_card : S14.card = 14 := by
    rw [Finset.card_image_of_injective _ hrows_inj, Finset.card_fin]
  have hle1 : p.height ≤ 1 := by
    have hle := height_le_card_compl_of_disjoint_subring S14 p (fun F hFp ↦ by
      let e14 : Fin 14 ≃ S14 := Equiv.ofBijective
        (fun i ↦ ⟨rows14 i, Finset.mem_image_of_mem rows14 (Finset.mem_univ i)⟩)
        ⟨fun i j h ↦ hrows_inj (congrArg Subtype.val h), fun ⟨r, hr⟩ ↦ by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hr; exact ⟨i, Subtype.ext hi⟩⟩
      let F14 : MvPolynomial (Fin 14) K := rename e14.symm F
      have hF14_zero : aeval (fun i : Fin 14 ↦ u (rows14 i)) F14 = 0 := by
        have hcomp : rows14 ∘ e14.symm = Subtype.val :=
          funext fun r ↦ congrArg Subtype.val (e14.apply_symm_apply r)
        have h1 : rename rows14 F14 = rename Subtype.val F := by
          dsimp only [F14]; rw [rename_rename, hcomp]
        have h0 : aeval u (rename rows14 F14) = 0 := by rw [h1]; exact hFp
        rw [aeval_rename] at h0; exact h0
      have hF14_eq0 := algIndep_of_jacobian_det_ne_zero (fun i : Fin 14 ↦ u (rows14 i)) cols14 hdet F14 hF14_zero
      exact rename_injective e14.symm e14.symm.injective (hF14_eq0.trans (map_zero _).symm))
    rw [Fintype.card_fin, hS14_card] at hle
    exact hle
  have h21 : (2 : ℕ∞) ≤ 1 := hge2.trans hle1
  exact absurd h21 (by decide)

/-- Single strictly lower-triangular `14×14` minor theorem on `Ψ₁|Z₁₂`:
if `c1` appears exclusively in `lam_{m1}` at slot `slot14` and `c2` appears exclusively in
`lam_{m2}` at slot `slot14` (avoiding the 8 free direct cols, `{5, 6, 7}`, and `11`),
then `fracDeriv slot14 (lamStarFrac Q RF3 SF3) = 0`! -/
theorem caseII_kill_lamStar_slot [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1)
    {RF3 SF3 : MvPolynomial (Fin 3) K} (hSF3_ne : SF3 ≠ 0)
    (hFl3 : fracDeriv 2
      (algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) RF3 /
       algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) SF3) ≠ 0)
    (hSF23 : ∀ q : Fin 3, rename (![0, 1, ⟨q.1 + 5, by omega⟩] : Fin 3 → Fin 23) SF3 ≠ 0)
    (hpsi0_lag : ∀ q : Fin 4,
      upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 0 ⟨q.1 + 11, by omega⟩ = z12LagDef RF3 SF3 q)
    (hlam_eq : ∀ q : Fin 3,
      let m := (0 : Fin 5).succAbove q.succ
      z12Coord Q RF3 SF3 (f0Private q.succ) =
        algebraMap (MvPolynomial (Fin 23) K) _ (rename (z12Low14 m) (lamStarNum14 Q RF3 SF3)) /
        algebraMap (MvPolynomial (Fin 23) K) _ (rename (z12Low14 m) (lamStarDen14 Q RF3 SF3)))
    (hA1 : aeval (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1) (n01A15 Q) = 0)
    (hB1 : aeval (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1) (n01B15 Q) = 0)
    (hdz0 : fracDeriv 11 (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1 11) ≠ 0)
    (hden14 : lamStarDen14 Q RF3 SF3 ≠ 0)
    (slot14 : Fin 14) (q1 q2 : Fin 3) (c1 c2 : Fin 23)
    (hq12 : q1 ≠ q2)
    (hc1_slot : z12Low14 ((0 : Fin 5).succAbove q1.succ) slot14 = c1)
    (hc2_slot : z12Low14 ((0 : Fin 5).succAbove q2.succ) slot14 = c2)
    (hc2_not1 : ∀ i : Fin 14, z12Low14 ((0 : Fin 5).succAbove q1.succ) i ≠ c2)
    (hcols_inj : Function.Injective (![13, 1, 17, 18, 19, 8, 9, 10, 5, 6, 7, c1, c2, 11] : Fin 14 → Fin 23))
    (hc1_not01 : c1 ≠ 0 ∧ c1 ≠ 1) (hc2_not01 : c2 ≠ 0 ∧ c2 ≠ 1) :
    fracDeriv slot14 (lamStarFrac Q RF3 SF3) = 0 := by
  by_contra hne
  let yZ12 := z12Coord Q RF3 SF3
  let psi1 := upperFaceCoord (K := K) Q yZ12 1
  -- Build the 14 rows and 14 columns!
  let rows14 : Fin 14 → Fin 15 :=
    ![0, 1, 2, 3, 4, 8, 9, 10, 12, 13, 14, ⟨q1.1 + 5, by omega⟩, ⟨q2.1 + 5, by omega⟩, 11]
  let cols14 : Fin 14 → Fin 23 := ![13, 1, 17, 18, 19, 8, 9, 10, 5, 6, 7, c1, c2, 11]
  have hrows_inj : Function.Injective rows14 := z12_rows14_inj q1 q2 hq12
  -- Compute the free direct rows `0..7`:
  have hdir8 : ∀ i : Fin 8, psi1 (rows14 ⟨i.1, by omega⟩) = Xfrac (K := K) (cols14 ⟨i.1, by omega⟩) := by
    intro i
    let r11 : Fin 11 := (![0, 1, 2, 3, 4, 8, 9, 10] : Fin 8 → Fin 11) i
    have hr_lt : (rows14 ⟨i.1, by omega⟩).1 < 11 := by fin_cases i <;> simp [rows14]
    have hr_eq : (⟨(rows14 ⟨i.1, by omega⟩).1, hr_lt⟩ : Fin 11) = r11 := by fin_cases i <;> rfl
    have hc_eq : cols14 ⟨i.1, by omega⟩ = (![13, 1, 17, 18, 19, 8, 9, 10] : Fin 8 → Fin 23) i := by
      fin_cases i <;> rfl
    simp only [psi1, upperFaceCoord, hr_lt, ↓reduceDIte, hr_eq]
    change z12Coord Q RF3 SF3 (upper26Direct 1 ((![0, 1, 2, 3, 4, 8, 9, 10] : Fin 8 → Fin 11) i)) = _
    rw [z12Coord_free Q RF3 SF3 (z12_psi1_dir8_lt i), z12_psi1_dir8_col i, hc_eq]
  -- Compute lag rows `8, 9, 10` (`z₂, z₃, z₄`):
  have hlag3 (k : Fin 3) :
      psi1 (rows14 ⟨k.1 + 8, by omega⟩) =
        evalF3 RF3 SF3 (Xfrac (K := K) (0 : Fin 23)) (Xfrac (K := K) (1 : Fin 23))
          (Xfrac (K := K) (⟨k.1 + 5, by omega⟩ : Fin 23)) := by
    have h0 := hpsi0_lag k.succ
    have hm1 : (1 : Fin 5).succAbove k.succ = (0 : Fin 5).succAbove k.succ := by fin_cases k <;> decide
    have hpsi1_eq : psi1 ⟨k.1 + 12, by omega⟩ = upperFaceCoord (K := K) Q yZ12 0 ⟨k.1 + 12, by omega⟩ := by
      simp only [psi1, upperFaceCoord, show ¬ (k.1 + 12 < 11) by omega, ↓reduceDIte]
      have hidx : (⟨k.1 + 12 - 11, by omega⟩ : Fin 4) = k.succ := by ext; simp
      rw [hidx, hm1]
    have hrow : rows14 ⟨k.1 + 8, by omega⟩ = ⟨k.1 + 12, by omega⟩ := by fin_cases k <;> rfl
    rw [hrow, hpsi1_eq, show (⟨k.1 + 12, by omega⟩ : Fin 15) = ⟨k.succ.1 + 11, by omega⟩ by ext; simp, h0]
    simp only [z12LagDef, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
  -- Helper: `fracDeriv c (evalF3 RF3 SF3 (X 0) (X 1) (X (5+k)))`:
  have hF3_eq_ren (k : Fin 3) :
      evalF3 RF3 SF3 (Xfrac (K := K) (0 : Fin 23)) (Xfrac (K := K) (1 : Fin 23))
        (Xfrac (K := K) (⟨k.1 + 5, by omega⟩ : Fin 23)) =
      algebraMap (MvPolynomial (Fin 23) K) _ (rename ![0, 1, ⟨k.1 + 5, by omega⟩] RF3) /
        algebraMap (MvPolynomial (Fin 23) K) _ (rename ![0, 1, ⟨k.1 + 5, by omega⟩] SF3) := by
    rw [evalF3, algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
    congr 1 <;> (congr 2; funext i; fin_cases i <;> rfl)
  have hF3_diag (k : Fin 3) :
      fracDeriv ⟨k.1 + 5, by omega⟩ (psi1 (rows14 ⟨k.1 + 8, by omega⟩)) ≠ 0 := by
    rw [hlag3 k, hF3_eq_ren k]
    have hinj : Function.Injective (![0, 1, ⟨k.1 + 5, by omega⟩] : Fin 3 → Fin 23) := by
      fin_cases k
      · exact (by decide : Function.Injective (![0, 1, 5] : Fin 3 → Fin 23))
      · exact (by decide : Function.Injective (![0, 1, 6] : Fin 3 → Fin 23))
      · exact (by decide : Function.Injective (![0, 1, 7] : Fin 3 → Fin 23))
    intro h0
    exact hFl3 ((fracDeriv_rename_frac_eq_zero_iff _ hinj hSF3_ne 2).mp h0)
  have hF3_zero (k : Fin 3) (c : Fin 23) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hck : c ≠ ⟨k.1 + 5, by omega⟩) :
      fracDeriv c (psi1 (rows14 ⟨k.1 + 8, by omega⟩)) = 0 := by
    rw [hlag3 k, hF3_eq_ren k]
    exact fracDeriv_rename_frac_eq_zero_of_notMem _ (hSF23 k) c
      (fun i ↦ by fin_cases i <;> simp [hc0.symm, hc1.symm, hck.symm])
  -- Compute lamStar rows `11, 12` (`λ_{m1}, λ_{m2}`):
  have hlam_row (q : Fin 3) :
      psi1 ⟨q.1 + 5, by omega⟩ =
        algebraMap (MvPolynomial (Fin 23) K) _ (rename (z12Low14 ((0 : Fin 5).succAbove q.succ)) (lamStarNum14 Q RF3 SF3)) /
        algebraMap (MvPolynomial (Fin 23) K) _ (rename (z12Low14 ((0 : Fin 5).succAbove q.succ)) (lamStarDen14 Q RF3 SF3)) := by
    have hu : upper26Direct 1 ⟨q.1 + 5, by omega⟩ = f0Private q.succ := by fin_cases q <;> rfl
    simp only [psi1, upperFaceCoord, show (⟨q.1 + 5, by omega⟩ : Fin 15).1 < 11 by dsimp; omega, ↓reduceDIte]
    rw [hu]; exact hlam_eq q
  have hlam_diag (q : Fin 3) (c : Fin 23) (hc : z12Low14 ((0 : Fin 5).succAbove q.succ) slot14 = c) :
      fracDeriv c (psi1 ⟨q.1 + 5, by omega⟩) ≠ 0 := by
    rw [hlam_row q, ← hc]
    intro h0
    exact hne ((fracDeriv_rename_frac_eq_zero_iff (z12Low14 ((0 : Fin 5).succAbove q.succ))
      (z12Low14_inj q) hden14 slot14).mp h0)
  have hlam_zero (q : Fin 3) (c : Fin 23) (hc : ∀ i : Fin 14, z12Low14 ((0 : Fin 5).succAbove q.succ) i ≠ c) :
      fracDeriv c (psi1 ⟨q.1 + 5, by omega⟩) = 0 := by
    rw [hlam_row q]
    have hden_ne : rename (z12Low14 ((0 : Fin 5).succAbove q.succ)) (lamStarDen14 Q RF3 SF3) ≠ 0 :=
      fun hz ↦ hden14 (rename_injective _ (z12Low14_inj q) (by rw [map_zero]; exact hz))
    exact fracDeriv_rename_frac_eq_zero_of_notMem _ hden_ne c hc
  -- Prove the `14×14` Jacobian `J` is strictly lower-triangular with nonzero diagonal!
  let J : Matrix (Fin 14) (Fin 14) (FractionRing (MvPolynomial (Fin 23) K)) :=
    Matrix.of fun i j ↦ fracDeriv (cols14 j) (psi1 (rows14 i))
  have htri : J.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    by_cases hi8 : i.1 < 8
    · have hd := hdir8 ⟨i.1, hi8⟩
      simp only [J, Matrix.of_apply, hd, Xfrac, fracDeriv_algebraMap, pderiv_X]
      rw [Pi.single_eq_of_ne (hcols_inj.ne (ne_of_lt hlt)), map_zero]
    · by_cases hi11 : i.1 < 11
      · rcases (⟨⟨i.1 - 8, by omega⟩, by ext; simp; omega⟩ :
          ∃ k : Fin 3, i = ⟨k.1 + 8, Nat.lt_of_lt_of_le (Nat.add_lt_add_right k.isLt 8) (by decide)⟩) with ⟨k, rfl⟩
        change fracDeriv (cols14 j) (psi1 (rows14 ⟨k.1 + 8, by omega⟩)) = 0
        have hj_gt : j.1 ≥ 9 := by omega
        have hcj_ne : cols14 j ≠ 0 ∧ cols14 j ≠ 1 ∧ cols14 j ≠ ⟨k.1 + 5, by omega⟩ := by
          have hkcol : cols14 ⟨k.1 + 8, by omega⟩ = ⟨k.1 + 5, by omega⟩ := by fin_cases k <;> rfl
          have hne_k : cols14 j ≠ ⟨k.1 + 5, by omega⟩ := by
            rw [← hkcol]; exact hcols_inj.ne (ne_of_gt hlt)
          have hne01 : cols14 j ≠ 0 ∧ cols14 j ≠ 1 := by
            have hjc : j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
            rcases hjc with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by simp [cols14], by simp [cols14]⟩
            · exact ⟨by simp [cols14], by simp [cols14]⟩
            · exact hc1_not01
            · exact hc2_not01
            · exact ⟨by simp [cols14], by simp [cols14]⟩
          exact ⟨hne01.1, hne01.2, hne_k⟩
        exact hF3_zero k (cols14 j) hcj_ne.1 hcj_ne.2.1 hcj_ne.2.2
      · by_cases hi12 : i.1 = 11
        · have hi : i = 11 := Fin.ext hi12
          subst hi
          change fracDeriv (cols14 j) (psi1 ⟨q1.1 + 5, by omega⟩) = 0
          have hjc : j = 12 ∨ j = 13 := by omega
          rcases hjc with rfl | rfl
          · exact hlam_zero q1 c2 hc2_not1
          · exact hlam_zero q1 11 (z12Low14_ne_11 q1)
        · have hi : i = 12 := by ext; omega
          have hj : j = 13 := by ext; omega
          subst hi; subst hj
          change fracDeriv 11 (psi1 ⟨q2.1 + 5, by omega⟩) = 0
          exact hlam_zero q2 11 (z12Low14_ne_11 q2)
  have hdet : J.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular J htri]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    by_cases hi8 : i.1 < 8
    · have hd := hdir8 ⟨i.1, hi8⟩
      simp [J, hd, Xfrac, fracDeriv_algebraMap, pderiv_X]
    · by_cases hi11 : i.1 < 11
      · rcases (⟨⟨i.1 - 8, by omega⟩, by ext; simp; omega⟩ :
          ∃ k : Fin 3, i = ⟨k.1 + 8, Nat.lt_of_lt_of_le (Nat.add_lt_add_right k.isLt 8) (by decide)⟩) with ⟨k, rfl⟩
        have hkcol : cols14 ⟨k.1 + 8, by omega⟩ = ⟨k.1 + 5, by omega⟩ := by fin_cases k <;> rfl
        simpa [J, hkcol] using hF3_diag k
      · have hic : i = 11 ∨ i = 12 ∨ i = 13 := by omega
        rcases hic with rfl | rfl | rfl
        · simpa [J, cols14, rows14] using hlam_diag q1 c1 hc1_slot
        · simpa [J, cols14, rows14] using hlam_diag q2 c2 hc2_slot
        · simpa [J, cols14, rows14] using hdz0
  exact false_of_jacobian14_vanish_AB hMA hI hFull psi1 hA1 hB1 rows14 cols14 hrows_inj hdet

/-- **The 5-slot kill on `Λ*`:** `fracDeriv slot (lamStarFrac Q RF3 SF3) = 0` for all 5 excluded
slots `slot ∈ {5 (w₂₃), 3 (s₂), 4 (s₃), 9 (w₀₂), 8 (w₀₃)}`! -/
theorem caseII_lamStar_five_kills [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1)
    {RF3 SF3 : MvPolynomial (Fin 3) K} (hSF3_ne : SF3 ≠ 0)
    (hFl3 : fracDeriv 2
      (algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) RF3 /
       algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) SF3) ≠ 0)
    (hSF23 : ∀ q : Fin 3, rename (![0, 1, ⟨q.1 + 5, by omega⟩] : Fin 3 → Fin 23) SF3 ≠ 0)
    (hpsi0_lag : ∀ q : Fin 4,
      upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 0 ⟨q.1 + 11, by omega⟩ = z12LagDef RF3 SF3 q)
    (hlam_eq : ∀ q : Fin 3,
      let m := (0 : Fin 5).succAbove q.succ
      z12Coord Q RF3 SF3 (f0Private q.succ) =
        algebraMap (MvPolynomial (Fin 23) K) _ (rename (z12Low14 m) (lamStarNum14 Q RF3 SF3)) /
        algebraMap (MvPolynomial (Fin 23) K) _ (rename (z12Low14 m) (lamStarDen14 Q RF3 SF3)))
    (hA1 : aeval (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1) (n01A15 Q) = 0)
    (hB1 : aeval (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1) (n01B15 Q) = 0)
    (hdz0 : fracDeriv 11 (upperFaceCoord (K := K) Q (z12Coord Q RF3 SF3) 1 11) ≠ 0)
    (hden14 : lamStarDen14 Q RF3 SF3 ≠ 0) :
    fracDeriv 5 (lamStarFrac Q RF3 SF3) = 0 ∧
    fracDeriv 3 (lamStarFrac Q RF3 SF3) = 0 ∧
    fracDeriv 4 (lamStarFrac Q RF3 SF3) = 0 ∧
    fracDeriv 9 (lamStarFrac Q RF3 SF3) = 0 ∧
    fracDeriv 8 (lamStarFrac Q RF3 SF3) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact caseII_kill_lamStar_slot hMA hI hFull hSF3_ne hFl3 hSF23 hpsi0_lag hlam_eq hA1 hB1 hdz0
      hden14 5 0 1 22 21 (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  · exact caseII_kill_lamStar_slot hMA hI hFull hSF3_ne hFl3 hSF23 hpsi0_lag hlam_eq hA1 hB1 hdz0
      hden14 3 0 1 15 14 (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  · exact caseII_kill_lamStar_slot hMA hI hFull hSF3_ne hFl3 hSF23 hpsi0_lag hlam_eq hA1 hB1 hdz0
      hden14 4 1 2 16 15 (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  · exact caseII_kill_lamStar_slot hMA hI hFull hSF3_ne hFl3 hSF23 hpsi0_lag hlam_eq hA1 hB1 hdz0
      hden14 9 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  · exact caseII_kill_lamStar_slot hMA hI hFull hSF3_ne hFl3 hSF23 hpsi0_lag hlam_eq hA1 hB1 hdz0
      hden14 8 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩

/-- The 9 surviving slots of `Λ*` inside `Fin 14`: `{b=0, s0=1, s1=2, w13=6, w12=7, w01=10, l1=11, l2=12, l3=13}`. -/
def keep9Set : Finset (Fin 14) := {0, 1, 2, 6, 7, 10, 11, 12, 13}

private theorem keep9Set_compl_cases : ∀ j : Fin 14, j ∉ keep9Set →
    j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 8 ∨ j = 9 := by decide

private theorem keep9Set_mem_cases : ∀ j : Fin 14, j ∈ keep9Set →
    (![0, 1, 3, 4, 5, 6, 7, 10, 11, 12, 13] : Fin 11 → Fin 14) ((sigmaProject 0 ∘ skip11) j) =
      update (id : Fin 14 → Fin 14) 2 1 j := by decide

/-- **Diagonal identity (`Λ*|_{s₁ = s₀} = l₁`):**
after killing the 5 excluded slots `{3, 4, 5, 8, 9}`, setting `s₁ = s₀` (`update id 2 1`) makes
`lamStarNum14 = X 11 * lamStarDen14` as a polynomial identity in `MvPolynomial (Fin 14) K`! -/
theorem caseII_lamStar_diag_eq_l1 [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hg0 : normG Q x 0 ≠ 0)
    {RF SF : MvPolynomial (Fin 4) K}
    (hcross : (-sigma01B Q) * rename sigma4To11 SF = rename sigma4To11 RF * sigma01A Q)
    (hSF_eval : eval x SF ≠ 0)
    {RF3 SF3 : MvPolynomial (Fin 3) K} (hSF3_ne : SF3 ≠ 0)
    (hSF3_eval : eval ![x 1, x 2, x 3] SF3 ≠ 0)
    (hcross3 : RF * rename Fin.succ SF3 = rename Fin.succ RF3 * SF)
    (hkill5 : fracDeriv 5 (lamStarFrac Q RF3 SF3) = 0 ∧
      fracDeriv 3 (lamStarFrac Q RF3 SF3) = 0 ∧
      fracDeriv 4 (lamStarFrac Q RF3 SF3) = 0 ∧
      fracDeriv 9 (lamStarFrac Q RF3 SF3) = 0 ∧
      fracDeriv 8 (lamStarFrac Q RF3 SF3) = 0) :
    rename (update (id : Fin 14 → Fin 14) 2 1) (lamStarNum14 Q RF3 SF3) =
      X 11 * rename (update (id : Fin 14 → Fin 14) 2 1) (lamStarDen14 Q RF3 SF3) := by
  have hF4_eval := eval_F4_layered hMA hΔ hα hA hcross hSF_eval
  have hF3_eval : eval ![x 1, x 2, x 3] RF3 / eval ![x 1, x 2, x 3] SF3 = x4Val Q x := by
    have he := congrArg (MvPolynomial.eval x) hcross3
    have hx_comp : x ∘ Fin.succ = ![x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
    simp only [map_mul, eval_rename, hx_comp] at he
    rw [← hF4_eval, div_eq_div_iff hSF3_eval hSF_eval]; linear_combination -he
  have hden_eval := (eval_lamStar_layered hMA hΔ hα hA hg0 hSF3_eval hF3_eval).1
  have hden14 : lamStarDen14 Q RF3 SF3 ≠ 0 := fun h0 ↦ hden_eval (by rw [h0, map_zero])
  -- 1. Project `(lamStarNum14, lamStarDen14)` to `keep9Set` via `evalKeep`:
  let R9 := evalKeep keep9Set (layered14 x) (lamStarNum14 Q RF3 SF3)
  let S9 := evalKeep keep9Set (layered14 x) (lamStarDen14 Q RF3 SF3)
  have hcross9 : lamStarNum14 Q RF3 SF3 * S9 = R9 * lamStarDen14 Q RF3 SF3 := by
    refine evalKeep_cross_eq keep9Set (layered14 x) _ _ hden14 fun j hj ↦ ?_
    rcases keep9Set_compl_cases j hj with rfl | rfl | rfl | rfl | rfl
    · exact hkill5.2.1
    · exact hkill5.2.2.1
    · exact hkill5.1
    · exact hkill5.2.2.2.2
    · exact hkill5.2.2.2.1
  -- 2. Map `Fin 14 → Fin 11` (`Σ₀₁`) via `σ01 := sigmaProject 0 ∘ skip11`:
  let σ01 : Fin 14 → Fin 11 := sigmaProject 0 ∘ skip11
  let x11 : Fin 11 → K := ![x 0, x 1, x 1, x 1, x 2, x 2, x 2, x 2, x 3, x 3, x 3]
  have hx11_comp : x11 ∘ σ01 = layered14 x := by funext i; fin_cases i <;> rfl
  have hden11_eval : eval x11 (rename σ01 (lamStarDen14 Q RF3 SF3)) ≠ 0 := by
    rw [eval_rename, hx11_comp]; exact hden_eval
  have hden11_ne : rename σ01 (lamStarDen14 Q RF3 SF3) ≠ 0 := fun h0 ↦ hden11_eval (by rw [h0, map_zero])
  -- Prove `rename σ01 lamStarNum14 = X 8 * rename σ01 lamStarDen14` in `MvPolynomial (Fin 11) K`!
  have hσ01_eq : rename σ01 (lamStarNum14 Q RF3 SF3) = X 8 * rename σ01 (lamStarDen14 Q RF3 SF3) := by
    let u14 : Fin 14 → FractionRing (MvPolynomial (Fin 11) K) := fun i ↦ Xfrac (K := K) (σ01 i)
    have harg3 : ![u14 1, u14 10, u14 11] =
        ![Xfrac (K := K) (1 : Fin 11), Xfrac (K := K) (7 : Fin 11), Xfrac (K := K) (8 : Fin 11)] := by
      funext i; fin_cases i <;> rfl
    have hSF3_11 : rename (![1, 7, 8] : Fin 3 → Fin 11) SF3 ≠ 0 := by
      have hinj : Function.Injective (![1, 7, 8] : Fin 3 → Fin 11) := by decide
      exact fun hz ↦ hSF3_ne (rename_injective _ hinj (by rw [map_zero]; exact hz))
    have hS3 : aeval ![u14 1, u14 10, u14 11] SF3 ≠ 0 := by
      rw [harg3]
      have hr : aeval ![Xfrac (K := K) (1 : Fin 11), Xfrac (K := K) (7 : Fin 11), Xfrac (K := K) (8 : Fin 11)] SF3 =
          algebraMap (MvPolynomial (Fin 11) K) _ (rename ![1, 7, 8] SF3) := by
        rw [algebraMap_rename_eq_aeval]; congr 2; funext i; fin_cases i <;> rfl
      rw [hr]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hSF3_11)
    have hnum := aeval_lamStarNum14 hMA RF3 SF3 u14 hS3
    have hden := aeval_lamStarDen14 hMA RF3 SF3 u14 hS3
    let t11 : FractionRing (MvPolynomial (Fin 11) K) := evalF3 RF3 SF3 (u14 1) (u14 10) (u14 11)
    have hu15 : (fun r : Fin 15 ↦ match invSkip11 r with | some i => u14 i | none => t11) =
        update (fun r : Fin 15 ↦ Xfrac (K := K) (sigmaProject 0 r)) 11 t11 := by
      funext r
      by_cases hr : r = 11
      · subst hr; simp [invSkip11]
      · rw [update_of_ne hr]; fin_cases r <;> first | exact (hr rfl).elim | rfl
    rw [hu15] at hnum hden
    dsimp only at hnum hden
    have hden_rev_ne : aeval (update (fun r : Fin 15 ↦ Xfrac (K := K) (sigmaProject 0 r)) 11 t11) (revRootDen Q 11) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hden
      have h1 : algebraMap (MvPolynomial (Fin 11) K) (FractionRing (MvPolynomial (Fin 11) K))
          (rename σ01 (lamStarDen14 Q RF3 SF3)) = 0 := by
        rw [algebraMap_rename_eq_aeval]; exact hden
      exact hden11_ne (IsFractionRing.injective (MvPolynomial (Fin 11) K) _ (h1.trans (map_zero _).symm))
    have hlin : aeval (update (fun r : Fin 15 ↦ Xfrac (K := K) (sigmaProject 0 r)) 11 (Xfrac (K := K) (8 : Fin 11))) (n01A15 Q) * t11 +
        aeval (update (fun r : Fin 15 ↦ Xfrac (K := K) (sigmaProject 0 r)) 11 (Xfrac (K := K) (8 : Fin 11))) (n01B15 Q) = 0 := by
      have h11 : sigmaProject 0 11 = 8 := by decide
      rw [← h11, update_eq_self]
      have hA_ren : aeval (fun r : Fin 15 ↦ Xfrac (K := K) (sigmaProject 0 r)) (n01A15 Q) =
          algebraMap (MvPolynomial (Fin 11) K) _ (sigma01A Q) := by
        rw [sigma01A, algebraMap_rename_eq_aeval]
      have hB_ren : aeval (fun r : Fin 15 ↦ Xfrac (K := K) (sigmaProject 0 r)) (n01B15 Q) =
          algebraMap (MvPolynomial (Fin 11) K) _ (sigma01B Q) := by
        rw [sigma01B, algebraMap_rename_eq_aeval]
      -- Show `t11 = rename sigma4To11 RF / rename sigma4To11 SF`!
      have ht11 : t11 = algebraMap (MvPolynomial (Fin 11) K) _ (rename sigma4To11 RF) /
          algebraMap (MvPolynomial (Fin 11) K) _ (rename sigma4To11 SF) := by
        have hr3 (P : MvPolynomial (Fin 3) K) :
            aeval ![u14 1, u14 10, u14 11] P = algebraMap (MvPolynomial (Fin 11) K) _ (rename ![1, 7, 8] P) := by
          rw [harg3, algebraMap_rename_eq_aeval]; congr 2; funext i; fin_cases i <;> rfl
        have hS4_11 : rename sigma4To11 SF ≠ 0 := fun hz ↦
          hSF_eval (by rw [show SF = 0 from rename_injective sigma4To11 sigma4To11_injective (by rw [map_zero]; exact hz), map_zero])
        have hm3 : algebraMap (MvPolynomial (Fin 11) K) (FractionRing (MvPolynomial (Fin 11) K)) (rename ![1, 7, 8] SF3) ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hSF3_11)
        have hm4 : algebraMap (MvPolynomial (Fin 11) K) (FractionRing (MvPolynomial (Fin 11) K)) (rename sigma4To11 SF) ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hS4_11)
        rw [show t11 = evalF3 RF3 SF3 (u14 1) (u14 10) (u14 11) from rfl, evalF3, hr3 RF3, hr3 SF3,
          div_eq_div_iff hm3 hm4, ← map_mul, ← map_mul]
        congr 1
        have hcomp : sigma4To11 ∘ Fin.succ = ![1, 7, 8] := by funext i; fin_cases i <;> decide
        have hc := congrArg (rename sigma4To11) hcross3
        simpa only [map_mul, rename_rename, hcomp] using hc.symm
      rw [hA_ren, hB_ren, ht11]
      have hS4_11 : rename sigma4To11 SF ≠ 0 := fun hz ↦
        hSF_eval (by rw [show SF = 0 from rename_injective sigma4To11 sigma4To11_injective (by rw [map_zero]; exact hz), map_zero])
      have hm4 : algebraMap (MvPolynomial (Fin 11) K) (FractionRing (MvPolynomial (Fin 11) K)) (rename sigma4To11 SF) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hS4_11)
      have hcr := congrArg (algebraMap (MvPolynomial (Fin 11) K) (FractionRing (MvPolynomial (Fin 11) K))) hcross
      simp only [map_mul, map_neg] at hcr
      field_simp [hm4]
      linear_combination -hcr
    have huniq := revRoot_unique_eq hMA 11 (fun r : Fin 15 ↦ Xfrac (K := K) (sigmaProject 0 r)) t11
      (Xfrac (K := K) (8 : Fin 11)) hden_rev_ne hlin
    have hfrac_eq : algebraMap (MvPolynomial (Fin 11) K) (FractionRing (MvPolynomial (Fin 11) K))
        (rename σ01 (lamStarNum14 Q RF3 SF3)) =
        algebraMap (MvPolynomial (Fin 11) K) (FractionRing (MvPolynomial (Fin 11) K))
          (X 8 * rename σ01 (lamStarDen14 Q RF3 SF3)) := by
      rw [algebraMap_rename_eq_aeval, map_mul, algebraMap_rename_eq_aeval]
      change aeval u14 (lamStarNum14 Q RF3 SF3) = Xfrac (K := K) (8 : Fin 11) * aeval u14 (lamStarDen14 Q RF3 SF3)
      rw [hnum, hden, huniq]
      field_simp [hden_rev_ne]
    exact IsFractionRing.injective (MvPolynomial (Fin 11) K) _ hfrac_eq
  -- 3. Transfer `rename σ01` to `R9, S9`, lift back to `Fin 14` via `ι9To14`, then back to `lamStarNum14, lamStarDen14`!
  have hR9_σ01 : rename σ01 R9 = X 8 * rename σ01 S9 := by
    have h1 := congrArg (rename σ01) hcross9
    rw [map_mul, map_mul, hσ01_eq] at h1
    exact mul_right_cancel₀ hden11_ne (by linear_combination -h1)
  let ι9To14 : Fin 11 → Fin 14 := ![0, 1, 3, 4, 5, 6, 7, 10, 11, 12, 13]
  have hback (P : MvPolynomial (Fin 14) K) (hdeg : ∀ j ∉ keep9Set, P.degreeOf j = 0) :
      rename ι9To14 (rename σ01 P) = rename (update (id : Fin 14 → Fin 14) 2 1) P := by
    rw [rename_rename, rename_eq_aeval, rename_eq_aeval]
    refine aeval_eq_of_degreeOf_zero_outside keep9Set P hdeg fun j hj ↦ ?_
    exact congrArg X (keep9Set_mem_cases j hj)
  have hR9_diag : rename (update (id : Fin 14 → Fin 14) 2 1) R9 =
      X 11 * rename (update (id : Fin 14 → Fin 14) 2 1) S9 := by
    have h1 := congrArg (rename ι9To14) hR9_σ01
    rw [map_mul, rename_X, show ι9To14 8 = 11 by decide,
      hback R9 (fun j hj ↦ evalKeep_degreeOf_zero keep9Set (layered14 x) _ hj),
      hback S9 (fun j hj ↦ evalKeep_degreeOf_zero keep9Set (layered14 x) _ hj)] at h1
    exact h1
  have hS9_diag_ne : rename (update (id : Fin 14 → Fin 14) 2 1) S9 ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (layered14 x)) h0
    rw [eval_rename, map_zero] at hev
    have hcomp : layered14 x ∘ update (id : Fin 14 → Fin 14) 2 1 = layered14 x := by
      funext i; fin_cases i <;> rfl
    rw [hcomp, eval_evalKeep_self] at hev
    exact hden_eval hev
  have hfinal := congrArg (rename (update (id : Fin 14 → Fin 14) 2 1)) hcross9
  rw [map_mul, map_mul, hR9_diag] at hfinal
  exact mul_right_cancel₀ hS9_diag_ne (by linear_combination hfinal)

end LamStarReduction

#print axioms evalKeep_cross_eq
#print axioms exists_F3_of_fracDeriv0_eq_zero
#print axioms caseII_Z12_core
#print axioms caseII_lamStar_five_kills
#print axioms caseII_lamStar_diag_eq_l1

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0N01

