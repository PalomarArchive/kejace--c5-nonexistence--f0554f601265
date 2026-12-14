/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03LO04Defs
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03LO04CubicData

/-!
# Theorem LO-04, cell `{0,3}`, `a = 0`: no multiaffine semi-invariants of degree `≥ 3`

Main result: `noHighSemiInv` (target `NoHighSemiInv ρ` of the Defs module) for `ρ ∉ {0, 1, -1}` in
characteristic zero.

Proof.
1. `dd p = Σ_a p_a ∂_a` is the directional derivative; `Flat p P` means `∂_p ∂_p P = 0`.
   A multiaffine `P` is flat along every basis vector (`flat_single`).
2. Chain rule `∂_p (P ∘ M) = (∂_{M p} P) ∘ M` (`dd_aeval_mSub`); with `P ∘ M = κ P` and `M`
   invertible this gives `Flat p P → Flat (M p) P` (`flat_mVec`), also after rescaling (`flat_step`).
3. Differentiating `∂_p ∂_p P = 0` once more along `e_j` gives the row `E(p, j)` (data module) in
   the sorted third derivatives `T3 P a b c`, `a < b < c` (`row_tac`, `rowsN`), for 24 points
   `p = M^k e_i` up to scalars (`flats`).
4. The generated certificate `core0 … core9`, `core` (over any domain of characteristic zero with
   `r ≠ 0, r - 1 ≠ 0, r + 1 ≠ 0`) derives all 120 sorted third derivatives `= 0` from 120 rows:
   every step is a `linear_combination` whose pivot is `n r^a (r-1)^b (r+1)^c`.
   It is generated and checked exactly by `scripts/cas/o1-cell03-lo04-lean/gen.py`.
5. All third derivatives vanish (`T3_all`), and Euler's identity three times gives `P = 0`.

The block between `BEGIN GENERATED` and `END GENERATED` is written by
`scripts/cas/o1-cell03-lo04-lean/assemble.py` from the output of `gen.py`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03LO04

open MvPolynomial

variable {K : Type*} [Field K]

/-- The directional derivative `∂_p = Σ_a p_a ∂_a`. -/
def dd (p : Fin 10 → K) : Derivation K (MvPolynomial (Fin 10) K) (MvPolynomial (Fin 10) K) :=
  mkDerivation K (fun i => C (p i))

theorem dd_X (p : Fin 10 → K) (i : Fin 10) : dd p (X i) = C (p i) :=
  mkDerivation_X _ _ _

theorem dd_apply (p : Fin 10 → K) (f : MvPolynomial (Fin 10) K) :
    dd p f = ∑ a, C (p a) * pderiv a f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [dd]
  | add f g hf hg => simp [hf, hg, mul_add, Finset.sum_add_distrib]
  | mul_X f i hf =>
    classical
    simp only [Derivation.leibniz, dd_X, hf, smul_eq_mul, pderiv_X, Finset.mul_sum, mul_add,
      Finset.sum_add_distrib, Pi.single_apply]
    simp [mul_comm, mul_left_comm]

/-- The action of `M` on direction vectors: `(M p)_i` is the linear form `mSub ρ i` at `p`. -/
def mVec (ρ : K) (p : Fin 10 → K) : Fin 10 → K :=
  ![p 2, p 4, p 5, p 8 - ρ * p 0, p 7 - ρ * p 1, p 6 - ρ * p 3,
    p 6 - ρ * p 3 + ρ * p 9 - ρ ^ 2 * p 0, p 6, p 7, p 8]

theorem dd_mSub (ρ : K) (p : Fin 10 → K) (i : Fin 10) : dd p (mSub ρ i) = C (mVec ρ p i) := by
  fin_cases i <;> simp [mSub, mVec, dd_X, Derivation.leibniz, map_sub, map_add, map_mul, map_pow]

theorem dd_aeval_mSub (ρ : K) (p : Fin 10 → K) (f : MvPolynomial (Fin 10) K) :
    dd p (aeval (mSub ρ) f) = aeval (mSub ρ) (dd (mVec ρ p) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f i hf =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, dd_mSub, hf, dd_X, map_add]
    simp

theorem aeval_mInvSub_mSub {ρ : K} (hρ : ρ ≠ 0) (f : MvPolynomial (Fin 10) K) :
    aeval (mInvSub ρ) (aeval (mSub ρ) f) = f := by
  have hC : C ρ * C ρ⁻¹ = (1 : MvPolynomial (Fin 10) K) := by
    rw [← C_mul, mul_inv_cancel₀ hρ, C_1]
  rw [comp_aeval_apply]
  have : (fun i => aeval (mInvSub ρ) (mSub ρ i)) = X := by
    funext i
    fin_cases i <;> simp [mSub, mInvSub]
    · linear_combination (X 3 - X 9) * hC
    · linear_combination (X 4 - X 8) * hC
    · linear_combination (X 5 - X 7) * hC
    · linear_combination (X 6 - X 7 - C ρ * (X 9 - X 3)) * hC
  rw [this, aeval_X_left_apply]

theorem dd_C_mul (p : Fin 10 → K) (c : K) (f : MvPolynomial (Fin 10) K) :
    dd p (C c * f) = C c * dd p f := by
  simp only [Derivation.leibniz, derivation_C, smul_eq_mul, mul_zero, add_zero]

/-- The second directional derivative vanishes along `p`. -/
def Flat (p : Fin 10 → K) (P : MvPolynomial (Fin 10) K) : Prop := dd p (dd p P) = 0

theorem flat_mVec {ρ κ : K} (hρ : ρ ≠ 0) {P : MvPolynomial (Fin 10) K} (hP : SemiInv ρ κ P)
    {p : Fin 10 → K} (h : Flat p P) : Flat (mVec ρ p) P := by
  have h1 : aeval (mSub ρ) (dd (mVec ρ p) (dd (mVec ρ p) P)) = 0 := by
    rw [← dd_aeval_mSub, ← dd_aeval_mSub, hP, dd_C_mul, dd_C_mul, h, mul_zero]
  have h2 := congrArg (aeval (mInvSub ρ)) h1
  rwa [aeval_mInvSub_mSub hρ, map_zero] at h2

theorem dd_smul (p : Fin 10 → K) (c : K) (f : MvPolynomial (Fin 10) K) :
    dd (fun i => c * p i) f = C c * dd p f := by
  simp [dd_apply, Finset.mul_sum, mul_assoc]

theorem flat_of_smul {p q : Fin 10 → K} {c : K} (hc : c ≠ 0) (hpq : p = fun i => c * q i)
    {P : MvPolynomial (Fin 10) K} (h : Flat p P) : Flat q P := by
  unfold Flat at *
  rw [hpq, dd_smul, dd_smul, dd_C_mul, ← mul_assoc] at h
  have hc' : (C c * C c : MvPolynomial (Fin 10) K) ≠ 0 := by
    rw [← C_mul]; exact (C_ne_zero).2 (mul_ne_zero hc hc)
  exact (mul_eq_zero.mp h).resolve_left hc'

/-- One step along the orbit: if `M p = c q` with `c ≠ 0`, flatness passes from `p` to `q`. -/
theorem flat_step {ρ κ : K} (hρ : ρ ≠ 0) {P : MvPolynomial (Fin 10) K} (hP : SemiInv ρ κ P)
    {p q : Fin 10 → K} {c : K} (hc : c ≠ 0) (hpq : mVec ρ p = fun i => c * q i)
    (h : Flat p P) : Flat q P :=
  flat_of_smul hc hpq (flat_mVec hρ hP h)

theorem pderiv_pderiv_self_of_degreeOf {P : MvPolynomial (Fin 10) K} {i : Fin 10}
    (h : P.degreeOf i ≤ 1) : pderiv i (pderiv i P) = 0 := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hs1 : s i ≤ 1 := (monomial_le_degreeOf i hs).trans h
  rw [pderiv_monomial, pderiv_monomial]
  have : (s - Finsupp.single i 1 : Fin 10 →₀ ℕ) i = s i - 1 := by simp
  rw [this]
  interval_cases (s i) <;> simp

theorem dd_single (i : Fin 10) (f : MvPolynomial (Fin 10) K) :
    dd (Pi.single i 1) f = pderiv i f := by
  classical
  rw [dd_apply, Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp

theorem flat_single {P : MvPolynomial (Fin 10) K} (hP : IsMA P) (i : Fin 10) :
    Flat (Pi.single i 1) P := by
  unfold Flat
  rw [dd_single, dd_single]
  exact pderiv_pderiv_self_of_degreeOf (hP i)

theorem pderiv_dd_dd (p : Fin 10 → K) (j : Fin 10) (P : MvPolynomial (Fin 10) K) :
    pderiv j (dd p (dd p P)) =
      ∑ a, ∑ b, C (p a) * (C (p b) * pderiv j (pderiv b (pderiv a P))) := by
  simp [dd_apply, map_sum, Finset.mul_sum]

theorem pderiv_comm (i j : Fin 10) (f : MvPolynomial (Fin 10) K) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  have : ⁅(pderiv i : Derivation K (MvPolynomial (Fin 10) K) (MvPolynomial (Fin 10) K)),
      (pderiv j : Derivation K (MvPolynomial (Fin 10) K) (MvPolynomial (Fin 10) K))⁆ = 0 := by
    apply derivation_ext
    intro k
    classical
    simp only [Derivation.commutator_apply, pderiv_X, Pi.single_apply, Derivation.zero_apply]
    split_ifs <;> simp
  have h2 := congrArg (fun D => D f) this
  simpa [Derivation.commutator_apply, sub_eq_zero] using h2

theorem pderiv_swap {i j : Fin 10} (_h : j < i) (f : MvPolynomial (Fin 10) K) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := pderiv_comm i j f

theorem sum10 {A : Type*} [AddCommMonoid A] (f : Fin 10 → A) :
    ∑ a, f a = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

theorem pderiv_pderiv_self {P : MvPolynomial (Fin 10) K} (hP : IsMA P) (i : Fin 10) :
    pderiv i (pderiv i P) = 0 := pderiv_pderiv_self_of_degreeOf (hP i)

theorem pderiv_pderiv_self' {P : MvPolynomial (Fin 10) K} (hP : IsMA P) (i k : Fin 10) :
    pderiv i (pderiv i (pderiv k P)) = 0 := by
  rw [pderiv_comm i k, pderiv_comm i k, pderiv_pderiv_self hP, map_zero]

/-- The third partial derivative `∂_a ∂_b ∂_c P`. -/
def T3 (P : MvPolynomial (Fin 10) K) (a b c : Fin 10) : MvPolynomial (Fin 10) K :=
  pderiv a (pderiv b (pderiv c P))

theorem row_aux {P : MvPolynomial (Fin 10) K} {p : Fin 10 → K} (hF : Flat p P) (j : Fin 10) :
    ∑ a, ∑ b, C (p a) * (C (p b) * pderiv j (pderiv b (pderiv a P))) = 0 := by
  rw [← pderiv_dd_dd, hF, map_zero]

theorem two_cancel [CharZero K] {S : MvPolynomial (Fin 10) K} (h : 2 * S = 0) : S = 0 :=
  (mul_eq_zero.mp h).resolve_left two_ne_zero

/-- Cancel a nonzero factor `n ρ^a (ρ - 1)^b (ρ + 1)^c` in a domain of characteristic zero. -/
theorem cancel_good {A : Type*} [CommRing A] [IsDomain A] [CharZero A] {r : A} (h0 : r ≠ 0)
    (h1 : r - 1 ≠ 0) (h2 : r + 1 ≠ 0) (n a b c : ℕ) (hn : n ≠ 0) {S : A}
    (h : (n : A) * r ^ a * (r - 1) ^ b * (r + 1) ^ c * S = 0) : S = 0 := by
  have : (n : A) * r ^ a * (r - 1) ^ b * (r + 1) ^ c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hn) (pow_ne_zero _ h0))
      (pow_ne_zero _ h1)) (pow_ne_zero _ h2)
  exact (mul_eq_zero.mp h).resolve_left this

/-- From flatness along `p`, the row `E(p, j)` in sorted third derivatives. -/
macro "row_tac " hP:term:max hF:term:max j:num : tactic => `(tactic| (
  have h1 := row_aux $hF $j
  simp only [sum10, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, mul_zero,
    zero_mul, add_zero, zero_add, pderiv_pderiv_self $hP, pderiv_pderiv_self' $hP, map_one, one_mul,
    mul_one, map_sub, map_pow, map_neg, map_add, map_mul] at h1
  simp (disch := decide) only [pderiv_swap, pderiv_pderiv_self $hP, pderiv_pderiv_self' $hP,
    map_zero, mul_zero, add_zero, zero_add] at h1
  unfold T3
  apply two_cancel
  linear_combination h1))

theorem C_sub_one_ne {ρ : K} (h : ρ ≠ 1) : (C ρ - 1 : MvPolynomial (Fin 10) K) ≠ 0 := by
  rw [← C_1, ← C_sub]; exact C_ne_zero.2 (sub_ne_zero.2 h)

theorem C_add_one_ne {ρ : K} (h : ρ ≠ -1) : (C ρ + 1 : MvPolynomial (Fin 10) K) ≠ 0 := by
  rw [← C_1, ← C_add]
  exact C_ne_zero.2 fun h' => h (eq_neg_of_add_eq_zero_left h')

-- BEGIN GENERATED
-- Generated by `python3 scripts/cas/o1-cell03-lo04-lean/gen.py steps5.pkl rows5.txt OUT 40`
-- (certificate from `elim.py`); do not edit by hand.


set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem core0 {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (r : A) (h0 : r ≠ 0) (h1 : r - 1 ≠ 0)
    (h2 : r + 1 ≠ 0) (t : Fin 10 → Fin 10 → Fin 10 → A)
    (e1_0 : E1_0 r t) (e1_1 : E1_1 r t) (e1_2 : E1_2 r t) (e1_4 : E1_4 r t) (e1_5 : E1_5 r t)
    (e1_7 : E1_7 r t) (e1_8 : E1_8 r t) (e1_9 : E1_9 r t) (e3_0 : E3_0 r t) (e3_1 : E3_1 r t)
    (e3_2 : E3_2 r t) (e3_3 : E3_3 r t) (e3_5 : E3_5 r t) (e3_6 : E3_6 r t) (e3_7 : E3_7 r t)
    (e3_9 : E3_9 r t) (e4_1 : E4_1 r t) (e5_0 : E5_0 r t) (e5_1 : E5_1 r t) (e5_2 : E5_2 r t)
    (e5_3 : E5_3 r t) (e5_6 : E5_6 r t) (e5_7 : E5_7 r t) (e5_9 : E5_9 r t) (e6_0 : E6_0 r t)
    (e6_3 : E6_3 r t) (e6_4 : E6_4 r t) (e6_5 : E6_5 r t) (e6_6 : E6_6 r t) (e6_7 : E6_7 r t)
    (e6_8 : E6_8 r t) (e6_9 : E6_9 r t) (e7_1 : E7_1 r t) (e7_2 : E7_2 r t) (e7_3 : E7_3 r t)
    (e7_6 : E7_6 r t) (e7_7 : E7_7 r t) (e7_9 : E7_9 r t) (e13_0 : E13_0 r t) (e13_1 : E13_1 r t)
    :
    (t 0 3 6 = 0) ∧ (t 1 3 6 = 0) ∧ (t 2 3 6 = 0) ∧ (t 3 4 6 = 0) ∧ (t 3 5 6 = 0) ∧ (t 3 6 7 = 0) ∧
    (t 3 6 8 = 0) ∧ (t 3 6 9 = 0) ∧ (t 0 4 8 = 0) ∧ (t 1 4 8 = 0) ∧ (t 2 4 8 = 0) ∧ (t 3 4 8 = 0) ∧
    (t 4 5 8 = 0) ∧ (t 4 6 8 = 0) ∧ (t 4 7 8 = 0) ∧ (t 4 8 9 = 0) ∧ (t 1 3 9 = 0) ∧ (t 0 4 5 = 0) ∧
    (t 1 4 5 = 0) ∧ (t 2 4 5 = 0) ∧ (t 3 4 5 = 0) ∧ (t 4 5 6 = 0) ∧ (t 4 5 7 = 0) ∧ (t 4 5 9 = 0) ∧
    (t 0 1 2 = 0) ∧ (t 1 2 3 = 0) ∧ (t 1 2 4 = 0) ∧ (t 1 2 5 = 0) ∧ (t 1 2 6 = 0) ∧ (t 1 2 7 = 0) ∧
    (t 1 2 8 = 0) ∧ (t 1 2 9 = 0) ∧ (t 0 1 4 = 0) ∧ (t 0 2 4 = 0) ∧ (t 0 3 4 = 0) ∧ (t 0 4 6 = 0) ∧
    (t 0 4 7 = 0) ∧ (t 0 4 9 = 0) ∧ (t 0 5 6 = 0) ∧ (t 1 5 6 = 0) := by
  unfold E1_0 at e1_0 ; unfold E1_1 at e1_1 ; unfold E1_2 at e1_2 ; unfold E1_4 at e1_4 ;
  unfold E1_5 at e1_5 ; unfold E1_7 at e1_7 ; unfold E1_8 at e1_8 ; unfold E1_9 at e1_9 ;
  unfold E3_0 at e3_0 ; unfold E3_1 at e3_1 ; unfold E3_2 at e3_2 ; unfold E3_3 at e3_3 ;
  unfold E3_5 at e3_5 ; unfold E3_6 at e3_6 ; unfold E3_7 at e3_7 ; unfold E3_9 at e3_9 ;
  unfold E4_1 at e4_1 ; unfold E5_0 at e5_0 ; unfold E5_1 at e5_1 ; unfold E5_2 at e5_2 ;
  unfold E5_3 at e5_3 ; unfold E5_6 at e5_6 ; unfold E5_7 at e5_7 ; unfold E5_9 at e5_9 ;
  unfold E6_0 at e6_0 ; unfold E6_3 at e6_3 ; unfold E6_4 at e6_4 ; unfold E6_5 at e6_5 ;
  unfold E6_6 at e6_6 ; unfold E6_7 at e6_7 ; unfold E6_8 at e6_8 ; unfold E6_9 at e6_9 ;
  unfold E7_1 at e7_1 ; unfold E7_2 at e7_2 ; unfold E7_3 at e7_3 ; unfold E7_6 at e7_6 ;
  unfold E7_7 at e7_7 ; unfold E7_9 at e7_9 ; unfold E13_0 at e13_0 ; unfold E13_1 at e13_1
  have z036 : t 0 3 6 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * e1_0)
  have z136 : t 1 3 6 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * e1_1)
  have z236 : t 2 3 6 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * e1_2)
  have z346 : t 3 4 6 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * e1_4)
  have z356 : t 3 5 6 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * e1_5)
  have z367 : t 3 6 7 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * e1_7)
  have z368 : t 3 6 8 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * e1_8)
  have z369 : t 3 6 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * e1_9)
  have z048 : t 0 4 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e3_0)
  have z148 : t 1 4 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e3_1)
  have z248 : t 2 4 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e3_2)
  have z348 : t 3 4 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e3_3)
  have z458 : t 4 5 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e3_5)
  have z468 : t 4 6 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e3_6)
  have z478 : t 4 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e3_7)
  have z489 : t 4 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e3_9)
  have z139 : t 1 3 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e4_1)
  have z045 : t 0 4 5 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e5_0)
  have z145 : t 1 4 5 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e5_1)
  have z245 : t 2 4 5 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e5_2)
  have z345 : t 3 4 5 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e5_3)
  have z456 : t 4 5 6 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e5_6)
  have z457 : t 4 5 7 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e5_7)
  have z459 : t 4 5 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e5_9)
  have z012 : t 0 1 2 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e6_0)
  have z123 : t 1 2 3 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e6_3)
  have z124 : t 1 2 4 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e6_4)
  have z125 : t 1 2 5 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e6_5)
  have z126 : t 1 2 6 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e6_6)
  have z127 : t 1 2 7 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e6_7)
  have z128 : t 1 2 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e6_8)
  have z129 : t 1 2 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e6_9)
  have z014 : t 0 1 4 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination (-1) * e7_1)
  have z024 : t 0 2 4 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination (-1) * e7_2)
  have z034 : t 0 3 4 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination (-1) * e7_3)
  have z046 : t 0 4 6 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination (-1) * e7_6)
  have z047 : t 0 4 7 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination (-1) * e7_7)
  have z049 : t 0 4 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination (-1) * e7_9)
  have z056 : t 0 5 6 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e13_0)
  have z156 : t 1 5 6 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e13_1)
  exact ⟨z036, z136, z236, z346, z356, z367, z368, z369, z048, z148, z248, z348, z458, z468, z478, z489, z139, z045, z145, z245, z345, z456, z457, z459, z012, z123, z124, z125, z126, z127, z128, z129, z014, z024, z034, z046, z047, z049, z056, z156⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem core1 {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (r : A) (h0 : r ≠ 0) (h1 : r - 1 ≠ 0)
    (h2 : r + 1 ≠ 0) (t : Fin 10 → Fin 10 → Fin 10 → A)
    (e13_2 : E13_2 r t) (e13_7 : E13_7 r t) (e13_8 : E13_8 r t) (e13_9 : E13_9 r t) (e31_1 : E31_1 r t)
    (e31_2 : E31_2 r t) (e31_3 : E31_3 r t) (e31_6 : E31_6 r t) (e31_9 : E31_9 r t) (e34_0 : E34_0 r t)
    (e34_2 : E34_2 r t) (e34_4 : E34_4 r t) (e34_5 : E34_5 r t) (e34_7 : E34_7 r t) (e34_8 : E34_8 r t)
    (e4_6 : E4_6 r t) (z136 : t 1 3 6 = 0) (z369 : t 3 6 9 = 0) (e8_5 : E8_5 r t) (z156 : t 1 5 6 = 0)
    (z356 : t 3 5 6 = 0) (e4_5 : E4_5 r t) (e14_5 : E14_5 r t) (e14_2 : E14_2 r t) (e23_3 : E23_3 r t)
    (z367 : t 3 6 7 = 0) (e32_0 : E32_0 r t) (z014 : t 0 1 4 = 0) (z048 : t 0 4 8 = 0)
    (e32_5 : E32_5 r t) (z145 : t 1 4 5 = 0) (z458 : t 4 5 8 = 0) (e32_7 : E32_7 r t)
    (z478 : t 4 7 8 = 0) (e14_4 : E14_4 r t) (z245 : t 2 4 5 = 0) (z456 : t 4 5 6 = 0)
    (z457 : t 4 5 7 = 0) (e28_1 : E28_1 r t) (e4_0 : E4_0 r t) (z012 : t 0 1 2 = 0) (z123 : t 1 2 3 = 0)
    (z124 : t 1 2 4 = 0) (z125 : t 1 2 5 = 0) (z126 : t 1 2 6 = 0) (z127 : t 1 2 7 = 0)
    (z128 : t 1 2 8 = 0) (z129 : t 1 2 9 = 0) (z139 : t 1 3 9 = 0) (z148 : t 1 4 8 = 0)
    (e17_1 : E17_1 r t) (e26_1 : E26_1 r t) (e18_7 : E18_7 r t) (e4_7 : E4_7 r t) (z047 : t 0 4 7 = 0)
    (e27_7 : E27_7 r t) (e17_4 : E17_4 r t) (e32_9 : E32_9 r t) (z024 : t 0 2 4 = 0)
    (z034 : t 0 3 4 = 0) (z045 : t 0 4 5 = 0) (z046 : t 0 4 6 = 0) (z049 : t 0 4 9 = 0)
    (z248 : t 2 4 8 = 0) (z345 : t 3 4 5 = 0) (z346 : t 3 4 6 = 0) (z348 : t 3 4 8 = 0)
    (z459 : t 4 5 9 = 0) (z468 : t 4 6 8 = 0) (z489 : t 4 8 9 = 0) (e25_4 : E25_4 r t)
    (e18_4 : E18_4 r t) (e4_4 : E4_4 r t)
    :
    (t 2 5 6 = 0) ∧ (t 5 6 7 = 0) ∧ (t 5 6 8 = 0) ∧ (t 5 6 9 = 0) ∧ (t 1 4 7 = 0) ∧ (t 2 4 7 = 0) ∧
    (t 3 4 7 = 0) ∧ (t 4 6 7 = 0) ∧ (t 4 7 9 = 0) ∧ (t 0 3 9 = 0) ∧ (t 2 3 9 = 0) ∧ (t 3 4 9 = 0) ∧
    (t 3 5 9 = 0) ∧ (t 3 7 9 = 0) ∧ (t 3 8 9 = 0) ∧ (t 1 6 9 = 0) ∧ (t 1 3 5 = 0) ∧ (t 1 5 9 = 0) ∧
    (t 2 5 7 = 0) ∧ (t 2 6 7 = 0) ∧ (t 3 5 7 = 0) ∧ (t 0 1 8 = 0) ∧ (t 1 5 8 = 0) ∧ (t 1 7 8 = 0) ∧
    (t 2 4 6 = 0) ∧
    ((-r + 1) * t 0 1 7 + (-r + 1) * t 0 2 7 + (-r + 1) * t 0 3 7 + (-r + 1) * t 0 5 7 + (-r*r + 1) * t 0 6 7 + (-r*r + 1) * t 0 7 8 + t 0 7 9 + (r*r - r) * t 1 3 7 + (r*r - 2*r + 1) * t 1 5 7 + (r*r*r - r*r - r + 1) * t 1 6 7 + (r*r - 2*r + 1) * t 2 3 7 + (r*r*r - r*r - r + 1) * t 2 7 8 + (-r + 1) * t 2 7 9 + (r*r*r - r*r - r + 1) * t 3 7 8 + (r*r*r - r*r - r + 1) * t 5 7 8 + (-r + 1) * t 5 7 9 + (r*r*r*r - 2*r*r + 1) * t 6 7 8 + (-r*r + 1) * t 6 7 9 + (-r*r + 1) * t 7 8 9 = 0) ∧
    ((-r + 1) * t 0 1 7 + (-r + 1) * t 0 2 7 + (-r + 1) * t 0 3 7 + (-r + 1) * t 0 5 7 + (-r*r + 1) * t 0 6 7 + t 0 7 8 + t 0 7 9 + (r*r - r) * t 1 3 7 + (r*r - 2*r + 1) * t 1 5 7 + (r*r*r - r*r - r + 1) * t 1 6 7 + (r*r - 2*r + 1) * t 2 3 7 + (-r + 1) * t 2 7 8 + (-r + 1) * t 2 7 9 + (-r + 1) * t 3 7 8 + (-r + 1) * t 5 7 8 + (-r + 1) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + (-r*r + 1) * t 6 7 9 + t 7 8 9 = 0) ∧
    ((r - 1) * t 1 3 4 + (r*r - 1) * t 1 4 6 + t 1 8 9 + (r - 1) * t 2 3 4 + (-1) * t 2 4 9 + (r*r - 1) * t 4 6 9 = 0) ∧
    ((-r) * t 0 1 3 + (-r + 1) * t 0 1 5 + (-r*r + 1) * t 0 1 6 + (-r*r + 1) * t 0 1 7 + (-r + 1) * t 1 3 4 + (-r*r - r) * t 1 3 7 + (-r*r + 1) * t 1 3 8 + (-r*r + 1) * t 1 4 6 + (-r*r + 1) * t 1 5 7 + (-r*r*r - r*r + r + 1) * t 1 6 7 + (-r*r*r - r*r + r + 1) * t 1 6 8 + r * t 1 8 9 = 0) ∧
    ((-1) * t 1 3 4 + (-1) * t 1 4 6 + t 1 8 9 + (-1) * t 2 3 4 + (-1) * t 2 4 9 + (-1) * t 4 6 9 = 0) ∧
    (r * t 0 1 3 + (r - 1) * t 0 1 5 + (r*r - 1) * t 0 1 6 + (-1) * t 0 1 7 + (-r*r + 2*r - 1) * t 1 3 4 + r * t 1 3 7 + (r - 1) * t 1 3 8 + (-r*r*r + r*r + r - 1) * t 1 4 6 + (r - 1) * t 1 5 7 + (r*r - 1) * t 1 6 7 + (r*r - 1) * t 1 6 8 + (-r) * t 1 8 9 = 0) ∧
    ((-r + 1) * t 1 3 4 + (-r*r + 1) * t 1 4 6 + (-1) * t 1 8 9 + (-r + 1) * t 2 3 4 + t 2 4 9 + (r + 1) * t 4 6 9 = 0) ∧
    (r * t 0 1 3 + (r - 1) * t 0 1 5 + (r*r - 1) * t 0 1 6 + (r*r - 1) * t 0 1 7 + (-r*r + 2*r - 1) * t 1 3 4 + (-r*r*r + r) * t 1 3 7 + (r - 1) * t 1 3 8 + (-r*r*r + r*r + r - 1) * t 1 4 6 + (-r*r*r + r*r + r - 1) * t 1 5 7 + (-r*r*r*r + 2*r*r - 1) * t 1 6 7 + (r*r - 1) * t 1 6 8 + (-r) * t 1 8 9 = 0) ∧
    ((-1) * t 1 3 4 + t 1 8 9 = 0) := by
  unfold E13_2 at e13_2 ; unfold E13_7 at e13_7 ; unfold E13_8 at e13_8 ; unfold E13_9 at e13_9 ;
  unfold E31_1 at e31_1 ; unfold E31_2 at e31_2 ; unfold E31_3 at e31_3 ; unfold E31_6 at e31_6 ;
  unfold E31_9 at e31_9 ; unfold E34_0 at e34_0 ; unfold E34_2 at e34_2 ; unfold E34_4 at e34_4 ;
  unfold E34_5 at e34_5 ; unfold E34_7 at e34_7 ; unfold E34_8 at e34_8 ; unfold E4_6 at e4_6 ;
  unfold E8_5 at e8_5 ; unfold E4_5 at e4_5 ; unfold E14_5 at e14_5 ; unfold E14_2 at e14_2 ;
  unfold E23_3 at e23_3 ; unfold E32_0 at e32_0 ; unfold E32_5 at e32_5 ; unfold E32_7 at e32_7 ;
  unfold E14_4 at e14_4 ; unfold E28_1 at e28_1 ; unfold E4_0 at e4_0 ; unfold E17_1 at e17_1 ;
  unfold E26_1 at e26_1 ; unfold E18_7 at e18_7 ; unfold E4_7 at e4_7 ; unfold E27_7 at e27_7 ;
  unfold E17_4 at e17_4 ; unfold E32_9 at e32_9 ; unfold E25_4 at e25_4 ; unfold E18_4 at e18_4 ;
  unfold E4_4 at e4_4
  have z256 : t 2 5 6 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e13_2)
  have z567 : t 5 6 7 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e13_7)
  have z568 : t 5 6 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e13_8)
  have z569 : t 5 6 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e13_9)
  have z147 : t 1 4 7 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * e31_1)
  have z247 : t 2 4 7 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * e31_2)
  have z347 : t 3 4 7 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * e31_3)
  have z467 : t 4 6 7 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * e31_6)
  have z479 : t 4 7 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * e31_9)
  have z039 : t 0 3 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e34_0)
  have z239 : t 2 3 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e34_2)
  have z349 : t 3 4 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e34_4)
  have z359 : t 3 5 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e34_5)
  have z379 : t 3 7 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e34_7)
  have z389 : t 3 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e34_8)
  have z169 : t 1 6 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e4_6 + (-1) * z136 + (-1) * z369)
  have z135 : t 1 3 5 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e8_5 + (-r) * z156 + (-r) * z356)
  have z159 : t 1 5 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e4_5 + (-1) * z135 + (-1) * z359)
  have z257 : t 2 5 7 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e14_5 + (-1) * z256 + (-1) * z567)
  have z267 : t 2 6 7 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e14_2 + (-1) * z256 + (-1) * z257)
  have z357 : t 3 5 7 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e23_3 + (-1) * z356 + (-1) * z367)
  have z018 : t 0 1 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * e32_0 + (-1) * z014 + 1 * z048)
  have z158 : t 1 5 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * e32_5 + (-1) * z145 + 1 * z458)
  have z178 : t 1 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * e32_7 + (-1) * z147 + 1 * z478)
  have z246 : t 2 4 6 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e14_4 + (-1) * z245 + (-1) * z247 + (-1) * z456 + (-1) * z457 + (-1) * z467)
  have d1 : r * t 0 1 3 + (r - 1) * t 0 1 5 + (r*r - 1) * t 0 1 6 + (r*r - 1) * t 0 1 7 + (r - 1) * t 1 3 4 + (r*r - 1) * t 1 3 7 + (r*r - 1) * t 1 3 8 + (r*r - 1) * t 1 4 6 + (-1) * t 1 4 9 + (r*r - 1) * t 1 5 7 + (r*r*r + r*r - r - 1) * t 1 6 7 + (r*r*r + r*r - r - 1) * t 1 6 8 + (-r - 1) * t 1 7 9 + (-r - 1) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 1 0 (by norm_num) (by linear_combination 1 * e28_1 + (r - 1) * e4_0 + (-r*r + 2*r - 1) * z012 + (-r*r + 2*r - 1) * z014 + (-r*r*r + r*r + r - 1) * z018 + (-r*r + 2*r - 1) * z123 + (-r*r + 2*r - 1) * z124 + (-r*r + 2*r - 1) * z125 + (-r*r*r + r*r + r - 1) * z126 + (-r*r*r + r*r + r - 1) * z127 + (-r*r*r + r*r + r - 1) * z128 + (r - 1) * z129 + (-r*r + 2*r - 1) * z135 + (-r*r*r + r*r + r - 1) * z136 + (r - 1) * z139 + (-r*r + 2*r - 1) * z145 + (-r*r*r + r*r + r - 1) * z147 + (-r*r*r + r*r + r - 1) * z148 + (-r*r*r + r*r + r - 1) * z156 + (-r*r*r + r*r + r - 1) * z158 + (r - 1) * z159 + (r*r - 1) * z169 + (-r*r*r*r + 2*r*r - 1) * z178 + (-r + 1) * z039)
  have d2 : (-r) * t 0 1 3 + (-r + 1) * t 0 1 5 + (-r*r + 1) * t 0 1 6 + (-r*r + 1) * t 0 1 7 + (r*r - 2*r + 1) * t 1 3 4 + (r*r*r - r*r - r + 1) * t 1 3 7 + (-r + 1) * t 1 3 8 + (r*r*r - r*r - r + 1) * t 1 4 6 + (-r + 1) * t 1 4 9 + (r*r*r - r*r - r + 1) * t 1 5 7 + (r*r*r*r - 2*r*r + 1) * t 1 6 7 + (-r*r + 1) * t 1 6 8 + (-r*r + 1) * t 1 7 9 + t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e17_1 + (-1) * e4_0 + (-1) * z012 + (r - 1) * z014 + (-1) * z018 + (r - 1) * z123 + (r - 1) * z124 + (r - 1) * z125 + (r*r - 1) * z126 + (r*r - 1) * z127 + (-1) * z128 + (-1) * z129 + (-r*r + 2*r - 1) * z135 + (-r*r*r + r*r + r - 1) * z136 + (r - 1) * z139 + (-r*r + 2*r - 1) * z145 + (-r*r*r + r*r + r - 1) * z147 + (r - 1) * z148 + (-r*r*r + r*r + r - 1) * z156 + (r - 1) * z158 + (r - 1) * z159 + (r*r - 1) * z169 + (r*r - 1) * z178 + 1 * z039)
  have d3 : (-r) * t 0 1 3 + (-r + 1) * t 0 1 5 + (-r*r + 1) * t 0 1 6 + t 0 1 7 + (r*r - 2*r + 1) * t 1 3 4 + (-r + 1) * t 1 3 7 + (-r + 1) * t 1 3 8 + (r*r*r - r*r - r + 1) * t 1 4 6 + (-r + 1) * t 1 4 9 + (-r + 1) * t 1 5 7 + (-r*r + 1) * t 1 6 7 + (-r*r + 1) * t 1 6 8 + t 1 7 9 + t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e26_1 + (-1) * e4_0 + (-1) * z012 + (r - 1) * z014 + (-1) * z018 + (r - 1) * z123 + (r - 1) * z124 + (r - 1) * z125 + (r*r - 1) * z126 + (-1) * z127 + (-1) * z128 + (-1) * z129 + (-r*r + 2*r - 1) * z135 + (-r*r*r + r*r + r - 1) * z136 + (r - 1) * z139 + (-r*r + 2*r - 1) * z145 + (r - 1) * z147 + (r - 1) * z148 + (-r*r*r + r*r + r - 1) * z156 + (r - 1) * z158 + (r - 1) * z159 + (r*r - 1) * z169 + (-1) * z178 + 1 * z039)
  have d4 : (-r + 1) * t 0 1 7 + (-r + 1) * t 0 2 7 + (-r + 1) * t 0 3 7 + (-r + 1) * t 0 5 7 + (-r*r + 1) * t 0 6 7 + (-r*r + 1) * t 0 7 8 + t 0 7 9 + (r*r - r) * t 1 3 7 + (r*r - 2*r + 1) * t 1 5 7 + (r*r*r - r*r - r + 1) * t 1 6 7 + (r*r - 2*r + 1) * t 2 3 7 + (r*r*r - r*r - r + 1) * t 2 7 8 + (-r + 1) * t 2 7 9 + (r*r*r - r*r - r + 1) * t 3 7 8 + (r*r*r - r*r - r + 1) * t 5 7 8 + (-r + 1) * t 5 7 9 + (r*r*r*r - 2*r*r + 1) * t 6 7 8 + (-r*r + 1) * t 6 7 9 + (-r*r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e18_7 + (r - 1) * e4_7 + (r*r + r - 1) * z047 + (-r*r + 2*r - 1) * z127 + (-r*r*r + 2*r - 1) * z147 + (-r*r*r + r*r + r - 1) * z178 + (-r*r*r + 2*r - 1) * z247 + (-r*r + 2*r - 1) * z257 + (-r*r*r + r*r + r - 1) * z267 + (-r*r*r + 2*r - 1) * z347 + (-r*r + 2*r - 1) * z357 + (-r*r*r + r*r + r - 1) * z367 + (-r*r*r + 2*r - 1) * z457 + (-r*r*r*r - r*r*r + 2*r*r + r - 1) * z467 + (-r*r*r*r - r*r*r + 2*r*r + r - 1) * z478 + (r*r + r - 1) * z479 + (-r*r*r + r*r + r - 1) * z567)
  have d5 : (-r + 1) * t 0 1 7 + (-r + 1) * t 0 2 7 + (-r + 1) * t 0 3 7 + (-r + 1) * t 0 5 7 + (-r*r + 1) * t 0 6 7 + t 0 7 8 + t 0 7 9 + (r*r - r) * t 1 3 7 + (r*r - 2*r + 1) * t 1 5 7 + (r*r*r - r*r - r + 1) * t 1 6 7 + (r*r - 2*r + 1) * t 2 3 7 + (-r + 1) * t 2 7 8 + (-r + 1) * t 2 7 9 + (-r + 1) * t 3 7 8 + (-r + 1) * t 5 7 8 + (-r + 1) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + (-r*r + 1) * t 6 7 9 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e27_7 + (r - 1) * e4_7 + (r - 1) * z047 + (-r*r + 2*r - 1) * z127 + (-r*r + 2*r - 1) * z147 + (r - 1) * z178 + (-r*r + 2*r - 1) * z247 + (-r*r + 2*r - 1) * z257 + (-r*r*r + r*r + r - 1) * z267 + (-r*r + 2*r - 1) * z347 + (-r*r + 2*r - 1) * z357 + (-r*r*r + r*r + r - 1) * z367 + (-r*r + 2*r - 1) * z457 + (-r*r*r + r*r + r - 1) * z467 + (r - 1) * z478 + (r - 1) * z479 + (-r*r*r + r*r + r - 1) * z567)
  have d6 : r * t 0 1 3 + (r - 1) * t 0 1 5 + (r*r - 1) * t 0 1 6 + (r*r - 1) * t 0 1 7 + (r - 1) * t 1 3 4 + (r*r + r) * t 1 3 7 + (r*r - 1) * t 1 3 8 + (r*r - 1) * t 1 4 6 + (-1) * t 1 4 9 + (r*r - 1) * t 1 5 7 + (r*r*r + r*r - r - 1) * t 1 6 7 + (r*r*r + r*r - r - 1) * t 1 6 8 + (-r - 1) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d1 + (r + 1) * e4_7 + (-r - 1) * z379)
  have d7 : (-r) * t 0 1 3 + (-r + 1) * t 0 1 5 + (-r*r + 1) * t 0 1 6 + t 0 1 7 + (r*r - 2*r + 1) * t 1 3 4 + (-r) * t 1 3 7 + (-r + 1) * t 1 3 8 + (r*r*r - r*r - r + 1) * t 1 4 6 + (-r + 1) * t 1 4 9 + (-r + 1) * t 1 5 7 + (-r*r + 1) * t 1 6 7 + (-r*r + 1) * t 1 6 8 + t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d3 + (-1) * e4_7 + 1 * z379)
  have d8 : (-r) * t 0 1 3 + (-r + 1) * t 0 1 5 + (-r*r + 1) * t 0 1 6 + (-r*r + 1) * t 0 1 7 + (r*r - 2*r + 1) * t 1 3 4 + (r*r*r - r) * t 1 3 7 + (-r + 1) * t 1 3 8 + (r*r*r - r*r - r + 1) * t 1 4 6 + (-r + 1) * t 1 4 9 + (r*r*r - r*r - r + 1) * t 1 5 7 + (r*r*r*r - 2*r*r + 1) * t 1 6 7 + (-r*r + 1) * t 1 6 8 + t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d2 + (r*r - 1) * e4_7 + (-r*r + 1) * z379)
  have d9 : (r - 1) * t 1 3 4 + (r*r - 1) * t 1 4 6 + t 1 8 9 + (r - 1) * t 2 3 4 + (-1) * t 2 4 9 + (r*r - 1) * t 4 6 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * e17_4 + (-1) * e32_9 + 1 * z014 + 1 * z024 + (-r + 1) * z034 + (-r + 1) * z045 + (-r*r + 1) * z046 + (-r*r + 1) * z047 + 1 * z048 + 1 * z049 + 1 * z124 + (-r + 1) * z145 + (-r*r + 1) * z147 + 1 * z148 + (-r + 1) * z245 + (-r*r + 1) * z246 + (-r*r + 1) * z247 + 1 * z248 + (r*r - 2*r + 1) * z345 + (r*r*r - r*r - r + 1) * z346 + (r*r*r - r*r - r + 1) * z347 + (-r + 1) * z348 + (-r + 1) * z349 + (r*r*r - r*r - r + 1) * z456 + (r*r*r - r*r - r + 1) * z457 + (-r + 1) * z458 + (-r + 1) * z459 + (r*r*r*r - 2*r*r + 1) * z467 + (-r*r + 1) * z468 + (-r*r + 1) * z478 + (-r*r + 1) * z479 + 2 * z489)
  have d10 : (-r) * t 0 1 3 + (-r + 1) * t 0 1 5 + (-r*r + 1) * t 0 1 6 + (-r*r + 1) * t 0 1 7 + (-r + 1) * t 1 3 4 + (-r*r - r) * t 1 3 7 + (-r*r + 1) * t 1 3 8 + (-r*r + 1) * t 1 4 6 + (-r*r + 1) * t 1 5 7 + (-r*r*r - r*r + r + 1) * t 1 6 7 + (-r*r*r - r*r + r + 1) * t 1 6 8 + r * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d6 + 1 * e32_9 + (-1) * z489)
  have d11 : (-1) * t 1 3 4 + (-1) * t 1 4 6 + t 1 8 9 + (-1) * t 2 3 4 + (-1) * t 2 4 9 + (-1) * t 4 6 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * e25_4 + (-1) * e32_9 + 1 * z014 + 1 * z024 + 1 * z034 + 1 * z045 + 1 * z046 + 1 * z047 + 1 * z048 + 1 * z049 + 1 * z124 + 1 * z145 + 1 * z147 + 1 * z148 + 1 * z245 + 1 * z246 + 1 * z247 + 1 * z248 + 1 * z345 + 1 * z346 + 1 * z347 + 1 * z348 + 1 * z349 + 1 * z456 + 1 * z457 + 1 * z458 + 1 * z459 + 1 * z467 + 1 * z468 + 1 * z478 + 1 * z479 + 2 * z489)
  have d12 : r * t 0 1 3 + (r - 1) * t 0 1 5 + (r*r - 1) * t 0 1 6 + (-1) * t 0 1 7 + (-r*r + 2*r - 1) * t 1 3 4 + r * t 1 3 7 + (r - 1) * t 1 3 8 + (-r*r*r + r*r + r - 1) * t 1 4 6 + (r - 1) * t 1 5 7 + (r*r - 1) * t 1 6 7 + (r*r - 1) * t 1 6 8 + (-r) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d7 + (r - 1) * e32_9 + (-r + 1) * z489)
  have d13 : (-r + 1) * t 1 3 4 + (-r*r + 1) * t 1 4 6 + (-1) * t 1 8 9 + (-r + 1) * t 2 3 4 + t 2 4 9 + (r + 1) * t 4 6 9 = 0 := cancel_good h0 h1 h2 1 0 1 0 (by norm_num) (by linear_combination (-1) * e18_4 + (r - 1) * e32_9 + (-r + 1) * z014 + (-r + 1) * z024 + (-r + 1) * z034 + (-r + 1) * z045 + (-r*r + 1) * z046 + (-r*r + 1) * z047 + (-r*r + 1) * z048 + 1 * z049 + (r*r - 2*r + 1) * z124 + (r*r - 2*r + 1) * z145 + (r*r*r - r*r - r + 1) * z147 + (r*r*r - r*r - r + 1) * z148 + (r*r - 2*r + 1) * z245 + (r*r*r - r*r - r + 1) * z246 + (r*r*r - r*r - r + 1) * z247 + (r*r*r - r*r - r + 1) * z248 + (r*r - 2*r + 1) * z345 + (r*r*r - r*r - r + 1) * z346 + (r*r*r - r*r - r + 1) * z347 + (r*r*r - r*r - r + 1) * z348 + (-r + 1) * z349 + (r*r*r - r*r - r + 1) * z456 + (r*r*r - r*r - r + 1) * z457 + (r*r*r - r*r - r + 1) * z458 + (-r + 1) * z459 + (r*r*r*r - 2*r*r + 1) * z467 + (r*r*r*r - 2*r*r + 1) * z468 + (r*r*r*r - 2*r*r + 1) * z478 + (-r*r + 1) * z479 + (-r*r - r + 2) * z489)
  have d14 : r * t 0 1 3 + (r - 1) * t 0 1 5 + (r*r - 1) * t 0 1 6 + (r*r - 1) * t 0 1 7 + (-r*r + 2*r - 1) * t 1 3 4 + (-r*r*r + r) * t 1 3 7 + (r - 1) * t 1 3 8 + (-r*r*r + r*r + r - 1) * t 1 4 6 + (-r*r*r + r*r + r - 1) * t 1 5 7 + (-r*r*r*r + 2*r*r - 1) * t 1 6 7 + (r*r - 1) * t 1 6 8 + (-r) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d8 + (r - 1) * e32_9 + (-r + 1) * z489)
  have d15 : (-1) * t 1 3 4 + t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * e4_4 + (-1) * e32_9 + 1 * z349 + 1 * z489)
  exact ⟨z256, z567, z568, z569, z147, z247, z347, z467, z479, z039, z239, z349, z359, z379, z389, z169, z135, z159, z257, z267, z357, z018, z158, z178, z246, d4, d5, d9, d10, d11, d12, d13, d14, d15⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem core2 {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (r : A) (h0 : r ≠ 0) (h1 : r - 1 ≠ 0)
    (h2 : r + 1 ≠ 0) (t : Fin 10 → Fin 10 → Fin 10 → A)
    (e27_3 : E27_3 r t) (e8_0 : E8_0 r t) (z034 : t 0 3 4 = 0) (z036 : t 0 3 6 = 0) (z039 : t 0 3 9 = 0)
    (z123 : t 1 2 3 = 0) (z135 : t 1 3 5 = 0) (z136 : t 1 3 6 = 0) (z139 : t 1 3 9 = 0)
    (z236 : t 2 3 6 = 0) (z239 : t 2 3 9 = 0) (z345 : t 3 4 5 = 0) (z346 : t 3 4 6 = 0)
    (z347 : t 3 4 7 = 0) (z348 : t 3 4 8 = 0) (z349 : t 3 4 9 = 0) (z356 : t 3 5 6 = 0)
    (z357 : t 3 5 7 = 0) (z359 : t 3 5 9 = 0) (z367 : t 3 6 7 = 0) (z368 : t 3 6 8 = 0)
    (z369 : t 3 6 9 = 0) (z379 : t 3 7 9 = 0) (z389 : t 3 8 9 = 0) (e26_3 : E26_3 r t)
    (d12 : r * t 0 1 3 + (r - 1) * t 0 1 5 + (r*r - 1) * t 0 1 6 + (-1) * t 0 1 7 + (-r*r + 2*r - 1) * t 1 3 4 + r * t 1 3 7 + (r - 1) * t 1 3 8 + (-r*r*r + r*r + r - 1) * t 1 4 6 + (r - 1) * t 1 5 7 + (r*r - 1) * t 1 6 7 + (r*r - 1) * t 1 6 8 + (-r) * t 1 8 9 = 0)
    (d10 : (-r) * t 0 1 3 + (-r + 1) * t 0 1 5 + (-r*r + 1) * t 0 1 6 + (-r*r + 1) * t 0 1 7 + (-r + 1) * t 1 3 4 + (-r*r - r) * t 1 3 7 + (-r*r + 1) * t 1 3 8 + (-r*r + 1) * t 1 4 6 + (-r*r + 1) * t 1 5 7 + (-r*r*r - r*r + r + 1) * t 1 6 7 + (-r*r*r - r*r + r + 1) * t 1 6 8 + r * t 1 8 9 = 0)
    (d14 : r * t 0 1 3 + (r - 1) * t 0 1 5 + (r*r - 1) * t 0 1 6 + (r*r - 1) * t 0 1 7 + (-r*r + 2*r - 1) * t 1 3 4 + (-r*r*r + r) * t 1 3 7 + (r - 1) * t 1 3 8 + (-r*r*r + r*r + r - 1) * t 1 4 6 + (-r*r*r + r*r + r - 1) * t 1 5 7 + (-r*r*r*r + 2*r*r - 1) * t 1 6 7 + (r*r - 1) * t 1 6 8 + (-r) * t 1 8 9 = 0)
    (e25_3 : E25_3 r t) (e29_3 : E29_3 r t) (e14_9 : E14_9 r t) (e23_9 : E23_9 r t) (e16_6 : E16_6 r t)
    (z046 : t 0 4 6 = 0) (z056 : t 0 5 6 = 0) (z126 : t 1 2 6 = 0) (z156 : t 1 5 6 = 0)
    (z169 : t 1 6 9 = 0) (z246 : t 2 4 6 = 0) (z256 : t 2 5 6 = 0) (z267 : t 2 6 7 = 0)
    (z456 : t 4 5 6 = 0) (z467 : t 4 6 7 = 0) (z468 : t 4 6 8 = 0) (z567 : t 5 6 7 = 0)
    (z568 : t 5 6 8 = 0) (e27_6 : E27_6 r t) (z569 : t 5 6 9 = 0) (e18_6 : E18_6 r t)
    (e28_6 : E28_6 r t)
    (d4 : (-r + 1) * t 0 1 7 + (-r + 1) * t 0 2 7 + (-r + 1) * t 0 3 7 + (-r + 1) * t 0 5 7 + (-r*r + 1) * t 0 6 7 + (-r*r + 1) * t 0 7 8 + t 0 7 9 + (r*r - r) * t 1 3 7 + (r*r - 2*r + 1) * t 1 5 7 + (r*r*r - r*r - r + 1) * t 1 6 7 + (r*r - 2*r + 1) * t 2 3 7 + (r*r*r - r*r - r + 1) * t 2 7 8 + (-r + 1) * t 2 7 9 + (r*r*r - r*r - r + 1) * t 3 7 8 + (r*r*r - r*r - r + 1) * t 5 7 8 + (-r + 1) * t 5 7 9 + (r*r*r*r - 2*r*r + 1) * t 6 7 8 + (-r*r + 1) * t 6 7 9 + (-r*r + 1) * t 7 8 9 = 0)
    (d5 : (-r + 1) * t 0 1 7 + (-r + 1) * t 0 2 7 + (-r + 1) * t 0 3 7 + (-r + 1) * t 0 5 7 + (-r*r + 1) * t 0 6 7 + t 0 7 8 + t 0 7 9 + (r*r - r) * t 1 3 7 + (r*r - 2*r + 1) * t 1 5 7 + (r*r*r - r*r - r + 1) * t 1 6 7 + (r*r - 2*r + 1) * t 2 3 7 + (-r + 1) * t 2 7 8 + (-r + 1) * t 2 7 9 + (-r + 1) * t 3 7 8 + (-r + 1) * t 5 7 8 + (-r + 1) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + (-r*r + 1) * t 6 7 9 + t 7 8 9 = 0)
    (e24_9 : E24_9 r t) (z459 : t 4 5 9 = 0) (z479 : t 4 7 9 = 0) (z489 : t 4 8 9 = 0)
    (e14_3 : E14_3 r t) (e15_3 : E15_3 r t) (e24_3 : E24_3 r t) (e8_7 : E8_7 r t) (e24_0 : E24_0 r t)
    (e23_0 : E23_0 r t) (z024 : t 0 2 4 = 0) (z045 : t 0 4 5 = 0) (z047 : t 0 4 7 = 0)
    (z048 : t 0 4 8 = 0) (e15_6 : E15_6 r t)
    :
    (t 2 5 9 + t 2 6 9 + t 2 7 9 = 0) ∧
    ((r - 1) * t 0 1 6 + (r - 1) * t 0 2 6 + (r*r - 1) * t 0 6 7 + (r*r - 1) * t 0 6 8 + (-1) * t 0 6 9 + (r - 1) * t 1 4 6 + (r*r - 1) * t 1 6 7 + (r*r - 1) * t 1 6 8 + (r*r - 1) * t 2 6 8 + (-1) * t 2 6 9 + (-1) * t 4 6 9 + (r + 1) * t 5 7 9 + (r*r*r + r*r - r - 1) * t 6 7 8 + (-r - 1) * t 6 8 9 = 0) ∧
    (t 2 4 9 + t 2 8 9 + t 4 6 9 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0) ∧
    (t 0 2 3 + t 0 3 5 + t 0 3 7 + t 0 3 8 + t 2 3 4 + t 2 3 8 + t 3 5 8 + t 3 7 8 = 0) ∧
    (t 2 3 4 + t 2 3 8 + t 3 5 8 + t 3 7 8 = 0) ∧
    ((r*r - r) * t 0 1 6 + (-r + 1) * t 0 2 3 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 3 7 + t 0 3 8 + (r*r - 2*r + 1) * t 1 3 4 + (-r + 1) * t 1 3 8 + (-r*r*r*r + r*r*r + r*r - r) * t 1 6 7 + (r*r - 2*r + 1) * t 2 3 4 + (-r*r*r + 2*r*r - r) * t 2 3 5 + (-r + 1) * t 2 3 8 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 = 0) ∧
    ((r - 1) * t 0 1 5 + (-1) * t 0 1 6 + (r*r - 1) * t 0 1 7 + (-r*r + 2*r - 1) * t 1 3 4 + (r - 1) * t 1 3 8 + (-r*r*r + r*r + r - 1) * t 1 4 6 + (-r*r*r + r*r + r - 1) * t 1 5 7 + (r*r - 1) * t 1 6 7 + (r*r - 1) * t 1 6 8 + (-r) * t 1 8 9 = 0) ∧
    ((-r + 1) * t 0 1 5 + t 0 1 6 + (-r*r + 1) * t 0 1 7 + (-r + 1) * t 1 3 4 + (-r*r + 1) * t 1 3 8 + (-r*r + 1) * t 1 4 6 + (-r*r + 1) * t 1 5 7 + (r + 1) * t 1 6 7 + (-r*r*r - r*r + r + 1) * t 1 6 8 + r * t 1 8 9 = 0) ∧
    ((r - 1) * t 0 1 5 + (-1) * t 0 1 6 + (-1) * t 0 1 7 + (-r*r + 2*r - 1) * t 1 3 4 + (r - 1) * t 1 3 8 + (-r*r*r + r*r + r - 1) * t 1 4 6 + (r - 1) * t 1 5 7 + (-1) * t 1 6 7 + (r*r - 1) * t 1 6 8 + (-r) * t 1 8 9 = 0) ∧
    ((-r + 1) * t 0 1 7 + (-r + 1) * t 0 2 7 + (-r + 1) * t 0 3 7 + (-r + 1) * t 0 5 7 + (-r*r + 1) * t 0 6 7 + (-r*r + 1) * t 0 7 8 + t 0 7 9 + (r*r - 2*r + 1) * t 1 5 7 + (-r + 1) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (r*r*r - r*r - r + 1) * t 2 7 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (r*r*r - r*r - r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (r*r*r*r - 2*r*r + 1) * t 6 7 8 + (-r*r + 1) * t 7 8 9 = 0) ∧
    ((-r) * t 0 1 6 + t 0 2 3 + t 0 3 5 + t 0 3 7 + t 0 3 8 + t 1 3 4 + t 1 3 8 + (-r) * t 1 6 7 + t 2 3 4 + t 2 3 8 + t 3 5 8 + t 3 7 8 = 0) ∧
    ((-r + 1) * t 0 1 7 + (-r + 1) * t 0 2 7 + (-r + 1) * t 0 3 7 + (-r + 1) * t 0 5 7 + (-r*r + 1) * t 0 6 7 + t 0 7 8 + t 0 7 9 + (r*r - 2*r + 1) * t 1 5 7 + (-r + 1) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (-r + 1) * t 2 7 8 + (-r + 1) * t 3 7 8 + (-r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + t 7 8 9 = 0) ∧
    ((-r) * t 0 1 6 + t 0 2 3 + (-r + 1) * t 0 3 5 + t 0 3 7 + t 0 3 8 + (-r + 1) * t 1 3 4 + t 1 3 8 + (-r) * t 1 6 7 + (-r + 1) * t 2 3 4 + (-r) * t 2 3 5 + t 2 3 8 + (-r + 1) * t 3 5 8 + t 3 7 8 = 0) ∧
    ((-r) * t 0 1 6 + t 0 2 3 + t 0 3 5 + (r + 1) * t 0 3 7 + (r + 1) * t 0 3 8 + t 1 3 4 + (r + 1) * t 1 3 8 + (-r*r - r) * t 1 6 7 + t 2 3 4 + (-r) * t 2 3 5 + (r + 1) * t 2 3 8 + (r + 1) * t 3 5 8 + (r*r + 2*r + 1) * t 3 7 8 = 0) ∧
    (t 0 2 5 + t 0 2 6 + t 0 2 7 + t 0 2 8 + t 0 5 8 + t 0 6 8 + t 0 7 8 = 0) ∧
    ((-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + (-r*r + 1) * t 0 6 8 + t 0 6 9 + (r*r*r - 2*r + 1) * t 1 4 6 + (r*r*r - r*r - r + 1) * t 1 6 7 + (r*r*r - r*r - r + 1) * t 1 6 8 + (r*r*r - r*r - r + 1) * t 2 6 8 + (-r + 1) * t 2 6 9 + (-r*r - r + 1) * t 4 6 9 + (r*r - 1) * t 5 7 9 + (r*r*r*r - 2*r*r + 1) * t 6 7 8 + (-r*r + 1) * t 6 8 9 = 0) ∧
    (t 0 2 6 + (-1) * t 0 5 7 + t 0 6 8 + t 2 6 8 + t 6 7 8 = 0) ∧
    (t 0 1 6 + t 0 2 6 + (-1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + t 1 4 6 + t 1 6 7 + t 1 6 8 + t 2 6 8 + t 2 6 9 + t 4 6 9 + (-1) * t 5 7 9 + t 6 7 8 + t 6 8 9 = 0) ∧
    ((-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + (r*r - 2*r + 1) * t 1 4 6 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r + 1) * t 1 6 8 + (-r + 1) * t 2 6 8 + (-r + 1) * t 2 6 9 + (-r + 1) * t 4 6 9 + (r*r - 1) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + t 6 8 9 = 0) := by
  unfold E27_3 at e27_3 ; unfold E8_0 at e8_0 ; unfold E26_3 at e26_3 ; unfold E25_3 at e25_3 ;
  unfold E29_3 at e29_3 ; unfold E14_9 at e14_9 ; unfold E23_9 at e23_9 ; unfold E16_6 at e16_6 ;
  unfold E27_6 at e27_6 ; unfold E18_6 at e18_6 ; unfold E28_6 at e28_6 ; unfold E24_9 at e24_9 ;
  unfold E14_3 at e14_3 ; unfold E15_3 at e15_3 ; unfold E24_3 at e24_3 ; unfold E8_7 at e8_7 ;
  unfold E24_0 at e24_0 ; unfold E23_0 at e23_0 ; unfold E15_6 at e15_6
  have d16 : (r*r - r) * t 0 1 6 + (-r + 1) * t 0 2 3 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 3 7 + t 0 3 8 + (r*r - 2*r + 1) * t 1 3 4 + (r*r*r - r*r - r + 1) * t 1 3 7 + (-r + 1) * t 1 3 8 + (r*r - 2*r + 1) * t 2 3 4 + (r*r - 2*r + 1) * t 2 3 5 + (r*r*r - r*r - r + 1) * t 2 3 7 + (-r + 1) * t 2 3 8 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e27_3 + (r - 1) * e8_0 + (r - 1) * z034 + (r - 1) * z036 + (-1) * z039 + (-r*r + 2*r - 1) * z123 + (-r*r + 2*r - 1) * z135 + (-r*r*r + r*r + r - 1) * z136 + (r - 1) * z139 + (-r*r*r + r*r + r - 1) * z236 + (r - 1) * z239 + (-r*r + 2*r - 1) * z345 + (-r*r*r + r*r + r - 1) * z346 + (-r*r*r + r*r + r - 1) * z347 + (r - 1) * z348 + (r - 1) * z349 + (-r*r*r + r*r + r - 1) * z356 + (-r*r*r + r*r + r - 1) * z357 + (r - 1) * z359 + (-r*r*r*r + 2*r*r - 1) * z367 + (r*r - 1) * z368 + (r*r - 1) * z369 + (r*r - 1) * z379 + (-1) * z389)
  have d17 : (-r) * t 0 1 6 + t 0 2 3 + (-r + 1) * t 0 3 5 + t 0 3 7 + t 0 3 8 + (-r + 1) * t 1 3 4 + t 1 3 7 + t 1 3 8 + (-r + 1) * t 2 3 4 + (-r + 1) * t 2 3 5 + t 2 3 7 + t 2 3 8 + (-r + 1) * t 3 5 8 + t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e26_3 + (-1) * e8_0 + (r - 1) * z034 + (r*r + r - 1) * z036 + (-1) * z039 + (-1) * z123 + (r - 1) * z135 + (r*r - 1) * z136 + (-1) * z139 + (r*r - 1) * z236 + (-1) * z239 + (-r*r + 2*r - 1) * z345 + (-r*r*r + r*r + r - 1) * z346 + (r - 1) * z347 + (r - 1) * z348 + (r - 1) * z349 + (-r*r*r + r*r + r - 1) * z356 + (r - 1) * z357 + (r - 1) * z359 + (r*r - 1) * z367 + (r*r - 1) * z368 + (r*r - 1) * z369 + (-1) * z379 + (-1) * z389)
  have d18 : (r - 1) * t 0 1 5 + (-1) * t 0 1 6 + (-1) * t 0 1 7 + (-r*r + 2*r - 1) * t 1 3 4 + r * t 1 3 7 + (r - 1) * t 1 3 8 + (-r*r*r + r*r + r - 1) * t 1 4 6 + (r - 1) * t 1 5 7 + (r*r - 1) * t 1 6 7 + (r*r - 1) * t 1 6 8 + (-r) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d12 + (-r) * e8_0 + r*r * z036)
  have d19 : (-r + 1) * t 0 1 5 + t 0 1 6 + (-r*r + 1) * t 0 1 7 + (-r + 1) * t 1 3 4 + (-r*r - r) * t 1 3 7 + (-r*r + 1) * t 1 3 8 + (-r*r + 1) * t 1 4 6 + (-r*r + 1) * t 1 5 7 + (-r*r*r - r*r + r + 1) * t 1 6 7 + (-r*r*r - r*r + r + 1) * t 1 6 8 + r * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d10 + r * e8_0 + (-r*r) * z036)
  have d20 : (r - 1) * t 0 1 5 + (-1) * t 0 1 6 + (r*r - 1) * t 0 1 7 + (-r*r + 2*r - 1) * t 1 3 4 + (-r*r*r + r) * t 1 3 7 + (r - 1) * t 1 3 8 + (-r*r*r + r*r + r - 1) * t 1 4 6 + (-r*r*r + r*r + r - 1) * t 1 5 7 + (-r*r*r*r + 2*r*r - 1) * t 1 6 7 + (r*r - 1) * t 1 6 8 + (-r) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d14 + (-r) * e8_0 + r*r * z036)
  have d21 : (-r) * t 0 1 6 + t 0 2 3 + t 0 3 5 + t 0 3 7 + t 0 3 8 + t 1 3 4 + t 1 3 7 + t 1 3 8 + t 2 3 4 + t 2 3 5 + t 2 3 7 + t 2 3 8 + t 3 5 8 + t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e25_3 + (-1) * e8_0 + (-1) * z034 + (r - 1) * z036 + (-1) * z039 + (-1) * z123 + (-1) * z135 + (-1) * z136 + (-1) * z139 + (-1) * z236 + (-1) * z239 + (-1) * z345 + (-1) * z346 + (-1) * z347 + (-1) * z348 + (-1) * z349 + (-1) * z356 + (-1) * z357 + (-1) * z359 + (-1) * z367 + (-1) * z368 + (-1) * z369 + (-1) * z379 + (-1) * z389)
  have d22 : (-r) * t 0 1 6 + t 0 2 3 + t 0 3 5 + (r + 1) * t 0 3 7 + (r + 1) * t 0 3 8 + t 1 3 4 + (r + 1) * t 1 3 7 + (r + 1) * t 1 3 8 + t 2 3 4 + t 2 3 5 + (r + 1) * t 2 3 7 + (r + 1) * t 2 3 8 + (r + 1) * t 3 5 8 + (r*r + 2*r + 1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 2 0 (by norm_num) (by linear_combination 1 * e29_3 + (-r*r + 2*r - 1) * e8_0 + (-r*r + 2*r - 1) * z034 + (r*r*r*r - r*r*r - r*r + 2*r - 1) * z036 + (-r*r*r + r*r + r - 1) * z039 + (-r*r + 2*r - 1) * z123 + (-r*r + 2*r - 1) * z135 + (r*r*r*r - 2*r*r*r + r*r + r - 1) * z136 + (-r*r*r + r*r + r - 1) * z139 + (r*r*r*r - 2*r*r*r + r*r + r - 1) * z236 + (-r*r*r + r*r + r - 1) * z239 + (-r*r + 2*r - 1) * z345 + (r*r*r*r - 2*r*r*r + r*r + r - 1) * z346 + (-r*r*r + r*r + r - 1) * z347 + (-r*r*r + r*r + r - 1) * z348 + (-r*r*r + r*r + r - 1) * z349 + (r*r*r*r - 2*r*r*r + r*r + r - 1) * z356 + (-r*r*r + r*r + r - 1) * z357 + (-r*r*r + r*r + r - 1) * z359 + (r*r*r*r*r - r*r*r*r - r*r*r + 2*r*r - 1) * z367 + (r*r*r*r*r - r*r*r*r - r*r*r + 2*r*r - 1) * z368 + (r*r*r*r*r - r*r*r*r - r*r*r + 2*r*r - 1) * z369 + (-r*r*r*r + 2*r*r - 1) * z379 + (-r*r*r*r + 2*r*r - 1) * z389)
  have d23 : t 2 5 9 + t 2 6 9 + t 2 7 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e14_9 + (-1) * e23_9)
  have d24 : t 0 1 6 + t 0 2 6 + t 0 6 7 + t 0 6 8 + t 0 6 9 + t 1 4 6 + t 1 6 7 + t 1 6 8 + t 2 6 8 + t 2 6 9 + t 4 6 9 + (-1) * t 5 7 9 + t 6 7 8 + t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e16_6 + (-1) * e23_9 + (r - 1) * z036 + (-1) * z046 + (-1) * z056 + (-1) * z126 + (r - 1) * z136 + (-1) * z156 + (-1) * z169 + (r - 1) * z236 + (-1) * z246 + (-1) * z256 + (-1) * z267 + (r - 1) * z346 + (r - 1) * z356 + (r - 1) * z367 + (r - 1) * z368 + (r - 1) * z369 + (-1) * z456 + (-1) * z467 + (-1) * z468 + (-1) * z567 + (-1) * z568)
  have d25 : (-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (-r*r + 1) * t 0 6 7 + t 0 6 8 + t 0 6 9 + (r*r - 2*r + 1) * t 1 4 6 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r + 1) * t 1 6 8 + (-r + 1) * t 2 6 8 + (-r + 1) * t 2 6 9 + (-r + 1) * t 4 6 9 + (r*r - 1) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e27_6 + (r*r - 1) * e23_9 + (r - 1) * z036 + (r - 1) * z046 + (r - 1) * z056 + (-r*r + 2*r - 1) * z126 + (-r*r + 2*r - 1) * z136 + (-r*r + 2*r - 1) * z156 + (r - 1) * z169 + (-r*r + 2*r - 1) * z236 + (-r*r + 2*r - 1) * z246 + (-r*r + 2*r - 1) * z256 + (-r*r*r + r*r + r - 1) * z267 + (-r*r + 2*r - 1) * z346 + (-r*r + 2*r - 1) * z356 + (-r*r*r + r*r + r - 1) * z367 + (r - 1) * z368 + (r - 1) * z369 + (-r*r + 2*r - 1) * z456 + (-r*r*r + r*r + r - 1) * z467 + (r - 1) * z468 + (-r*r*r + r*r + r - 1) * z567 + (r - 1) * z568 + (-r*r + r) * z569)
  have d26 : (-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (-r*r + 1) * t 0 6 7 + (-r*r + 1) * t 0 6 8 + t 0 6 9 + (r*r*r - 2*r + 1) * t 1 4 6 + (r*r*r - r*r - r + 1) * t 1 6 7 + (r*r*r - r*r - r + 1) * t 1 6 8 + (r*r*r - r*r - r + 1) * t 2 6 8 + (-r + 1) * t 2 6 9 + (-r*r - r + 1) * t 4 6 9 + (r*r - 1) * t 5 7 9 + (r*r*r*r - 2*r*r + 1) * t 6 7 8 + (-r*r + 1) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e18_6 + (r*r - 1) * e23_9 + (r - 1) * z036 + (r*r + r - 1) * z046 + (r - 1) * z056 + (-r*r + 2*r - 1) * z126 + (-r*r + 2*r - 1) * z136 + (-r*r + 2*r - 1) * z156 + (r - 1) * z169 + (-r*r + 2*r - 1) * z236 + (-r*r*r + 2*r - 1) * z246 + (-r*r + 2*r - 1) * z256 + (-r*r*r + r*r + r - 1) * z267 + (-r*r*r + 2*r - 1) * z346 + (-r*r + 2*r - 1) * z356 + (-r*r*r + r*r + r - 1) * z367 + (-r*r*r + r*r + r - 1) * z368 + (r - 1) * z369 + (-r*r*r + 2*r - 1) * z456 + (-r*r*r*r - r*r*r + 2*r*r + r - 1) * z467 + (-r*r*r*r - r*r*r + 2*r*r + r - 1) * z468 + (-r*r*r + r*r + r - 1) * z567 + (-r*r*r + r*r + r - 1) * z568 + (-r*r + r) * z569)
  have d27 : (r - 1) * t 0 1 6 + (r - 1) * t 0 2 6 + (r*r - 1) * t 0 6 7 + (r*r - 1) * t 0 6 8 + (-1) * t 0 6 9 + (r - 1) * t 1 4 6 + (r*r - 1) * t 1 6 7 + (r*r - 1) * t 1 6 8 + (r*r - 1) * t 2 6 8 + (-1) * t 2 6 9 + (-1) * t 4 6 9 + (r + 1) * t 5 7 9 + (r*r*r + r*r - r - 1) * t 6 7 8 + (-r - 1) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 1 0 (by norm_num) (by linear_combination 1 * e28_6 + (r*r - 1) * e23_9 + (-r*r + 2*r - 1) * z036 + (-r*r + 2*r - 1) * z046 + (-r*r + 2*r - 1) * z056 + (-r*r + 2*r - 1) * z126 + (-r*r + 2*r - 1) * z136 + (-r*r + 2*r - 1) * z156 + (r - 1) * z169 + (-r*r + 2*r - 1) * z236 + (-r*r + 2*r - 1) * z246 + (-r*r + 2*r - 1) * z256 + (-r*r*r + r*r + r - 1) * z267 + (-r*r + 2*r - 1) * z346 + (-r*r + 2*r - 1) * z356 + (-r*r*r + r*r + r - 1) * z367 + (-r*r*r + r*r + r - 1) * z368 + (r - 1) * z369 + (-r*r + 2*r - 1) * z456 + (-r*r*r + r*r + r - 1) * z467 + (-r*r*r + r*r + r - 1) * z468 + (-r*r*r + r*r + r - 1) * z567 + (-r*r*r + r*r + r - 1) * z568 + (-r*r + r) * z569)
  have d28 : (-r + 1) * t 0 1 7 + (-r + 1) * t 0 2 7 + (-r + 1) * t 0 3 7 + (-r + 1) * t 0 5 7 + (-r*r + 1) * t 0 6 7 + (-r*r + 1) * t 0 7 8 + t 0 7 9 + (r*r - r) * t 1 3 7 + (r*r - 2*r + 1) * t 1 5 7 + (r*r*r - r*r - r + 1) * t 1 6 7 + (r*r - 2*r + 1) * t 2 3 7 + (r*r*r - r*r - r + 1) * t 2 7 8 + (-r + 1) * t 2 7 9 + (r*r*r - r*r - r + 1) * t 3 7 8 + (r*r*r - r*r - r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (r*r*r*r - 2*r*r + 1) * t 6 7 8 + (-r*r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d4 + (r*r - 1) * e23_9 + (-r*r + 1) * z569)
  have d29 : (-r + 1) * t 0 1 7 + (-r + 1) * t 0 2 7 + (-r + 1) * t 0 3 7 + (-r + 1) * t 0 5 7 + (-r*r + 1) * t 0 6 7 + t 0 7 8 + t 0 7 9 + (r*r - r) * t 1 3 7 + (r*r - 2*r + 1) * t 1 5 7 + (r*r*r - r*r - r + 1) * t 1 6 7 + (r*r - 2*r + 1) * t 2 3 7 + (-r + 1) * t 2 7 8 + (-r + 1) * t 2 7 9 + (-r + 1) * t 3 7 8 + (-r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d5 + (r*r - 1) * e23_9 + (-r*r + 1) * z569)
  have d30 : t 2 4 9 + t 2 5 9 + t 2 6 9 + t 2 7 9 + t 2 8 9 + t 4 6 9 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e24_9 + (-1) * e23_9 + (-1) * z459 + (-1) * z479 + (-1) * z489)
  have d31 : t 2 4 9 + t 2 8 9 + t 4 6 9 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d30 + (-1) * d23)
  have d32 : (-r + 1) * t 0 1 7 + (-r + 1) * t 0 2 7 + (-r + 1) * t 0 3 7 + (-r + 1) * t 0 5 7 + (-r*r + 1) * t 0 6 7 + t 0 7 8 + t 0 7 9 + (r*r - r) * t 1 3 7 + (r*r - 2*r + 1) * t 1 5 7 + (r*r*r - r*r - r + 1) * t 1 6 7 + (r*r - 2*r + 1) * t 2 3 7 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (-r + 1) * t 2 7 8 + (-r + 1) * t 3 7 8 + (-r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d29 + (r - 1) * d23)
  have d33 : (-r + 1) * t 0 1 7 + (-r + 1) * t 0 2 7 + (-r + 1) * t 0 3 7 + (-r + 1) * t 0 5 7 + (-r*r + 1) * t 0 6 7 + (-r*r + 1) * t 0 7 8 + t 0 7 9 + (r*r - r) * t 1 3 7 + (r*r - 2*r + 1) * t 1 5 7 + (r*r*r - r*r - r + 1) * t 1 6 7 + (r*r - 2*r + 1) * t 2 3 7 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (r*r*r - r*r - r + 1) * t 2 7 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (r*r*r - r*r - r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (r*r*r*r - 2*r*r + 1) * t 6 7 8 + (-r*r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d28 + (r - 1) * d23)
  have d34 : (-r) * t 0 1 6 + t 0 2 3 + (-r + 1) * t 0 3 5 + t 0 3 7 + t 0 3 8 + (-r + 1) * t 1 3 4 + t 1 3 7 + t 1 3 8 + (-r + 1) * t 2 3 4 + (-r) * t 2 3 5 + t 2 3 8 + (-r + 1) * t 3 5 8 + t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d17 + (-1) * e14_3 + 1 * z236 + 1 * z356 + 1 * z357 + 1 * z367)
  have d35 : (r*r - r) * t 0 1 6 + (-r + 1) * t 0 2 3 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 3 7 + t 0 3 8 + (r*r - 2*r + 1) * t 1 3 4 + (r*r*r - r*r - r + 1) * t 1 3 7 + (-r + 1) * t 1 3 8 + (r*r - 2*r + 1) * t 2 3 4 + (-r*r*r + 2*r*r - r) * t 2 3 5 + (-r + 1) * t 2 3 8 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d16 + (-r*r*r + r*r + r - 1) * e14_3 + (r*r*r - r*r - r + 1) * z236 + (r*r*r - r*r - r + 1) * z356 + (r*r*r - r*r - r + 1) * z357 + (r*r*r - r*r - r + 1) * z367)
  have d36 : t 0 2 3 + t 0 3 5 + t 0 3 7 + t 0 3 8 + t 2 3 4 + t 2 3 8 + t 3 5 8 + t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e15_3 + (-1) * e14_3 + (-1) * z034 + (-1) * z036 + (-1) * z345 + (-1) * z346 + (-1) * z347 + (-1) * z348 + (-1) * z368)
  have d37 : (-r) * t 0 1 6 + t 0 2 3 + t 0 3 5 + t 0 3 7 + t 0 3 8 + t 1 3 4 + t 1 3 7 + t 1 3 8 + t 2 3 4 + t 2 3 8 + t 3 5 8 + t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d21 + (-1) * e14_3 + 1 * z236 + 1 * z356 + 1 * z357 + 1 * z367)
  have d38 : (-r + 1) * t 0 1 7 + (-r + 1) * t 0 2 7 + (-r + 1) * t 0 3 7 + (-r + 1) * t 0 5 7 + (-r*r + 1) * t 0 6 7 + t 0 7 8 + t 0 7 9 + (r*r - r) * t 1 3 7 + (r*r - 2*r + 1) * t 1 5 7 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (-r + 1) * t 2 7 8 + (-r + 1) * t 3 7 8 + (-r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d32 + (-r*r + 2*r - 1) * e14_3 + (r*r - 2*r + 1) * z236 + (r*r - 2*r + 1) * z356 + (r*r - 2*r + 1) * z357 + (r*r - 2*r + 1) * z367)
  have d39 : (-r + 1) * t 0 1 7 + (-r + 1) * t 0 2 7 + (-r + 1) * t 0 3 7 + (-r + 1) * t 0 5 7 + (-r*r + 1) * t 0 6 7 + (-r*r + 1) * t 0 7 8 + t 0 7 9 + (r*r - r) * t 1 3 7 + (r*r - 2*r + 1) * t 1 5 7 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (r*r*r - r*r - r + 1) * t 2 7 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (r*r*r - r*r - r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (r*r*r*r - 2*r*r + 1) * t 6 7 8 + (-r*r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d33 + (-r*r + 2*r - 1) * e14_3 + (r*r - 2*r + 1) * z236 + (r*r - 2*r + 1) * z356 + (r*r - 2*r + 1) * z357 + (r*r - 2*r + 1) * z367)
  have d40 : (-r) * t 0 1 6 + t 0 2 3 + t 0 3 5 + (r + 1) * t 0 3 7 + (r + 1) * t 0 3 8 + t 1 3 4 + (r + 1) * t 1 3 7 + (r + 1) * t 1 3 8 + t 2 3 4 + (-r) * t 2 3 5 + (r + 1) * t 2 3 8 + (r + 1) * t 3 5 8 + (r*r + 2*r + 1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d22 + (-r - 1) * e14_3 + (r + 1) * z236 + (r + 1) * z356 + (r + 1) * z357 + (r + 1) * z367)
  have d41 : t 2 3 4 + t 2 3 8 + t 3 5 8 + t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e24_3 + (-1) * e14_3 + (-1) * z345 + (-1) * z346 + (-1) * z347 + (-1) * z348 + (-1) * z368)
  have d42 : (r*r - r) * t 0 1 6 + (-r + 1) * t 0 2 3 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 3 7 + t 0 3 8 + (r*r - 2*r + 1) * t 1 3 4 + (-r + 1) * t 1 3 8 + (-r*r*r*r + r*r*r + r*r - r) * t 1 6 7 + (r*r - 2*r + 1) * t 2 3 4 + (-r*r*r + 2*r*r - r) * t 2 3 5 + (-r + 1) * t 2 3 8 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d35 + (-r*r*r + r*r + r - 1) * e8_7 + (r*r*r*r - r*r*r - r*r + r) * z367)
  have d43 : (r - 1) * t 0 1 5 + (-1) * t 0 1 6 + (r*r - 1) * t 0 1 7 + (-r*r + 2*r - 1) * t 1 3 4 + (r - 1) * t 1 3 8 + (-r*r*r + r*r + r - 1) * t 1 4 6 + (-r*r*r + r*r + r - 1) * t 1 5 7 + (r*r - 1) * t 1 6 7 + (r*r - 1) * t 1 6 8 + (-r) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d20 + (r*r*r - r) * e8_7 + (-r*r*r*r + r*r) * z367)
  have d44 : (-r + 1) * t 0 1 5 + t 0 1 6 + (-r*r + 1) * t 0 1 7 + (-r + 1) * t 1 3 4 + (-r*r + 1) * t 1 3 8 + (-r*r + 1) * t 1 4 6 + (-r*r + 1) * t 1 5 7 + (r + 1) * t 1 6 7 + (-r*r*r - r*r + r + 1) * t 1 6 8 + r * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d19 + (r*r + r) * e8_7 + (-r*r*r - r*r) * z367)
  have d45 : (r - 1) * t 0 1 5 + (-1) * t 0 1 6 + (-1) * t 0 1 7 + (-r*r + 2*r - 1) * t 1 3 4 + (r - 1) * t 1 3 8 + (-r*r*r + r*r + r - 1) * t 1 4 6 + (r - 1) * t 1 5 7 + (-1) * t 1 6 7 + (r*r - 1) * t 1 6 8 + (-r) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d18 + (-r) * e8_7 + r*r * z367)
  have d46 : (-r + 1) * t 0 1 7 + (-r + 1) * t 0 2 7 + (-r + 1) * t 0 3 7 + (-r + 1) * t 0 5 7 + (-r*r + 1) * t 0 6 7 + (-r*r + 1) * t 0 7 8 + t 0 7 9 + (r*r - 2*r + 1) * t 1 5 7 + (-r + 1) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (r*r*r - r*r - r + 1) * t 2 7 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (r*r*r - r*r - r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (r*r*r*r - 2*r*r + 1) * t 6 7 8 + (-r*r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d39 + (-r*r + r) * e8_7 + (r*r*r - r*r) * z367)
  have d47 : (-r) * t 0 1 6 + t 0 2 3 + t 0 3 5 + t 0 3 7 + t 0 3 8 + t 1 3 4 + t 1 3 8 + (-r) * t 1 6 7 + t 2 3 4 + t 2 3 8 + t 3 5 8 + t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d37 + (-1) * e8_7 + r * z367)
  have d48 : (-r + 1) * t 0 1 7 + (-r + 1) * t 0 2 7 + (-r + 1) * t 0 3 7 + (-r + 1) * t 0 5 7 + (-r*r + 1) * t 0 6 7 + t 0 7 8 + t 0 7 9 + (r*r - 2*r + 1) * t 1 5 7 + (-r + 1) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (-r + 1) * t 2 7 8 + (-r + 1) * t 3 7 8 + (-r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d38 + (-r*r + r) * e8_7 + (r*r*r - r*r) * z367)
  have d49 : (-r) * t 0 1 6 + t 0 2 3 + (-r + 1) * t 0 3 5 + t 0 3 7 + t 0 3 8 + (-r + 1) * t 1 3 4 + t 1 3 8 + (-r) * t 1 6 7 + (-r + 1) * t 2 3 4 + (-r) * t 2 3 5 + t 2 3 8 + (-r + 1) * t 3 5 8 + t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d34 + (-1) * e8_7 + r * z367)
  have d50 : (-r) * t 0 1 6 + t 0 2 3 + t 0 3 5 + (r + 1) * t 0 3 7 + (r + 1) * t 0 3 8 + t 1 3 4 + (r + 1) * t 1 3 8 + (-r*r - r) * t 1 6 7 + t 2 3 4 + (-r) * t 2 3 5 + (r + 1) * t 2 3 8 + (r + 1) * t 3 5 8 + (r*r + 2*r + 1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d40 + (-r - 1) * e8_7 + (r*r + r) * z367)
  have d51 : t 0 2 5 + t 0 2 6 + t 0 2 7 + t 0 2 8 + t 0 5 8 + t 0 6 8 + t 0 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e24_0 + (-1) * e23_0 + (-1) * z024 + (-1) * z045 + (-1) * z046 + (-1) * z047 + (-1) * z048)
  have d52 : (-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + (-r*r + 1) * t 0 6 8 + t 0 6 9 + (r*r*r - 2*r + 1) * t 1 4 6 + (r*r*r - r*r - r + 1) * t 1 6 7 + (r*r*r - r*r - r + 1) * t 1 6 8 + (r*r*r - r*r - r + 1) * t 2 6 8 + (-r + 1) * t 2 6 9 + (-r*r - r + 1) * t 4 6 9 + (r*r - 1) * t 5 7 9 + (r*r*r*r - 2*r*r + 1) * t 6 7 8 + (-r*r + 1) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d26 + (r*r - 1) * e23_0 + (-r*r + 1) * z056)
  have d53 : t 0 2 6 + (-1) * t 0 5 7 + t 0 6 8 + t 2 6 8 + t 6 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e15_6 + (-1) * e23_0 + (-1) * z046 + (-1) * z246 + (-1) * z256 + (-1) * z267 + (-1) * z456 + (-1) * z467 + (-1) * z468 + (-1) * z567 + (-1) * z568)
  have d54 : t 0 1 6 + t 0 2 6 + (-1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + t 1 4 6 + t 1 6 7 + t 1 6 8 + t 2 6 8 + t 2 6 9 + t 4 6 9 + (-1) * t 5 7 9 + t 6 7 8 + t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d24 + (-1) * e23_0 + 1 * z056)
  have d55 : (-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + (r*r - 2*r + 1) * t 1 4 6 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r + 1) * t 1 6 8 + (-r + 1) * t 2 6 8 + (-r + 1) * t 2 6 9 + (-r + 1) * t 4 6 9 + (r*r - 1) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d25 + (r*r - 1) * e23_0 + (-r*r + 1) * z056)
  exact ⟨d23, d27, d31, d36, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51, d52, d53, d54, d55⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem core3 {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (r : A) (h0 : r ≠ 0) (h1 : r - 1 ≠ 0)
    (h2 : r + 1 ≠ 0) (t : Fin 10 → Fin 10 → Fin 10 → A)
    (d46 : (-r + 1) * t 0 1 7 + (-r + 1) * t 0 2 7 + (-r + 1) * t 0 3 7 + (-r + 1) * t 0 5 7 + (-r*r + 1) * t 0 6 7 + (-r*r + 1) * t 0 7 8 + t 0 7 9 + (r*r - 2*r + 1) * t 1 5 7 + (-r + 1) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (r*r*r - r*r - r + 1) * t 2 7 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (r*r*r - r*r - r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (r*r*r*r - 2*r*r + 1) * t 6 7 8 + (-r*r + 1) * t 7 8 9 = 0)
    (e23_0 : E23_0 r t) (z056 : t 0 5 6 = 0) (e14_0 : E14_0 r t) (e15_7 : E15_7 r t)
    (z047 : t 0 4 7 = 0) (z247 : t 2 4 7 = 0) (z257 : t 2 5 7 = 0) (z267 : t 2 6 7 = 0)
    (z457 : t 4 5 7 = 0) (z467 : t 4 6 7 = 0) (z478 : t 4 7 8 = 0) (z567 : t 5 6 7 = 0)
    (d48 : (-r + 1) * t 0 1 7 + (-r + 1) * t 0 2 7 + (-r + 1) * t 0 3 7 + (-r + 1) * t 0 5 7 + (-r*r + 1) * t 0 6 7 + t 0 7 8 + t 0 7 9 + (r*r - 2*r + 1) * t 1 5 7 + (-r + 1) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (-r + 1) * t 2 7 8 + (-r + 1) * t 3 7 8 + (-r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + t 7 8 9 = 0)
    (d27 : (r - 1) * t 0 1 6 + (r - 1) * t 0 2 6 + (r*r - 1) * t 0 6 7 + (r*r - 1) * t 0 6 8 + (-1) * t 0 6 9 + (r - 1) * t 1 4 6 + (r*r - 1) * t 1 6 7 + (r*r - 1) * t 1 6 8 + (r*r - 1) * t 2 6 8 + (-1) * t 2 6 9 + (-1) * t 4 6 9 + (r + 1) * t 5 7 9 + (r*r*r + r*r - r - 1) * t 6 7 8 + (-r - 1) * t 6 8 9 = 0)
    (d51 : t 0 2 5 + t 0 2 6 + t 0 2 7 + t 0 2 8 + t 0 5 8 + t 0 6 8 + t 0 7 8 = 0)
    (d43 : (r - 1) * t 0 1 5 + (-1) * t 0 1 6 + (r*r - 1) * t 0 1 7 + (-r*r + 2*r - 1) * t 1 3 4 + (r - 1) * t 1 3 8 + (-r*r*r + r*r + r - 1) * t 1 4 6 + (-r*r*r + r*r + r - 1) * t 1 5 7 + (r*r - 1) * t 1 6 7 + (r*r - 1) * t 1 6 8 + (-r) * t 1 8 9 = 0)
    (d15 : (-1) * t 1 3 4 + t 1 8 9 = 0)
    (d11 : (-1) * t 1 3 4 + (-1) * t 1 4 6 + t 1 8 9 + (-1) * t 2 3 4 + (-1) * t 2 4 9 + (-1) * t 4 6 9 = 0)
    (d13 : (-r + 1) * t 1 3 4 + (-r*r + 1) * t 1 4 6 + (-1) * t 1 8 9 + (-r + 1) * t 2 3 4 + t 2 4 9 + (r + 1) * t 4 6 9 = 0)
    (e8_4 : E8_4 r t) (z346 : t 3 4 6 = 0)
    (d49 : (-r) * t 0 1 6 + t 0 2 3 + (-r + 1) * t 0 3 5 + t 0 3 7 + t 0 3 8 + (-r + 1) * t 1 3 4 + t 1 3 8 + (-r) * t 1 6 7 + (-r + 1) * t 2 3 4 + (-r) * t 2 3 5 + t 2 3 8 + (-r + 1) * t 3 5 8 + t 3 7 8 = 0)
    (d50 : (-r) * t 0 1 6 + t 0 2 3 + t 0 3 5 + (r + 1) * t 0 3 7 + (r + 1) * t 0 3 8 + t 1 3 4 + (r + 1) * t 1 3 8 + (-r*r - r) * t 1 6 7 + t 2 3 4 + (-r) * t 2 3 5 + (r + 1) * t 2 3 8 + (r + 1) * t 3 5 8 + (r*r + 2*r + 1) * t 3 7 8 = 0)
    (d45 : (r - 1) * t 0 1 5 + (-1) * t 0 1 6 + (-1) * t 0 1 7 + (-r*r + 2*r - 1) * t 1 3 4 + (r - 1) * t 1 3 8 + (-r*r*r + r*r + r - 1) * t 1 4 6 + (r - 1) * t 1 5 7 + (-1) * t 1 6 7 + (r*r - 1) * t 1 6 8 + (-r) * t 1 8 9 = 0)
    (d44 : (-r + 1) * t 0 1 5 + t 0 1 6 + (-r*r + 1) * t 0 1 7 + (-r + 1) * t 1 3 4 + (-r*r + 1) * t 1 3 8 + (-r*r + 1) * t 1 4 6 + (-r*r + 1) * t 1 5 7 + (r + 1) * t 1 6 7 + (-r*r*r - r*r + r + 1) * t 1 6 8 + r * t 1 8 9 = 0)
    (d9 : (r - 1) * t 1 3 4 + (r*r - 1) * t 1 4 6 + t 1 8 9 + (r - 1) * t 2 3 4 + (-1) * t 2 4 9 + (r*r - 1) * t 4 6 9 = 0)
    (d42 : (r*r - r) * t 0 1 6 + (-r + 1) * t 0 2 3 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 3 7 + t 0 3 8 + (r*r - 2*r + 1) * t 1 3 4 + (-r + 1) * t 1 3 8 + (-r*r*r*r + r*r*r + r*r - r) * t 1 6 7 + (r*r - 2*r + 1) * t 2 3 4 + (-r*r*r + 2*r*r - r) * t 2 3 5 + (-r + 1) * t 2 3 8 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 = 0)
    (d47 : (-r) * t 0 1 6 + t 0 2 3 + t 0 3 5 + t 0 3 7 + t 0 3 8 + t 1 3 4 + t 1 3 8 + (-r) * t 1 6 7 + t 2 3 4 + t 2 3 8 + t 3 5 8 + t 3 7 8 = 0)
    (d31 : t 2 4 9 + t 2 8 9 + t 4 6 9 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0) (e23_1 : E23_1 r t)
    (z156 : t 1 5 6 = 0) (e27_5 : E27_5 r t) (z045 : t 0 4 5 = 0) (z125 : t 1 2 5 = 0)
    (z135 : t 1 3 5 = 0) (z145 : t 1 4 5 = 0) (z158 : t 1 5 8 = 0) (z159 : t 1 5 9 = 0)
    (z245 : t 2 4 5 = 0) (z256 : t 2 5 6 = 0) (z345 : t 3 4 5 = 0) (z356 : t 3 5 6 = 0)
    (z357 : t 3 5 7 = 0) (z359 : t 3 5 9 = 0) (z456 : t 4 5 6 = 0) (z458 : t 4 5 8 = 0)
    (z459 : t 4 5 9 = 0) (z568 : t 5 6 8 = 0) (z569 : t 5 6 9 = 0) (e24_1 : E24_1 r t)
    (z124 : t 1 2 4 = 0) (z126 : t 1 2 6 = 0) (z127 : t 1 2 7 = 0) (z128 : t 1 2 8 = 0)
    (z147 : t 1 4 7 = 0) (z148 : t 1 4 8 = 0) (z178 : t 1 7 8 = 0) (e15_1 : E15_1 r t)
    (z012 : t 0 1 2 = 0) (z014 : t 0 1 4 = 0) (z018 : t 0 1 8 = 0) (e20_5 : E20_5 r t)
    (e28_5 : E28_5 r t) (e17_5 : E17_5 r t) (e25_5 : E25_5 r t)
    (d54 : t 0 1 6 + t 0 2 6 + (-1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + t 1 4 6 + t 1 6 7 + t 1 6 8 + t 2 6 8 + t 2 6 9 + t 4 6 9 + (-1) * t 5 7 9 + t 6 7 8 + t 6 8 9 = 0)
    (d55 : (-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + (r*r - 2*r + 1) * t 1 4 6 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r + 1) * t 1 6 8 + (-r + 1) * t 2 6 8 + (-r + 1) * t 2 6 9 + (-r + 1) * t 4 6 9 + (r*r - 1) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + t 6 8 9 = 0)
    :
    (t 0 2 5 + t 0 2 6 + t 0 2 7 = 0) ∧ (t 0 2 7 + t 0 7 8 + t 2 7 8 + t 5 7 8 + t 6 7 8 = 0) ∧
    ((r - 1) * t 0 1 6 + (r - 1) * t 0 2 6 + (-r*r + 1) * t 0 5 7 + (r*r - 1) * t 0 6 8 + (-1) * t 0 6 9 + (r - 1) * t 1 4 6 + (r*r - 1) * t 1 6 7 + (r*r - 1) * t 1 6 8 + (r*r - 1) * t 2 6 8 + (-1) * t 2 6 9 + (-1) * t 4 6 9 + (r + 1) * t 5 7 9 + (r*r*r + r*r - r - 1) * t 6 7 8 + (-r - 1) * t 6 8 9 = 0) ∧
    ((-1) * t 0 2 5 + (-1) * t 0 2 6 + t 0 7 8 + t 2 7 8 + t 5 7 8 + t 6 7 8 = 0) ∧
    (t 0 2 8 + t 0 5 8 + t 0 6 8 + t 0 7 8 = 0) ∧ (t 1 4 6 + t 2 3 4 + t 2 4 9 + t 4 6 9 = 0) ∧
    ((-r) * t 1 4 6 + (-1) * t 1 8 9 = 0) ∧
    (r * t 0 1 6 + (-1) * t 0 2 3 + (r - 1) * t 0 3 5 + (-1) * t 0 3 7 + (-1) * t 0 3 8 + (-1) * t 1 3 8 + r * t 1 6 7 + (r - 1) * t 1 8 9 + (r - 1) * t 2 3 4 + r * t 2 3 5 + (-1) * t 2 3 8 + (r - 1) * t 3 5 8 + (-1) * t 3 7 8 = 0) ∧
    (r * t 0 1 6 + (-1) * t 0 2 3 + (-1) * t 0 3 5 + (-r - 1) * t 0 3 7 + (-r - 1) * t 0 3 8 + (-r - 1) * t 1 3 8 + (r*r + r) * t 1 6 7 + (-1) * t 1 8 9 + (-1) * t 2 3 4 + r * t 2 3 5 + (-r - 1) * t 2 3 8 + (-r - 1) * t 3 5 8 + (-r*r - 2*r - 1) * t 3 7 8 = 0) ∧
    ((-r*r + r) * t 0 1 6 + (r - 1) * t 0 2 3 + (r - 1) * t 0 3 5 + (r*r - 1) * t 0 3 7 + (-1) * t 0 3 8 + (r - 1) * t 1 3 8 + (r*r*r*r - r*r*r - r*r + r) * t 1 6 7 + (-r*r + 2*r - 1) * t 1 8 9 + (-r*r + 2*r - 1) * t 2 3 4 + (r*r*r - 2*r*r + r) * t 2 3 5 + (r - 1) * t 2 3 8 + (r - 1) * t 3 5 8 + (r*r - 1) * t 3 7 8 = 0) ∧
    (r * t 0 1 6 + (-1) * t 0 2 3 + (-1) * t 0 3 5 + (-1) * t 0 3 7 + (-1) * t 0 3 8 + (-1) * t 1 3 8 + r * t 1 6 7 + (-1) * t 1 8 9 + (-1) * t 2 3 4 + (-1) * t 2 3 8 + (-1) * t 3 5 8 + (-1) * t 3 7 8 = 0) ∧
    ((-1) * t 1 4 6 + (-1) * t 2 3 4 + t 2 8 9 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0) ∧
    (r * t 1 4 6 + t 1 8 9 + t 2 3 4 + (-1) * t 4 6 9 = 0) ∧
    ((-r + 1) * t 0 1 5 + t 0 1 6 + t 0 1 7 + (-r + 1) * t 1 3 8 + (r*r*r - r*r - r + 1) * t 1 4 6 + r * t 1 6 7 + (-r*r + 1) * t 1 6 8 + (r*r - r + 1) * t 1 8 9 = 0) ∧
    ((-r + 1) * t 0 1 5 + (-r + 1) * t 0 2 5 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 5 7 + t 0 5 8 + t 0 5 9 + (-r*r*r + r*r + r - 1) * t 1 6 7 + (r*r - 2*r + 1) * t 2 3 5 + (-r + 1) * t 2 5 8 + (-r + 1) * t 2 5 9 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 5 7 8 + (-r*r + 1) * t 5 7 9 + t 5 8 9 = 0) ∧
    (t 1 4 6 + t 1 6 8 = 0) ∧
    (t 0 1 5 + t 0 2 5 + t 0 3 5 + (r + 1) * t 0 5 7 + (r + 1) * t 0 5 8 + (r + 1) * t 0 5 9 + (-r - 1) * t 1 6 7 + t 2 3 5 + (r + 1) * t 2 5 8 + (r + 1) * t 2 5 9 + (r + 1) * t 3 5 8 + (r*r + 2*r + 1) * t 5 7 8 + (r*r + 2*r + 1) * t 5 7 9 + (r*r + 2*r + 1) * t 5 8 9 = 0) ∧
    ((r - 1) * t 0 1 5 + (r - 1) * t 0 2 5 + (r - 1) * t 0 3 5 + (r*r - 1) * t 0 5 7 + (r*r - 1) * t 0 5 8 + (-1) * t 0 5 9 + (-r*r + 1) * t 1 6 7 + (r - 1) * t 2 3 5 + (r*r - 1) * t 2 5 8 + (-1) * t 2 5 9 + (r*r - 1) * t 3 5 8 + (r*r*r + r*r - r - 1) * t 5 7 8 + (-r - 1) * t 5 7 9 + (-r - 1) * t 5 8 9 = 0) ∧
    (t 0 1 5 + t 0 2 5 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 5 7 + t 0 5 8 + t 0 5 9 + (r*r - 1) * t 1 6 7 + (-r + 1) * t 2 3 5 + t 2 5 8 + t 2 5 9 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 5 7 8 + (-r*r + 1) * t 5 7 9 + t 5 8 9 = 0) ∧
    (t 0 1 5 + t 0 2 5 + t 0 3 5 + t 0 5 7 + t 0 5 8 + t 0 5 9 + (-1) * t 1 6 7 + t 2 3 5 + t 2 5 8 + t 2 5 9 + t 3 5 8 + t 5 7 8 + t 5 7 9 + t 5 8 9 = 0) ∧
    ((r - 1) * t 0 1 5 + (-1) * t 0 1 6 + (r*r - 1) * t 0 1 7 + (r*r - 1) * t 1 3 8 + (r*r - 1) * t 1 4 6 + (-r*r - r) * t 1 6 7 + (r*r*r + r*r - r - 1) * t 1 6 8 + (-1) * t 1 8 9 = 0) ∧
    ((-r + 1) * t 0 1 7 + (r - 1) * t 0 2 5 + (r - 1) * t 0 2 6 + (-r + 1) * t 0 3 7 + (r*r - r) * t 0 5 7 + t 0 7 8 + t 0 7 9 + (-r*r + r) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (-r + 1) * t 2 7 8 + (-r + 1) * t 3 7 8 + (-r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + t 7 8 9 = 0) ∧
    ((-r + 1) * t 0 1 7 + (r - 1) * t 0 2 5 + (r - 1) * t 0 2 6 + (-r + 1) * t 0 3 7 + (r*r - r) * t 0 5 7 + (-r*r + 1) * t 0 7 8 + t 0 7 9 + (-r*r + r) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (r*r*r - r*r - r + 1) * t 2 7 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (r*r*r - r*r - r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (r*r*r*r - 2*r*r + 1) * t 6 7 8 + (-r*r + 1) * t 7 8 9 = 0) ∧
    ((-r + 1) * t 0 1 5 + t 0 1 6 + (-r*r + 1) * t 0 1 7 + (-r + 1) * t 1 3 8 + (-r*r*r + r) * t 1 6 7 + (-r*r*r + r) * t 1 6 8 + (r*r - r + 1) * t 1 8 9 = 0) ∧
    (t 0 1 5 + t 0 1 6 + t 0 1 7 = 0) ∧
    (t 0 1 6 + t 0 2 6 + (-1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + t 1 6 7 + t 2 6 8 + t 2 6 9 + t 4 6 9 + (-1) * t 5 7 9 + t 6 7 8 + t 6 8 9 = 0) ∧
    ((-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r + 1) * t 2 6 8 + (-r + 1) * t 2 6 9 + (-r + 1) * t 4 6 9 + (r*r - 1) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + t 6 8 9 = 0) ∧
    (r * t 1 6 8 + (-1) * t 1 8 9 + (-1) * t 2 3 4 + (-r) * t 4 6 9 = 0) := by
  unfold E23_0 at e23_0 ; unfold E14_0 at e14_0 ; unfold E15_7 at e15_7 ; unfold E8_4 at e8_4 ;
  unfold E23_1 at e23_1 ; unfold E27_5 at e27_5 ; unfold E24_1 at e24_1 ; unfold E15_1 at e15_1 ;
  unfold E20_5 at e20_5 ; unfold E28_5 at e28_5 ; unfold E17_5 at e17_5 ; unfold E25_5 at e25_5
  have d56 : (-r + 1) * t 0 1 7 + (-r + 1) * t 0 2 7 + (-r + 1) * t 0 3 7 + (r*r - r) * t 0 5 7 + (-r*r + 1) * t 0 7 8 + t 0 7 9 + (r*r - 2*r + 1) * t 1 5 7 + (-r + 1) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (r*r*r - r*r - r + 1) * t 2 7 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (r*r*r - r*r - r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (r*r*r*r - 2*r*r + 1) * t 6 7 8 + (-r*r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d46 + (r*r - 1) * e23_0 + (-r*r + 1) * z056)
  have d57 : t 0 2 5 + t 0 2 6 + t 0 2 7 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e14_0 + (-1) * e23_0)
  have d58 : t 0 2 7 + t 0 7 8 + t 2 7 8 + t 5 7 8 + t 6 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e15_7 + (-1) * e23_0 + (-1) * z047 + (-1) * z247 + (-1) * z257 + (-1) * z267 + (-1) * z457 + (-1) * z467 + (-1) * z478 + (-1) * z567 + 1 * z056)
  have d59 : (-r + 1) * t 0 1 7 + (-r + 1) * t 0 2 7 + (-r + 1) * t 0 3 7 + (r*r - r) * t 0 5 7 + t 0 7 8 + t 0 7 9 + (r*r - 2*r + 1) * t 1 5 7 + (-r + 1) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (-r + 1) * t 2 7 8 + (-r + 1) * t 3 7 8 + (-r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d48 + (r*r - 1) * e23_0 + (-r*r + 1) * z056)
  have d60 : (r - 1) * t 0 1 6 + (r - 1) * t 0 2 6 + (-r*r + 1) * t 0 5 7 + (r*r - 1) * t 0 6 8 + (-1) * t 0 6 9 + (r - 1) * t 1 4 6 + (r*r - 1) * t 1 6 7 + (r*r - 1) * t 1 6 8 + (r*r - 1) * t 2 6 8 + (-1) * t 2 6 9 + (-1) * t 4 6 9 + (r + 1) * t 5 7 9 + (r*r*r + r*r - r - 1) * t 6 7 8 + (-r - 1) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d27 + (-r*r + 1) * e23_0 + (r*r - 1) * z056)
  have d61 : (-1) * t 0 2 5 + (-1) * t 0 2 6 + t 0 7 8 + t 2 7 8 + t 5 7 8 + t 6 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d58 + (-1) * d57)
  have d62 : (-r + 1) * t 0 1 7 + (r - 1) * t 0 2 5 + (r - 1) * t 0 2 6 + (-r + 1) * t 0 3 7 + (r*r - r) * t 0 5 7 + (-r*r + 1) * t 0 7 8 + t 0 7 9 + (r*r - 2*r + 1) * t 1 5 7 + (-r + 1) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (r*r*r - r*r - r + 1) * t 2 7 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (r*r*r - r*r - r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (r*r*r*r - 2*r*r + 1) * t 6 7 8 + (-r*r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d56 + (r - 1) * d57)
  have d63 : t 0 2 8 + t 0 5 8 + t 0 6 8 + t 0 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d51 + (-1) * d57)
  have d64 : (-r + 1) * t 0 1 7 + (r - 1) * t 0 2 5 + (r - 1) * t 0 2 6 + (-r + 1) * t 0 3 7 + (r*r - r) * t 0 5 7 + t 0 7 8 + t 0 7 9 + (r*r - 2*r + 1) * t 1 5 7 + (-r + 1) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (-r + 1) * t 2 7 8 + (-r + 1) * t 3 7 8 + (-r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d59 + (r - 1) * d57)
  have d65 : (-r + 1) * t 0 1 5 + t 0 1 6 + (-r*r + 1) * t 0 1 7 + (-r + 1) * t 1 3 8 + (r*r*r - r*r - r + 1) * t 1 4 6 + (r*r*r - r*r - r + 1) * t 1 5 7 + (-r*r + 1) * t 1 6 7 + (-r*r + 1) * t 1 6 8 + (r*r - r + 1) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d43 + (r*r - 2*r + 1) * d15)
  have d66 : t 1 4 6 + t 2 3 4 + t 2 4 9 + t 4 6 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d11 + 1 * d15)
  have d67 : (r*r - 1) * t 1 4 6 + r * t 1 8 9 + (r - 1) * t 2 3 4 + (-1) * t 2 4 9 + (-r - 1) * t 4 6 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d13 + (r - 1) * d15)
  have d68 : (-r) * t 1 4 6 + (-1) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * e8_4 + (-1) * d15 + r * z346)
  have d69 : r * t 0 1 6 + (-1) * t 0 2 3 + (r - 1) * t 0 3 5 + (-1) * t 0 3 7 + (-1) * t 0 3 8 + (-1) * t 1 3 8 + r * t 1 6 7 + (r - 1) * t 1 8 9 + (r - 1) * t 2 3 4 + r * t 2 3 5 + (-1) * t 2 3 8 + (r - 1) * t 3 5 8 + (-1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d49 + (r - 1) * d15)
  have d70 : r * t 0 1 6 + (-1) * t 0 2 3 + (-1) * t 0 3 5 + (-r - 1) * t 0 3 7 + (-r - 1) * t 0 3 8 + (-r - 1) * t 1 3 8 + (r*r + r) * t 1 6 7 + (-1) * t 1 8 9 + (-1) * t 2 3 4 + r * t 2 3 5 + (-r - 1) * t 2 3 8 + (-r - 1) * t 3 5 8 + (-r*r - 2*r - 1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d50 + (-1) * d15)
  have d71 : (-r + 1) * t 0 1 5 + t 0 1 6 + t 0 1 7 + (-r + 1) * t 1 3 8 + (r*r*r - r*r - r + 1) * t 1 4 6 + (-r + 1) * t 1 5 7 + t 1 6 7 + (-r*r + 1) * t 1 6 8 + (r*r - r + 1) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d45 + (r*r - 2*r + 1) * d15)
  have d72 : (r - 1) * t 0 1 5 + (-1) * t 0 1 6 + (r*r - 1) * t 0 1 7 + (r*r - 1) * t 1 3 8 + (r*r - 1) * t 1 4 6 + (r*r - 1) * t 1 5 7 + (-r - 1) * t 1 6 7 + (r*r*r + r*r - r - 1) * t 1 6 8 + (-1) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d44 + (r - 1) * d15)
  have d73 : (-r*r + 1) * t 1 4 6 + (-r) * t 1 8 9 + (-r + 1) * t 2 3 4 + t 2 4 9 + (-r*r + 1) * t 4 6 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d9 + (-r + 1) * d15)
  have d74 : (-r*r + r) * t 0 1 6 + (r - 1) * t 0 2 3 + (r - 1) * t 0 3 5 + (r*r - 1) * t 0 3 7 + (-1) * t 0 3 8 + (r - 1) * t 1 3 8 + (r*r*r*r - r*r*r - r*r + r) * t 1 6 7 + (-r*r + 2*r - 1) * t 1 8 9 + (-r*r + 2*r - 1) * t 2 3 4 + (r*r*r - 2*r*r + r) * t 2 3 5 + (r - 1) * t 2 3 8 + (r - 1) * t 3 5 8 + (r*r - 1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d42 + (-r*r + 2*r - 1) * d15)
  have d75 : r * t 0 1 6 + (-1) * t 0 2 3 + (-1) * t 0 3 5 + (-1) * t 0 3 7 + (-1) * t 0 3 8 + (-1) * t 1 3 8 + r * t 1 6 7 + (-1) * t 1 8 9 + (-1) * t 2 3 4 + (-1) * t 2 3 8 + (-1) * t 3 5 8 + (-1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d47 + (-1) * d15)
  have d76 : (-r) * t 1 4 6 + (-1) * t 1 8 9 + (-1) * t 2 3 4 + (-r) * t 4 6 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * d73 + (-1) * d66)
  have d77 : (-1) * t 1 4 6 + (-1) * t 2 3 4 + t 2 8 9 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d31 + (-1) * d66)
  have d78 : r * t 1 4 6 + t 1 8 9 + t 2 3 4 + (-1) * t 4 6 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * d67 + 1 * d66)
  have d79 : (-r + 1) * t 0 1 5 + t 0 1 6 + t 0 1 7 + (-r + 1) * t 1 3 8 + (r*r*r - r*r - r + 1) * t 1 4 6 + r * t 1 6 7 + (-r*r + 1) * t 1 6 8 + (r*r - r + 1) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d71 + (r - 1) * e23_1 + (-r + 1) * z156)
  have d80 : (-r + 1) * t 0 1 5 + (-r + 1) * t 0 2 5 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 5 7 + t 0 5 8 + t 0 5 9 + (-r*r*r + r*r + r - 1) * t 1 6 7 + (r*r - 2*r + 1) * t 2 3 5 + (-r + 1) * t 2 5 8 + (-r + 1) * t 2 5 9 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 5 7 8 + (-r*r + 1) * t 5 7 9 + t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e27_5 + (-r*r*r + r*r + r - 1) * e23_1 + (r - 1) * z045 + (r*r - 1) * z056 + (-r*r + 2*r - 1) * z125 + (-r*r + 2*r - 1) * z135 + (-r*r + 2*r - 1) * z145 + (r - 1) * z158 + (r - 1) * z159 + (-r*r + 2*r - 1) * z245 + (-r*r*r + r*r + r - 1) * z256 + (-r*r*r + r*r + r - 1) * z257 + (-r*r + 2*r - 1) * z345 + (-r*r*r + r*r + r - 1) * z356 + (-r*r*r + r*r + r - 1) * z357 + (r - 1) * z359 + (-r*r*r + r*r + r - 1) * z456 + (-r*r*r + r*r + r - 1) * z457 + (r - 1) * z458 + (r - 1) * z459 + (-r*r*r*r + 2*r*r - 1) * z567 + (r*r - 1) * z568 + (r*r - 1) * z569)
  have d81 : (-r + 1) * t 0 1 5 + t 0 1 6 + (-r*r + 1) * t 0 1 7 + (-r + 1) * t 1 3 8 + (r*r*r - r*r - r + 1) * t 1 4 6 + (-r*r*r + r) * t 1 6 7 + (-r*r + 1) * t 1 6 8 + (r*r - r + 1) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d65 + (-r*r*r + r*r + r - 1) * e23_1 + (r*r*r - r*r - r + 1) * z156)
  have d82 : t 1 4 6 + t 1 6 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e24_1 + (-1) * e23_1 + (-1) * z124 + (-1) * z125 + (-1) * z126 + (-1) * z127 + (-1) * z128 + (-1) * z145 + (-1) * z147 + (-1) * z148 + (-1) * z158 + (-1) * z178)
  have d83 : t 0 1 5 + t 0 1 6 + t 0 1 7 + t 1 4 6 + t 1 6 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e15_1 + (-1) * e23_1 + (-1) * z012 + (-1) * z014 + (-1) * z018 + (-1) * z124 + (-1) * z125 + (-1) * z126 + (-1) * z127 + (-1) * z128 + (-1) * z145 + (-1) * z147 + (-1) * z148 + (-1) * z158 + (-1) * z178)
  have d84 : t 0 1 5 + t 0 2 5 + t 0 3 5 + (r + 1) * t 0 5 7 + (r + 1) * t 0 5 8 + (r + 1) * t 0 5 9 + (-r - 1) * t 1 6 7 + t 2 3 5 + (r + 1) * t 2 5 8 + (r + 1) * t 2 5 9 + (r + 1) * t 3 5 8 + (r*r + 2*r + 1) * t 5 7 8 + (r*r + 2*r + 1) * t 5 7 9 + (r*r + 2*r + 1) * t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 2 0 (by norm_num) (by linear_combination 1 * e20_5 + (-r*r*r + r*r + r - 1) * e23_1 + (r*r*r*r - r*r*r - r*r + 2*r - 1) * z045 + (r*r*r*r - 2*r*r*r + r*r + r - 1) * z056 + (-r*r + 2*r - 1) * z125 + (-r*r + 2*r - 1) * z135 + (r*r*r*r - r*r*r - r*r + 2*r - 1) * z145 + (r*r*r*r - r*r*r) * z156 + (-r*r*r + r*r + r - 1) * z158 + (-r*r*r + r*r + r - 1) * z159 + (r*r*r*r - r*r*r - r*r + 2*r - 1) * z245 + (r*r*r*r - 2*r*r*r + r*r + r - 1) * z256 + (-r*r*r + r*r + r - 1) * z257 + (r*r*r*r - r*r*r - r*r + 2*r - 1) * z345 + (r*r*r*r - 2*r*r*r + r*r + r - 1) * z356 + (-r*r*r + r*r + r - 1) * z357 + (-r*r*r + r*r + r - 1) * z359 + (-r*r*r*r*r*r + r*r*r*r*r + r*r*r*r - 3*r*r*r + r*r + r - 1) * z456 + (r*r*r*r*r - 2*r*r*r + r*r + r - 1) * z457 + (r*r*r*r*r - 2*r*r*r + r*r + r - 1) * z458 + (r*r*r*r*r - 2*r*r*r + r*r + r - 1) * z459 + (r*r*r*r*r - r*r*r*r - r*r*r + 2*r*r - 1) * z567 + (r*r*r*r*r - r*r*r*r - r*r*r + 2*r*r - 1) * z568 + (r*r*r*r*r - r*r*r*r - r*r*r + 2*r*r - 1) * z569)
  have d85 : (r - 1) * t 0 1 5 + (r - 1) * t 0 2 5 + (r - 1) * t 0 3 5 + (r*r - 1) * t 0 5 7 + (r*r - 1) * t 0 5 8 + (-1) * t 0 5 9 + (-r*r + 1) * t 1 6 7 + (r - 1) * t 2 3 5 + (r*r - 1) * t 2 5 8 + (-1) * t 2 5 9 + (r*r - 1) * t 3 5 8 + (r*r*r + r*r - r - 1) * t 5 7 8 + (-r - 1) * t 5 7 9 + (-r - 1) * t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 1 0 (by norm_num) (by linear_combination 1 * e28_5 + (-r*r*r + r*r + r - 1) * e23_1 + (-r*r + 2*r - 1) * z045 + (-r*r*r + r*r + r - 1) * z056 + (-r*r + 2*r - 1) * z125 + (-r*r + 2*r - 1) * z135 + (-r*r + 2*r - 1) * z145 + (-r*r*r + r*r + r - 1) * z158 + (r - 1) * z159 + (-r*r + 2*r - 1) * z245 + (-r*r*r + r*r + r - 1) * z256 + (-r*r*r + r*r + r - 1) * z257 + (-r*r + 2*r - 1) * z345 + (-r*r*r + r*r + r - 1) * z356 + (-r*r*r + r*r + r - 1) * z357 + (r - 1) * z359 + (-r*r*r + r*r + r - 1) * z456 + (-r*r*r + r*r + r - 1) * z457 + (-r*r*r + r*r + r - 1) * z458 + (r - 1) * z459 + (-r*r*r*r + 2*r*r - 1) * z567 + (-r*r*r*r + 2*r*r - 1) * z568 + (r*r - 1) * z569)
  have d86 : t 0 1 5 + t 0 2 5 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 5 7 + t 0 5 8 + t 0 5 9 + (r*r - 1) * t 1 6 7 + (-r + 1) * t 2 3 5 + t 2 5 8 + t 2 5 9 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 5 7 8 + (-r*r + 1) * t 5 7 9 + t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e17_5 + (r*r - 1) * e23_1 + (r - 1) * z045 + (r*r - 1) * z056 + (-1) * z125 + (r - 1) * z135 + (r - 1) * z145 + (-1) * z158 + (-1) * z159 + (r - 1) * z245 + (r*r - 1) * z256 + (r*r - 1) * z257 + (-r*r + 2*r - 1) * z345 + (-r*r*r + r*r + r - 1) * z356 + (-r*r*r + r*r + r - 1) * z357 + (r - 1) * z359 + (-r*r*r + r*r + r - 1) * z456 + (-r*r*r + r*r + r - 1) * z457 + (r - 1) * z458 + (r - 1) * z459 + (-r*r*r*r + 2*r*r - 1) * z567 + (r*r - 1) * z568 + (r*r - 1) * z569)
  have d87 : t 0 1 5 + t 0 2 5 + t 0 3 5 + t 0 5 7 + t 0 5 8 + t 0 5 9 + (-1) * t 1 6 7 + t 2 3 5 + t 2 5 8 + t 2 5 9 + t 3 5 8 + t 5 7 8 + t 5 7 9 + t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e25_5 + (-1) * e23_1 + (-1) * z045 + (-1) * z056 + (-1) * z125 + (-1) * z135 + (-1) * z145 + (-1) * z158 + (-1) * z159 + (-1) * z245 + (-1) * z256 + (-1) * z257 + (-1) * z345 + (-1) * z356 + (-1) * z357 + (-1) * z359 + (-1) * z456 + (-1) * z457 + (-1) * z458 + (-1) * z459 + (-1) * z567 + (-1) * z568 + (-1) * z569)
  have d88 : (r - 1) * t 0 1 5 + (-1) * t 0 1 6 + (r*r - 1) * t 0 1 7 + (r*r - 1) * t 1 3 8 + (r*r - 1) * t 1 4 6 + (-r*r - r) * t 1 6 7 + (r*r*r + r*r - r - 1) * t 1 6 8 + (-1) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d72 + (-r*r + 1) * e23_1 + (r*r - 1) * z156)
  have d89 : (-r + 1) * t 0 1 7 + (r - 1) * t 0 2 5 + (r - 1) * t 0 2 6 + (-r + 1) * t 0 3 7 + (r*r - r) * t 0 5 7 + t 0 7 8 + t 0 7 9 + (-r*r + r) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (-r + 1) * t 2 7 8 + (-r + 1) * t 3 7 8 + (-r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d64 + (-r*r + 2*r - 1) * e23_1 + (r*r - 2*r + 1) * z156)
  have d90 : (-r + 1) * t 0 1 7 + (r - 1) * t 0 2 5 + (r - 1) * t 0 2 6 + (-r + 1) * t 0 3 7 + (r*r - r) * t 0 5 7 + (-r*r + 1) * t 0 7 8 + t 0 7 9 + (-r*r + r) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (r*r*r - r*r - r + 1) * t 2 7 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (r*r*r - r*r - r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (r*r*r*r - 2*r*r + 1) * t 6 7 8 + (-r*r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d62 + (-r*r + 2*r - 1) * e23_1 + (r*r - 2*r + 1) * z156)
  have d91 : (-r + 1) * t 0 1 5 + t 0 1 6 + (-r*r + 1) * t 0 1 7 + (-r + 1) * t 1 3 8 + (-r*r*r + r) * t 1 6 7 + (-r*r*r + r) * t 1 6 8 + (r*r - r + 1) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d81 + (-r*r*r + r*r + r - 1) * d82)
  have d92 : t 0 1 5 + t 0 1 6 + t 0 1 7 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d83 + (-1) * d82)
  have d93 : t 0 1 6 + t 0 2 6 + (-1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + t 1 6 7 + t 2 6 8 + t 2 6 9 + t 4 6 9 + (-1) * t 5 7 9 + t 6 7 8 + t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d54 + (-1) * d82)
  have d94 : (-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r + 1) * t 2 6 8 + (-r + 1) * t 2 6 9 + (-r + 1) * t 4 6 9 + (r*r - 1) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d55 + (-r*r + 2*r - 1) * d82)
  have d95 : r * t 1 6 8 + (-1) * t 1 8 9 + (-1) * t 2 3 4 + (-r) * t 4 6 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d76 + r * d82)
  exact ⟨d57, d58, d60, d61, d63, d66, d68, d69, d70, d74, d75, d77, d78, d79, d80, d82, d84, d85, d86, d87, d88, d89, d90, d91, d92, d93, d94, d95⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem core4 {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (r : A) (h0 : r ≠ 0) (h1 : r - 1 ≠ 0)
    (h2 : r + 1 ≠ 0) (t : Fin 10 → Fin 10 → Fin 10 → A)
    (d78 : r * t 1 4 6 + t 1 8 9 + t 2 3 4 + (-1) * t 4 6 9 = 0) (d82 : t 1 4 6 + t 1 6 8 = 0)
    (d88 : (r - 1) * t 0 1 5 + (-1) * t 0 1 6 + (r*r - 1) * t 0 1 7 + (r*r - 1) * t 1 3 8 + (r*r - 1) * t 1 4 6 + (-r*r - r) * t 1 6 7 + (r*r*r + r*r - r - 1) * t 1 6 8 + (-1) * t 1 8 9 = 0)
    (d77 : (-1) * t 1 4 6 + (-1) * t 2 3 4 + t 2 8 9 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0)
    (d52 : (-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + (-r*r + 1) * t 0 6 8 + t 0 6 9 + (r*r*r - 2*r + 1) * t 1 4 6 + (r*r*r - r*r - r + 1) * t 1 6 7 + (r*r*r - r*r - r + 1) * t 1 6 8 + (r*r*r - r*r - r + 1) * t 2 6 8 + (-r + 1) * t 2 6 9 + (-r*r - r + 1) * t 4 6 9 + (r*r - 1) * t 5 7 9 + (r*r*r*r - 2*r*r + 1) * t 6 7 8 + (-r*r + 1) * t 6 8 9 = 0)
    (d60 : (r - 1) * t 0 1 6 + (r - 1) * t 0 2 6 + (-r*r + 1) * t 0 5 7 + (r*r - 1) * t 0 6 8 + (-1) * t 0 6 9 + (r - 1) * t 1 4 6 + (r*r - 1) * t 1 6 7 + (r*r - 1) * t 1 6 8 + (r*r - 1) * t 2 6 8 + (-1) * t 2 6 9 + (-1) * t 4 6 9 + (r + 1) * t 5 7 9 + (r*r*r + r*r - r - 1) * t 6 7 8 + (-r - 1) * t 6 8 9 = 0)
    (d68 : (-r) * t 1 4 6 + (-1) * t 1 8 9 = 0)
    (d79 : (-r + 1) * t 0 1 5 + t 0 1 6 + t 0 1 7 + (-r + 1) * t 1 3 8 + (r*r*r - r*r - r + 1) * t 1 4 6 + r * t 1 6 7 + (-r*r + 1) * t 1 6 8 + (r*r - r + 1) * t 1 8 9 = 0)
    (d92 : t 0 1 5 + t 0 1 6 + t 0 1 7 = 0)
    (d91 : (-r + 1) * t 0 1 5 + t 0 1 6 + (-r*r + 1) * t 0 1 7 + (-r + 1) * t 1 3 8 + (-r*r*r + r) * t 1 6 7 + (-r*r*r + r) * t 1 6 8 + (r*r - r + 1) * t 1 8 9 = 0)
    (d89 : (-r + 1) * t 0 1 7 + (r - 1) * t 0 2 5 + (r - 1) * t 0 2 6 + (-r + 1) * t 0 3 7 + (r*r - r) * t 0 5 7 + t 0 7 8 + t 0 7 9 + (-r*r + r) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (-r + 1) * t 2 7 8 + (-r + 1) * t 3 7 8 + (-r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + t 7 8 9 = 0)
    (d90 : (-r + 1) * t 0 1 7 + (r - 1) * t 0 2 5 + (r - 1) * t 0 2 6 + (-r + 1) * t 0 3 7 + (r*r - r) * t 0 5 7 + (-r*r + 1) * t 0 7 8 + t 0 7 9 + (-r*r + r) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (r*r*r - r*r - r + 1) * t 2 7 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (r*r*r - r*r - r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (r*r*r*r - 2*r*r + 1) * t 6 7 8 + (-r*r + 1) * t 7 8 9 = 0)
    (d93 : t 0 1 6 + t 0 2 6 + (-1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + t 1 6 7 + t 2 6 8 + t 2 6 9 + t 4 6 9 + (-1) * t 5 7 9 + t 6 7 8 + t 6 8 9 = 0)
    (e24_6 : E24_6 r t) (z246 : t 2 4 6 = 0) (z256 : t 2 5 6 = 0) (z267 : t 2 6 7 = 0)
    (z456 : t 4 5 6 = 0) (z467 : t 4 6 7 = 0) (z468 : t 4 6 8 = 0) (z567 : t 5 6 7 = 0)
    (z568 : t 5 6 8 = 0) (e27_8 : E27_8 r t) (z018 : t 0 1 8 = 0) (z048 : t 0 4 8 = 0)
    (z128 : t 1 2 8 = 0) (z148 : t 1 4 8 = 0) (z158 : t 1 5 8 = 0) (z178 : t 1 7 8 = 0)
    (z248 : t 2 4 8 = 0) (z348 : t 3 4 8 = 0) (z368 : t 3 6 8 = 0) (z389 : t 3 8 9 = 0)
    (z458 : t 4 5 8 = 0) (z478 : t 4 7 8 = 0) (z489 : t 4 8 9 = 0)
    (d53 : t 0 2 6 + (-1) * t 0 5 7 + t 0 6 8 + t 2 6 8 + t 6 7 8 = 0)
    (d94 : (-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r + 1) * t 2 6 8 + (-r + 1) * t 2 6 9 + (-r + 1) * t 4 6 9 + (r*r - 1) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + t 6 8 9 = 0)
    (e17_8 : E17_8 r t) (e29_8 : E29_8 r t) (e14_8 : E14_8 r t) (e28_8 : E28_8 r t) (e25_8 : E25_8 r t)
    (e16_8 : E16_8 r t) (e23_8 : E23_8 r t)
    (d61 : (-1) * t 0 2 5 + (-1) * t 0 2 6 + t 0 7 8 + t 2 7 8 + t 5 7 8 + t 6 7 8 = 0)
    (d74 : (-r*r + r) * t 0 1 6 + (r - 1) * t 0 2 3 + (r - 1) * t 0 3 5 + (r*r - 1) * t 0 3 7 + (-1) * t 0 3 8 + (r - 1) * t 1 3 8 + (r*r*r*r - r*r*r - r*r + r) * t 1 6 7 + (-r*r + 2*r - 1) * t 1 8 9 + (-r*r + 2*r - 1) * t 2 3 4 + (r*r*r - 2*r*r + r) * t 2 3 5 + (r - 1) * t 2 3 8 + (r - 1) * t 3 5 8 + (r*r - 1) * t 3 7 8 = 0)
    (e4_8 : E4_8 r t)
    (d69 : r * t 0 1 6 + (-1) * t 0 2 3 + (r - 1) * t 0 3 5 + (-1) * t 0 3 7 + (-1) * t 0 3 8 + (-1) * t 1 3 8 + r * t 1 6 7 + (r - 1) * t 1 8 9 + (r - 1) * t 2 3 4 + r * t 2 3 5 + (-1) * t 2 3 8 + (r - 1) * t 3 5 8 + (-1) * t 3 7 8 = 0)
    :
    ((-r) * t 1 6 8 + t 1 8 9 + t 2 3 4 + (-1) * t 4 6 9 = 0) ∧
    (t 1 6 8 + (-1) * t 2 3 4 + t 2 8 9 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0) ∧
    (r * t 1 6 8 + (-1) * t 1 8 9 = 0) ∧
    ((-r*r + r) * t 0 1 5 + (-r*r) * t 0 1 6 + (r*r - 1) * t 1 3 8 + (-r*r - r) * t 1 6 7 + (r*r*r - r) * t 1 6 8 + (-1) * t 1 8 9 = 0) ∧
    (t 0 1 6 + t 0 2 6 + (-1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + t 1 6 7 + t 2 6 9 + t 4 6 9 + (-1) * t 5 7 9 + t 6 8 9 = 0) ∧
    (t 0 2 6 + (-1) * t 0 5 7 + t 0 6 8 = 0) ∧ (t 2 5 8 + t 2 7 8 + t 5 7 8 = 0) ∧
    (t 0 2 8 + t 0 3 8 + t 0 5 8 + t 0 6 8 + t 0 7 8 + t 0 8 9 + t 1 3 8 + t 1 6 8 + t 1 8 9 + t 2 3 8 + t 2 5 8 + t 2 7 8 + t 2 8 9 + t 3 5 8 + t 3 7 8 + t 5 7 8 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0) ∧
    (t 0 2 8 + (-r + 1) * t 0 3 8 + t 0 5 8 + (-r*r + 1) * t 0 6 8 + t 0 7 8 + t 0 8 9 + (-r + 1) * t 1 3 8 + (-r*r + 1) * t 1 6 8 + t 1 8 9 + (-r + 1) * t 2 3 8 + t 2 5 8 + t 2 7 8 + t 2 8 9 + (-r + 1) * t 3 5 8 + (-r + 1) * t 3 7 8 + t 5 7 8 + t 5 8 9 + (-r*r + 1) * t 6 8 9 + t 7 8 9 = 0) ∧
    ((r - 1) * t 0 1 5 + (r - 1) * t 0 1 6 + (r - 1) * t 0 2 5 + (r - 1) * t 0 2 6 + (-r + 1) * t 0 3 7 + (r*r - r) * t 0 5 7 + (-r*r + 1) * t 0 7 8 + t 0 7 9 + (-r*r + r) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (r*r*r - r*r - r + 1) * t 2 7 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (-r*r*r*r + r*r*r + r*r - r) * t 5 7 8 + (r*r - r) * t 5 7 9 + (-r*r + 1) * t 7 8 9 = 0) ∧
    ((r - 1) * t 0 1 5 + (r - 1) * t 0 1 6 + (r - 1) * t 0 2 5 + (r - 1) * t 0 2 6 + (-r + 1) * t 0 3 7 + (r*r - r) * t 0 5 7 + t 0 7 8 + t 0 7 9 + (-r*r + r) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (-r + 1) * t 2 7 8 + (-r + 1) * t 3 7 8 + (r*r - r) * t 5 7 8 + (r*r - r) * t 5 7 9 + t 7 8 9 = 0) ∧
    ((-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r + 1) * t 2 6 9 + (-r + 1) * t 4 6 9 + (r*r - r) * t 5 7 8 + (r*r - 1) * t 5 7 9 + t 6 8 9 = 0) ∧
    ((r - 1) * t 0 2 8 + (r - 1) * t 0 3 8 + (r - 1) * t 0 5 8 + (r*r - 1) * t 0 6 8 + (r*r - 1) * t 0 7 8 + (-1) * t 0 8 9 + (r - 1) * t 1 3 8 + (r*r - 1) * t 1 6 8 + (-1) * t 1 8 9 + (r - 1) * t 2 3 8 + (r - 1) * t 2 5 8 + (r*r - 1) * t 2 7 8 + (-1) * t 2 8 9 + (r - 1) * t 3 5 8 + (r*r - 1) * t 3 7 8 + (-r*r*r + r*r + r - 1) * t 5 7 8 + (-1) * t 5 8 9 + (-r - 1) * t 6 8 9 + (-r - 1) * t 7 8 9 = 0) ∧
    ((r - 1) * t 0 1 6 + (r - 1) * t 0 2 6 + (-r*r + 1) * t 0 5 7 + (r*r - 1) * t 0 6 8 + (-1) * t 0 6 9 + (r*r - 1) * t 1 6 7 + (r*r - r) * t 1 6 8 + (-1) * t 2 6 9 + (-1) * t 4 6 9 + (-r*r*r + r) * t 5 7 8 + (r + 1) * t 5 7 9 + (-r - 1) * t 6 8 9 = 0) ∧
    (t 0 2 8 + (-r + 1) * t 0 3 8 + (-r + 1) * t 0 5 8 + (-r*r + 1) * t 0 6 8 + (-r*r + 1) * t 0 7 8 + t 0 8 9 + (-r + 1) * t 1 3 8 + (-r*r + 1) * t 1 6 8 + t 1 8 9 + (-r + 1) * t 2 3 8 + (-r + 1) * t 2 5 8 + (-r*r + 1) * t 2 7 8 + t 2 8 9 + (r*r - 2*r + 1) * t 3 5 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (-r*r*r*r + r*r*r - r + 1) * t 5 7 8 + (-r + 1) * t 5 8 9 + (-r*r + 1) * t 6 8 9 + (-r*r + 1) * t 7 8 9 = 0) ∧
    ((-1) * t 0 2 5 + (-1) * t 0 2 6 + t 0 7 8 + t 2 7 8 = 0) ∧
    ((-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + (-r*r + 1) * t 0 6 8 + t 0 6 9 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r + 1) * t 2 6 9 + (-r*r - r + 1) * t 4 6 9 + (-r*r*r*r + r*r*r + r*r - r) * t 5 7 8 + (r*r - 1) * t 5 7 9 + (-r*r + 1) * t 6 8 9 = 0) ∧
    ((-r*r + r) * t 0 1 6 + (r - 1) * t 0 2 3 + (r - 1) * t 0 3 5 + (r*r - 1) * t 0 3 7 + (-1) * t 0 3 8 + (r*r*r*r - r*r*r - r*r + r) * t 1 6 7 + (-r*r + r) * t 1 8 9 + (-r*r + 2*r - 1) * t 2 3 4 + (r*r*r - 2*r*r + r) * t 2 3 5 + (r - 1) * t 2 3 8 + (r - 1) * t 3 5 8 + (r*r - 1) * t 3 7 8 = 0) ∧
    ((-r + 1) * t 0 2 8 + (-r + 1) * t 0 3 8 + (-r + 1) * t 0 5 8 + (-r*r + 1) * t 0 6 8 + (-r*r + 1) * t 0 7 8 + t 0 8 9 + (r*r*r - r*r - r + 1) * t 1 6 8 + (-r*r + r) * t 1 8 9 + (r*r - 2*r + 1) * t 2 3 8 + (r*r - 2*r + 1) * t 2 5 8 + (r*r*r - r*r - r + 1) * t 2 7 8 + (-r + 1) * t 2 8 9 + (r*r - 2*r + 1) * t 3 5 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (-r*r*r*r + 2*r*r*r - 2*r + 1) * t 5 7 8 + (-r + 1) * t 5 8 9 + (-r*r + 1) * t 6 8 9 + (-r*r + 1) * t 7 8 9 = 0) ∧
    ((r - 1) * t 0 1 5 + r * t 0 1 6 + (-r*r + 1) * t 1 6 7 + (-r*r + 1) * t 1 6 8 + r * t 1 8 9 = 0) ∧
    (r * t 0 1 6 + (-1) * t 0 2 3 + (r - 1) * t 0 3 5 + (-1) * t 0 3 7 + (-1) * t 0 3 8 + r * t 1 6 7 + r * t 1 8 9 + (r - 1) * t 2 3 4 + r * t 2 3 5 + (-1) * t 2 3 8 + (r - 1) * t 3 5 8 + (-1) * t 3 7 8 = 0) ∧
    ((r - 1) * t 0 2 8 + (r - 1) * t 0 3 8 + (r - 1) * t 0 5 8 + (-r*r*r + r*r - 1) * t 0 6 8 + (r*r - 1) * t 0 7 8 + (r*r - 1) * t 0 8 9 + (-r*r*r + r*r - 1) * t 1 6 8 + (r*r - r) * t 1 8 9 + (r - 1) * t 2 3 8 + (r - 1) * t 2 5 8 + (r*r - 1) * t 2 7 8 + (r*r - 1) * t 2 8 9 + (r - 1) * t 3 5 8 + (r*r - 1) * t 3 7 8 + (r*r*r*r - r*r*r + r*r + r - 1) * t 5 7 8 + (r*r - 1) * t 5 8 9 + (-r*r*r*r + r*r - r - 1) * t 6 8 9 + (r*r*r + r*r - r - 1) * t 7 8 9 = 0) ∧
    ((-1) * t 0 1 5 + t 1 6 7 + (-r*r + 1) * t 1 6 8 + r * t 1 8 9 = 0) := by
  unfold E24_6 at e24_6 ; unfold E27_8 at e27_8 ; unfold E17_8 at e17_8 ; unfold E29_8 at e29_8 ;
  unfold E14_8 at e14_8 ; unfold E28_8 at e28_8 ; unfold E25_8 at e25_8 ; unfold E16_8 at e16_8 ;
  unfold E23_8 at e23_8 ; unfold E4_8 at e4_8
  have d96 : (-r) * t 1 6 8 + t 1 8 9 + t 2 3 4 + (-1) * t 4 6 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d78 + (-r) * d82)
  have d97 : (r - 1) * t 0 1 5 + (-1) * t 0 1 6 + (r*r - 1) * t 0 1 7 + (r*r - 1) * t 1 3 8 + (-r*r - r) * t 1 6 7 + (r*r*r - r) * t 1 6 8 + (-1) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d88 + (-r*r + 1) * d82)
  have d98 : t 1 6 8 + (-1) * t 2 3 4 + t 2 8 9 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d77 + 1 * d82)
  have d99 : (-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + (-r*r + 1) * t 0 6 8 + t 0 6 9 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (r*r*r - r*r - r + 1) * t 2 6 8 + (-r + 1) * t 2 6 9 + (-r*r - r + 1) * t 4 6 9 + (r*r - 1) * t 5 7 9 + (r*r*r*r - 2*r*r + 1) * t 6 7 8 + (-r*r + 1) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d52 + (-r*r*r + 2*r - 1) * d82)
  have d100 : (r - 1) * t 0 1 6 + (r - 1) * t 0 2 6 + (-r*r + 1) * t 0 5 7 + (r*r - 1) * t 0 6 8 + (-1) * t 0 6 9 + (r*r - 1) * t 1 6 7 + (r*r - r) * t 1 6 8 + (r*r - 1) * t 2 6 8 + (-1) * t 2 6 9 + (-1) * t 4 6 9 + (r + 1) * t 5 7 9 + (r*r*r + r*r - r - 1) * t 6 7 8 + (-r - 1) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d60 + (-r + 1) * d82)
  have d101 : r * t 1 6 8 + (-1) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d68 + r * d82)
  have d102 : (-r + 1) * t 0 1 5 + t 0 1 6 + t 0 1 7 + (-r + 1) * t 1 3 8 + r * t 1 6 7 + (-r*r*r + r) * t 1 6 8 + (r*r - r + 1) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d79 + (-r*r*r + r*r + r - 1) * d82)
  have d103 : (-r*r + r) * t 0 1 5 + (-r*r) * t 0 1 6 + (r*r - 1) * t 1 3 8 + (-r*r - r) * t 1 6 7 + (r*r*r - r) * t 1 6 8 + (-1) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d97 + (-r*r + 1) * d92)
  have d104 : (-r) * t 0 1 5 + (-r + 1) * t 1 3 8 + r * t 1 6 7 + (-r*r*r + r) * t 1 6 8 + (r*r - r + 1) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d102 + (-1) * d92)
  have d105 : (r*r - r) * t 0 1 5 + r*r * t 0 1 6 + (-r + 1) * t 1 3 8 + (-r*r*r + r) * t 1 6 7 + (-r*r*r + r) * t 1 6 8 + (r*r - r + 1) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d91 + (r*r - 1) * d92)
  have d106 : (r - 1) * t 0 1 5 + (r - 1) * t 0 1 6 + (r - 1) * t 0 2 5 + (r - 1) * t 0 2 6 + (-r + 1) * t 0 3 7 + (r*r - r) * t 0 5 7 + t 0 7 8 + t 0 7 9 + (-r*r + r) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (-r + 1) * t 2 7 8 + (-r + 1) * t 3 7 8 + (-r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (-r*r + 1) * t 6 7 8 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d89 + (r - 1) * d92)
  have d107 : (r - 1) * t 0 1 5 + (r - 1) * t 0 1 6 + (r - 1) * t 0 2 5 + (r - 1) * t 0 2 6 + (-r + 1) * t 0 3 7 + (r*r - r) * t 0 5 7 + (-r*r + 1) * t 0 7 8 + t 0 7 9 + (-r*r + r) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (r*r*r - r*r - r + 1) * t 2 7 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (r*r*r - r*r - r + 1) * t 5 7 8 + (r*r - r) * t 5 7 9 + (r*r*r*r - 2*r*r + 1) * t 6 7 8 + (-r*r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d90 + (r - 1) * d92)
  have d108 : t 0 1 6 + t 0 2 6 + (-1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + t 1 6 7 + t 2 6 9 + t 4 6 9 + (-1) * t 5 7 9 + t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d93 + (-1) * e24_6 + 1 * z246 + 1 * z256 + 1 * z267 + 1 * z456 + 1 * z467 + 1 * z468 + 1 * z567 + 1 * z568)
  have d109 : (-r + 1) * t 0 2 8 + (-r + 1) * t 0 3 8 + (-r + 1) * t 0 5 8 + (-r*r + 1) * t 0 6 8 + (-r*r + 1) * t 0 7 8 + t 0 8 9 + (r*r - 2*r + 1) * t 1 3 8 + (r*r*r - r*r - r + 1) * t 1 6 8 + (-r + 1) * t 1 8 9 + (r*r - 2*r + 1) * t 2 3 8 + (r*r - 2*r + 1) * t 2 5 8 + (r*r*r - r*r - r + 1) * t 2 7 8 + (-r + 1) * t 2 8 9 + (r*r - 2*r + 1) * t 3 5 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (r*r*r - r*r - r + 1) * t 5 7 8 + (-r + 1) * t 5 8 9 + (r*r*r*r - r*r*r - r*r + r) * t 6 7 8 + (-r*r + 1) * t 6 8 9 + (-r*r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e27_8 + (-r*r*r + r*r + r - 1) * e24_6 + (r - 1) * z018 + (r - 1) * z048 + (-r*r + 2*r - 1) * z128 + (-r*r + 2*r - 1) * z148 + (-r*r + 2*r - 1) * z158 + (-r*r*r + r*r + r - 1) * z178 + (-r*r + 2*r - 1) * z248 + (-r*r + 2*r - 1) * z348 + (-r*r*r + r*r + r - 1) * z368 + (r - 1) * z389 + (-r*r + 2*r - 1) * z458 + (-r*r*r + r*r + r - 1) * z478 + (r - 1) * z489 + (r*r*r - r*r - r + 1) * z246 + (r*r*r - r*r - r + 1) * z256 + (r*r*r - r*r - r + 1) * z267 + (r*r*r - r*r - r + 1) * z456 + (r*r*r - r*r - r + 1) * z467 + (r*r*r - r*r - r + 1) * z567)
  have d110 : t 0 2 6 + (-1) * t 0 5 7 + t 0 6 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d53 + (-1) * e24_6 + 1 * z246 + 1 * z256 + 1 * z267 + 1 * z456 + 1 * z467 + 1 * z468 + 1 * z567 + 1 * z568)
  have d111 : (-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r + 1) * t 2 6 9 + (-r + 1) * t 4 6 9 + (r*r - 1) * t 5 7 9 + (-r*r + r) * t 6 7 8 + t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d94 + (r - 1) * e24_6 + (-r + 1) * z246 + (-r + 1) * z256 + (-r + 1) * z267 + (-r + 1) * z456 + (-r + 1) * z467 + (-r + 1) * z468 + (-r + 1) * z567 + (-r + 1) * z568)
  have d112 : t 0 2 8 + (-r + 1) * t 0 3 8 + (-r + 1) * t 0 5 8 + (-r*r + 1) * t 0 6 8 + (-r*r + 1) * t 0 7 8 + t 0 8 9 + (-r + 1) * t 1 3 8 + (-r*r + 1) * t 1 6 8 + t 1 8 9 + (-r + 1) * t 2 3 8 + (-r + 1) * t 2 5 8 + (-r*r + 1) * t 2 7 8 + t 2 8 9 + (r*r - 2*r + 1) * t 3 5 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (r*r*r - r*r - r + 1) * t 5 7 8 + (-r + 1) * t 5 8 9 + (r*r*r*r - r*r) * t 6 7 8 + (-r*r + 1) * t 6 8 9 + (-r*r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e17_8 + (r*r - 1) * e24_6 + (-1) * z018 + (r - 1) * z048 + (-1) * z128 + (r - 1) * z148 + (r - 1) * z158 + (r*r - 1) * z178 + (r - 1) * z248 + (-r*r + 2*r - 1) * z348 + (-r*r*r + r*r + r - 1) * z368 + (r - 1) * z389 + (-r*r + 2*r - 1) * z458 + (-r*r*r + r) * z468 + (-r*r*r + r*r + r - 1) * z478 + (r - 1) * z489 + (-r*r*r + r) * z568 + (-r*r + 1) * z246 + (-r*r + 1) * z256 + (-r*r + 1) * z267 + (-r*r + 1) * z456 + (-r*r + 1) * z467 + (-r*r + 1) * z567)
  have d113 : (-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + (-r*r + 1) * t 0 6 8 + t 0 6 9 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r + 1) * t 2 6 9 + (-r*r - r + 1) * t 4 6 9 + (r*r - 1) * t 5 7 9 + (r*r*r*r - r*r*r - r*r + r) * t 6 7 8 + (-r*r + 1) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d99 + (-r*r*r + r*r + r - 1) * e24_6 + (r*r*r - r*r - r + 1) * z246 + (r*r*r - r*r - r + 1) * z256 + (r*r*r - r*r - r + 1) * z267 + (r*r*r - r*r - r + 1) * z456 + (r*r*r - r*r - r + 1) * z467 + (r*r*r - r*r - r + 1) * z468 + (r*r*r - r*r - r + 1) * z567 + (r*r*r - r*r - r + 1) * z568)
  have d114 : (r - 1) * t 0 2 8 + (r - 1) * t 0 3 8 + (r - 1) * t 0 5 8 + (-r*r*r + r*r - 1) * t 0 6 8 + (r*r - 1) * t 0 7 8 + (r*r - 1) * t 0 8 9 + (r - 1) * t 1 3 8 + (-r*r*r + r*r - 1) * t 1 6 8 + (r*r - 1) * t 1 8 9 + (r - 1) * t 2 3 8 + (r - 1) * t 2 5 8 + (r*r - 1) * t 2 7 8 + (r*r - 1) * t 2 8 9 + (r - 1) * t 3 5 8 + (r*r - 1) * t 3 7 8 + (r*r - 1) * t 5 7 8 + (r*r - 1) * t 5 8 9 + (-r*r*r*r + r*r*r - r) * t 6 7 8 + (-r*r*r*r + r*r - r - 1) * t 6 8 9 + (r*r*r + r*r - r - 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 1 0 (by norm_num) (by linear_combination 1 * e29_8 + (r*r*r*r - 2*r*r*r + r*r + r - 1) * e24_6 + (-r*r + 2*r - 1) * z018 + (-r*r + 2*r - 1) * z048 + (-r*r + 2*r - 1) * z128 + (-r*r + 2*r - 1) * z148 + (-r*r + 2*r - 1) * z158 + (-r*r*r + r*r + r - 1) * z178 + (-r*r + 2*r - 1) * z248 + (-r*r + 2*r - 1) * z348 + (r*r*r*r - 2*r*r*r + r*r + r - 1) * z368 + (-r*r*r + r*r + r - 1) * z389 + (-r*r + 2*r - 1) * z458 + (-r*r*r + r*r + r - 1) * z478 + (-r*r*r + r*r + r - 1) * z489 + (-r*r*r*r + 2*r*r*r - r*r - r + 1) * z246 + (-r*r*r*r + 2*r*r*r - r*r - r + 1) * z256 + (-r*r*r*r + 2*r*r*r - r*r - r + 1) * z267 + (-r*r*r*r + 2*r*r*r - r*r - r + 1) * z456 + (-r*r*r*r + 2*r*r*r - r*r - r + 1) * z467 + (-r*r*r*r + 2*r*r*r - r*r - r + 1) * z567)
  have d115 : t 2 5 8 + t 2 7 8 + t 5 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e14_8 + (-1) * e24_6 + 1 * z246 + 1 * z256 + 1 * z267 + 1 * z456 + 1 * z467 + 1 * z468 + 1 * z567)
  have d116 : (r - 1) * t 0 2 8 + (r - 1) * t 0 3 8 + (r - 1) * t 0 5 8 + (r*r - 1) * t 0 6 8 + (r*r - 1) * t 0 7 8 + (-1) * t 0 8 9 + (r - 1) * t 1 3 8 + (r*r - 1) * t 1 6 8 + (-1) * t 1 8 9 + (r - 1) * t 2 3 8 + (r - 1) * t 2 5 8 + (r*r - 1) * t 2 7 8 + (-1) * t 2 8 9 + (r - 1) * t 3 5 8 + (r*r - 1) * t 3 7 8 + (r*r - 1) * t 5 7 8 + (-1) * t 5 8 9 + (r*r*r - r) * t 6 7 8 + (-r - 1) * t 6 8 9 + (-r - 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 1 0 (by norm_num) (by linear_combination 1 * e28_8 + (-r*r*r + r*r + r - 1) * e24_6 + (-r*r + 2*r - 1) * z018 + (-r*r + 2*r - 1) * z048 + (-r*r + 2*r - 1) * z128 + (-r*r + 2*r - 1) * z148 + (-r*r + 2*r - 1) * z158 + (-r*r*r + r*r + r - 1) * z178 + (-r*r + 2*r - 1) * z248 + (-r*r + 2*r - 1) * z348 + (-r*r*r + r*r + r - 1) * z368 + (r - 1) * z389 + (-r*r + 2*r - 1) * z458 + (-r*r*r + r*r + r - 1) * z478 + (r - 1) * z489 + (r*r*r - r*r - r + 1) * z246 + (r*r*r - r*r - r + 1) * z256 + (r*r*r - r*r - r + 1) * z267 + (r*r*r - r*r - r + 1) * z456 + (r*r*r - r*r - r + 1) * z467 + (r*r*r - r*r - r + 1) * z567)
  have d117 : t 0 2 8 + t 0 3 8 + t 0 5 8 + t 0 6 8 + t 0 7 8 + t 0 8 9 + t 1 3 8 + t 1 6 8 + t 1 8 9 + t 2 3 8 + t 2 5 8 + t 2 7 8 + t 2 8 9 + t 3 5 8 + t 3 7 8 + t 5 7 8 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e25_8 + (-1) * e24_6 + (-1) * z018 + (-1) * z048 + (-1) * z128 + (-1) * z148 + (-1) * z158 + (-1) * z178 + (-1) * z248 + (-1) * z348 + (-1) * z368 + (-1) * z389 + (-1) * z458 + (-1) * z478 + (-1) * z489 + 1 * z246 + 1 * z256 + 1 * z267 + 1 * z456 + 1 * z467 + 1 * z567)
  have d118 : (r - 1) * t 0 1 6 + (r - 1) * t 0 2 6 + (-r*r + 1) * t 0 5 7 + (r*r - 1) * t 0 6 8 + (-1) * t 0 6 9 + (r*r - 1) * t 1 6 7 + (r*r - r) * t 1 6 8 + (-1) * t 2 6 9 + (-1) * t 4 6 9 + (r + 1) * t 5 7 9 + (r*r*r - r) * t 6 7 8 + (-r - 1) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d100 + (-r*r + 1) * e24_6 + (r*r - 1) * z246 + (r*r - 1) * z256 + (r*r - 1) * z267 + (r*r - 1) * z456 + (r*r - 1) * z467 + (r*r - 1) * z468 + (r*r - 1) * z567 + (r*r - 1) * z568)
  have d119 : t 0 2 8 + (-r + 1) * t 0 3 8 + t 0 5 8 + (-r*r + 1) * t 0 6 8 + t 0 7 8 + t 0 8 9 + (-r + 1) * t 1 3 8 + (-r*r + 1) * t 1 6 8 + t 1 8 9 + (-r + 1) * t 2 3 8 + t 2 5 8 + t 2 7 8 + t 2 8 9 + (-r + 1) * t 3 5 8 + (-r + 1) * t 3 7 8 + t 5 7 8 + t 5 8 9 + (-r*r + 1) * t 6 8 9 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e16_8 + (r*r - 1) * e24_6 + (-1) * z018 + (-1) * z048 + (-1) * z128 + (-1) * z148 + (-1) * z158 + (-1) * z178 + (-1) * z248 + (r - 1) * z348 + (-r*r*r + r*r + r - 1) * z368 + (r - 1) * z389 + (-1) * z458 + (-1) * z478 + (-1) * z489 + (-r*r + 1) * z246 + (-r*r + 1) * z256 + (-r*r + 1) * z267 + (-r*r + 1) * z456 + (-r*r + 1) * z467 + (-r*r + 1) * z567)
  have d120 : (r - 1) * t 0 1 5 + (r - 1) * t 0 1 6 + (r - 1) * t 0 2 5 + (r - 1) * t 0 2 6 + (-r + 1) * t 0 3 7 + (r*r - r) * t 0 5 7 + (-r*r + 1) * t 0 7 8 + t 0 7 9 + (-r*r + r) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (r*r*r - r*r - r + 1) * t 2 7 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (-r*r*r*r + r*r*r + r*r - r) * t 5 7 8 + (r*r - r) * t 5 7 9 + (-r*r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d107 + (-r*r*r*r + 2*r*r - 1) * e23_8 + (r*r*r*r - 2*r*r + 1) * z568)
  have d121 : (r - 1) * t 0 1 5 + (r - 1) * t 0 1 6 + (r - 1) * t 0 2 5 + (r - 1) * t 0 2 6 + (-r + 1) * t 0 3 7 + (r*r - r) * t 0 5 7 + t 0 7 8 + t 0 7 9 + (-r*r + r) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (-r + 1) * t 2 7 8 + (-r + 1) * t 3 7 8 + (r*r - r) * t 5 7 8 + (r*r - r) * t 5 7 9 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d106 + (r*r - 1) * e23_8 + (-r*r + 1) * z568)
  have d122 : (-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r + 1) * t 2 6 9 + (-r + 1) * t 4 6 9 + (r*r - r) * t 5 7 8 + (r*r - 1) * t 5 7 9 + t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d111 + (r*r - r) * e23_8 + (-r*r + r) * z568)
  have d123 : (r - 1) * t 0 2 8 + (r - 1) * t 0 3 8 + (r - 1) * t 0 5 8 + (r*r - 1) * t 0 6 8 + (r*r - 1) * t 0 7 8 + (-1) * t 0 8 9 + (r - 1) * t 1 3 8 + (r*r - 1) * t 1 6 8 + (-1) * t 1 8 9 + (r - 1) * t 2 3 8 + (r - 1) * t 2 5 8 + (r*r - 1) * t 2 7 8 + (-1) * t 2 8 9 + (r - 1) * t 3 5 8 + (r*r - 1) * t 3 7 8 + (-r*r*r + r*r + r - 1) * t 5 7 8 + (-1) * t 5 8 9 + (-r - 1) * t 6 8 9 + (-r - 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d116 + (-r*r*r + r) * e23_8 + (r*r*r - r) * z568)
  have d124 : (-r + 1) * t 0 2 8 + (-r + 1) * t 0 3 8 + (-r + 1) * t 0 5 8 + (-r*r + 1) * t 0 6 8 + (-r*r + 1) * t 0 7 8 + t 0 8 9 + (r*r - 2*r + 1) * t 1 3 8 + (r*r*r - r*r - r + 1) * t 1 6 8 + (-r + 1) * t 1 8 9 + (r*r - 2*r + 1) * t 2 3 8 + (r*r - 2*r + 1) * t 2 5 8 + (r*r*r - r*r - r + 1) * t 2 7 8 + (-r + 1) * t 2 8 9 + (r*r - 2*r + 1) * t 3 5 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (-r*r*r*r + 2*r*r*r - 2*r + 1) * t 5 7 8 + (-r + 1) * t 5 8 9 + (-r*r + 1) * t 6 8 9 + (-r*r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d109 + (-r*r*r*r + r*r*r + r*r - r) * e23_8 + (r*r*r*r - r*r*r - r*r + r) * z568)
  have d125 : (r - 1) * t 0 1 6 + (r - 1) * t 0 2 6 + (-r*r + 1) * t 0 5 7 + (r*r - 1) * t 0 6 8 + (-1) * t 0 6 9 + (r*r - 1) * t 1 6 7 + (r*r - r) * t 1 6 8 + (-1) * t 2 6 9 + (-1) * t 4 6 9 + (-r*r*r + r) * t 5 7 8 + (r + 1) * t 5 7 9 + (-r - 1) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d118 + (-r*r*r + r) * e23_8 + (r*r*r - r) * z568)
  have d126 : (r - 1) * t 0 2 8 + (r - 1) * t 0 3 8 + (r - 1) * t 0 5 8 + (-r*r*r + r*r - 1) * t 0 6 8 + (r*r - 1) * t 0 7 8 + (r*r - 1) * t 0 8 9 + (r - 1) * t 1 3 8 + (-r*r*r + r*r - 1) * t 1 6 8 + (r*r - 1) * t 1 8 9 + (r - 1) * t 2 3 8 + (r - 1) * t 2 5 8 + (r*r - 1) * t 2 7 8 + (r*r - 1) * t 2 8 9 + (r - 1) * t 3 5 8 + (r*r - 1) * t 3 7 8 + (r*r*r*r - r*r*r + r*r + r - 1) * t 5 7 8 + (r*r - 1) * t 5 8 9 + (-r*r*r*r + r*r - r - 1) * t 6 8 9 + (r*r*r + r*r - r - 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d114 + (r*r*r*r - r*r*r + r) * e23_8 + (-r*r*r*r + r*r*r - r) * z568)
  have d127 : t 0 2 8 + (-r + 1) * t 0 3 8 + (-r + 1) * t 0 5 8 + (-r*r + 1) * t 0 6 8 + (-r*r + 1) * t 0 7 8 + t 0 8 9 + (-r + 1) * t 1 3 8 + (-r*r + 1) * t 1 6 8 + t 1 8 9 + (-r + 1) * t 2 3 8 + (-r + 1) * t 2 5 8 + (-r*r + 1) * t 2 7 8 + t 2 8 9 + (r*r - 2*r + 1) * t 3 5 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (-r*r*r*r + r*r*r - r + 1) * t 5 7 8 + (-r + 1) * t 5 8 9 + (-r*r + 1) * t 6 8 9 + (-r*r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d112 + (-r*r*r*r + r*r) * e23_8 + (r*r*r*r - r*r) * z568)
  have d128 : (-1) * t 0 2 5 + (-1) * t 0 2 6 + t 0 7 8 + t 2 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d61 + (-1) * e23_8 + 1 * z568)
  have d129 : (-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + (-r*r + 1) * t 0 6 8 + t 0 6 9 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r + 1) * t 2 6 9 + (-r*r - r + 1) * t 4 6 9 + (-r*r*r*r + r*r*r + r*r - r) * t 5 7 8 + (r*r - 1) * t 5 7 9 + (-r*r + 1) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d113 + (-r*r*r*r + r*r*r + r*r - r) * e23_8 + (r*r*r*r - r*r*r - r*r + r) * z568)
  have d130 : (-r*r + r) * t 0 1 6 + (r - 1) * t 0 2 3 + (r - 1) * t 0 3 5 + (r*r - 1) * t 0 3 7 + (-1) * t 0 3 8 + (r*r*r*r - r*r*r - r*r + r) * t 1 6 7 + (-r*r + r) * t 1 8 9 + (-r*r + 2*r - 1) * t 2 3 4 + (r*r*r - 2*r*r + r) * t 2 3 5 + (r - 1) * t 2 3 8 + (r - 1) * t 3 5 8 + (r*r - 1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d74 + (-r + 1) * e4_8 + (r - 1) * z389)
  have d131 : (-r + 1) * t 0 2 8 + (-r + 1) * t 0 3 8 + (-r + 1) * t 0 5 8 + (-r*r + 1) * t 0 6 8 + (-r*r + 1) * t 0 7 8 + t 0 8 9 + (r*r*r - r*r - r + 1) * t 1 6 8 + (-r*r + r) * t 1 8 9 + (r*r - 2*r + 1) * t 2 3 8 + (r*r - 2*r + 1) * t 2 5 8 + (r*r*r - r*r - r + 1) * t 2 7 8 + (-r + 1) * t 2 8 9 + (r*r - 2*r + 1) * t 3 5 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (-r*r*r*r + 2*r*r*r - 2*r + 1) * t 5 7 8 + (-r + 1) * t 5 8 9 + (-r*r + 1) * t 6 8 9 + (-r*r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d124 + (-r*r + 2*r - 1) * e4_8 + (r*r - 2*r + 1) * z389)
  have d132 : (r - 1) * t 0 1 5 + r * t 0 1 6 + (-r*r + 1) * t 1 6 7 + (-r*r + 1) * t 1 6 8 + r * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * d105 + (r - 1) * e4_8 + (-r + 1) * z389)
  have d133 : r * t 0 1 6 + (-1) * t 0 2 3 + (r - 1) * t 0 3 5 + (-1) * t 0 3 7 + (-1) * t 0 3 8 + r * t 1 6 7 + r * t 1 8 9 + (r - 1) * t 2 3 4 + r * t 2 3 5 + (-1) * t 2 3 8 + (r - 1) * t 3 5 8 + (-1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d69 + 1 * e4_8 + (-1) * z389)
  have d134 : (r - 1) * t 0 2 8 + (r - 1) * t 0 3 8 + (r - 1) * t 0 5 8 + (-r*r*r + r*r - 1) * t 0 6 8 + (r*r - 1) * t 0 7 8 + (r*r - 1) * t 0 8 9 + (-r*r*r + r*r - 1) * t 1 6 8 + (r*r - r) * t 1 8 9 + (r - 1) * t 2 3 8 + (r - 1) * t 2 5 8 + (r*r - 1) * t 2 7 8 + (r*r - 1) * t 2 8 9 + (r - 1) * t 3 5 8 + (r*r - 1) * t 3 7 8 + (r*r*r*r - r*r*r + r*r + r - 1) * t 5 7 8 + (r*r - 1) * t 5 8 9 + (-r*r*r*r + r*r - r - 1) * t 6 8 9 + (r*r*r + r*r - r - 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d126 + (-r + 1) * e4_8 + (r - 1) * z389)
  have d135 : (-1) * t 0 1 5 + t 1 6 7 + (-r*r + 1) * t 1 6 8 + r * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * d104 + (r - 1) * e4_8 + (-r + 1) * z389)
  exact ⟨d96, d98, d101, d103, d108, d110, d115, d117, d119, d120, d121, d122, d123, d125, d127, d128, d129, d130, d131, d132, d133, d134, d135⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem core5 {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (r : A) (h0 : r ≠ 0) (h1 : r - 1 ≠ 0)
    (h2 : r + 1 ≠ 0) (t : Fin 10 → Fin 10 → Fin 10 → A)
    (d119 : t 0 2 8 + (-r + 1) * t 0 3 8 + t 0 5 8 + (-r*r + 1) * t 0 6 8 + t 0 7 8 + t 0 8 9 + (-r + 1) * t 1 3 8 + (-r*r + 1) * t 1 6 8 + t 1 8 9 + (-r + 1) * t 2 3 8 + t 2 5 8 + t 2 7 8 + t 2 8 9 + (-r + 1) * t 3 5 8 + (-r + 1) * t 3 7 8 + t 5 7 8 + t 5 8 9 + (-r*r + 1) * t 6 8 9 + t 7 8 9 = 0)
    (e4_8 : E4_8 r t) (z389 : t 3 8 9 = 0)
    (d123 : (r - 1) * t 0 2 8 + (r - 1) * t 0 3 8 + (r - 1) * t 0 5 8 + (r*r - 1) * t 0 6 8 + (r*r - 1) * t 0 7 8 + (-1) * t 0 8 9 + (r - 1) * t 1 3 8 + (r*r - 1) * t 1 6 8 + (-1) * t 1 8 9 + (r - 1) * t 2 3 8 + (r - 1) * t 2 5 8 + (r*r - 1) * t 2 7 8 + (-1) * t 2 8 9 + (r - 1) * t 3 5 8 + (r*r - 1) * t 3 7 8 + (-r*r*r + r*r + r - 1) * t 5 7 8 + (-1) * t 5 8 9 + (-r - 1) * t 6 8 9 + (-r - 1) * t 7 8 9 = 0)
    (d127 : t 0 2 8 + (-r + 1) * t 0 3 8 + (-r + 1) * t 0 5 8 + (-r*r + 1) * t 0 6 8 + (-r*r + 1) * t 0 7 8 + t 0 8 9 + (-r + 1) * t 1 3 8 + (-r*r + 1) * t 1 6 8 + t 1 8 9 + (-r + 1) * t 2 3 8 + (-r + 1) * t 2 5 8 + (-r*r + 1) * t 2 7 8 + t 2 8 9 + (r*r - 2*r + 1) * t 3 5 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (-r*r*r*r + r*r*r - r + 1) * t 5 7 8 + (-r + 1) * t 5 8 9 + (-r*r + 1) * t 6 8 9 + (-r*r + 1) * t 7 8 9 = 0)
    (d70 : r * t 0 1 6 + (-1) * t 0 2 3 + (-1) * t 0 3 5 + (-r - 1) * t 0 3 7 + (-r - 1) * t 0 3 8 + (-r - 1) * t 1 3 8 + (r*r + r) * t 1 6 7 + (-1) * t 1 8 9 + (-1) * t 2 3 4 + r * t 2 3 5 + (-r - 1) * t 2 3 8 + (-r - 1) * t 3 5 8 + (-r*r - 2*r - 1) * t 3 7 8 = 0)
    (d117 : t 0 2 8 + t 0 3 8 + t 0 5 8 + t 0 6 8 + t 0 7 8 + t 0 8 9 + t 1 3 8 + t 1 6 8 + t 1 8 9 + t 2 3 8 + t 2 5 8 + t 2 7 8 + t 2 8 9 + t 3 5 8 + t 3 7 8 + t 5 7 8 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0)
    (d75 : r * t 0 1 6 + (-1) * t 0 2 3 + (-1) * t 0 3 5 + (-1) * t 0 3 7 + (-1) * t 0 3 8 + (-1) * t 1 3 8 + r * t 1 6 7 + (-1) * t 1 8 9 + (-1) * t 2 3 4 + (-1) * t 2 3 8 + (-1) * t 3 5 8 + (-1) * t 3 7 8 = 0)
    (d103 : (-r*r + r) * t 0 1 5 + (-r*r) * t 0 1 6 + (r*r - 1) * t 1 3 8 + (-r*r - r) * t 1 6 7 + (r*r*r - r) * t 1 6 8 + (-1) * t 1 8 9 = 0)
    (e24_5 : E24_5 r t) (z245 : t 2 4 5 = 0) (z256 : t 2 5 6 = 0) (z257 : t 2 5 7 = 0)
    (z456 : t 4 5 6 = 0) (z457 : t 4 5 7 = 0) (z458 : t 4 5 8 = 0) (z567 : t 5 6 7 = 0)
    (z568 : t 5 6 8 = 0)
    (d85 : (r - 1) * t 0 1 5 + (r - 1) * t 0 2 5 + (r - 1) * t 0 3 5 + (r*r - 1) * t 0 5 7 + (r*r - 1) * t 0 5 8 + (-1) * t 0 5 9 + (-r*r + 1) * t 1 6 7 + (r - 1) * t 2 3 5 + (r*r - 1) * t 2 5 8 + (-1) * t 2 5 9 + (r*r - 1) * t 3 5 8 + (r*r*r + r*r - r - 1) * t 5 7 8 + (-r - 1) * t 5 7 9 + (-r - 1) * t 5 8 9 = 0)
    (d84 : t 0 1 5 + t 0 2 5 + t 0 3 5 + (r + 1) * t 0 5 7 + (r + 1) * t 0 5 8 + (r + 1) * t 0 5 9 + (-r - 1) * t 1 6 7 + t 2 3 5 + (r + 1) * t 2 5 8 + (r + 1) * t 2 5 9 + (r + 1) * t 3 5 8 + (r*r + 2*r + 1) * t 5 7 8 + (r*r + 2*r + 1) * t 5 7 9 + (r*r + 2*r + 1) * t 5 8 9 = 0)
    (d131 : (-r + 1) * t 0 2 8 + (-r + 1) * t 0 3 8 + (-r + 1) * t 0 5 8 + (-r*r + 1) * t 0 6 8 + (-r*r + 1) * t 0 7 8 + t 0 8 9 + (r*r*r - r*r - r + 1) * t 1 6 8 + (-r*r + r) * t 1 8 9 + (r*r - 2*r + 1) * t 2 3 8 + (r*r - 2*r + 1) * t 2 5 8 + (r*r*r - r*r - r + 1) * t 2 7 8 + (-r + 1) * t 2 8 9 + (r*r - 2*r + 1) * t 3 5 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (-r*r*r*r + 2*r*r*r - 2*r + 1) * t 5 7 8 + (-r + 1) * t 5 8 9 + (-r*r + 1) * t 6 8 9 + (-r*r + 1) * t 7 8 9 = 0)
    (d87 : t 0 1 5 + t 0 2 5 + t 0 3 5 + t 0 5 7 + t 0 5 8 + t 0 5 9 + (-1) * t 1 6 7 + t 2 3 5 + t 2 5 8 + t 2 5 9 + t 3 5 8 + t 5 7 8 + t 5 7 9 + t 5 8 9 = 0)
    (d80 : (-r + 1) * t 0 1 5 + (-r + 1) * t 0 2 5 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 5 7 + t 0 5 8 + t 0 5 9 + (-r*r*r + r*r + r - 1) * t 1 6 7 + (r*r - 2*r + 1) * t 2 3 5 + (-r + 1) * t 2 5 8 + (-r + 1) * t 2 5 9 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 5 7 8 + (-r*r + 1) * t 5 7 9 + t 5 8 9 = 0)
    (d134 : (r - 1) * t 0 2 8 + (r - 1) * t 0 3 8 + (r - 1) * t 0 5 8 + (-r*r*r + r*r - 1) * t 0 6 8 + (r*r - 1) * t 0 7 8 + (r*r - 1) * t 0 8 9 + (-r*r*r + r*r - 1) * t 1 6 8 + (r*r - r) * t 1 8 9 + (r - 1) * t 2 3 8 + (r - 1) * t 2 5 8 + (r*r - 1) * t 2 7 8 + (r*r - 1) * t 2 8 9 + (r - 1) * t 3 5 8 + (r*r - 1) * t 3 7 8 + (r*r*r*r - r*r*r + r*r + r - 1) * t 5 7 8 + (r*r - 1) * t 5 8 9 + (-r*r*r*r + r*r - r - 1) * t 6 8 9 + (r*r*r + r*r - r - 1) * t 7 8 9 = 0)
    (e15_5 : E15_5 r t) (z045 : t 0 4 5 = 0) (z056 : t 0 5 6 = 0)
    (d115 : t 2 5 8 + t 2 7 8 + t 5 7 8 = 0)
    (d86 : t 0 1 5 + t 0 2 5 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 5 7 + t 0 5 8 + t 0 5 9 + (r*r - 1) * t 1 6 7 + (-r + 1) * t 2 3 5 + t 2 5 8 + t 2 5 9 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 5 7 8 + (-r*r + 1) * t 5 7 9 + t 5 8 9 = 0)
    (d132 : (r - 1) * t 0 1 5 + r * t 0 1 6 + (-r*r + 1) * t 1 6 7 + (-r*r + 1) * t 1 6 8 + r * t 1 8 9 = 0)
    (d101 : r * t 1 6 8 + (-1) * t 1 8 9 = 0)
    (d135 : (-1) * t 0 1 5 + t 1 6 7 + (-r*r + 1) * t 1 6 8 + r * t 1 8 9 = 0)
    (d133 : r * t 0 1 6 + (-1) * t 0 2 3 + (r - 1) * t 0 3 5 + (-1) * t 0 3 7 + (-1) * t 0 3 8 + r * t 1 6 7 + r * t 1 8 9 + (r - 1) * t 2 3 4 + r * t 2 3 5 + (-1) * t 2 3 8 + (r - 1) * t 3 5 8 + (-1) * t 3 7 8 = 0)
    (d95 : r * t 1 6 8 + (-1) * t 1 8 9 + (-1) * t 2 3 4 + (-r) * t 4 6 9 = 0)
    (d96 : (-r) * t 1 6 8 + t 1 8 9 + t 2 3 4 + (-1) * t 4 6 9 = 0)
    (d130 : (-r*r + r) * t 0 1 6 + (r - 1) * t 0 2 3 + (r - 1) * t 0 3 5 + (r*r - 1) * t 0 3 7 + (-1) * t 0 3 8 + (r*r*r*r - r*r*r - r*r + r) * t 1 6 7 + (-r*r + r) * t 1 8 9 + (-r*r + 2*r - 1) * t 2 3 4 + (r*r*r - 2*r*r + r) * t 2 3 5 + (r - 1) * t 2 3 8 + (r - 1) * t 3 5 8 + (r*r - 1) * t 3 7 8 = 0)
    (d129 : (-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + (-r*r + 1) * t 0 6 8 + t 0 6 9 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r + 1) * t 2 6 9 + (-r*r - r + 1) * t 4 6 9 + (-r*r*r*r + r*r*r + r*r - r) * t 5 7 8 + (r*r - 1) * t 5 7 9 + (-r*r + 1) * t 6 8 9 = 0)
    (d108 : t 0 1 6 + t 0 2 6 + (-1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + t 1 6 7 + t 2 6 9 + t 4 6 9 + (-1) * t 5 7 9 + t 6 8 9 = 0)
    (d125 : (r - 1) * t 0 1 6 + (r - 1) * t 0 2 6 + (-r*r + 1) * t 0 5 7 + (r*r - 1) * t 0 6 8 + (-1) * t 0 6 9 + (r*r - 1) * t 1 6 7 + (r*r - r) * t 1 6 8 + (-1) * t 2 6 9 + (-1) * t 4 6 9 + (-r*r*r + r) * t 5 7 8 + (r + 1) * t 5 7 9 + (-r - 1) * t 6 8 9 = 0)
    (d122 : (-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r + 1) * t 2 6 9 + (-r + 1) * t 4 6 9 + (r*r - r) * t 5 7 8 + (r*r - 1) * t 5 7 9 + t 6 8 9 = 0)
    :
    (r * t 0 1 6 + (-1) * t 0 2 3 + (-1) * t 0 3 5 + (-1) * t 0 3 7 + (-1) * t 0 3 8 + r * t 1 6 7 + (-1) * t 2 3 4 + (-1) * t 2 3 8 + (-1) * t 3 5 8 + (-1) * t 3 7 8 = 0) ∧
    ((r - 1) * t 0 1 5 + (r - 1) * t 0 2 5 + (r - 1) * t 0 3 5 + (r*r - 1) * t 0 5 7 + (r*r - 1) * t 0 5 8 + (-1) * t 0 5 9 + (-r*r + 1) * t 1 6 7 + (r - 1) * t 2 3 5 + (-1) * t 2 5 9 + (r*r - 1) * t 3 5 8 + (r*r*r - r) * t 5 7 8 + (-r - 1) * t 5 7 9 + (-r - 1) * t 5 8 9 = 0) ∧
    (t 0 1 5 + t 0 2 5 + t 0 3 5 + (r + 1) * t 0 5 7 + (r + 1) * t 0 5 8 + (r + 1) * t 0 5 9 + (-r - 1) * t 1 6 7 + t 2 3 5 + (r + 1) * t 2 5 9 + (r + 1) * t 3 5 8 + (r*r + r) * t 5 7 8 + (r*r + 2*r + 1) * t 5 7 9 + (r*r + 2*r + 1) * t 5 8 9 = 0) ∧
    (t 0 2 8 + t 0 3 8 + t 0 5 8 + t 0 6 8 + t 0 7 8 + t 0 8 9 + t 1 6 8 + t 2 3 8 + t 2 7 8 + t 2 8 9 + t 3 5 8 + t 3 7 8 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0) ∧
    (t 0 1 5 + t 0 2 5 + t 0 3 5 + t 0 5 7 + t 0 5 8 + t 0 5 9 + (-1) * t 1 6 7 + t 2 3 5 + t 2 5 9 + t 3 5 8 + t 5 7 9 + t 5 8 9 = 0) ∧
    ((-r + 1) * t 0 1 5 + (-r + 1) * t 0 2 5 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 5 7 + t 0 5 8 + t 0 5 9 + (-r*r*r + r*r + r - 1) * t 1 6 7 + (r*r - 2*r + 1) * t 2 3 5 + (-r + 1) * t 2 5 9 + (-r + 1) * t 3 5 8 + (-r*r + r) * t 5 7 8 + (-r*r + 1) * t 5 7 9 + t 5 8 9 = 0) ∧
    (t 0 2 5 + t 0 5 7 + t 0 5 8 = 0) ∧
    (t 0 1 5 + t 0 2 5 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 5 7 + t 0 5 8 + t 0 5 9 + (r*r - 1) * t 1 6 7 + (-r + 1) * t 2 3 5 + t 2 5 9 + (-r + 1) * t 3 5 8 + (-r*r) * t 5 7 8 + (-r*r + 1) * t 5 7 9 + t 5 8 9 = 0) ∧
    (t 2 7 8 = 0) ∧ ((-r + 1) * t 0 1 5 + (-r) * t 0 1 6 + (r*r - 1) * t 1 6 7 + (-1) * t 1 6 8 = 0) ∧
    ((-1) * t 0 2 8 + (r - 1) * t 0 3 8 + (r - 1) * t 0 5 8 + (r*r - 1) * t 0 6 8 + (r*r - 1) * t 0 7 8 + (-1) * t 0 8 9 + (-1) * t 1 6 8 + (r - 1) * t 2 3 8 + (-1) * t 2 8 9 + (-r*r + 2*r - 1) * t 3 5 8 + (-r*r*r + r*r + r - 1) * t 3 7 8 + (r*r*r*r - r*r*r) * t 5 7 8 + (r - 1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (r*r - 1) * t 7 8 9 = 0) ∧
    ((-r) * t 0 1 6 + t 0 2 3 + t 0 3 5 + (r + 1) * t 0 3 7 + (r + 1) * t 0 3 8 + (-r*r - r) * t 1 6 7 + (-r*r) * t 1 6 8 + t 2 3 4 + (-r) * t 2 3 5 + (r + 1) * t 2 3 8 + (r + 1) * t 3 5 8 + (r*r + 2*r + 1) * t 3 7 8 = 0) ∧
    (t 0 1 5 + (-1) * t 1 6 7 + (-1) * t 1 6 8 = 0) ∧
    ((r - 1) * t 0 1 5 + r * t 0 1 6 + (r + 1) * t 1 6 7 + t 1 6 8 = 0) ∧
    ((-r) * t 0 1 6 + t 0 2 3 + (-r + 1) * t 0 3 5 + t 0 3 7 + t 0 3 8 + (-r) * t 1 6 7 + (-r*r) * t 1 6 8 + (-r + 1) * t 2 3 4 + (-r) * t 2 3 5 + t 2 3 8 + (-r + 1) * t 3 5 8 + t 3 7 8 = 0) ∧
    ((r - 1) * t 0 2 8 + (r - 1) * t 0 3 8 + (r - 1) * t 0 5 8 + (r*r - 1) * t 0 6 8 + (r*r - 1) * t 0 7 8 + (-1) * t 0 8 9 + (r - 1) * t 1 6 8 + (-r*r + 2*r - 1) * t 2 3 8 + (r - 1) * t 2 8 9 + (-r*r + 2*r - 1) * t 3 5 8 + (-r*r*r + r*r + r - 1) * t 3 7 8 + (r*r*r*r - 2*r*r*r + r*r) * t 5 7 8 + (r - 1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (r*r - 1) * t 7 8 9 = 0) ∧
    (t 2 3 4 + r * t 4 6 9 = 0) ∧
    ((-1) * t 0 2 8 + (r - 1) * t 0 3 8 + (-1) * t 0 5 8 + (r*r - 1) * t 0 6 8 + (-1) * t 0 7 8 + (-1) * t 0 8 9 + (-1) * t 1 6 8 + (r - 1) * t 2 3 8 + (-1) * t 2 8 9 + (r - 1) * t 3 5 8 + (r - 1) * t 3 7 8 + (-1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (-1) * t 7 8 9 = 0) ∧
    ((-r + 1) * t 0 2 8 + (-r + 1) * t 0 3 8 + (-r + 1) * t 0 5 8 + (r*r*r - r*r + 1) * t 0 6 8 + (-r*r + 1) * t 0 7 8 + (-r*r + 1) * t 0 8 9 + t 1 6 8 + (-r + 1) * t 2 3 8 + (-r*r + 1) * t 2 8 9 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 + (-r*r*r*r + r*r*r - r*r) * t 5 7 8 + (-r*r + 1) * t 5 8 9 + (r*r*r*r - r*r + r + 1) * t 6 8 9 + (-r*r*r - r*r + r + 1) * t 7 8 9 = 0) ∧
    ((-r + 1) * t 0 2 8 + (-r + 1) * t 0 3 8 + (-r + 1) * t 0 5 8 + (-r*r + 1) * t 0 6 8 + (-r*r + 1) * t 0 7 8 + t 0 8 9 + t 1 6 8 + (-r + 1) * t 2 3 8 + t 2 8 9 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 + (r*r*r - r*r) * t 5 7 8 + t 5 8 9 + (r + 1) * t 6 8 9 + (r + 1) * t 7 8 9 = 0) ∧
    ((r*r - r) * t 0 1 6 + (-r + 1) * t 0 2 3 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 3 7 + t 0 3 8 + (-r*r*r*r + r*r*r + r*r - r) * t 1 6 7 + (r*r*r - r*r) * t 1 6 8 + (r*r - 2*r + 1) * t 2 3 4 + (-r*r*r + 2*r*r - r) * t 2 3 5 + (-r + 1) * t 2 3 8 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 = 0) ∧
    ((-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + (-r*r + 1) * t 0 6 8 + t 0 6 9 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r*r - r + 1) * t 2 3 4 + (-r + 1) * t 2 6 9 + (-r*r*r*r + r*r*r + r*r - r) * t 5 7 8 + (r*r - 1) * t 5 7 9 + (-r*r + 1) * t 6 8 9 = 0) ∧
    (t 0 1 6 + t 0 2 6 + (-1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + t 1 6 7 + t 2 3 4 + t 2 6 9 + (-1) * t 5 7 9 + t 6 8 9 = 0) ∧
    ((r - 1) * t 0 1 6 + (r - 1) * t 0 2 6 + (-r*r + 1) * t 0 5 7 + (r*r - 1) * t 0 6 8 + (-1) * t 0 6 9 + (r*r - 1) * t 1 6 7 + (r*r - r) * t 1 6 8 + (-1) * t 2 3 4 + (-1) * t 2 6 9 + (-r*r*r + r) * t 5 7 8 + (r + 1) * t 5 7 9 + (-r - 1) * t 6 8 9 = 0) ∧
    ((-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r + 1) * t 2 3 4 + (-r + 1) * t 2 6 9 + (r*r - r) * t 5 7 8 + (r*r - 1) * t 5 7 9 + t 6 8 9 = 0) ∧
    (t 2 3 4 = 0) := by
  unfold E4_8 at e4_8 ; unfold E24_5 at e24_5 ; unfold E15_5 at e15_5
  have d136 : t 0 2 8 + (-r + 1) * t 0 3 8 + t 0 5 8 + (-r*r + 1) * t 0 6 8 + t 0 7 8 + t 0 8 9 + (-r*r + 1) * t 1 6 8 + r * t 1 8 9 + (-r + 1) * t 2 3 8 + t 2 5 8 + t 2 7 8 + t 2 8 9 + (-r + 1) * t 3 5 8 + (-r + 1) * t 3 7 8 + t 5 7 8 + t 5 8 9 + (-r*r + 1) * t 6 8 9 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d119 + (r - 1) * e4_8 + (-r + 1) * z389)
  have d137 : (r - 1) * t 0 2 8 + (r - 1) * t 0 3 8 + (r - 1) * t 0 5 8 + (r*r - 1) * t 0 6 8 + (r*r - 1) * t 0 7 8 + (-1) * t 0 8 9 + (r*r - 1) * t 1 6 8 + (-r) * t 1 8 9 + (r - 1) * t 2 3 8 + (r - 1) * t 2 5 8 + (r*r - 1) * t 2 7 8 + (-1) * t 2 8 9 + (r - 1) * t 3 5 8 + (r*r - 1) * t 3 7 8 + (-r*r*r + r*r + r - 1) * t 5 7 8 + (-1) * t 5 8 9 + (-r - 1) * t 6 8 9 + (-r - 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d123 + (-r + 1) * e4_8 + (r - 1) * z389)
  have d138 : t 0 2 8 + (-r + 1) * t 0 3 8 + (-r + 1) * t 0 5 8 + (-r*r + 1) * t 0 6 8 + (-r*r + 1) * t 0 7 8 + t 0 8 9 + (-r*r + 1) * t 1 6 8 + r * t 1 8 9 + (-r + 1) * t 2 3 8 + (-r + 1) * t 2 5 8 + (-r*r + 1) * t 2 7 8 + t 2 8 9 + (r*r - 2*r + 1) * t 3 5 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (-r*r*r*r + r*r*r - r + 1) * t 5 7 8 + (-r + 1) * t 5 8 9 + (-r*r + 1) * t 6 8 9 + (-r*r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d127 + (r - 1) * e4_8 + (-r + 1) * z389)
  have d139 : r * t 0 1 6 + (-1) * t 0 2 3 + (-1) * t 0 3 5 + (-r - 1) * t 0 3 7 + (-r - 1) * t 0 3 8 + (r*r + r) * t 1 6 7 + r * t 1 8 9 + (-1) * t 2 3 4 + r * t 2 3 5 + (-r - 1) * t 2 3 8 + (-r - 1) * t 3 5 8 + (-r*r - 2*r - 1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d70 + (r + 1) * e4_8 + (-r - 1) * z389)
  have d140 : t 0 2 8 + t 0 3 8 + t 0 5 8 + t 0 6 8 + t 0 7 8 + t 0 8 9 + t 1 6 8 + t 2 3 8 + t 2 5 8 + t 2 7 8 + t 2 8 9 + t 3 5 8 + t 3 7 8 + t 5 7 8 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d117 + (-1) * e4_8 + 1 * z389)
  have d141 : r * t 0 1 6 + (-1) * t 0 2 3 + (-1) * t 0 3 5 + (-1) * t 0 3 7 + (-1) * t 0 3 8 + r * t 1 6 7 + (-1) * t 2 3 4 + (-1) * t 2 3 8 + (-1) * t 3 5 8 + (-1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d75 + 1 * e4_8 + (-1) * z389)
  have d142 : (-r + 1) * t 0 1 5 + (-r) * t 0 1 6 + (-r - 1) * t 1 6 7 + (r*r - 1) * t 1 6 8 + (-r) * t 1 8 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * d103 + (-r*r + 1) * e4_8 + (r*r - 1) * z389)
  have d143 : t 0 2 8 + (-r + 1) * t 0 3 8 + (-r + 1) * t 0 5 8 + (-r*r + 1) * t 0 6 8 + (-r*r + 1) * t 0 7 8 + t 0 8 9 + (-r*r + 1) * t 1 6 8 + r * t 1 8 9 + (-r + 1) * t 2 3 8 + (-r*r + 1) * t 2 7 8 + t 2 8 9 + (r*r - 2*r + 1) * t 3 5 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (-r*r*r*r + r*r*r) * t 5 7 8 + (-r + 1) * t 5 8 9 + (-r*r + 1) * t 6 8 9 + (-r*r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d138 + (r - 1) * e24_5 + (-r + 1) * z245 + (-r + 1) * z256 + (-r + 1) * z257 + (-r + 1) * z456 + (-r + 1) * z457 + (-r + 1) * z458 + (-r + 1) * z567 + (-r + 1) * z568)
  have d144 : (r - 1) * t 0 2 8 + (r - 1) * t 0 3 8 + (r - 1) * t 0 5 8 + (r*r - 1) * t 0 6 8 + (r*r - 1) * t 0 7 8 + (-1) * t 0 8 9 + (r*r - 1) * t 1 6 8 + (-r) * t 1 8 9 + (r - 1) * t 2 3 8 + (r*r - 1) * t 2 7 8 + (-1) * t 2 8 9 + (r - 1) * t 3 5 8 + (r*r - 1) * t 3 7 8 + (-r*r*r + r*r) * t 5 7 8 + (-1) * t 5 8 9 + (-r - 1) * t 6 8 9 + (-r - 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d137 + (-r + 1) * e24_5 + (r - 1) * z245 + (r - 1) * z256 + (r - 1) * z257 + (r - 1) * z456 + (r - 1) * z457 + (r - 1) * z458 + (r - 1) * z567 + (r - 1) * z568)
  have d145 : (r - 1) * t 0 1 5 + (r - 1) * t 0 2 5 + (r - 1) * t 0 3 5 + (r*r - 1) * t 0 5 7 + (r*r - 1) * t 0 5 8 + (-1) * t 0 5 9 + (-r*r + 1) * t 1 6 7 + (r - 1) * t 2 3 5 + (-1) * t 2 5 9 + (r*r - 1) * t 3 5 8 + (r*r*r - r) * t 5 7 8 + (-r - 1) * t 5 7 9 + (-r - 1) * t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d85 + (-r*r + 1) * e24_5 + (r*r - 1) * z245 + (r*r - 1) * z256 + (r*r - 1) * z257 + (r*r - 1) * z456 + (r*r - 1) * z457 + (r*r - 1) * z458 + (r*r - 1) * z567 + (r*r - 1) * z568)
  have d146 : t 0 1 5 + t 0 2 5 + t 0 3 5 + (r + 1) * t 0 5 7 + (r + 1) * t 0 5 8 + (r + 1) * t 0 5 9 + (-r - 1) * t 1 6 7 + t 2 3 5 + (r + 1) * t 2 5 9 + (r + 1) * t 3 5 8 + (r*r + r) * t 5 7 8 + (r*r + 2*r + 1) * t 5 7 9 + (r*r + 2*r + 1) * t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d84 + (-r - 1) * e24_5 + (r + 1) * z245 + (r + 1) * z256 + (r + 1) * z257 + (r + 1) * z456 + (r + 1) * z457 + (r + 1) * z458 + (r + 1) * z567 + (r + 1) * z568)
  have d147 : t 0 2 8 + t 0 3 8 + t 0 5 8 + t 0 6 8 + t 0 7 8 + t 0 8 9 + t 1 6 8 + t 2 3 8 + t 2 7 8 + t 2 8 9 + t 3 5 8 + t 3 7 8 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d140 + (-1) * e24_5 + 1 * z245 + 1 * z256 + 1 * z257 + 1 * z456 + 1 * z457 + 1 * z458 + 1 * z567 + 1 * z568)
  have d148 : (-r + 1) * t 0 2 8 + (-r + 1) * t 0 3 8 + (-r + 1) * t 0 5 8 + (-r*r + 1) * t 0 6 8 + (-r*r + 1) * t 0 7 8 + t 0 8 9 + (r*r*r - r*r - r + 1) * t 1 6 8 + (-r*r + r) * t 1 8 9 + (r*r - 2*r + 1) * t 2 3 8 + (r*r*r - r*r - r + 1) * t 2 7 8 + (-r + 1) * t 2 8 9 + (r*r - 2*r + 1) * t 3 5 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (-r*r*r*r + 2*r*r*r - r*r) * t 5 7 8 + (-r + 1) * t 5 8 9 + (-r*r + 1) * t 6 8 9 + (-r*r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d131 + (-r*r + 2*r - 1) * e24_5 + (r*r - 2*r + 1) * z245 + (r*r - 2*r + 1) * z256 + (r*r - 2*r + 1) * z257 + (r*r - 2*r + 1) * z456 + (r*r - 2*r + 1) * z457 + (r*r - 2*r + 1) * z458 + (r*r - 2*r + 1) * z567 + (r*r - 2*r + 1) * z568)
  have d149 : t 0 1 5 + t 0 2 5 + t 0 3 5 + t 0 5 7 + t 0 5 8 + t 0 5 9 + (-1) * t 1 6 7 + t 2 3 5 + t 2 5 9 + t 3 5 8 + t 5 7 9 + t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d87 + (-1) * e24_5 + 1 * z245 + 1 * z256 + 1 * z257 + 1 * z456 + 1 * z457 + 1 * z458 + 1 * z567 + 1 * z568)
  have d150 : (-r + 1) * t 0 1 5 + (-r + 1) * t 0 2 5 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 5 7 + t 0 5 8 + t 0 5 9 + (-r*r*r + r*r + r - 1) * t 1 6 7 + (r*r - 2*r + 1) * t 2 3 5 + (-r + 1) * t 2 5 9 + (-r + 1) * t 3 5 8 + (-r*r + r) * t 5 7 8 + (-r*r + 1) * t 5 7 9 + t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d80 + (r - 1) * e24_5 + (-r + 1) * z245 + (-r + 1) * z256 + (-r + 1) * z257 + (-r + 1) * z456 + (-r + 1) * z457 + (-r + 1) * z458 + (-r + 1) * z567 + (-r + 1) * z568)
  have d151 : (r - 1) * t 0 2 8 + (r - 1) * t 0 3 8 + (r - 1) * t 0 5 8 + (-r*r*r + r*r - 1) * t 0 6 8 + (r*r - 1) * t 0 7 8 + (r*r - 1) * t 0 8 9 + (-r*r*r + r*r - 1) * t 1 6 8 + (r*r - r) * t 1 8 9 + (r - 1) * t 2 3 8 + (r*r - 1) * t 2 7 8 + (r*r - 1) * t 2 8 9 + (r - 1) * t 3 5 8 + (r*r - 1) * t 3 7 8 + (r*r*r*r - r*r*r + r*r) * t 5 7 8 + (r*r - 1) * t 5 8 9 + (-r*r*r*r + r*r - r - 1) * t 6 8 9 + (r*r*r + r*r - r - 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d134 + (-r + 1) * e24_5 + (r - 1) * z245 + (r - 1) * z256 + (r - 1) * z257 + (r - 1) * z456 + (r - 1) * z457 + (r - 1) * z458 + (r - 1) * z567 + (r - 1) * z568)
  have d152 : t 0 2 5 + t 0 5 7 + t 0 5 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e15_5 + (-1) * e24_5 + (-1) * z045 + (-1) * z056)
  have d153 : t 2 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d115 + (-1) * e24_5 + 1 * z245 + 1 * z256 + 1 * z257 + 1 * z456 + 1 * z457 + 1 * z458 + 1 * z567 + 1 * z568)
  have d154 : t 0 2 8 + (-r + 1) * t 0 3 8 + t 0 5 8 + (-r*r + 1) * t 0 6 8 + t 0 7 8 + t 0 8 9 + (-r*r + 1) * t 1 6 8 + r * t 1 8 9 + (-r + 1) * t 2 3 8 + t 2 7 8 + t 2 8 9 + (-r + 1) * t 3 5 8 + (-r + 1) * t 3 7 8 + t 5 8 9 + (-r*r + 1) * t 6 8 9 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d136 + (-1) * e24_5 + 1 * z245 + 1 * z256 + 1 * z257 + 1 * z456 + 1 * z457 + 1 * z458 + 1 * z567 + 1 * z568)
  have d155 : t 0 1 5 + t 0 2 5 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 5 7 + t 0 5 8 + t 0 5 9 + (r*r - 1) * t 1 6 7 + (-r + 1) * t 2 3 5 + t 2 5 9 + (-r + 1) * t 3 5 8 + (-r*r) * t 5 7 8 + (-r*r + 1) * t 5 7 9 + t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d86 + (-1) * e24_5 + 1 * z245 + 1 * z256 + 1 * z257 + 1 * z456 + 1 * z457 + 1 * z458 + 1 * z567 + 1 * z568)
  have z278 : t 2 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d153)
  have d156 : (-r + 1) * t 0 1 5 + (-r) * t 0 1 6 + (r*r - 1) * t 1 6 7 + (-1) * t 1 6 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d132 + (-r) * d101)
  have d157 : (-1) * t 0 2 8 + (r - 1) * t 0 3 8 + (r - 1) * t 0 5 8 + (r*r - 1) * t 0 6 8 + (r*r - 1) * t 0 7 8 + (-1) * t 0 8 9 + (-1) * t 1 6 8 + (r - 1) * t 2 3 8 + (-1) * t 2 8 9 + (-r*r + 2*r - 1) * t 3 5 8 + (-r*r*r + r*r + r - 1) * t 3 7 8 + (r*r*r*r - r*r*r) * t 5 7 8 + (r - 1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (r*r - 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d143 + (-r) * d101 + (-r*r + 1) * z278)
  have d158 : (-r) * t 0 1 6 + t 0 2 3 + t 0 3 5 + (r + 1) * t 0 3 7 + (r + 1) * t 0 3 8 + (-r*r - r) * t 1 6 7 + (-r*r) * t 1 6 8 + t 2 3 4 + (-r) * t 2 3 5 + (r + 1) * t 2 3 8 + (r + 1) * t 3 5 8 + (r*r + 2*r + 1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d139 + (-r) * d101)
  have d159 : t 0 1 5 + (-1) * t 1 6 7 + (-1) * t 1 6 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d135 + (-r) * d101)
  have d160 : (r - 1) * t 0 1 5 + r * t 0 1 6 + (r + 1) * t 1 6 7 + t 1 6 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d142 + r * d101)
  have d161 : (-r) * t 0 1 6 + t 0 2 3 + (-r + 1) * t 0 3 5 + t 0 3 7 + t 0 3 8 + (-r) * t 1 6 7 + (-r*r) * t 1 6 8 + (-r + 1) * t 2 3 4 + (-r) * t 2 3 5 + t 2 3 8 + (-r + 1) * t 3 5 8 + t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d133 + (-r) * d101)
  have d162 : (r - 1) * t 0 2 8 + (r - 1) * t 0 3 8 + (r - 1) * t 0 5 8 + (r*r - 1) * t 0 6 8 + (r*r - 1) * t 0 7 8 + (-1) * t 0 8 9 + (r - 1) * t 1 6 8 + (-r*r + 2*r - 1) * t 2 3 8 + (r - 1) * t 2 8 9 + (-r*r + 2*r - 1) * t 3 5 8 + (-r*r*r + r*r + r - 1) * t 3 7 8 + (r*r*r*r - 2*r*r*r + r*r) * t 5 7 8 + (r - 1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (r*r - 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d148 + (r*r - r) * d101 + (r*r*r - r*r - r + 1) * z278)
  have d163 : t 2 3 4 + r * t 4 6 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d95 + 1 * d101)
  have d164 : (-1) * t 0 2 8 + (r - 1) * t 0 3 8 + (-1) * t 0 5 8 + (r*r - 1) * t 0 6 8 + (-1) * t 0 7 8 + (-1) * t 0 8 9 + (-1) * t 1 6 8 + (r - 1) * t 2 3 8 + (-1) * t 2 8 9 + (r - 1) * t 3 5 8 + (r - 1) * t 3 7 8 + (-1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (-1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d154 + (-r) * d101 + 1 * z278)
  have d165 : (-r + 1) * t 0 2 8 + (-r + 1) * t 0 3 8 + (-r + 1) * t 0 5 8 + (r*r*r - r*r + 1) * t 0 6 8 + (-r*r + 1) * t 0 7 8 + (-r*r + 1) * t 0 8 9 + t 1 6 8 + (-r + 1) * t 2 3 8 + (-r*r + 1) * t 2 8 9 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 + (-r*r*r*r + r*r*r - r*r) * t 5 7 8 + (-r*r + 1) * t 5 8 9 + (r*r*r*r - r*r + r + 1) * t 6 8 9 + (-r*r*r - r*r + r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d151 + (-r*r + r) * d101 + (r*r - 1) * z278)
  have d166 : (-r + 1) * t 0 2 8 + (-r + 1) * t 0 3 8 + (-r + 1) * t 0 5 8 + (-r*r + 1) * t 0 6 8 + (-r*r + 1) * t 0 7 8 + t 0 8 9 + t 1 6 8 + (-r + 1) * t 2 3 8 + t 2 8 9 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 + (r*r*r - r*r) * t 5 7 8 + t 5 8 9 + (r + 1) * t 6 8 9 + (r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d144 + r * d101 + (r*r - 1) * z278)
  have d167 : (-1) * t 2 3 4 + t 4 6 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d96 + (-1) * d101)
  have d168 : (r*r - r) * t 0 1 6 + (-r + 1) * t 0 2 3 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 3 7 + t 0 3 8 + (-r*r*r*r + r*r*r + r*r - r) * t 1 6 7 + (r*r*r - r*r) * t 1 6 8 + (r*r - 2*r + 1) * t 2 3 4 + (-r*r*r + 2*r*r - r) * t 2 3 5 + (-r + 1) * t 2 3 8 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d130 + (r*r - r) * d101)
  have d169 : t 2 3 4 = 0 := cancel_good h0 h1 h2 1 0 0 1 (by norm_num) (by linear_combination 1 * d163 + (-r) * d167)
  have d170 : (-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + (-r*r + 1) * t 0 6 8 + t 0 6 9 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r*r - r + 1) * t 2 3 4 + (-r + 1) * t 2 6 9 + (-r*r*r*r + r*r*r + r*r - r) * t 5 7 8 + (r*r - 1) * t 5 7 9 + (-r*r + 1) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d129 + (r*r + r - 1) * d167)
  have d171 : t 0 1 6 + t 0 2 6 + (-1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + t 1 6 7 + t 2 3 4 + t 2 6 9 + (-1) * t 5 7 9 + t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d108 + (-1) * d167)
  have d172 : (r - 1) * t 0 1 6 + (r - 1) * t 0 2 6 + (-r*r + 1) * t 0 5 7 + (r*r - 1) * t 0 6 8 + (-1) * t 0 6 9 + (r*r - 1) * t 1 6 7 + (r*r - r) * t 1 6 8 + (-1) * t 2 3 4 + (-1) * t 2 6 9 + (-r*r*r + r) * t 5 7 8 + (r + 1) * t 5 7 9 + (-r - 1) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d125 + 1 * d167)
  have d173 : (-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r + 1) * t 2 3 4 + (-r + 1) * t 2 6 9 + (r*r - r) * t 5 7 8 + (r*r - 1) * t 5 7 9 + t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d122 + (r - 1) * d167)
  have z234 : t 2 3 4 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d169)
  exact ⟨d141, d145, d146, d147, d149, d150, d152, d155, z278, d156, d157, d158, d159, d160, d161, d162, d163, d164, d165, d166, d168, d170, d171, d172, d173, z234⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem core6 {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (r : A) (h0 : r ≠ 0) (h1 : r - 1 ≠ 0)
    (h2 : r + 1 ≠ 0) (t : Fin 10 → Fin 10 → Fin 10 → A)
    (d163 : t 2 3 4 + r * t 4 6 9 = 0) (z234 : t 2 3 4 = 0)
    (d171 : t 0 1 6 + t 0 2 6 + (-1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + t 1 6 7 + t 2 3 4 + t 2 6 9 + (-1) * t 5 7 9 + t 6 8 9 = 0)
    (d110 : t 0 2 6 + (-1) * t 0 5 7 + t 0 6 8 = 0)
    (d170 : (-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + (-r*r + 1) * t 0 6 8 + t 0 6 9 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r*r - r + 1) * t 2 3 4 + (-r + 1) * t 2 6 9 + (-r*r*r*r + r*r*r + r*r - r) * t 5 7 8 + (r*r - 1) * t 5 7 9 + (-r*r + 1) * t 6 8 9 = 0)
    (d120 : (r - 1) * t 0 1 5 + (r - 1) * t 0 1 6 + (r - 1) * t 0 2 5 + (r - 1) * t 0 2 6 + (-r + 1) * t 0 3 7 + (r*r - r) * t 0 5 7 + (-r*r + 1) * t 0 7 8 + t 0 7 9 + (-r*r + r) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (r*r*r - r*r - r + 1) * t 2 7 8 + (r*r*r - r*r - r + 1) * t 3 7 8 + (-r*r*r*r + r*r*r + r*r - r) * t 5 7 8 + (r*r - r) * t 5 7 9 + (-r*r + 1) * t 7 8 9 = 0)
    (z278 : t 2 7 8 = 0)
    (d173 : (-r + 1) * t 0 1 6 + (-r + 1) * t 0 2 6 + (r*r - 1) * t 0 5 7 + t 0 6 8 + t 0 6 9 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r + 1) * t 2 3 4 + (-r + 1) * t 2 6 9 + (r*r - r) * t 5 7 8 + (r*r - 1) * t 5 7 9 + t 6 8 9 = 0)
    (d121 : (r - 1) * t 0 1 5 + (r - 1) * t 0 1 6 + (r - 1) * t 0 2 5 + (r - 1) * t 0 2 6 + (-r + 1) * t 0 3 7 + (r*r - r) * t 0 5 7 + t 0 7 8 + t 0 7 9 + (-r*r + r) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (-r + 1) * t 2 7 8 + (-r + 1) * t 3 7 8 + (r*r - r) * t 5 7 8 + (r*r - r) * t 5 7 9 + t 7 8 9 = 0)
    (d172 : (r - 1) * t 0 1 6 + (r - 1) * t 0 2 6 + (-r*r + 1) * t 0 5 7 + (r*r - 1) * t 0 6 8 + (-1) * t 0 6 9 + (r*r - 1) * t 1 6 7 + (r*r - r) * t 1 6 8 + (-1) * t 2 3 4 + (-1) * t 2 6 9 + (-r*r*r + r) * t 5 7 8 + (r + 1) * t 5 7 9 + (-r - 1) * t 6 8 9 = 0)
    (d128 : (-1) * t 0 2 5 + (-1) * t 0 2 6 + t 0 7 8 + t 2 7 8 = 0)
    (d149 : t 0 1 5 + t 0 2 5 + t 0 3 5 + t 0 5 7 + t 0 5 8 + t 0 5 9 + (-1) * t 1 6 7 + t 2 3 5 + t 2 5 9 + t 3 5 8 + t 5 7 9 + t 5 8 9 = 0)
    (d152 : t 0 2 5 + t 0 5 7 + t 0 5 8 = 0)
    (d150 : (-r + 1) * t 0 1 5 + (-r + 1) * t 0 2 5 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 5 7 + t 0 5 8 + t 0 5 9 + (-r*r*r + r*r + r - 1) * t 1 6 7 + (r*r - 2*r + 1) * t 2 3 5 + (-r + 1) * t 2 5 9 + (-r + 1) * t 3 5 8 + (-r*r + r) * t 5 7 8 + (-r*r + 1) * t 5 7 9 + t 5 8 9 = 0)
    (d145 : (r - 1) * t 0 1 5 + (r - 1) * t 0 2 5 + (r - 1) * t 0 3 5 + (r*r - 1) * t 0 5 7 + (r*r - 1) * t 0 5 8 + (-1) * t 0 5 9 + (-r*r + 1) * t 1 6 7 + (r - 1) * t 2 3 5 + (-1) * t 2 5 9 + (r*r - 1) * t 3 5 8 + (r*r*r - r) * t 5 7 8 + (-r - 1) * t 5 7 9 + (-r - 1) * t 5 8 9 = 0)
    (d146 : t 0 1 5 + t 0 2 5 + t 0 3 5 + (r + 1) * t 0 5 7 + (r + 1) * t 0 5 8 + (r + 1) * t 0 5 9 + (-r - 1) * t 1 6 7 + t 2 3 5 + (r + 1) * t 2 5 9 + (r + 1) * t 3 5 8 + (r*r + r) * t 5 7 8 + (r*r + 2*r + 1) * t 5 7 9 + (r*r + 2*r + 1) * t 5 8 9 = 0)
    (d155 : t 0 1 5 + t 0 2 5 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 5 7 + t 0 5 8 + t 0 5 9 + (r*r - 1) * t 1 6 7 + (-r + 1) * t 2 3 5 + t 2 5 9 + (-r + 1) * t 3 5 8 + (-r*r) * t 5 7 8 + (-r*r + 1) * t 5 7 9 + t 5 8 9 = 0)
    (d156 : (-r + 1) * t 0 1 5 + (-r) * t 0 1 6 + (r*r - 1) * t 1 6 7 + (-1) * t 1 6 8 = 0)
    (d159 : t 0 1 5 + (-1) * t 1 6 7 + (-1) * t 1 6 8 = 0)
    (d160 : (r - 1) * t 0 1 5 + r * t 0 1 6 + (r + 1) * t 1 6 7 + t 1 6 8 = 0)
    (d168 : (r*r - r) * t 0 1 6 + (-r + 1) * t 0 2 3 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 3 7 + t 0 3 8 + (-r*r*r*r + r*r*r + r*r - r) * t 1 6 7 + (r*r*r - r*r) * t 1 6 8 + (r*r - 2*r + 1) * t 2 3 4 + (-r*r*r + 2*r*r - r) * t 2 3 5 + (-r + 1) * t 2 3 8 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 = 0)
    (d158 : (-r) * t 0 1 6 + t 0 2 3 + t 0 3 5 + (r + 1) * t 0 3 7 + (r + 1) * t 0 3 8 + (-r*r - r) * t 1 6 7 + (-r*r) * t 1 6 8 + t 2 3 4 + (-r) * t 2 3 5 + (r + 1) * t 2 3 8 + (r + 1) * t 3 5 8 + (r*r + 2*r + 1) * t 3 7 8 = 0)
    (d161 : (-r) * t 0 1 6 + t 0 2 3 + (-r + 1) * t 0 3 5 + t 0 3 7 + t 0 3 8 + (-r) * t 1 6 7 + (-r*r) * t 1 6 8 + (-r + 1) * t 2 3 4 + (-r) * t 2 3 5 + t 2 3 8 + (-r + 1) * t 3 5 8 + t 3 7 8 = 0)
    (d141 : r * t 0 1 6 + (-1) * t 0 2 3 + (-1) * t 0 3 5 + (-1) * t 0 3 7 + (-1) * t 0 3 8 + r * t 1 6 7 + (-1) * t 2 3 4 + (-1) * t 2 3 8 + (-1) * t 3 5 8 + (-1) * t 3 7 8 = 0)
    (e8_7 : E8_7 r t) (z367 : t 3 6 7 = 0) (e4_7 : E4_7 r t) (z379 : t 3 7 9 = 0) (e23_1 : E23_1 r t)
    (z156 : t 1 5 6 = 0)
    (d166 : (-r + 1) * t 0 2 8 + (-r + 1) * t 0 3 8 + (-r + 1) * t 0 5 8 + (-r*r + 1) * t 0 6 8 + (-r*r + 1) * t 0 7 8 + t 0 8 9 + t 1 6 8 + (-r + 1) * t 2 3 8 + t 2 8 9 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 + (r*r*r - r*r) * t 5 7 8 + t 5 8 9 + (r + 1) * t 6 8 9 + (r + 1) * t 7 8 9 = 0)
    (d162 : (r - 1) * t 0 2 8 + (r - 1) * t 0 3 8 + (r - 1) * t 0 5 8 + (r*r - 1) * t 0 6 8 + (r*r - 1) * t 0 7 8 + (-1) * t 0 8 9 + (r - 1) * t 1 6 8 + (-r*r + 2*r - 1) * t 2 3 8 + (r - 1) * t 2 8 9 + (-r*r + 2*r - 1) * t 3 5 8 + (-r*r*r + r*r + r - 1) * t 3 7 8 + (r*r*r*r - 2*r*r*r + r*r) * t 5 7 8 + (r - 1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (r*r - 1) * t 7 8 9 = 0)
    (d63 : t 0 2 8 + t 0 5 8 + t 0 6 8 + t 0 7 8 = 0)
    (d164 : (-1) * t 0 2 8 + (r - 1) * t 0 3 8 + (-1) * t 0 5 8 + (r*r - 1) * t 0 6 8 + (-1) * t 0 7 8 + (-1) * t 0 8 9 + (-1) * t 1 6 8 + (r - 1) * t 2 3 8 + (-1) * t 2 8 9 + (r - 1) * t 3 5 8 + (r - 1) * t 3 7 8 + (-1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (-1) * t 7 8 9 = 0)
    :
    (t 4 6 9 = 0) ∧ (t 0 1 6 + t 0 6 9 + t 1 6 7 + t 2 6 9 + (-1) * t 5 7 9 + t 6 8 9 = 0) ∧
    ((r - 1) * t 0 1 5 + (r - 1) * t 0 1 6 + (r - 1) * t 0 2 5 + (-r + 1) * t 0 3 7 + (r*r - 1) * t 0 5 7 + (-r + 1) * t 0 6 8 + (-r*r + 1) * t 0 7 8 + t 0 7 9 + (-r*r + r) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (r*r*r - r*r - r + 1) * t 3 7 8 + (-r*r*r*r + r*r*r + r*r - r) * t 5 7 8 + (r*r - r) * t 5 7 9 + (-r*r + 1) * t 7 8 9 = 0) ∧
    ((-1) * t 0 1 6 + (r - 1) * t 0 5 7 + t 0 6 8 + (r*r - r - 1) * t 1 6 7 + (-r + 1) * t 1 6 8 + (-1) * t 2 6 9 + (r - 1) * t 5 7 8 + r * t 5 7 9 = 0) ∧
    ((-1) * t 0 7 8 + (r - 1) * t 3 7 8 + (-r*r + r) * t 5 7 8 + (-1) * t 7 8 9 = 0) ∧
    (t 0 6 8 + (r*r - r) * t 5 7 8 + t 6 8 9 = 0) ∧ (t 0 5 8 + t 0 6 8 + t 0 7 8 = 0) ∧
    ((-1) * t 0 1 6 + (r - 1) * t 1 6 7 + (-1) * t 1 6 8 = 0) ∧
    ((-r + 1) * t 0 3 5 + (-r*r + r) * t 0 5 7 + r * t 0 5 8 + t 0 5 9 + (-r*r*r + r*r) * t 1 6 7 + (-r + 1) * t 1 6 8 + (r*r - 2*r + 1) * t 2 3 5 + (-r + 1) * t 2 5 9 + (-r + 1) * t 3 5 8 + (-r*r + r) * t 5 7 8 + (-r*r + 1) * t 5 7 9 + t 5 8 9 = 0) ∧
    (t 0 3 5 + r * t 0 5 7 + r * t 0 5 8 + (r + 1) * t 0 5 9 + (-r) * t 1 6 7 + t 1 6 8 + t 2 3 5 + (r + 1) * t 2 5 9 + (r + 1) * t 3 5 8 + (r*r + r) * t 5 7 8 + (r*r + 2*r + 1) * t 5 7 9 + (r*r + 2*r + 1) * t 5 8 9 = 0) ∧
    ((-r + 1) * t 0 3 5 + (-r*r) * t 0 5 7 + t 0 5 9 + r*r * t 1 6 7 + t 1 6 8 + (-r + 1) * t 2 3 5 + t 2 5 9 + (-r + 1) * t 3 5 8 + (-r*r) * t 5 7 8 + (-r*r + 1) * t 5 7 9 + t 5 8 9 = 0) ∧
    ((r - 1) * t 0 3 5 + (r*r - r) * t 0 5 7 + (r*r - r) * t 0 5 8 + (-1) * t 0 5 9 + (-r*r + r) * t 1 6 7 + (r - 1) * t 1 6 8 + (r - 1) * t 2 3 5 + (-1) * t 2 5 9 + (r*r - 1) * t 3 5 8 + (r*r*r - r) * t 5 7 8 + (-r - 1) * t 5 7 9 + (-r - 1) * t 5 8 9 = 0) ∧
    (t 0 3 5 + t 0 5 9 + t 1 6 8 + t 2 3 5 + t 2 5 9 + t 3 5 8 + t 5 7 9 + t 5 8 9 = 0) ∧
    ((-r + 1) * t 0 2 3 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 3 7 + t 0 3 8 + (-r*r*r*r + r*r*r - r*r + r) * t 1 6 7 + (r*r*r - 2*r*r + r) * t 1 6 8 + (-r*r*r + 2*r*r - r) * t 2 3 5 + (-r + 1) * t 2 3 8 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 = 0) ∧
    (t 0 2 3 + t 0 3 5 + (r + 1) * t 0 3 7 + (r + 1) * t 0 3 8 + (-r*r + r) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r) * t 2 3 5 + (r + 1) * t 2 3 8 + (r + 1) * t 3 5 8 + (r*r + 2*r + 1) * t 3 7 8 = 0) ∧
    (t 0 2 3 + (-r + 1) * t 0 3 5 + t 0 3 7 + t 0 3 8 + r * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r) * t 2 3 5 + t 2 3 8 + (-r + 1) * t 3 5 8 + t 3 7 8 = 0) ∧
    ((-1) * t 0 2 3 + (-1) * t 0 3 5 + (-1) * t 0 3 7 + (-1) * t 0 3 8 + (-r) * t 1 6 7 + (-r) * t 1 6 8 + (-1) * t 2 3 8 + (-1) * t 3 5 8 + (-1) * t 3 7 8 = 0) ∧
    ((-r + 1) * t 0 5 7 + (r - 1) * t 0 6 8 + (r - 2) * t 1 6 7 + (r - 2) * t 1 6 8 + (-r*r + 1) * t 5 7 8 + t 5 7 9 + (-1) * t 6 8 9 = 0) ∧
    (t 1 6 7 = 0) ∧ (t 1 3 7 = 0) ∧ (t 1 7 9 = 0) ∧ (t 1 5 7 = 0) ∧
    ((-r + 1) * t 0 2 8 + (-r + 1) * t 0 3 8 + (r*r - r) * t 0 5 8 + t 0 8 9 + t 1 6 8 + (-r + 1) * t 2 3 8 + t 2 8 9 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 + (r*r*r - r*r) * t 5 7 8 + t 5 8 9 + (r + 1) * t 6 8 9 + (r + 1) * t 7 8 9 = 0) ∧
    ((r - 1) * t 0 2 8 + (r - 1) * t 0 3 8 + (-r*r + r) * t 0 5 8 + (-1) * t 0 8 9 + (r - 1) * t 1 6 8 + (-r*r + 2*r - 1) * t 2 3 8 + (r - 1) * t 2 8 9 + (-r*r + 2*r - 1) * t 3 5 8 + (-r*r*r + r*r + r - 1) * t 3 7 8 + (r*r*r*r - 2*r*r*r + r*r) * t 5 7 8 + (r - 1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (r*r - 1) * t 7 8 9 = 0) ∧
    (t 0 2 8 = 0) ∧
    ((-1) * t 0 2 8 + (r - 1) * t 0 3 8 + r*r * t 0 6 8 + (-1) * t 0 8 9 + (-1) * t 1 6 8 + (r - 1) * t 2 3 8 + (-1) * t 2 8 9 + (r - 1) * t 3 5 8 + (r - 1) * t 3 7 8 + (-1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (-1) * t 7 8 9 = 0) := by
  unfold E8_7 at e8_7 ; unfold E4_7 at e4_7 ; unfold E23_1 at e23_1
  have z469 : t 4 6 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * d163 + (-1) * z234)
  have d174 : t 0 1 6 + t 0 6 9 + t 1 6 7 + t 2 6 9 + (-1) * t 5 7 9 + t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d171 + (-1) * d110 + (-1) * z234)
  have d175 : (-r + 1) * t 0 1 6 + (r*r - r) * t 0 5 7 + (-r*r + r) * t 0 6 8 + t 0 6 9 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r + 1) * t 2 6 9 + (-r*r*r*r + r*r*r + r*r - r) * t 5 7 8 + (r*r - 1) * t 5 7 9 + (-r*r + 1) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d170 + (r - 1) * d110 + (r*r + r - 1) * z234)
  have d176 : (r - 1) * t 0 1 5 + (r - 1) * t 0 1 6 + (r - 1) * t 0 2 5 + (-r + 1) * t 0 3 7 + (r*r - 1) * t 0 5 7 + (-r + 1) * t 0 6 8 + (-r*r + 1) * t 0 7 8 + t 0 7 9 + (-r*r + r) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (r*r*r - r*r - r + 1) * t 3 7 8 + (-r*r*r*r + r*r*r + r*r - r) * t 5 7 8 + (r*r - r) * t 5 7 9 + (-r*r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d120 + (-r + 1) * d110 + (-r*r*r + r*r + r - 1) * z278)
  have d177 : (-r + 1) * t 0 1 6 + (r*r - r) * t 0 5 7 + r * t 0 6 8 + t 0 6 9 + (r*r*r - r*r - r + 1) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r + 1) * t 2 6 9 + (r*r - r) * t 5 7 8 + (r*r - 1) * t 5 7 9 + t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d173 + (r - 1) * d110 + (r - 1) * z234)
  have d178 : (r - 1) * t 0 1 5 + (r - 1) * t 0 1 6 + (r - 1) * t 0 2 5 + (-r + 1) * t 0 3 7 + (r*r - 1) * t 0 5 7 + (-r + 1) * t 0 6 8 + t 0 7 8 + t 0 7 9 + (-r*r + r) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (-r + 1) * t 3 7 8 + (r*r - r) * t 5 7 8 + (r*r - r) * t 5 7 9 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d121 + (-r + 1) * d110 + (r - 1) * z278)
  have d179 : (r - 1) * t 0 1 6 + (-r*r + r) * t 0 5 7 + (r*r - r) * t 0 6 8 + (-1) * t 0 6 9 + (r*r - 1) * t 1 6 7 + (r*r - r) * t 1 6 8 + (-1) * t 2 6 9 + (-r*r*r + r) * t 5 7 8 + (r + 1) * t 5 7 9 + (-r - 1) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d172 + (-r + 1) * d110 + 1 * z234)
  have d180 : (-1) * t 0 2 5 + (-1) * t 0 5 7 + t 0 6 8 + t 0 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d128 + 1 * d110 + (-1) * z278)
  have d181 : (-1) * t 0 1 6 + (r - 1) * t 0 5 7 + t 0 6 8 + (r*r - r - 1) * t 1 6 7 + (-r + 1) * t 1 6 8 + (-1) * t 2 6 9 + (r - 1) * t 5 7 8 + r * t 5 7 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * d177 + (-1) * d174)
  have d182 : t 0 1 6 + (-r + 1) * t 0 5 7 + (r - 1) * t 0 6 8 + r * t 1 6 7 + (r - 1) * t 1 6 8 + (-r*r + 1) * t 5 7 8 + t 5 7 9 + (-1) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * d179 + 1 * d174)
  have d183 : (-1) * t 0 1 6 + (r - 1) * t 0 5 7 + (-r + 1) * t 0 6 8 + (r*r - r - 1) * t 1 6 7 + (-r + 1) * t 1 6 8 + (-1) * t 2 6 9 + (-r*r*r + r*r + r - 1) * t 5 7 8 + r * t 5 7 9 + (-r) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * d175 + (-1) * d174)
  have d184 : (-1) * t 0 7 8 + (r - 1) * t 3 7 8 + (-r*r + r) * t 5 7 8 + (-1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 2 0 0 (by norm_num) (by linear_combination 1 * d176 + (-1) * d178)
  have d185 : t 0 6 8 + (r*r - r) * t 5 7 8 + t 6 8 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination (-1) * d183 + 1 * d181)
  have d186 : t 0 1 5 + t 0 3 5 + t 0 5 9 + (-1) * t 1 6 7 + t 2 3 5 + t 2 5 9 + t 3 5 8 + t 5 7 9 + t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d149 + (-1) * d152)
  have d187 : (-r + 1) * t 0 1 5 + (-r + 1) * t 0 3 5 + (-r*r + r) * t 0 5 7 + r * t 0 5 8 + t 0 5 9 + (-r*r*r + r*r + r - 1) * t 1 6 7 + (r*r - 2*r + 1) * t 2 3 5 + (-r + 1) * t 2 5 9 + (-r + 1) * t 3 5 8 + (-r*r + r) * t 5 7 8 + (-r*r + 1) * t 5 7 9 + t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d150 + (r - 1) * d152)
  have d188 : t 0 5 8 + t 0 6 8 + t 0 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d180 + 1 * d152)
  have d189 : (r - 1) * t 0 1 5 + (r - 1) * t 0 3 5 + (r*r - r) * t 0 5 7 + (r*r - r) * t 0 5 8 + (-1) * t 0 5 9 + (-r*r + 1) * t 1 6 7 + (r - 1) * t 2 3 5 + (-1) * t 2 5 9 + (r*r - 1) * t 3 5 8 + (r*r*r - r) * t 5 7 8 + (-r - 1) * t 5 7 9 + (-r - 1) * t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d145 + (-r + 1) * d152)
  have d190 : t 0 1 5 + t 0 3 5 + r * t 0 5 7 + r * t 0 5 8 + (r + 1) * t 0 5 9 + (-r - 1) * t 1 6 7 + t 2 3 5 + (r + 1) * t 2 5 9 + (r + 1) * t 3 5 8 + (r*r + r) * t 5 7 8 + (r*r + 2*r + 1) * t 5 7 9 + (r*r + 2*r + 1) * t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d146 + (-1) * d152)
  have d191 : t 0 1 5 + (-r + 1) * t 0 3 5 + (-r*r) * t 0 5 7 + t 0 5 9 + (r*r - 1) * t 1 6 7 + (-r + 1) * t 2 3 5 + t 2 5 9 + (-r + 1) * t 3 5 8 + (-r*r) * t 5 7 8 + (-r*r + 1) * t 5 7 9 + t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d155 + (-1) * d152)
  have d192 : (-1) * t 0 1 6 + (r - 1) * t 1 6 7 + (-1) * t 1 6 8 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * d156 + (r - 1) * d159)
  have d193 : (-r + 1) * t 0 3 5 + (-r*r + r) * t 0 5 7 + r * t 0 5 8 + t 0 5 9 + (-r*r*r + r*r) * t 1 6 7 + (-r + 1) * t 1 6 8 + (r*r - 2*r + 1) * t 2 3 5 + (-r + 1) * t 2 5 9 + (-r + 1) * t 3 5 8 + (-r*r + r) * t 5 7 8 + (-r*r + 1) * t 5 7 9 + t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d187 + (r - 1) * d159)
  have d194 : t 0 3 5 + r * t 0 5 7 + r * t 0 5 8 + (r + 1) * t 0 5 9 + (-r) * t 1 6 7 + t 1 6 8 + t 2 3 5 + (r + 1) * t 2 5 9 + (r + 1) * t 3 5 8 + (r*r + r) * t 5 7 8 + (r*r + 2*r + 1) * t 5 7 9 + (r*r + 2*r + 1) * t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d190 + (-1) * d159)
  have d195 : (-r + 1) * t 0 3 5 + (-r*r) * t 0 5 7 + t 0 5 9 + r*r * t 1 6 7 + t 1 6 8 + (-r + 1) * t 2 3 5 + t 2 5 9 + (-r + 1) * t 3 5 8 + (-r*r) * t 5 7 8 + (-r*r + 1) * t 5 7 9 + t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d191 + (-1) * d159)
  have d196 : t 0 1 6 + 2 * t 1 6 7 + t 1 6 8 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * d160 + (-r + 1) * d159)
  have d197 : (r - 1) * t 0 3 5 + (r*r - r) * t 0 5 7 + (r*r - r) * t 0 5 8 + (-1) * t 0 5 9 + (-r*r + r) * t 1 6 7 + (r - 1) * t 1 6 8 + (r - 1) * t 2 3 5 + (-1) * t 2 5 9 + (r*r - 1) * t 3 5 8 + (r*r*r - r) * t 5 7 8 + (-r - 1) * t 5 7 9 + (-r - 1) * t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d189 + (-r + 1) * d159)
  have d198 : t 0 3 5 + t 0 5 9 + t 1 6 8 + t 2 3 5 + t 2 5 9 + t 3 5 8 + t 5 7 9 + t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d186 + (-1) * d159)
  have d199 : (-r + 1) * t 0 2 3 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 3 7 + t 0 3 8 + (-r*r*r*r + r*r*r - r*r + r) * t 1 6 7 + (r*r*r - 2*r*r + r) * t 1 6 8 + (-r*r*r + 2*r*r - r) * t 2 3 5 + (-r + 1) * t 2 3 8 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d168 + (-r*r + r) * d196 + (-r*r + 2*r - 1) * z234)
  have d200 : t 1 6 7 = 0 := cancel_good h0 h1 h2 1 0 0 1 (by norm_num) (by linear_combination 1 * d192 + 1 * d196)
  have d201 : t 0 2 3 + t 0 3 5 + (r + 1) * t 0 3 7 + (r + 1) * t 0 3 8 + (-r*r + r) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r) * t 2 3 5 + (r + 1) * t 2 3 8 + (r + 1) * t 3 5 8 + (r*r + 2*r + 1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d158 + r * d196 + (-1) * z234)
  have d202 : t 0 2 3 + (-r + 1) * t 0 3 5 + t 0 3 7 + t 0 3 8 + r * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r) * t 2 3 5 + t 2 3 8 + (-r + 1) * t 3 5 8 + t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d161 + r * d196 + (r - 1) * z234)
  have d203 : (-1) * t 0 2 3 + (-1) * t 0 3 5 + (-1) * t 0 3 7 + (-1) * t 0 3 8 + (-r) * t 1 6 7 + (-r) * t 1 6 8 + (-1) * t 2 3 8 + (-1) * t 3 5 8 + (-1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d141 + (-r) * d196 + 1 * z234)
  have d204 : (-r + 1) * t 0 5 7 + (r - 1) * t 0 6 8 + (r - 2) * t 1 6 7 + (r - 2) * t 1 6 8 + (-r*r + 1) * t 5 7 8 + t 5 7 9 + (-1) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d182 + (-1) * d196)
  have z167 : t 1 6 7 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d200)
  have z137 : t 1 3 7 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e8_7 + (-r) * z167 + (-r) * z367)
  have z179 : t 1 7 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e4_7 + (-1) * z137 + (-1) * z379)
  have z157 : t 1 5 7 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e23_1 + (-1) * z156 + (-1) * z167)
  have d205 : (-r + 1) * t 0 2 8 + (-r + 1) * t 0 3 8 + (r*r - r) * t 0 5 8 + t 0 8 9 + t 1 6 8 + (-r + 1) * t 2 3 8 + t 2 8 9 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 + (r*r*r - r*r) * t 5 7 8 + t 5 8 9 + (r + 1) * t 6 8 9 + (r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d166 + (r*r - 1) * d188)
  have d206 : (r - 1) * t 0 2 8 + (r - 1) * t 0 3 8 + (-r*r + r) * t 0 5 8 + (-1) * t 0 8 9 + (r - 1) * t 1 6 8 + (-r*r + 2*r - 1) * t 2 3 8 + (r - 1) * t 2 8 9 + (-r*r + 2*r - 1) * t 3 5 8 + (-r*r*r + r*r + r - 1) * t 3 7 8 + (r*r*r*r - 2*r*r*r + r*r) * t 5 7 8 + (r - 1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (r*r - 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d162 + (-r*r + 1) * d188)
  have d207 : t 0 2 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d63 + (-1) * d188)
  have d208 : (-1) * t 0 2 8 + (r - 1) * t 0 3 8 + r*r * t 0 6 8 + (-1) * t 0 8 9 + (-1) * t 1 6 8 + (r - 1) * t 2 3 8 + (-1) * t 2 8 9 + (r - 1) * t 3 5 8 + (r - 1) * t 3 7 8 + (-1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (-1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d164 + 1 * d188)
  exact ⟨z469, d174, d176, d181, d184, d185, d188, d192, d193, d194, d195, d197, d198, d199, d201, d202, d203, d204, z167, z137, z179, z157, d205, d206, d207, d208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem core7 {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (r : A) (h0 : r ≠ 0) (h1 : r - 1 ≠ 0)
    (h2 : r + 1 ≠ 0) (t : Fin 10 → Fin 10 → Fin 10 → A)
    (d165 : (-r + 1) * t 0 2 8 + (-r + 1) * t 0 3 8 + (-r + 1) * t 0 5 8 + (r*r*r - r*r + 1) * t 0 6 8 + (-r*r + 1) * t 0 7 8 + (-r*r + 1) * t 0 8 9 + t 1 6 8 + (-r + 1) * t 2 3 8 + (-r*r + 1) * t 2 8 9 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 + (-r*r*r*r + r*r*r - r*r) * t 5 7 8 + (-r*r + 1) * t 5 8 9 + (r*r*r*r - r*r + r + 1) * t 6 8 9 + (-r*r*r - r*r + r + 1) * t 7 8 9 = 0)
    (d188 : t 0 5 8 + t 0 6 8 + t 0 7 8 = 0)
    (d147 : t 0 2 8 + t 0 3 8 + t 0 5 8 + t 0 6 8 + t 0 7 8 + t 0 8 9 + t 1 6 8 + t 2 3 8 + t 2 7 8 + t 2 8 9 + t 3 5 8 + t 3 7 8 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0)
    (z278 : t 2 7 8 = 0)
    (d184 : (-1) * t 0 7 8 + (r - 1) * t 3 7 8 + (-r*r + r) * t 5 7 8 + (-1) * t 7 8 9 = 0)
    (d157 : (-1) * t 0 2 8 + (r - 1) * t 0 3 8 + (r - 1) * t 0 5 8 + (r*r - 1) * t 0 6 8 + (r*r - 1) * t 0 7 8 + (-1) * t 0 8 9 + (-1) * t 1 6 8 + (r - 1) * t 2 3 8 + (-1) * t 2 8 9 + (-r*r + 2*r - 1) * t 3 5 8 + (-r*r*r + r*r + r - 1) * t 3 7 8 + (r*r*r*r - r*r*r) * t 5 7 8 + (r - 1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (r*r - 1) * t 7 8 9 = 0)
    (d207 : t 0 2 8 = 0)
    (d208 : (-1) * t 0 2 8 + (r - 1) * t 0 3 8 + r*r * t 0 6 8 + (-1) * t 0 8 9 + (-1) * t 1 6 8 + (r - 1) * t 2 3 8 + (-1) * t 2 8 9 + (r - 1) * t 3 5 8 + (r - 1) * t 3 7 8 + (-1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (-1) * t 7 8 9 = 0)
    (d185 : t 0 6 8 + (r*r - r) * t 5 7 8 + t 6 8 9 = 0)
    (d204 : (-r + 1) * t 0 5 7 + (r - 1) * t 0 6 8 + (r - 2) * t 1 6 7 + (r - 2) * t 1 6 8 + (-r*r + 1) * t 5 7 8 + t 5 7 9 + (-1) * t 6 8 9 = 0)
    (z167 : t 1 6 7 = 0)
    (d195 : (-r + 1) * t 0 3 5 + (-r*r) * t 0 5 7 + t 0 5 9 + r*r * t 1 6 7 + t 1 6 8 + (-r + 1) * t 2 3 5 + t 2 5 9 + (-r + 1) * t 3 5 8 + (-r*r) * t 5 7 8 + (-r*r + 1) * t 5 7 9 + t 5 8 9 = 0)
    (d193 : (-r + 1) * t 0 3 5 + (-r*r + r) * t 0 5 7 + r * t 0 5 8 + t 0 5 9 + (-r*r*r + r*r) * t 1 6 7 + (-r + 1) * t 1 6 8 + (r*r - 2*r + 1) * t 2 3 5 + (-r + 1) * t 2 5 9 + (-r + 1) * t 3 5 8 + (-r*r + r) * t 5 7 8 + (-r*r + 1) * t 5 7 9 + t 5 8 9 = 0)
    (d194 : t 0 3 5 + r * t 0 5 7 + r * t 0 5 8 + (r + 1) * t 0 5 9 + (-r) * t 1 6 7 + t 1 6 8 + t 2 3 5 + (r + 1) * t 2 5 9 + (r + 1) * t 3 5 8 + (r*r + r) * t 5 7 8 + (r*r + 2*r + 1) * t 5 7 9 + (r*r + 2*r + 1) * t 5 8 9 = 0)
    (d197 : (r - 1) * t 0 3 5 + (r*r - r) * t 0 5 7 + (r*r - r) * t 0 5 8 + (-1) * t 0 5 9 + (-r*r + r) * t 1 6 7 + (r - 1) * t 1 6 8 + (r - 1) * t 2 3 5 + (-1) * t 2 5 9 + (r*r - 1) * t 3 5 8 + (r*r*r - r) * t 5 7 8 + (-r - 1) * t 5 7 9 + (-r - 1) * t 5 8 9 = 0)
    (d199 : (-r + 1) * t 0 2 3 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 3 7 + t 0 3 8 + (-r*r*r*r + r*r*r - r*r + r) * t 1 6 7 + (r*r*r - 2*r*r + r) * t 1 6 8 + (-r*r*r + 2*r*r - r) * t 2 3 5 + (-r + 1) * t 2 3 8 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 = 0)
    (d41 : t 2 3 4 + t 2 3 8 + t 3 5 8 + t 3 7 8 = 0) (z234 : t 2 3 4 = 0)
    (d36 : t 0 2 3 + t 0 3 5 + t 0 3 7 + t 0 3 8 + t 2 3 4 + t 2 3 8 + t 3 5 8 + t 3 7 8 = 0)
    (d205 : (-r + 1) * t 0 2 8 + (-r + 1) * t 0 3 8 + (r*r - r) * t 0 5 8 + t 0 8 9 + t 1 6 8 + (-r + 1) * t 2 3 8 + t 2 8 9 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 + (r*r*r - r*r) * t 5 7 8 + t 5 8 9 + (r + 1) * t 6 8 9 + (r + 1) * t 7 8 9 = 0)
    (d206 : (r - 1) * t 0 2 8 + (r - 1) * t 0 3 8 + (-r*r + r) * t 0 5 8 + (-1) * t 0 8 9 + (r - 1) * t 1 6 8 + (-r*r + 2*r - 1) * t 2 3 8 + (r - 1) * t 2 8 9 + (-r*r + 2*r - 1) * t 3 5 8 + (-r*r*r + r*r + r - 1) * t 3 7 8 + (r*r*r*r - 2*r*r*r + r*r) * t 5 7 8 + (r - 1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (r*r - 1) * t 7 8 9 = 0)
    (d203 : (-1) * t 0 2 3 + (-1) * t 0 3 5 + (-1) * t 0 3 7 + (-1) * t 0 3 8 + (-r) * t 1 6 7 + (-r) * t 1 6 8 + (-1) * t 2 3 8 + (-1) * t 3 5 8 + (-1) * t 3 7 8 = 0)
    (d202 : t 0 2 3 + (-r + 1) * t 0 3 5 + t 0 3 7 + t 0 3 8 + r * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r) * t 2 3 5 + t 2 3 8 + (-r + 1) * t 3 5 8 + t 3 7 8 = 0)
    (d201 : t 0 2 3 + t 0 3 5 + (r + 1) * t 0 3 7 + (r + 1) * t 0 3 8 + (-r*r + r) * t 1 6 7 + (-r*r + r) * t 1 6 8 + (-r) * t 2 3 5 + (r + 1) * t 2 3 8 + (r + 1) * t 3 5 8 + (r*r + 2*r + 1) * t 3 7 8 = 0)
    (d82 : t 1 4 6 + t 1 6 8 = 0) (d68 : (-r) * t 1 4 6 + (-1) * t 1 8 9 = 0)
    (d15 : (-1) * t 1 3 4 + t 1 8 9 = 0) (e4_4 : E4_4 r t) (z349 : t 3 4 9 = 0) (e4_8 : E4_8 r t)
    (z389 : t 3 8 9 = 0) (d159 : t 0 1 5 + (-1) * t 1 6 7 + (-1) * t 1 6 8 = 0)
    (d192 : (-1) * t 0 1 6 + (r - 1) * t 1 6 7 + (-1) * t 1 6 8 = 0) (e8_0 : E8_0 r t)
    (z036 : t 0 3 6 = 0) (e4_0 : E4_0 r t) (z039 : t 0 3 9 = 0) (d92 : t 0 1 5 + t 0 1 6 + t 0 1 7 = 0)
    (d66 : t 1 4 6 + t 2 3 4 + t 2 4 9 + t 4 6 9 = 0) (z469 : t 4 6 9 = 0)
    :
    (t 0 2 8 = 0) ∧
    (t 0 5 8 + (r - 1) * t 3 7 8 + (-2*r*r + 2*r) * t 5 7 8 + (-1) * t 6 8 9 + (-1) * t 7 8 9 = 0) ∧
    ((-r + 1) * t 0 5 7 + (r - 2) * t 1 6 8 + (-r*r*r + r*r - r + 1) * t 5 7 8 + t 5 7 9 + (-r) * t 6 8 9 = 0) ∧
    ((r*r - 2*r + 1) * t 0 3 5 + (-r + 1) * t 0 5 9 + (r*r*r - 2*r*r - r + 1) * t 1 6 8 + (r*r - 2*r + 1) * t 2 3 5 + (-r + 1) * t 2 5 9 + (r*r - 2*r + 1) * t 3 5 8 + (-r*r*r*r*r + r*r*r*r) * t 5 7 8 + (r*r*r - r + 1) * t 5 7 9 + (-r + 1) * t 5 8 9 + (-r*r*r) * t 6 8 9 = 0) ∧
    ((r - 1) * t 0 3 5 + (-r) * t 0 5 8 + (-1) * t 0 5 9 + (r*r - r - 1) * t 1 6 8 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 3 5 8 + (-r*r*r*r + r*r*r) * t 5 7 8 + (r*r + r - 1) * t 5 7 9 + (-1) * t 5 8 9 + (-r*r) * t 6 8 9 = 0) ∧
    ((-r + 1) * t 0 3 5 + (-r*r + r) * t 0 5 8 + (-r*r + 1) * t 0 5 9 + (-r*r + r + 1) * t 1 6 8 + (-r + 1) * t 2 3 5 + (-r*r + 1) * t 2 5 9 + (-r*r + 1) * t 3 5 8 + (r*r*r*r - 2*r*r*r + r*r) * t 5 7 8 + (-r*r*r - r*r + 1) * t 5 7 9 + (-r*r*r - r*r + r + 1) * t 5 8 9 + r*r * t 6 8 9 = 0) ∧
    ((-r + 1) * t 0 3 5 + (-r*r + r) * t 0 5 8 + t 0 5 9 + (-r*r + r + 1) * t 1 6 8 + (-r + 1) * t 2 3 5 + t 2 5 9 + (-r*r + 1) * t 3 5 8 + (r*r*r*r - 2*r*r*r + r*r) * t 5 7 8 + t 5 7 9 + (r + 1) * t 5 8 9 + r*r * t 6 8 9 = 0) ∧
    ((r - 1) * t 0 3 8 + (-r*r + r) * t 0 5 8 + (-1) * t 0 8 9 + (-1) * t 1 6 8 + (-1) * t 2 8 9 + (-r*r + r) * t 3 5 8 + (-r*r*r + r*r) * t 3 7 8 + (r*r*r*r - r*r*r) * t 5 7 8 + (r - 1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (r*r - 1) * t 7 8 9 = 0) ∧
    (t 0 3 8 + t 0 8 9 + t 1 6 8 + t 2 8 9 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0) ∧
    (t 0 2 3 + t 0 3 5 + t 0 3 7 + t 0 3 8 = 0) ∧
    ((-r + 1) * t 0 3 8 + (r*r - r) * t 0 5 8 + t 0 8 9 + t 1 6 8 + t 2 8 9 + (-r*r + r) * t 3 7 8 + (r*r*r - r*r) * t 5 7 8 + t 5 8 9 + (r + 1) * t 6 8 9 + (r + 1) * t 7 8 9 = 0) ∧
    ((r - 1) * t 0 3 8 + (-r*r + r) * t 0 5 8 + (-1) * t 0 8 9 + (r - 1) * t 1 6 8 + (r - 1) * t 2 8 9 + (-r*r*r + 2*r*r - r) * t 3 7 8 + (r*r*r*r - 2*r*r*r + r*r) * t 5 7 8 + (r - 1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (r*r - 1) * t 7 8 9 = 0) ∧
    ((r - 1) * t 0 3 8 + (-1) * t 0 8 9 + (-1) * t 1 6 8 + (-1) * t 2 8 9 + (-r*r*r*r + r*r*r) * t 5 7 8 + (-1) * t 5 8 9 + (-1) * t 6 8 9 + (-1) * t 7 8 9 = 0) ∧
    ((-r + 1) * t 0 3 8 + (r*r - r) * t 0 5 8 + (-r*r + 1) * t 0 8 9 + t 1 6 8 + (-r*r + 1) * t 2 8 9 + (-r*r + r) * t 3 7 8 + (-r*r*r*r*r + r*r*r - r*r) * t 5 7 8 + (-r*r + 1) * t 5 8 9 + (r*r*r*r - r*r*r - r*r + r + 1) * t 6 8 9 + (-r*r*r - r*r + r + 1) * t 7 8 9 = 0) ∧
    ((-1) * t 0 2 3 + (-1) * t 0 3 5 + (-r + 1) * t 1 6 8 + (-1) * t 2 3 5 + (r + 1) * t 3 7 8 = 0) ∧
    ((-1) * t 0 3 5 + (-r + 1) * t 1 6 8 + (-1) * t 2 3 5 + (-1) * t 3 5 8 = 0) ∧
    ((r - 1) * t 0 2 3 + (r - 1) * t 0 3 5 + r * t 0 3 8 + (r*r - 2*r + 1) * t 1 6 8 + (-r*r + 2*r - 1) * t 2 3 5 + (-r + 1) * t 3 7 8 = 0) ∧
    (t 1 6 8 = 0) ∧ (t 1 4 6 = 0) ∧ (t 1 8 9 = 0) ∧ (t 1 3 4 = 0) ∧ (t 1 4 9 = 0) ∧ (t 1 3 8 = 0) ∧
    (t 0 1 5 = 0) ∧ (t 0 1 6 = 0) ∧ (t 0 1 3 = 0) ∧ (t 0 1 9 = 0) ∧ (t 0 1 7 = 0) ∧ (t 2 4 9 = 0) := by
  unfold E4_4 at e4_4 ; unfold E4_8 at e4_8 ; unfold E8_0 at e8_0 ; unfold E4_0 at e4_0
  have d209 : (-r + 1) * t 0 2 8 + (-r + 1) * t 0 3 8 + (r*r - r) * t 0 5 8 + r*r*r * t 0 6 8 + (-r*r + 1) * t 0 8 9 + t 1 6 8 + (-r + 1) * t 2 3 8 + (-r*r + 1) * t 2 8 9 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 + (-r*r*r*r + r*r*r - r*r) * t 5 7 8 + (-r*r + 1) * t 5 8 9 + (r*r*r*r - r*r + r + 1) * t 6 8 9 + (-r*r*r - r*r + r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d165 + (r*r - 1) * d188)
  have d210 : t 0 2 8 + t 0 3 8 + t 0 8 9 + t 1 6 8 + t 2 3 8 + t 2 8 9 + t 3 5 8 + t 3 7 8 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d147 + (-1) * d188 + (-1) * z278)
  have d211 : t 0 5 8 + t 0 6 8 + (r - 1) * t 3 7 8 + (-r*r + r) * t 5 7 8 + (-1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d184 + 1 * d188)
  have d212 : (-1) * t 0 2 8 + (r - 1) * t 0 3 8 + (-r*r + r) * t 0 5 8 + (-1) * t 0 8 9 + (-1) * t 1 6 8 + (r - 1) * t 2 3 8 + (-1) * t 2 8 9 + (-r*r + 2*r - 1) * t 3 5 8 + (-r*r*r + r*r + r - 1) * t 3 7 8 + (r*r*r*r - r*r*r) * t 5 7 8 + (r - 1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (r*r - 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d157 + (-r*r + 1) * d188)
  have z028 : t 0 2 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d207)
  have d213 : (r - 1) * t 0 3 8 + (-1) * t 0 8 9 + (-1) * t 1 6 8 + (r - 1) * t 2 3 8 + (-1) * t 2 8 9 + (r - 1) * t 3 5 8 + (r - 1) * t 3 7 8 + (-r*r*r*r + r*r*r) * t 5 7 8 + (-1) * t 5 8 9 + (-1) * t 6 8 9 + (-1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d208 + (-r*r) * d185 + 1 * z028)
  have d214 : t 0 5 8 + (r - 1) * t 3 7 8 + (-2*r*r + 2*r) * t 5 7 8 + (-1) * t 6 8 9 + (-1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d211 + (-1) * d185)
  have d215 : (-r + 1) * t 0 5 7 + (r - 2) * t 1 6 8 + (-r*r*r + r*r - r + 1) * t 5 7 8 + t 5 7 9 + (-r) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d204 + (-r + 1) * d185 + (-r + 2) * z167)
  have d216 : (-r + 1) * t 0 3 8 + (r*r - r) * t 0 5 8 + (-r*r + 1) * t 0 8 9 + t 1 6 8 + (-r + 1) * t 2 3 8 + (-r*r + 1) * t 2 8 9 + (-r + 1) * t 3 5 8 + (-r*r + 1) * t 3 7 8 + (-r*r*r*r*r + r*r*r - r*r) * t 5 7 8 + (-r*r + 1) * t 5 8 9 + (r*r*r*r - r*r*r - r*r + r + 1) * t 6 8 9 + (-r*r*r - r*r + r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d209 + (-r*r*r) * d185 + (r - 1) * z028)
  have d217 : (r*r - 2*r + 1) * t 0 3 5 + (-r + 1) * t 0 5 9 + (r*r*r - 2*r*r - r + 1) * t 1 6 8 + (r*r - 2*r + 1) * t 2 3 5 + (-r + 1) * t 2 5 9 + (r*r - 2*r + 1) * t 3 5 8 + (-r*r*r*r*r + r*r*r*r) * t 5 7 8 + (r*r*r - r + 1) * t 5 7 9 + (-r + 1) * t 5 8 9 + (-r*r*r) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-r + 1) * d195 + r*r * d215 + (r*r*r - r*r) * z167)
  have d218 : (r - 1) * t 0 3 5 + (-r) * t 0 5 8 + (-1) * t 0 5 9 + (r*r - r - 1) * t 1 6 8 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 3 5 8 + (-r*r*r*r + r*r*r) * t 5 7 8 + (r*r + r - 1) * t 5 7 9 + (-1) * t 5 8 9 + (-r*r) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d193 + r * d215 + (-r*r*r + r*r) * z167)
  have d219 : (-r + 1) * t 0 3 5 + (-r*r + r) * t 0 5 8 + (-r*r + 1) * t 0 5 9 + (-r*r + r + 1) * t 1 6 8 + (-r + 1) * t 2 3 5 + (-r*r + 1) * t 2 5 9 + (-r*r + 1) * t 3 5 8 + (r*r*r*r - 2*r*r*r + r*r) * t 5 7 8 + (-r*r*r - r*r + 1) * t 5 7 9 + (-r*r*r - r*r + r + 1) * t 5 8 9 + r*r * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-r + 1) * d194 + (-r) * d215 + (-r*r + r) * z167)
  have d220 : (-r + 1) * t 0 3 5 + (-r*r + r) * t 0 5 8 + t 0 5 9 + (-r*r + r + 1) * t 1 6 8 + (-r + 1) * t 2 3 5 + t 2 5 9 + (-r*r + 1) * t 3 5 8 + (r*r*r*r - 2*r*r*r + r*r) * t 5 7 8 + t 5 7 9 + (r + 1) * t 5 8 9 + r*r * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d197 + (-r) * d215 + (-r*r + r) * z167)
  have d221 : (-r + 1) * t 0 2 3 + (-r + 1) * t 0 3 5 + (-r*r + 1) * t 0 3 7 + t 0 3 8 + (r*r*r - 2*r*r + r) * t 1 6 8 + (-r*r*r + 2*r*r - r) * t 2 3 5 + (-r*r + r) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d199 + (r - 1) * d41 + (r*r*r*r - r*r*r + r*r - r) * z167 + (-r + 1) * z234)
  have d222 : (r - 1) * t 0 3 8 + (-r*r + r) * t 0 5 8 + (-1) * t 0 8 9 + (-1) * t 1 6 8 + (-1) * t 2 8 9 + (-r*r + r) * t 3 5 8 + (-r*r*r + r*r) * t 3 7 8 + (r*r*r*r - r*r*r) * t 5 7 8 + (r - 1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (r*r - 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d212 + (-r + 1) * d41 + 1 * z028 + (r - 1) * z234)
  have d223 : t 0 3 8 + t 0 8 9 + t 1 6 8 + t 2 8 9 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d210 + (-1) * d41 + (-1) * z028 + 1 * z234)
  have d224 : t 0 2 3 + t 0 3 5 + t 0 3 7 + t 0 3 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d36 + (-1) * d41)
  have d225 : (-r + 1) * t 0 3 8 + (r*r - r) * t 0 5 8 + t 0 8 9 + t 1 6 8 + t 2 8 9 + (-r*r + r) * t 3 7 8 + (r*r*r - r*r) * t 5 7 8 + t 5 8 9 + (r + 1) * t 6 8 9 + (r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d205 + (r - 1) * d41 + (r - 1) * z028 + (-r + 1) * z234)
  have d226 : (r - 1) * t 0 3 8 + (-r*r + r) * t 0 5 8 + (-1) * t 0 8 9 + (r - 1) * t 1 6 8 + (r - 1) * t 2 8 9 + (-r*r*r + 2*r*r - r) * t 3 7 8 + (r*r*r*r - 2*r*r*r + r*r) * t 5 7 8 + (r - 1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (r*r - 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d206 + (r*r - 2*r + 1) * d41 + (-r + 1) * z028 + (-r*r + 2*r - 1) * z234)
  have d227 : (r - 1) * t 0 3 8 + (-1) * t 0 8 9 + (-1) * t 1 6 8 + (-1) * t 2 8 9 + (-r*r*r*r + r*r*r) * t 5 7 8 + (-1) * t 5 8 9 + (-1) * t 6 8 9 + (-1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d213 + (-r + 1) * d41 + (r - 1) * z234)
  have d228 : (-r + 1) * t 0 3 8 + (r*r - r) * t 0 5 8 + (-r*r + 1) * t 0 8 9 + t 1 6 8 + (-r*r + 1) * t 2 8 9 + (-r*r + r) * t 3 7 8 + (-r*r*r*r*r + r*r*r - r*r) * t 5 7 8 + (-r*r + 1) * t 5 8 9 + (r*r*r*r - r*r*r - r*r + r + 1) * t 6 8 9 + (-r*r*r - r*r + r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d216 + (r - 1) * d41 + (-r + 1) * z234)
  have d229 : (-1) * t 0 2 3 + (-1) * t 0 3 5 + (-1) * t 0 3 7 + (-1) * t 0 3 8 + (-r) * t 1 6 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d203 + 1 * d41 + r * z167 + (-1) * z234)
  have d230 : t 0 2 3 + (-r + 1) * t 0 3 5 + t 0 3 7 + t 0 3 8 + (-r*r + r) * t 1 6 8 + (-r) * t 2 3 5 + (-r) * t 3 5 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d202 + (-1) * d41 + (-r) * z167 + 1 * z234)
  have d231 : t 0 2 3 + t 0 3 5 + (r + 1) * t 0 3 7 + (r + 1) * t 0 3 8 + (-r*r + r) * t 1 6 8 + (-r) * t 2 3 5 + (r*r + r) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d201 + (-r - 1) * d41 + (r*r - r) * z167 + (r + 1) * z234)
  have d232 : (-1) * t 0 2 3 + (-1) * t 0 3 5 + (-r + 1) * t 1 6 8 + (-1) * t 2 3 5 + (r + 1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * d231 + (-r - 1) * d224)
  have d233 : (-1) * t 0 3 5 + (-r + 1) * t 1 6 8 + (-1) * t 2 3 5 + (-1) * t 3 5 8 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * d230 + (-1) * d224)
  have d234 : (r - 1) * t 0 2 3 + (r - 1) * t 0 3 5 + r * t 0 3 8 + (r*r - 2*r + 1) * t 1 6 8 + (-r*r + 2*r - 1) * t 2 3 5 + (-r + 1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * d221 + (r*r - 1) * d224)
  have d235 : (-1) * t 1 6 8 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * d229 + 1 * d224)
  have z168 : t 1 6 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d235)
  have z146 : t 1 4 6 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d82 + (-1) * z168)
  have z189 : t 1 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d68 + (-r) * z146)
  have z134 : t 1 3 4 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d15 + 1 * z189)
  have z149 : t 1 4 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e4_4 + (-1) * z134 + (-1) * z349)
  have z138 : t 1 3 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e4_8 + (-1) * z189 + (-1) * z389)
  have z015 : t 0 1 5 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d159 + 1 * z168 + 1 * z167)
  have z016 : t 0 1 6 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d192 + (-1) * z168 + (r - 1) * z167)
  have z013 : t 0 1 3 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e8_0 + (-r) * z016 + (-r) * z036)
  have z019 : t 0 1 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e4_0 + (-1) * z013 + (-1) * z039)
  have z017 : t 0 1 7 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d92 + (-1) * z015 + (-1) * z016)
  have z249 : t 2 4 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d66 + (-1) * z469 + (-1) * z234 + (-1) * z146)
  exact ⟨z028, d214, d215, d217, d218, d219, d220, d222, d223, d224, d225, d226, d227, d228, d232, d233, d234, z168, z146, z189, z134, z149, z138, z015, z016, z013, z019, z017, z249⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem core8 {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (r : A) (h0 : r ≠ 0) (h1 : r - 1 ≠ 0)
    (h2 : r + 1 ≠ 0) (t : Fin 10 → Fin 10 → Fin 10 → A)
    (d234 : (r - 1) * t 0 2 3 + (r - 1) * t 0 3 5 + r * t 0 3 8 + (r*r - 2*r + 1) * t 1 6 8 + (-r*r + 2*r - 1) * t 2 3 5 + (-r + 1) * t 3 7 8 = 0)
    (d232 : (-1) * t 0 2 3 + (-1) * t 0 3 5 + (-r + 1) * t 1 6 8 + (-1) * t 2 3 5 + (r + 1) * t 3 7 8 = 0)
    (d217 : (r*r - 2*r + 1) * t 0 3 5 + (-r + 1) * t 0 5 9 + (r*r*r - 2*r*r - r + 1) * t 1 6 8 + (r*r - 2*r + 1) * t 2 3 5 + (-r + 1) * t 2 5 9 + (r*r - 2*r + 1) * t 3 5 8 + (-r*r*r*r*r + r*r*r*r) * t 5 7 8 + (r*r*r - r + 1) * t 5 7 9 + (-r + 1) * t 5 8 9 + (-r*r*r) * t 6 8 9 = 0)
    (d233 : (-1) * t 0 3 5 + (-r + 1) * t 1 6 8 + (-1) * t 2 3 5 + (-1) * t 3 5 8 = 0)
    (z168 : t 1 6 8 = 0)
    (d218 : (r - 1) * t 0 3 5 + (-r) * t 0 5 8 + (-1) * t 0 5 9 + (r*r - r - 1) * t 1 6 8 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 3 5 8 + (-r*r*r*r + r*r*r) * t 5 7 8 + (r*r + r - 1) * t 5 7 9 + (-1) * t 5 8 9 + (-r*r) * t 6 8 9 = 0)
    (d219 : (-r + 1) * t 0 3 5 + (-r*r + r) * t 0 5 8 + (-r*r + 1) * t 0 5 9 + (-r*r + r + 1) * t 1 6 8 + (-r + 1) * t 2 3 5 + (-r*r + 1) * t 2 5 9 + (-r*r + 1) * t 3 5 8 + (r*r*r*r - 2*r*r*r + r*r) * t 5 7 8 + (-r*r*r - r*r + 1) * t 5 7 9 + (-r*r*r - r*r + r + 1) * t 5 8 9 + r*r * t 6 8 9 = 0)
    (d198 : t 0 3 5 + t 0 5 9 + t 1 6 8 + t 2 3 5 + t 2 5 9 + t 3 5 8 + t 5 7 9 + t 5 8 9 = 0)
    (d220 : (-r + 1) * t 0 3 5 + (-r*r + r) * t 0 5 8 + t 0 5 9 + (-r*r + r + 1) * t 1 6 8 + (-r + 1) * t 2 3 5 + t 2 5 9 + (-r*r + 1) * t 3 5 8 + (r*r*r*r - 2*r*r*r + r*r) * t 5 7 8 + t 5 7 9 + (r + 1) * t 5 8 9 + r*r * t 6 8 9 = 0)
    (d222 : (r - 1) * t 0 3 8 + (-r*r + r) * t 0 5 8 + (-1) * t 0 8 9 + (-1) * t 1 6 8 + (-1) * t 2 8 9 + (-r*r + r) * t 3 5 8 + (-r*r*r + r*r) * t 3 7 8 + (r*r*r*r - r*r*r) * t 5 7 8 + (r - 1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (r*r - 1) * t 7 8 9 = 0)
    (d228 : (-r + 1) * t 0 3 8 + (r*r - r) * t 0 5 8 + (-r*r + 1) * t 0 8 9 + t 1 6 8 + (-r*r + 1) * t 2 8 9 + (-r*r + r) * t 3 7 8 + (-r*r*r*r*r + r*r*r - r*r) * t 5 7 8 + (-r*r + 1) * t 5 8 9 + (r*r*r*r - r*r*r - r*r + r + 1) * t 6 8 9 + (-r*r*r - r*r + r + 1) * t 7 8 9 = 0)
    (d227 : (r - 1) * t 0 3 8 + (-1) * t 0 8 9 + (-1) * t 1 6 8 + (-1) * t 2 8 9 + (-r*r*r*r + r*r*r) * t 5 7 8 + (-1) * t 5 8 9 + (-1) * t 6 8 9 + (-1) * t 7 8 9 = 0)
    (d225 : (-r + 1) * t 0 3 8 + (r*r - r) * t 0 5 8 + t 0 8 9 + t 1 6 8 + t 2 8 9 + (-r*r + r) * t 3 7 8 + (r*r*r - r*r) * t 5 7 8 + t 5 8 9 + (r + 1) * t 6 8 9 + (r + 1) * t 7 8 9 = 0)
    (d226 : (r - 1) * t 0 3 8 + (-r*r + r) * t 0 5 8 + (-1) * t 0 8 9 + (r - 1) * t 1 6 8 + (r - 1) * t 2 8 9 + (-r*r*r + 2*r*r - r) * t 3 7 8 + (r*r*r*r - 2*r*r*r + r*r) * t 5 7 8 + (r - 1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (r*r - 1) * t 7 8 9 = 0)
    (d214 : t 0 5 8 + (r - 1) * t 3 7 8 + (-2*r*r + 2*r) * t 5 7 8 + (-1) * t 6 8 9 + (-1) * t 7 8 9 = 0)
    (d223 : t 0 3 8 + t 0 8 9 + t 1 6 8 + t 2 8 9 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0)
    (d98 : t 1 6 8 + (-1) * t 2 3 4 + t 2 8 9 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0) (z234 : t 2 3 4 = 0)
    :
    ((-1) * t 0 3 8 + (r - 1) * t 2 3 5 + (-r + 1) * t 3 7 8 = 0) ∧
    ((-1) * t 0 5 9 + (-1) * t 2 5 9 + (-1) * t 5 7 9 + (-1) * t 5 8 9 = 0) ∧
    ((-r + 1) * t 0 5 8 + (-r + 1) * t 3 5 8 + (r*r*r - 2*r*r + r) * t 5 7 8 + t 5 8 9 + r * t 6 8 9 = 0) ∧
    ((-1) * t 0 5 9 + (-1) * t 2 5 9 + (-r*r + r) * t 5 7 8 + (-1) * t 5 8 9 + (-1) * t 6 8 9 = 0) ∧
    (t 0 3 8 + t 0 5 8 + (-1) * t 2 5 9 + (r - 1) * t 3 7 8 + (-r*r + r) * t 5 7 8 + (-1) * t 6 8 9 = 0) ∧
    ((r*r - r) * t 5 7 8 + t 5 8 9 + t 6 8 9 = 0) ∧
    ((r - 1) * t 0 3 8 + (-1) * t 0 8 9 + (-1) * t 2 8 9 + (-r*r*r + r*r) * t 3 7 8 + (-r - 1) * t 5 8 9 + (-r - 1) * t 6 8 9 + (r*r - 1) * t 7 8 9 = 0) ∧
    (2 * t 0 3 8 + (-2*r + 2) * t 2 8 9 + (-r) * t 6 8 9 + (-2*r + 2) * t 7 8 9 = 0) ∧
    (t 0 3 8 + (-r) * t 2 8 9 + (-r) * t 7 8 9 = 0) ∧
    ((2*r - 1) * t 0 3 8 + (r*r*r - 2*r*r + r) * t 7 8 9 = 0) ∧ (t 0 3 8 = 0) ∧ (t 0 8 9 = 0) := by
  have d236 : (-1) * t 0 3 8 + (r - 1) * t 2 3 5 + (-r + 1) * t 3 7 8 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination (-1) * d234 + (-r + 1) * d232)
  have d237 : (r - 1) * t 0 5 9 + (r - 1) * t 2 5 9 + (r*r*r*r*r - r*r*r*r) * t 5 7 8 + (-r*r*r + r - 1) * t 5 7 9 + (r - 1) * t 5 8 9 + r*r*r * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d217 + (-r*r + 2*r - 1) * d233 + (r*r - 4*r + 2) * z168)
  have d238 : r * t 0 5 8 + t 0 5 9 + (r*r - r) * t 2 3 5 + (-r + 1) * t 2 5 9 + (r*r*r*r - r*r*r) * t 5 7 8 + (-r*r - r + 1) * t 5 7 9 + t 5 8 9 + r*r * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d218 + (-r + 1) * d233 + (r - 2) * z168)
  have d239 : (r*r - r) * t 0 5 8 + (r*r - 1) * t 0 5 9 + (r*r - 1) * t 2 5 9 + (r*r - r) * t 3 5 8 + (-r*r*r*r + 2*r*r*r - r*r) * t 5 7 8 + (r*r*r + r*r - 1) * t 5 7 9 + (r*r*r + r*r - r - 1) * t 5 8 9 + (-r*r) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d219 + (r - 1) * d233 + (-r + 2) * z168)
  have d240 : (-1) * t 0 5 9 + (-1) * t 2 5 9 + (-1) * t 5 7 9 + (-1) * t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d198 + (-1) * d233 + (-r + 2) * z168)
  have d241 : (r*r - r) * t 0 5 8 + (-1) * t 0 5 9 + (-1) * t 2 5 9 + (r*r - r) * t 3 5 8 + (-r*r*r*r + 2*r*r*r - r*r) * t 5 7 8 + (-1) * t 5 7 9 + (-r - 1) * t 5 8 9 + (-r*r) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d220 + (r - 1) * d233 + (-r + 2) * z168)
  have d242 : r * t 0 3 8 + r * t 0 5 8 + t 0 5 9 + (-r + 1) * t 2 5 9 + (r*r - r) * t 3 7 8 + (r*r*r*r - r*r*r) * t 5 7 8 + (-r*r - r + 1) * t 5 7 9 + t 5 8 9 + r*r * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d238 + (-r) * d236)
  have d243 : (-1) * t 0 3 8 + (-1) * t 0 5 8 + (-r - 1) * t 0 5 9 + (-r) * t 2 5 9 + (-r + 1) * t 3 7 8 + (-r*r*r + r*r) * t 5 7 8 + (-r - 1) * t 5 8 9 + (-r) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination (-1) * d242 + (r*r + r - 1) * d240)
  have d244 : (-r + 1) * t 0 5 8 + r*r * t 0 5 9 + r*r * t 2 5 9 + (-r + 1) * t 3 5 8 + (r*r*r - 2*r*r + r) * t 5 7 8 + t 5 8 9 + r * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination (-1) * d239 + (-r*r*r - r*r + 1) * d240)
  have d245 : (-r + 1) * t 0 5 8 + (-r + 1) * t 3 5 8 + (r*r*r - 2*r*r + r) * t 5 7 8 + t 5 8 9 + r * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination (-1) * d241 + 1 * d240)
  have d246 : (-1) * t 0 5 9 + (-1) * t 2 5 9 + (-r*r + r) * t 5 7 8 + (-1) * t 5 8 9 + (-1) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 3 0 0 (by norm_num) (by linear_combination (-1) * d237 + (r*r*r - r + 1) * d240)
  have d247 : t 0 3 8 + t 0 5 8 + (-1) * t 2 5 9 + (r - 1) * t 3 7 8 + (-r*r + r) * t 5 7 8 + (-1) * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d243 + (r + 1) * d246)
  have d248 : t 0 5 8 + t 3 5 8 + (r*r*r - r*r + r) * t 5 7 8 + (r + 1) * t 5 8 9 + r * t 6 8 9 = 0 := cancel_good h0 h1 h2 1 0 1 0 (by norm_num) (by linear_combination (-1) * d244 + (-r*r) * d246)
  have d249 : (r - 1) * t 0 3 8 + (-1) * t 0 8 9 + (-1) * t 2 8 9 + (-r*r*r + r*r) * t 3 7 8 + (r*r*r*r*r - r*r*r*r + r*r*r - r*r) * t 5 7 8 + (r*r*r - 1) * t 5 8 9 + (r*r*r - 1) * t 6 8 9 + (r*r - 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d222 + (r*r - r) * d248 + 1 * z168)
  have d250 : (r*r - r) * t 5 7 8 + t 5 8 9 + t 6 8 9 = 0 := cancel_good h0 h1 h2 1 2 0 0 (by norm_num) (by linear_combination 1 * d245 + (r - 1) * d248)
  have d251 : (-r*r + 2*r - 1) * t 0 3 8 + (r*r*r - 2*r*r + r) * t 0 5 8 + (-r*r*r + r*r + r - 1) * t 0 8 9 + (-r*r*r + r*r + r - 1) * t 2 8 9 + (-r*r*r + 2*r*r - r) * t 3 7 8 + (r*r*r*r - r*r*r + 2*r - 1) * t 5 8 9 + (r*r*r*r*r - r*r*r*r + r*r + r - 1) * t 6 8 9 + (-r*r*r*r + 2*r*r - 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (r - 1) * d228 + (r*r*r*r - r*r + r) * d250 + (-r + 1) * z168)
  have d252 : (r - 1) * t 0 3 8 + (-1) * t 0 8 9 + (-1) * t 2 8 9 + (r*r - 1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (-1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d227 + r*r * d250 + 1 * z168)
  have d253 : (r - 1) * t 0 3 8 + (-1) * t 0 8 9 + (-1) * t 2 8 9 + (-r*r*r + r*r) * t 3 7 8 + (-r - 1) * t 5 8 9 + (-r - 1) * t 6 8 9 + (r*r - 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d249 + (-r*r*r - r) * d250)
  have d254 : (-r + 1) * t 0 3 8 + (r*r - r) * t 0 5 8 + t 0 8 9 + t 2 8 9 + (-r*r + r) * t 3 7 8 + (-r + 1) * t 5 8 9 + t 6 8 9 + (r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d225 + (-r) * d250 + (-1) * z168)
  have d255 : (r - 1) * t 0 3 8 + (-r*r + r) * t 0 5 8 + (-1) * t 0 8 9 + (r - 1) * t 2 8 9 + (-r*r*r + 2*r*r - r) * t 3 7 8 + (-r*r + 2*r - 1) * t 5 8 9 + (r - 1) * t 6 8 9 + (r*r - 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d226 + (-r*r + r) * d250 + (-r + 1) * z168)
  have d256 : t 0 5 8 + (r - 1) * t 3 7 8 + 2 * t 5 8 9 + t 6 8 9 + (-1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d214 + 2 * d250)
  have d257 : (-r + 1) * t 0 3 8 + t 0 8 9 + t 2 8 9 + (-r*r*r + r*r) * t 3 7 8 + (-2*r*r + r + 1) * t 5 8 9 + (-r*r + r + 1) * t 6 8 9 + (r*r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d254 + (-r*r + r) * d256)
  have d258 : (-r*r + 2*r - 1) * t 0 3 8 + (-r*r*r + r*r + r - 1) * t 0 8 9 + (-r*r*r + r*r + r - 1) * t 2 8 9 + (-r*r*r*r + 2*r*r*r - r*r) * t 3 7 8 + (r*r*r*r - 3*r*r*r + 4*r*r - 1) * t 5 8 9 + (r*r*r*r*r - r*r*r*r - r*r*r + 3*r*r - 1) * t 6 8 9 + (-r*r*r*r + r*r*r + r - 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d251 + (-r*r*r + 2*r*r - r) * d256)
  have d259 : (r - 1) * t 0 3 8 + (-1) * t 0 8 9 + (r - 1) * t 2 8 9 + (r*r - 1) * t 5 8 9 + (r*r - 1) * t 6 8 9 + (r - 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d255 + (r*r - r) * d256)
  have d260 : (2*r*r - 4*r + 2) * t 0 3 8 + (r*r*r - r*r - 2*r + 2) * t 0 8 9 + (r*r*r - r*r - 2*r + 2) * t 2 8 9 + (-r*r*r*r + 3*r*r*r - 5*r*r + 2) * t 5 8 9 + (-r*r*r*r*r + r*r*r*r + r*r*r - 4*r*r + 2) * t 6 8 9 + (r*r*r*r - r*r - 2*r + 2) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d258 + (r - 1) * d253)
  have d261 : (2*r - 2) * t 0 3 8 + (-2) * t 0 8 9 + (-2) * t 2 8 9 + (2*r*r - 2*r - 2) * t 5 8 9 + (r*r - 2*r - 2) * t 6 8 9 + (-2) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d257 + 1 * d253)
  have d262 : t 0 3 8 + t 0 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d223 + (-1) * d98 + (-1) * z234)
  have d263 : (r - 1) * t 0 3 8 + (-1) * t 0 8 9 + (-r*r + r) * t 2 8 9 + (-r*r + r) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d259 + (-r*r + 1) * d98 + (-r*r + 1) * z234 + (r*r - 1) * z168)
  have d264 : (2*r*r - 4*r + 2) * t 0 3 8 + (r*r*r - r*r - 2*r + 2) * t 0 8 9 + (r*r*r*r - 2*r*r*r + 4*r*r - 2*r) * t 2 8 9 + (-r*r*r*r*r + 2*r*r*r*r - 2*r*r*r + r*r) * t 6 8 9 + (2*r*r*r*r - 3*r*r*r + 4*r*r - 2*r) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d260 + (r*r*r*r - 3*r*r*r + 5*r*r - 2) * d98 + (r*r*r*r - 3*r*r*r + 5*r*r - 2) * z234 + (-r*r*r*r + 3*r*r*r - 5*r*r + 2) * z168)
  have d265 : (2*r - 2) * t 0 3 8 + (-2) * t 0 8 9 + (-2*r*r + 2*r) * t 2 8 9 + (-r*r) * t 6 8 9 + (-2*r*r + 2*r) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d261 + (-2*r*r + 2*r + 2) * d98 + (-2*r*r + 2*r + 2) * z234 + (2*r*r - 2*r - 2) * z168)
  have d266 : (r - 1) * t 0 3 8 + (-1) * t 0 8 9 + (-r*r) * t 2 8 9 + (-r*r) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d252 + (-r*r + 1) * d98 + (-r*r + 1) * z234 + (r*r - 1) * z168)
  have d267 : 2 * t 0 3 8 + (-2*r + 2) * t 2 8 9 + (-r) * t 6 8 9 + (-2*r + 2) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * d265 + 2 * d262)
  have d268 : t 0 3 8 + (-r) * t 2 8 9 + (-r) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * d266 + 1 * d262)
  have d269 : (-r*r + 3*r - 2) * t 0 3 8 + (r*r*r - 2*r*r + 4*r - 2) * t 2 8 9 + (-r*r*r*r + 2*r*r*r - 2*r*r + r) * t 6 8 9 + (2*r*r*r - 3*r*r + 4*r - 2) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * d264 + (-r*r*r + r*r + 2*r - 2) * d262)
  have d270 : t 0 3 8 + (-r + 1) * t 2 8 9 + (-r + 1) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination 1 * d263 + 1 * d262)
  have d271 : (2*r*r - 3*r + 1) * t 0 3 8 + (-2*r*r*r + 5*r*r - 6*r + 2) * t 2 8 9 + (-2*r*r*r + 4*r*r - 5*r + 2) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination (-1) * d269 + (r*r*r - 2*r*r + 2*r - 1) * d267)
  have d272 : (2*r - 1) * t 0 3 8 + (r*r*r - 2*r*r + r) * t 7 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-r + 1) * d271 + (2*r*r*r - 5*r*r + 6*r - 2) * d270)
  have d273 : t 0 3 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-r + 1) * d268 + r * d270)
  have z038 : t 0 3 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d273)
  have z089 : t 0 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d262 + (-1) * z038)
  exact ⟨d236, d240, d245, d246, d247, d250, d253, d267, d268, d272, z038, z089⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem core9 {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (r : A) (h0 : r ≠ 0) (h1 : r - 1 ≠ 0)
    (h2 : r + 1 ≠ 0) (t : Fin 10 → Fin 10 → Fin 10 → A)
    (d272 : (2*r - 1) * t 0 3 8 + (r*r*r - 2*r*r + r) * t 7 8 9 = 0) (z038 : t 0 3 8 = 0)
    (d268 : t 0 3 8 + (-r) * t 2 8 9 + (-r) * t 7 8 9 = 0)
    (d267 : 2 * t 0 3 8 + (-2*r + 2) * t 2 8 9 + (-r) * t 6 8 9 + (-2*r + 2) * t 7 8 9 = 0)
    (d31 : t 2 4 9 + t 2 8 9 + t 4 6 9 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0) (z469 : t 4 6 9 = 0)
    (z249 : t 2 4 9 = 0) (d250 : (r*r - r) * t 5 7 8 + t 5 8 9 + t 6 8 9 = 0) (e23_8 : E23_8 r t)
    (z568 : t 5 6 8 = 0) (d115 : t 2 5 8 + t 2 7 8 + t 5 7 8 = 0) (z278 : t 2 7 8 = 0)
    (d185 : t 0 6 8 + (r*r - r) * t 5 7 8 + t 6 8 9 = 0) (e14_8 : E14_8 r t)
    (d253 : (r - 1) * t 0 3 8 + (-1) * t 0 8 9 + (-1) * t 2 8 9 + (-r*r*r + r*r) * t 3 7 8 + (-r - 1) * t 5 8 9 + (-r - 1) * t 6 8 9 + (r*r - 1) * t 7 8 9 = 0)
    (z089 : t 0 8 9 = 0) (d236 : (-1) * t 0 3 8 + (r - 1) * t 2 3 5 + (-r + 1) * t 3 7 8 = 0)
    (d184 : (-1) * t 0 7 8 + (r - 1) * t 3 7 8 + (-r*r + r) * t 5 7 8 + (-1) * t 7 8 9 = 0)
    (d188 : t 0 5 8 + t 0 6 8 + t 0 7 8 = 0) (d58 : t 0 2 7 + t 0 7 8 + t 2 7 8 + t 5 7 8 + t 6 7 8 = 0)
    (d245 : (-r + 1) * t 0 5 8 + (-r + 1) * t 3 5 8 + (r*r*r - 2*r*r + r) * t 5 7 8 + t 5 8 9 + r * t 6 8 9 = 0)
    (d41 : t 2 3 4 + t 2 3 8 + t 3 5 8 + t 3 7 8 = 0) (z234 : t 2 3 4 = 0)
    (d233 : (-1) * t 0 3 5 + (-r + 1) * t 1 6 8 + (-1) * t 2 3 5 + (-1) * t 3 5 8 = 0)
    (z168 : t 1 6 8 = 0)
    (d232 : (-1) * t 0 2 3 + (-1) * t 0 3 5 + (-r + 1) * t 1 6 8 + (-1) * t 2 3 5 + (r + 1) * t 3 7 8 = 0)
    (d224 : t 0 2 3 + t 0 3 5 + t 0 3 7 + t 0 3 8 = 0) (e14_3 : E14_3 r t) (z236 : t 2 3 6 = 0)
    (z356 : t 3 5 6 = 0) (z357 : t 3 5 7 = 0) (z367 : t 3 6 7 = 0)
    (d247 : t 0 3 8 + t 0 5 8 + (-1) * t 2 5 9 + (r - 1) * t 3 7 8 + (-r*r + r) * t 5 7 8 + (-1) * t 6 8 9 = 0)
    (d246 : (-1) * t 0 5 9 + (-1) * t 2 5 9 + (-r*r + r) * t 5 7 8 + (-1) * t 5 8 9 + (-1) * t 6 8 9 = 0)
    (d240 : (-1) * t 0 5 9 + (-1) * t 2 5 9 + (-1) * t 5 7 9 + (-1) * t 5 8 9 = 0) (e23_9 : E23_9 r t)
    (z569 : t 5 6 9 = 0)
    (d215 : (-r + 1) * t 0 5 7 + (r - 2) * t 1 6 8 + (-r*r*r + r*r - r + 1) * t 5 7 8 + t 5 7 9 + (-r) * t 6 8 9 = 0)
    (e23_0 : E23_0 r t) (z056 : t 0 5 6 = 0) (d110 : t 0 2 6 + (-1) * t 0 5 7 + t 0 6 8 = 0)
    (d57 : t 0 2 5 + t 0 2 6 + t 0 2 7 = 0)
    (d181 : (-1) * t 0 1 6 + (r - 1) * t 0 5 7 + t 0 6 8 + (r*r - r - 1) * t 1 6 7 + (-r + 1) * t 1 6 8 + (-1) * t 2 6 9 + (r - 1) * t 5 7 8 + r * t 5 7 9 = 0)
    (z016 : t 0 1 6 = 0) (z167 : t 1 6 7 = 0) (d23 : t 2 5 9 + t 2 6 9 + t 2 7 9 = 0)
    (d174 : t 0 1 6 + t 0 6 9 + t 1 6 7 + t 2 6 9 + (-1) * t 5 7 9 + t 6 8 9 = 0)
    (d176 : (r - 1) * t 0 1 5 + (r - 1) * t 0 1 6 + (r - 1) * t 0 2 5 + (-r + 1) * t 0 3 7 + (r*r - 1) * t 0 5 7 + (-r + 1) * t 0 6 8 + (-r*r + 1) * t 0 7 8 + t 0 7 9 + (-r*r + r) * t 1 6 7 + (-r*r + 2*r - 1) * t 2 3 5 + (r - 1) * t 2 5 9 + (r - 1) * t 2 6 9 + (r*r*r - r*r - r + 1) * t 3 7 8 + (-r*r*r*r + r*r*r + r*r - r) * t 5 7 8 + (r*r - r) * t 5 7 9 + (-r*r + 1) * t 7 8 9 = 0)
    (z015 : t 0 1 5 = 0) (e16_0 : E16_0 r t) (z012 : t 0 1 2 = 0) (z013 : t 0 1 3 = 0)
    (z014 : t 0 1 4 = 0) (z017 : t 0 1 7 = 0) (z018 : t 0 1 8 = 0) (z019 : t 0 1 9 = 0)
    (z024 : t 0 2 4 = 0) (z028 : t 0 2 8 = 0) (z034 : t 0 3 4 = 0) (z036 : t 0 3 6 = 0)
    (z039 : t 0 3 9 = 0) (z045 : t 0 4 5 = 0) (z046 : t 0 4 6 = 0) (z047 : t 0 4 7 = 0)
    (z048 : t 0 4 8 = 0) (z049 : t 0 4 9 = 0)
    :
    (t 7 8 9 = 0) ∧ (t 2 8 9 = 0) ∧ (t 6 8 9 = 0) ∧ (t 5 8 9 = 0) ∧ (t 5 7 8 = 0) ∧ (t 6 7 8 = 0) ∧
    (t 2 5 8 = 0) ∧ (t 0 6 8 = 0) ∧ (t 2 6 8 = 0) ∧ (t 3 7 8 = 0) ∧ (t 2 3 5 = 0) ∧ (t 0 7 8 = 0) ∧
    (t 0 5 8 = 0) ∧ (t 0 2 7 = 0) ∧ (t 3 5 8 = 0) ∧ (t 2 3 8 = 0) ∧ (t 0 3 5 = 0) ∧ (t 0 2 3 = 0) ∧
    (t 0 3 7 = 0) ∧ (t 2 3 7 = 0) ∧ (t 2 5 9 = 0) ∧ (t 0 5 9 = 0) ∧ (t 5 7 9 = 0) ∧ (t 6 7 9 = 0) ∧
    (t 0 5 7 = 0) ∧ (t 0 6 7 = 0) ∧ (t 0 2 6 = 0) ∧ (t 0 2 5 = 0) ∧ (t 2 6 9 = 0) ∧ (t 2 7 9 = 0) ∧
    (t 0 6 9 = 0) ∧ (t 0 7 9 = 0) ∧ (t 0 2 9 = 0) := by
  unfold E23_8 at e23_8 ; unfold E14_8 at e14_8 ; unfold E14_3 at e14_3 ; unfold E23_9 at e23_9 ;
  unfold E23_0 at e23_0 ; unfold E16_0 at e16_0
  have z789 : t 7 8 9 = 0 := cancel_good h0 h1 h2 1 1 2 0 (by norm_num) (by linear_combination 1 * d272 + (-2*r + 1) * z038)
  have z289 : t 2 8 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination (-1) * d268 + (-r) * z789 + 1 * z038)
  have z689 : t 6 8 9 = 0 := cancel_good h0 h1 h2 1 1 0 0 (by norm_num) (by linear_combination (-1) * d267 + (-2*r + 2) * z289 + (-2*r + 2) * z789 + 2 * z038)
  have z589 : t 5 8 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d31 + (-1) * z289 + (-1) * z469 + (-1) * z689 + (-1) * z249 + (-1) * z789)
  have z578 : t 5 7 8 = 0 := cancel_good h0 h1 h2 1 1 1 0 (by norm_num) (by linear_combination 1 * d250 + (-1) * z589 + (-1) * z689)
  have z678 : t 6 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e23_8 + (-1) * z568 + (-1) * z578)
  have z258 : t 2 5 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d115 + (-1) * z578 + (-1) * z278)
  have z068 : t 0 6 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d185 + (-r*r + r) * z578 + (-1) * z689)
  have z268 : t 2 6 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e14_8 + (-1) * z258 + (-1) * z278 + (-1) * z568 + (-1) * z578 + (-1) * z678)
  have z378 : t 3 7 8 = 0 := cancel_good h0 h1 h2 1 2 1 0 (by norm_num) (by linear_combination (-1) * d253 + (-r - 1) * z589 + (-1) * z289 + (-r - 1) * z689 + (-1) * z089 + (r*r - 1) * z789 + (r - 1) * z038)
  have z235 : t 2 3 5 = 0 := cancel_good h0 h1 h2 1 0 1 0 (by norm_num) (by linear_combination 1 * d236 + (r - 1) * z378 + 1 * z038)
  have z078 : t 0 7 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d184 + (-r*r + r) * z578 + (r - 1) * z378 + (-1) * z789)
  have z058 : t 0 5 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d188 + (-1) * z068 + (-1) * z078)
  have z027 : t 0 2 7 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d58 + (-1) * z578 + (-1) * z278 + (-1) * z678 + (-1) * z078)
  have z358 : t 3 5 8 = 0 := cancel_good h0 h1 h2 1 0 1 0 (by norm_num) (by linear_combination (-1) * d245 + 1 * z589 + (r*r*r - 2*r*r + r) * z578 + r * z689 + (-r + 1) * z058)
  have z238 : t 2 3 8 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d41 + (-1) * z358 + (-1) * z234 + (-1) * z378)
  have z035 : t 0 3 5 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d233 + (-1) * z235 + (-1) * z358 + (-r + 1) * z168)
  have z023 : t 0 2 3 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d232 + (-1) * z235 + (-r + 1) * z168 + (r + 1) * z378 + (-1) * z035)
  have z037 : t 0 3 7 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d224 + (-1) * z023 + (-1) * z035 + (-1) * z038)
  have z237 : t 2 3 7 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e14_3 + (-1) * z235 + (-1) * z236 + (-1) * z356 + (-1) * z357 + (-1) * z367)
  have z259 : t 2 5 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d247 + (-r*r + r) * z578 + (-1) * z689 + 1 * z058 + (r - 1) * z378 + 1 * z038)
  have z059 : t 0 5 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d246 + (-1) * z589 + (-r*r + r) * z578 + (-1) * z689 + (-1) * z259)
  have z579 : t 5 7 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d240 + (-1) * z589 + (-1) * z059 + (-1) * z259)
  have z679 : t 6 7 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e23_9 + (-1) * z569 + (-1) * z579)
  have z057 : t 0 5 7 = 0 := cancel_good h0 h1 h2 1 0 1 0 (by norm_num) (by linear_combination (-1) * d215 + 1 * z579 + (-r*r*r + r*r - r + 1) * z578 + (-r) * z689 + (r - 2) * z168)
  have z067 : t 0 6 7 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e23_0 + (-1) * z056 + (-1) * z057)
  have z026 : t 0 2 6 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d110 + 1 * z057 + (-1) * z068)
  have z025 : t 0 2 5 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d57 + (-1) * z026 + (-1) * z027)
  have z269 : t 2 6 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination (-1) * d181 + (r - 1) * z057 + r * z579 + 1 * z068 + (r - 1) * z578 + (-1) * z016 + (-r + 1) * z168 + (r*r - r - 1) * z167)
  have z279 : t 2 7 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d23 + (-1) * z259 + (-1) * z269)
  have z069 : t 0 6 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d174 + 1 * z579 + (-1) * z269 + (-1) * z016 + (-1) * z689 + (-1) * z167)
  have z079 : t 0 7 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * d176 + (-r*r + 1) * z057 + (r - 1) * z068 + (r*r*r*r - r*r*r - r*r + r) * z578 + (r*r - 2*r + 1) * z235 + (-r + 1) * z016 + (r*r - 1) * z078 + (r*r - r) * z167 + (r - 1) * z037 + (-r*r + r) * z579 + (-r + 1) * z269 + (-r + 1) * z015 + (-r + 1) * z025 + (-r*r*r + r*r + r - 1) * z378 + (r*r - 1) * z789 + (-r + 1) * z259)
  have z029 : t 0 2 9 = 0 := cancel_good h0 h1 h2 1 0 0 0 (by norm_num) (by linear_combination 1 * e16_0 + (-1) * z012 + (r - 1) * z013 + (-1) * z014 + (-1) * z015 + (r*r - 1) * z016 + (-1) * z017 + (-1) * z018 + (-1) * z019 + (r - 1) * z023 + (-1) * z024 + (-1) * z025 + (r*r - 1) * z026 + (-1) * z027 + (-1) * z028 + (r - 1) * z034 + (r - 1) * z035 + (-r*r*r + r*r + r - 1) * z036 + (r - 1) * z037 + (r - 1) * z038 + (r - 1) * z039 + (-1) * z045 + (r*r - 1) * z046 + (-1) * z047 + (-1) * z048 + (-1) * z049 + (r*r - 1) * z056 + (-1) * z057 + (-1) * z058 + (-1) * z059 + (r*r - 1) * z067 + (r*r - 1) * z068 + (r*r - 1) * z069 + (-1) * z078 + (-1) * z079 + (-1) * z089)
  exact ⟨z789, z289, z689, z589, z578, z678, z258, z068, z268, z378, z235, z078, z058, z027, z358, z238, z035, z023, z037, z237, z259, z059, z579, z679, z057, z067, z026, z025, z269, z279, z069, z079, z029⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem core {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (r : A) (h0 : r ≠ 0) (h1 : r - 1 ≠ 0)
    (h2 : r + 1 ≠ 0) (t : Fin 10 → Fin 10 → Fin 10 → A)
    (e1_0 : E1_0 r t) (e1_1 : E1_1 r t) (e1_2 : E1_2 r t) (e1_4 : E1_4 r t) (e1_5 : E1_5 r t)
    (e1_7 : E1_7 r t) (e1_8 : E1_8 r t) (e1_9 : E1_9 r t) (e3_0 : E3_0 r t) (e3_1 : E3_1 r t)
    (e3_2 : E3_2 r t) (e3_3 : E3_3 r t) (e3_5 : E3_5 r t) (e3_6 : E3_6 r t) (e3_7 : E3_7 r t)
    (e3_9 : E3_9 r t) (e4_0 : E4_0 r t) (e4_1 : E4_1 r t) (e4_4 : E4_4 r t) (e4_5 : E4_5 r t)
    (e4_6 : E4_6 r t) (e4_7 : E4_7 r t) (e4_8 : E4_8 r t) (e5_0 : E5_0 r t) (e5_1 : E5_1 r t)
    (e5_2 : E5_2 r t) (e5_3 : E5_3 r t) (e5_6 : E5_6 r t) (e5_7 : E5_7 r t) (e5_9 : E5_9 r t)
    (e6_0 : E6_0 r t) (e6_3 : E6_3 r t) (e6_4 : E6_4 r t) (e6_5 : E6_5 r t) (e6_6 : E6_6 r t)
    (e6_7 : E6_7 r t) (e6_8 : E6_8 r t) (e6_9 : E6_9 r t) (e7_1 : E7_1 r t) (e7_2 : E7_2 r t)
    (e7_3 : E7_3 r t) (e7_6 : E7_6 r t) (e7_7 : E7_7 r t) (e7_9 : E7_9 r t) (e8_0 : E8_0 r t)
    (e8_4 : E8_4 r t) (e8_5 : E8_5 r t) (e8_7 : E8_7 r t) (e13_0 : E13_0 r t) (e13_1 : E13_1 r t)
    (e13_2 : E13_2 r t) (e13_7 : E13_7 r t) (e13_8 : E13_8 r t) (e13_9 : E13_9 r t) (e14_0 : E14_0 r t)
    (e14_2 : E14_2 r t) (e14_3 : E14_3 r t) (e14_4 : E14_4 r t) (e14_5 : E14_5 r t) (e14_8 : E14_8 r t)
    (e14_9 : E14_9 r t) (e15_1 : E15_1 r t) (e15_3 : E15_3 r t) (e15_5 : E15_5 r t) (e15_6 : E15_6 r t)
    (e15_7 : E15_7 r t) (e16_0 : E16_0 r t) (e16_6 : E16_6 r t) (e16_8 : E16_8 r t) (e17_1 : E17_1 r t)
    (e17_4 : E17_4 r t) (e17_5 : E17_5 r t) (e17_8 : E17_8 r t) (e18_4 : E18_4 r t) (e18_6 : E18_6 r t)
    (e18_7 : E18_7 r t) (e20_5 : E20_5 r t) (e23_0 : E23_0 r t) (e23_1 : E23_1 r t) (e23_3 : E23_3 r t)
    (e23_8 : E23_8 r t) (e23_9 : E23_9 r t) (e24_0 : E24_0 r t) (e24_1 : E24_1 r t) (e24_3 : E24_3 r t)
    (e24_5 : E24_5 r t) (e24_6 : E24_6 r t) (e24_9 : E24_9 r t) (e25_3 : E25_3 r t) (e25_4 : E25_4 r t)
    (e25_5 : E25_5 r t) (e25_8 : E25_8 r t) (e26_1 : E26_1 r t) (e26_3 : E26_3 r t) (e27_3 : E27_3 r t)
    (e27_5 : E27_5 r t) (e27_6 : E27_6 r t) (e27_7 : E27_7 r t) (e27_8 : E27_8 r t) (e28_1 : E28_1 r t)
    (e28_5 : E28_5 r t) (e28_6 : E28_6 r t) (e28_8 : E28_8 r t) (e29_3 : E29_3 r t) (e29_8 : E29_8 r t)
    (e31_1 : E31_1 r t) (e31_2 : E31_2 r t) (e31_3 : E31_3 r t) (e31_6 : E31_6 r t) (e31_9 : E31_9 r t)
    (e32_0 : E32_0 r t) (e32_5 : E32_5 r t) (e32_7 : E32_7 r t) (e32_9 : E32_9 r t) (e34_0 : E34_0 r t)
    (e34_2 : E34_2 r t) (e34_4 : E34_4 r t) (e34_5 : E34_5 r t) (e34_7 : E34_7 r t) (e34_8 : E34_8 r t)
    : ∀ a b c : Fin 10, a < b → b < c → t a b c = 0 := by
  obtain ⟨z036, z136, z236, z346, z356, z367, z368, z369, z048, z148, z248, z348, z458, z468, z478, z489, z139, z045, z145, z245, z345, z456, z457, z459, z012, z123, z124, z125, z126, z127, z128, z129, z014, z024, z034, z046, z047, z049, z056, z156⟩ := core0 r h0 h1 h2 t e1_0 e1_1 e1_2 e1_4 e1_5 e1_7 e1_8 e1_9 e3_0 e3_1 e3_2 e3_3 e3_5 e3_6 e3_7 e3_9 e4_1 e5_0 e5_1 e5_2 e5_3 e5_6 e5_7 e5_9 e6_0 e6_3 e6_4 e6_5 e6_6 e6_7 e6_8 e6_9 e7_1 e7_2 e7_3 e7_6 e7_7 e7_9 e13_0 e13_1
  obtain ⟨z256, z567, z568, z569, z147, z247, z347, z467, z479, z039, z239, z349, z359, z379, z389, z169, z135, z159, z257, z267, z357, z018, z158, z178, z246, d4, d5, d9, d10, d11, d12, d13, d14, d15⟩ := core1 r h0 h1 h2 t e13_2 e13_7 e13_8 e13_9 e31_1 e31_2 e31_3 e31_6 e31_9 e34_0 e34_2 e34_4 e34_5 e34_7 e34_8 e4_6 z136 z369 e8_5 z156 z356 e4_5 e14_5 e14_2 e23_3 z367 e32_0 z014 z048 e32_5 z145 z458 e32_7 z478 e14_4 z245 z456 z457 e28_1 e4_0 z012 z123 z124 z125 z126 z127 z128 z129 z139 z148 e17_1 e26_1 e18_7 e4_7 z047 e27_7 e17_4 e32_9 z024 z034 z045 z046 z049 z248 z345 z346 z348 z459 z468 z489 e25_4 e18_4 e4_4
  obtain ⟨d23, d27, d31, d36, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51, d52, d53, d54, d55⟩ := core2 r h0 h1 h2 t e27_3 e8_0 z034 z036 z039 z123 z135 z136 z139 z236 z239 z345 z346 z347 z348 z349 z356 z357 z359 z367 z368 z369 z379 z389 e26_3 d12 d10 d14 e25_3 e29_3 e14_9 e23_9 e16_6 z046 z056 z126 z156 z169 z246 z256 z267 z456 z467 z468 z567 z568 e27_6 z569 e18_6 e28_6 d4 d5 e24_9 z459 z479 z489 e14_3 e15_3 e24_3 e8_7 e24_0 e23_0 z024 z045 z047 z048 e15_6
  obtain ⟨d57, d58, d60, d61, d63, d66, d68, d69, d70, d74, d75, d77, d78, d79, d80, d82, d84, d85, d86, d87, d88, d89, d90, d91, d92, d93, d94, d95⟩ := core3 r h0 h1 h2 t d46 e23_0 z056 e14_0 e15_7 z047 z247 z257 z267 z457 z467 z478 z567 d48 d27 d51 d43 d15 d11 d13 e8_4 z346 d49 d50 d45 d44 d9 d42 d47 d31 e23_1 z156 e27_5 z045 z125 z135 z145 z158 z159 z245 z256 z345 z356 z357 z359 z456 z458 z459 z568 z569 e24_1 z124 z126 z127 z128 z147 z148 z178 e15_1 z012 z014 z018 e20_5 e28_5 e17_5 e25_5 d54 d55
  obtain ⟨d96, d98, d101, d103, d108, d110, d115, d117, d119, d120, d121, d122, d123, d125, d127, d128, d129, d130, d131, d132, d133, d134, d135⟩ := core4 r h0 h1 h2 t d78 d82 d88 d77 d52 d60 d68 d79 d92 d91 d89 d90 d93 e24_6 z246 z256 z267 z456 z467 z468 z567 z568 e27_8 z018 z048 z128 z148 z158 z178 z248 z348 z368 z389 z458 z478 z489 d53 d94 e17_8 e29_8 e14_8 e28_8 e25_8 e16_8 e23_8 d61 d74 e4_8 d69
  obtain ⟨d141, d145, d146, d147, d149, d150, d152, d155, z278, d156, d157, d158, d159, d160, d161, d162, d163, d164, d165, d166, d168, d170, d171, d172, d173, z234⟩ := core5 r h0 h1 h2 t d119 e4_8 z389 d123 d127 d70 d117 d75 d103 e24_5 z245 z256 z257 z456 z457 z458 z567 z568 d85 d84 d131 d87 d80 d134 e15_5 z045 z056 d115 d86 d132 d101 d135 d133 d95 d96 d130 d129 d108 d125 d122
  obtain ⟨z469, d174, d176, d181, d184, d185, d188, d192, d193, d194, d195, d197, d198, d199, d201, d202, d203, d204, z167, z137, z179, z157, d205, d206, d207, d208⟩ := core6 r h0 h1 h2 t d163 z234 d171 d110 d170 d120 z278 d173 d121 d172 d128 d149 d152 d150 d145 d146 d155 d156 d159 d160 d168 d158 d161 d141 e8_7 z367 e4_7 z379 e23_1 z156 d166 d162 d63 d164
  obtain ⟨z028, d214, d215, d217, d218, d219, d220, d222, d223, d224, d225, d226, d227, d228, d232, d233, d234, z168, z146, z189, z134, z149, z138, z015, z016, z013, z019, z017, z249⟩ := core7 r h0 h1 h2 t d165 d188 d147 z278 d184 d157 d207 d208 d185 d204 z167 d195 d193 d194 d197 d199 d41 z234 d36 d205 d206 d203 d202 d201 d82 d68 d15 e4_4 z349 e4_8 z389 d159 d192 e8_0 z036 e4_0 z039 d92 d66 z469
  obtain ⟨d236, d240, d245, d246, d247, d250, d253, d267, d268, d272, z038, z089⟩ := core8 r h0 h1 h2 t d234 d232 d217 d233 z168 d218 d219 d198 d220 d222 d228 d227 d225 d226 d214 d223 d98 z234
  obtain ⟨z789, z289, z689, z589, z578, z678, z258, z068, z268, z378, z235, z078, z058, z027, z358, z238, z035, z023, z037, z237, z259, z059, z579, z679, z057, z067, z026, z025, z269, z279, z069, z079, z029⟩ := core9 r h0 h1 h2 t d272 z038 d268 d267 d31 z469 z249 d250 e23_8 z568 d115 z278 d185 e14_8 d253 z089 d236 d184 d188 d58 d245 d41 z234 d233 z168 d232 d224 e14_3 z236 z356 z357 z367 d247 d246 d240 e23_9 z569 d215 e23_0 z056 d110 d57 d181 z016 z167 d23 d174 d176 z015 e16_0 z012 z013 z014 z017 z018 z019 z024 z028 z034 z036 z039 z045 z046 z047 z048 z049
  intro a b c hab hbc
  fin_cases a <;> fin_cases b <;> try (exact absurd hab (by decide))
  all_goals fin_cases c <;> try (exact absurd hbc (by decide))
  exacts [z012, z013, z014, z015, z016, z017, z018, z019, z023, z024, z025, z026, z027, z028, z029, z034, z035, z036, z037, z038, z039, z045, z046, z047, z048, z049, z056, z057, z058, z059, z067, z068, z069, z078, z079, z089, z123, z124, z125, z126, z127, z128, z129, z134, z135, z136, z137, z138, z139, z145, z146, z147, z148, z149, z156, z157, z158, z159, z167, z168, z169, z178, z179, z189, z234, z235, z236, z237, z238, z239, z245, z246, z247, z248, z249, z256, z257, z258, z259, z267, z268, z269, z278, z279, z289, z345, z346, z347, z348, z349, z356, z357, z358, z359, z367, z368, z369, z378, z379, z389, z456, z457, z458, z459, z467, z468, z469, z478, z479, z489, z567, z568, z569, z578, z579, z589, z678, z679, z689, z789]

set_option maxHeartbeats 1000000 in
/-- Flatness along the orbit points used by the certificate. -/
theorem flats {ρ κ : K} (hρ : ρ ≠ 0) {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hSI : SemiInv ρ κ P) :
    Flat ![0, 0, 0, 1, 0, 0, ρ, 0, 0, 0] P ∧
    Flat ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0] P ∧
    Flat ![0, 1, 0, 1, 0, 0, 0, 0, 0, 1] P ∧
    Flat ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0] P ∧
    Flat ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0] P ∧
    Flat ![1, 0, 0, 0, -ρ, 0, 0, 0, 0, 0] P ∧
    Flat ![0, 1, 0, 1, 0, 0, ρ, 0, 0, 0] P ∧
    Flat ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0] P ∧
    Flat ![0, 0, 1, 0, 0, 1, 1, 1, 0, 0] P ∧
    Flat ![1, 0, 1, 0, 1, 1, 1, 1, 1, 0] P ∧
    Flat ![1, 1, 1, -ρ + 1, 1, 1, -ρ*ρ + 1, 1, 1, 1] P ∧
    Flat ![1, 1, 1, -ρ + 1, -ρ + 1, -ρ + 1, -ρ*ρ + 1, -ρ*ρ + 1, 1, 1] P ∧
    Flat ![1, -ρ + 1, -ρ + 1, -ρ + 1, -ρ*ρ - ρ + 1, -ρ + 1, -ρ*ρ + 1, -ρ*ρ + 1, -ρ*ρ + 1, 1] P ∧
    Flat ![ρ - 1, ρ - 1, ρ - 1, ρ - 1, -ρ*ρ*ρ + ρ - 1, -ρ*ρ*ρ + ρ - 1, -ρ*ρ*ρ + ρ*ρ - 1, ρ*ρ - 1, ρ*ρ - 1, ρ*ρ - 1] P ∧
    Flat ![0, 0, 0, 0, 0, 1, 1, 1, 0, 0] P ∧
    Flat ![0, 0, 1, 0, 1, 1, 1, 1, 1, 0] P ∧
    Flat ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1] P ∧
    Flat ![1, 1, 1, -ρ + 1, -ρ + 1, -ρ + 1, -ρ*ρ + 1, 1, 1, 1] P ∧
    Flat ![1, -ρ + 1, -ρ + 1, -ρ + 1, -ρ + 1, -ρ + 1, -ρ*ρ + 1, -ρ*ρ + 1, 1, 1] P ∧
    Flat ![ρ - 1, ρ - 1, ρ - 1, ρ - 1, ρ - 1, ρ - 1, ρ*ρ - 1, ρ*ρ - 1, ρ*ρ - 1, -1] P ∧
    Flat ![ρ - 1, ρ - 1, ρ - 1, ρ - 1, ρ - 1, ρ - 1, -ρ*ρ*ρ + ρ*ρ - 1, ρ*ρ - 1, ρ*ρ - 1, ρ*ρ - 1] P ∧
    Flat ![0, 0, 0, 0, 1, 0, 0, -1, 0, 0] P ∧
    Flat ![0, 1, 0, 0, -1, 0, 0, 0, -1, 0] P ∧
    Flat ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1] P := by
  have hF0 : Flat ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0] P := by
    have hv : (![1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 10 → K) = Pi.single 0 1 := by
      funext i; fin_cases i <;> simp
    rw [hv]; exact flat_single hP 0
  have hF1 : Flat ![0, 0, 0, 1, 0, 0, ρ, 0, 0, 0] P :=
    flat_step hρ hSI (c := -ρ) (neg_ne_zero.2 hρ)
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF0
  have hF2 : Flat ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0] P :=
    flat_step hρ hSI (c := ρ) hρ
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF1
  have hF3 : Flat ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0] P :=
    flat_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF2
  have hF4 : Flat ![0, 1, 0, 1, 0, 0, 0, 0, 0, 1] P :=
    flat_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF3
  have hF5 : Flat ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0] P :=
    flat_step hρ hSI (c := -ρ) (neg_ne_zero.2 hρ)
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF4
  have hF6 : Flat ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0] P :=
    flat_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF5
  have hF7 : Flat ![1, 0, 0, 0, -ρ, 0, 0, 0, 0, 0] P :=
    flat_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF6
  have hF8 : Flat ![0, 1, 0, 1, 0, 0, ρ, 0, 0, 0] P :=
    flat_step hρ hSI (c := -ρ) (neg_ne_zero.2 hρ)
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF7
  have hF12 : Flat ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0] P := by
    have hv : (![0, 0, 0, 1, 0, 0, 0, 0, 0, 0] : Fin 10 → K) = Pi.single 3 1 := by
      funext i; fin_cases i <;> simp
    rw [hv]; exact flat_single hP 3
  have hF13 : Flat ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0] P :=
    flat_step hρ hSI (c := -ρ) (neg_ne_zero.2 hρ)
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF12
  have hF14 : Flat ![0, 0, 1, 0, 0, 1, 1, 1, 0, 0] P :=
    flat_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF13
  have hF15 : Flat ![1, 0, 1, 0, 1, 1, 1, 1, 1, 0] P :=
    flat_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF14
  have hF16 : Flat ![1, 1, 1, -ρ + 1, 1, 1, -ρ*ρ + 1, 1, 1, 1] P :=
    flat_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF15
  have hF17 : Flat ![1, 1, 1, -ρ + 1, -ρ + 1, -ρ + 1, -ρ*ρ + 1, -ρ*ρ + 1, 1, 1] P :=
    flat_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF16
  have hF18 : Flat ![1, -ρ + 1, -ρ + 1, -ρ + 1, -ρ*ρ - ρ + 1, -ρ + 1, -ρ*ρ + 1, -ρ*ρ + 1, -ρ*ρ + 1, 1] P :=
    flat_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF17
  have hF19 : Flat ![ρ - 1, ρ*ρ + ρ - 1, ρ - 1, ρ*ρ + ρ - 1, ρ - 1, ρ - 1, ρ*ρ - 1, ρ*ρ - 1, ρ*ρ - 1, ρ*ρ - 1] P :=
    flat_step hρ hSI (c := -1) (neg_ne_zero.2 one_ne_zero)
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF18
  have hF20 : Flat ![ρ - 1, ρ - 1, ρ - 1, ρ - 1, -ρ*ρ*ρ + ρ - 1, -ρ*ρ*ρ + ρ - 1, -ρ*ρ*ρ + ρ*ρ - 1, ρ*ρ - 1, ρ*ρ - 1, ρ*ρ - 1] P :=
    flat_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF19
  have hF22 : Flat ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0] P := by
    have hv : (![0, 0, 0, 0, 0, 0, 1, 0, 0, 0] : Fin 10 → K) = Pi.single 6 1 := by
      funext i; fin_cases i <;> simp
    rw [hv]; exact flat_single hP 6
  have hF23 : Flat ![0, 0, 0, 0, 0, 1, 1, 1, 0, 0] P :=
    flat_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF22
  have hF24 : Flat ![0, 0, 1, 0, 1, 1, 1, 1, 1, 0] P :=
    flat_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF23
  have hF25 : Flat ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1] P :=
    flat_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF24
  have hF26 : Flat ![1, 1, 1, -ρ + 1, -ρ + 1, -ρ + 1, -ρ*ρ + 1, 1, 1, 1] P :=
    flat_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF25
  have hF27 : Flat ![1, -ρ + 1, -ρ + 1, -ρ + 1, -ρ + 1, -ρ + 1, -ρ*ρ + 1, -ρ*ρ + 1, 1, 1] P :=
    flat_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF26
  have hF28 : Flat ![ρ - 1, ρ - 1, ρ - 1, ρ - 1, ρ - 1, ρ - 1, ρ*ρ - 1, ρ*ρ - 1, ρ*ρ - 1, -1] P :=
    flat_step hρ hSI (c := -1) (neg_ne_zero.2 one_ne_zero)
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF27
  have hF29 : Flat ![ρ - 1, ρ - 1, ρ - 1, ρ - 1, ρ - 1, ρ - 1, -ρ*ρ*ρ + ρ*ρ - 1, ρ*ρ - 1, ρ*ρ - 1, ρ*ρ - 1] P :=
    flat_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF28
  have hF31 : Flat ![0, 0, 0, 0, 1, 0, 0, -1, 0, 0] P :=
    flat_step hρ hSI (c := -ρ) (neg_ne_zero.2 hρ)
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF8
  have hF32 : Flat ![0, 1, 0, 0, -1, 0, 0, 0, -1, 0] P :=
    flat_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF31
  have hF33 : Flat ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0] P := by
    have hv : (![0, 0, 0, 0, 0, 0, 0, 0, 1, 0] : Fin 10 → K) = Pi.single 8 1 := by
      funext i; fin_cases i <;> simp
    rw [hv]; exact flat_single hP 8
  have hF34 : Flat ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1] P :=
    flat_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF33
  exact ⟨hF1, hF3, hF4, hF5, hF6, hF7, hF8, hF13, hF14, hF15, hF16, hF17, hF18, hF20, hF23, hF24, hF25, hF26, hF27, hF28, hF29, hF31, hF32, hF34⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows1 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![0, 0, 0, 1, 0, 0, ρ, 0, 0, 0] P) :
    E1_0 (C ρ) (T3 P) ∧
    E1_1 (C ρ) (T3 P) ∧
    E1_2 (C ρ) (T3 P) ∧
    E1_4 (C ρ) (T3 P) ∧
    E1_5 (C ρ) (T3 P) ∧
    E1_7 (C ρ) (T3 P) ∧
    E1_8 (C ρ) (T3 P) ∧
    E1_9 (C ρ) (T3 P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold E1_0; row_tac hP hF 0
  · unfold E1_1; row_tac hP hF 1
  · unfold E1_2; row_tac hP hF 2
  · unfold E1_4; row_tac hP hF 4
  · unfold E1_5; row_tac hP hF 5
  · unfold E1_7; row_tac hP hF 7
  · unfold E1_8; row_tac hP hF 8
  · unfold E1_9; row_tac hP hF 9

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows3 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0] P) :
    E3_0 (C ρ) (T3 P) ∧
    E3_1 (C ρ) (T3 P) ∧
    E3_2 (C ρ) (T3 P) ∧
    E3_3 (C ρ) (T3 P) ∧
    E3_5 (C ρ) (T3 P) ∧
    E3_6 (C ρ) (T3 P) ∧
    E3_7 (C ρ) (T3 P) ∧
    E3_9 (C ρ) (T3 P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold E3_0; row_tac hP hF 0
  · unfold E3_1; row_tac hP hF 1
  · unfold E3_2; row_tac hP hF 2
  · unfold E3_3; row_tac hP hF 3
  · unfold E3_5; row_tac hP hF 5
  · unfold E3_6; row_tac hP hF 6
  · unfold E3_7; row_tac hP hF 7
  · unfold E3_9; row_tac hP hF 9

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows4 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![0, 1, 0, 1, 0, 0, 0, 0, 0, 1] P) :
    E4_0 (C ρ) (T3 P) ∧
    E4_1 (C ρ) (T3 P) ∧
    E4_4 (C ρ) (T3 P) ∧
    E4_5 (C ρ) (T3 P) ∧
    E4_6 (C ρ) (T3 P) ∧
    E4_7 (C ρ) (T3 P) ∧
    E4_8 (C ρ) (T3 P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold E4_0; row_tac hP hF 0
  · unfold E4_1; row_tac hP hF 1
  · unfold E4_4; row_tac hP hF 4
  · unfold E4_5; row_tac hP hF 5
  · unfold E4_6; row_tac hP hF 6
  · unfold E4_7; row_tac hP hF 7
  · unfold E4_8; row_tac hP hF 8

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows5 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0] P) :
    E5_0 (C ρ) (T3 P) ∧
    E5_1 (C ρ) (T3 P) ∧
    E5_2 (C ρ) (T3 P) ∧
    E5_3 (C ρ) (T3 P) ∧
    E5_6 (C ρ) (T3 P) ∧
    E5_7 (C ρ) (T3 P) ∧
    E5_9 (C ρ) (T3 P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold E5_0; row_tac hP hF 0
  · unfold E5_1; row_tac hP hF 1
  · unfold E5_2; row_tac hP hF 2
  · unfold E5_3; row_tac hP hF 3
  · unfold E5_6; row_tac hP hF 6
  · unfold E5_7; row_tac hP hF 7
  · unfold E5_9; row_tac hP hF 9

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows6 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0] P) :
    E6_0 (C ρ) (T3 P) ∧
    E6_3 (C ρ) (T3 P) ∧
    E6_4 (C ρ) (T3 P) ∧
    E6_5 (C ρ) (T3 P) ∧
    E6_6 (C ρ) (T3 P) ∧
    E6_7 (C ρ) (T3 P) ∧
    E6_8 (C ρ) (T3 P) ∧
    E6_9 (C ρ) (T3 P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold E6_0; row_tac hP hF 0
  · unfold E6_3; row_tac hP hF 3
  · unfold E6_4; row_tac hP hF 4
  · unfold E6_5; row_tac hP hF 5
  · unfold E6_6; row_tac hP hF 6
  · unfold E6_7; row_tac hP hF 7
  · unfold E6_8; row_tac hP hF 8
  · unfold E6_9; row_tac hP hF 9

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows7 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![1, 0, 0, 0, -ρ, 0, 0, 0, 0, 0] P) :
    E7_1 (C ρ) (T3 P) ∧
    E7_2 (C ρ) (T3 P) ∧
    E7_3 (C ρ) (T3 P) ∧
    E7_6 (C ρ) (T3 P) ∧
    E7_7 (C ρ) (T3 P) ∧
    E7_9 (C ρ) (T3 P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold E7_1; row_tac hP hF 1
  · unfold E7_2; row_tac hP hF 2
  · unfold E7_3; row_tac hP hF 3
  · unfold E7_6; row_tac hP hF 6
  · unfold E7_7; row_tac hP hF 7
  · unfold E7_9; row_tac hP hF 9

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows8 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![0, 1, 0, 1, 0, 0, ρ, 0, 0, 0] P) :
    E8_0 (C ρ) (T3 P) ∧
    E8_4 (C ρ) (T3 P) ∧
    E8_5 (C ρ) (T3 P) ∧
    E8_7 (C ρ) (T3 P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold E8_0; row_tac hP hF 0
  · unfold E8_4; row_tac hP hF 4
  · unfold E8_5; row_tac hP hF 5
  · unfold E8_7; row_tac hP hF 7

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows13 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0] P) :
    E13_0 (C ρ) (T3 P) ∧
    E13_1 (C ρ) (T3 P) ∧
    E13_2 (C ρ) (T3 P) ∧
    E13_7 (C ρ) (T3 P) ∧
    E13_8 (C ρ) (T3 P) ∧
    E13_9 (C ρ) (T3 P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold E13_0; row_tac hP hF 0
  · unfold E13_1; row_tac hP hF 1
  · unfold E13_2; row_tac hP hF 2
  · unfold E13_7; row_tac hP hF 7
  · unfold E13_8; row_tac hP hF 8
  · unfold E13_9; row_tac hP hF 9

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows14 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![0, 0, 1, 0, 0, 1, 1, 1, 0, 0] P) :
    E14_0 (C ρ) (T3 P) ∧
    E14_2 (C ρ) (T3 P) ∧
    E14_3 (C ρ) (T3 P) ∧
    E14_4 (C ρ) (T3 P) ∧
    E14_5 (C ρ) (T3 P) ∧
    E14_8 (C ρ) (T3 P) ∧
    E14_9 (C ρ) (T3 P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold E14_0; row_tac hP hF 0
  · unfold E14_2; row_tac hP hF 2
  · unfold E14_3; row_tac hP hF 3
  · unfold E14_4; row_tac hP hF 4
  · unfold E14_5; row_tac hP hF 5
  · unfold E14_8; row_tac hP hF 8
  · unfold E14_9; row_tac hP hF 9

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows15 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![1, 0, 1, 0, 1, 1, 1, 1, 1, 0] P) :
    E15_1 (C ρ) (T3 P) ∧
    E15_3 (C ρ) (T3 P) ∧
    E15_5 (C ρ) (T3 P) ∧
    E15_6 (C ρ) (T3 P) ∧
    E15_7 (C ρ) (T3 P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold E15_1; row_tac hP hF 1
  · unfold E15_3; row_tac hP hF 3
  · unfold E15_5; row_tac hP hF 5
  · unfold E15_6; row_tac hP hF 6
  · unfold E15_7; row_tac hP hF 7

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows16 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![1, 1, 1, -ρ + 1, 1, 1, -ρ*ρ + 1, 1, 1, 1] P) :
    E16_0 (C ρ) (T3 P) ∧
    E16_6 (C ρ) (T3 P) ∧
    E16_8 (C ρ) (T3 P) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold E16_0; row_tac hP hF 0
  · unfold E16_6; row_tac hP hF 6
  · unfold E16_8; row_tac hP hF 8

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows17 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![1, 1, 1, -ρ + 1, -ρ + 1, -ρ + 1, -ρ*ρ + 1, -ρ*ρ + 1, 1, 1] P) :
    E17_1 (C ρ) (T3 P) ∧
    E17_4 (C ρ) (T3 P) ∧
    E17_5 (C ρ) (T3 P) ∧
    E17_8 (C ρ) (T3 P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold E17_1; row_tac hP hF 1
  · unfold E17_4; row_tac hP hF 4
  · unfold E17_5; row_tac hP hF 5
  · unfold E17_8; row_tac hP hF 8

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows18 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![1, -ρ + 1, -ρ + 1, -ρ + 1, -ρ*ρ - ρ + 1, -ρ + 1, -ρ*ρ + 1, -ρ*ρ + 1, -ρ*ρ + 1, 1] P) :
    E18_4 (C ρ) (T3 P) ∧
    E18_6 (C ρ) (T3 P) ∧
    E18_7 (C ρ) (T3 P) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold E18_4; row_tac hP hF 4
  · unfold E18_6; row_tac hP hF 6
  · unfold E18_7; row_tac hP hF 7

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows20 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![ρ - 1, ρ - 1, ρ - 1, ρ - 1, -ρ*ρ*ρ + ρ - 1, -ρ*ρ*ρ + ρ - 1, -ρ*ρ*ρ + ρ*ρ - 1, ρ*ρ - 1, ρ*ρ - 1, ρ*ρ - 1] P) :
    E20_5 (C ρ) (T3 P) := by
  unfold E20_5; row_tac hP hF 5

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows23 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![0, 0, 0, 0, 0, 1, 1, 1, 0, 0] P) :
    E23_0 (C ρ) (T3 P) ∧
    E23_1 (C ρ) (T3 P) ∧
    E23_3 (C ρ) (T3 P) ∧
    E23_8 (C ρ) (T3 P) ∧
    E23_9 (C ρ) (T3 P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold E23_0; row_tac hP hF 0
  · unfold E23_1; row_tac hP hF 1
  · unfold E23_3; row_tac hP hF 3
  · unfold E23_8; row_tac hP hF 8
  · unfold E23_9; row_tac hP hF 9

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows24 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![0, 0, 1, 0, 1, 1, 1, 1, 1, 0] P) :
    E24_0 (C ρ) (T3 P) ∧
    E24_1 (C ρ) (T3 P) ∧
    E24_3 (C ρ) (T3 P) ∧
    E24_5 (C ρ) (T3 P) ∧
    E24_6 (C ρ) (T3 P) ∧
    E24_9 (C ρ) (T3 P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold E24_0; row_tac hP hF 0
  · unfold E24_1; row_tac hP hF 1
  · unfold E24_3; row_tac hP hF 3
  · unfold E24_5; row_tac hP hF 5
  · unfold E24_6; row_tac hP hF 6
  · unfold E24_9; row_tac hP hF 9

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows25 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1] P) :
    E25_3 (C ρ) (T3 P) ∧
    E25_4 (C ρ) (T3 P) ∧
    E25_5 (C ρ) (T3 P) ∧
    E25_8 (C ρ) (T3 P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold E25_3; row_tac hP hF 3
  · unfold E25_4; row_tac hP hF 4
  · unfold E25_5; row_tac hP hF 5
  · unfold E25_8; row_tac hP hF 8

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows26 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![1, 1, 1, -ρ + 1, -ρ + 1, -ρ + 1, -ρ*ρ + 1, 1, 1, 1] P) :
    E26_1 (C ρ) (T3 P) ∧
    E26_3 (C ρ) (T3 P) := by
  refine ⟨?_, ?_⟩
  · unfold E26_1; row_tac hP hF 1
  · unfold E26_3; row_tac hP hF 3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows27 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![1, -ρ + 1, -ρ + 1, -ρ + 1, -ρ + 1, -ρ + 1, -ρ*ρ + 1, -ρ*ρ + 1, 1, 1] P) :
    E27_3 (C ρ) (T3 P) ∧
    E27_5 (C ρ) (T3 P) ∧
    E27_6 (C ρ) (T3 P) ∧
    E27_7 (C ρ) (T3 P) ∧
    E27_8 (C ρ) (T3 P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold E27_3; row_tac hP hF 3
  · unfold E27_5; row_tac hP hF 5
  · unfold E27_6; row_tac hP hF 6
  · unfold E27_7; row_tac hP hF 7
  · unfold E27_8; row_tac hP hF 8

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows28 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![ρ - 1, ρ - 1, ρ - 1, ρ - 1, ρ - 1, ρ - 1, ρ*ρ - 1, ρ*ρ - 1, ρ*ρ - 1, -1] P) :
    E28_1 (C ρ) (T3 P) ∧
    E28_5 (C ρ) (T3 P) ∧
    E28_6 (C ρ) (T3 P) ∧
    E28_8 (C ρ) (T3 P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold E28_1; row_tac hP hF 1
  · unfold E28_5; row_tac hP hF 5
  · unfold E28_6; row_tac hP hF 6
  · unfold E28_8; row_tac hP hF 8

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows29 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![ρ - 1, ρ - 1, ρ - 1, ρ - 1, ρ - 1, ρ - 1, -ρ*ρ*ρ + ρ*ρ - 1, ρ*ρ - 1, ρ*ρ - 1, ρ*ρ - 1] P) :
    E29_3 (C ρ) (T3 P) ∧
    E29_8 (C ρ) (T3 P) := by
  refine ⟨?_, ?_⟩
  · unfold E29_3; row_tac hP hF 3
  · unfold E29_8; row_tac hP hF 8

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows31 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![0, 0, 0, 0, 1, 0, 0, -1, 0, 0] P) :
    E31_1 (C ρ) (T3 P) ∧
    E31_2 (C ρ) (T3 P) ∧
    E31_3 (C ρ) (T3 P) ∧
    E31_6 (C ρ) (T3 P) ∧
    E31_9 (C ρ) (T3 P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold E31_1; row_tac hP hF 1
  · unfold E31_2; row_tac hP hF 2
  · unfold E31_3; row_tac hP hF 3
  · unfold E31_6; row_tac hP hF 6
  · unfold E31_9; row_tac hP hF 9

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows32 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![0, 1, 0, 0, -1, 0, 0, 0, -1, 0] P) :
    E32_0 (C ρ) (T3 P) ∧
    E32_5 (C ρ) (T3 P) ∧
    E32_7 (C ρ) (T3 P) ∧
    E32_9 (C ρ) (T3 P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold E32_0; row_tac hP hF 0
  · unfold E32_5; row_tac hP hF 5
  · unfold E32_7; row_tac hP hF 7
  · unfold E32_9; row_tac hP hF 9

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem rows34 [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hF : Flat ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1] P) :
    E34_0 (C ρ) (T3 P) ∧
    E34_2 (C ρ) (T3 P) ∧
    E34_4 (C ρ) (T3 P) ∧
    E34_5 (C ρ) (T3 P) ∧
    E34_7 (C ρ) (T3 P) ∧
    E34_8 (C ρ) (T3 P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold E34_0; row_tac hP hF 0
  · unfold E34_2; row_tac hP hF 2
  · unfold E34_4; row_tac hP hF 4
  · unfold E34_5; row_tac hP hF 5
  · unfold E34_7; row_tac hP hF 7
  · unfold E34_8; row_tac hP hF 8

theorem allT3 [CharZero K] {ρ κ : K} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) (hρm1 : ρ ≠ -1)
    {P : MvPolynomial (Fin 10) K} (hP : IsMA P) (hSI : SemiInv ρ κ P) :
    ∀ a b c : Fin 10, a < b → b < c → T3 P a b c = 0 := by
  obtain ⟨hF1, hF3, hF4, hF5, hF6, hF7, hF8, hF13, hF14, hF15, hF16, hF17, hF18, hF20, hF23, hF24, hF25, hF26, hF27, hF28, hF29, hF31, hF32, hF34⟩ := flats hρ0 hP hSI
  obtain ⟨e1_0, e1_1, e1_2, e1_4, e1_5, e1_7, e1_8, e1_9⟩ := rows1 hP hF1
  obtain ⟨e3_0, e3_1, e3_2, e3_3, e3_5, e3_6, e3_7, e3_9⟩ := rows3 hP hF3
  obtain ⟨e4_0, e4_1, e4_4, e4_5, e4_6, e4_7, e4_8⟩ := rows4 hP hF4
  obtain ⟨e5_0, e5_1, e5_2, e5_3, e5_6, e5_7, e5_9⟩ := rows5 hP hF5
  obtain ⟨e6_0, e6_3, e6_4, e6_5, e6_6, e6_7, e6_8, e6_9⟩ := rows6 hP hF6
  obtain ⟨e7_1, e7_2, e7_3, e7_6, e7_7, e7_9⟩ := rows7 hP hF7
  obtain ⟨e8_0, e8_4, e8_5, e8_7⟩ := rows8 hP hF8
  obtain ⟨e13_0, e13_1, e13_2, e13_7, e13_8, e13_9⟩ := rows13 hP hF13
  obtain ⟨e14_0, e14_2, e14_3, e14_4, e14_5, e14_8, e14_9⟩ := rows14 hP hF14
  obtain ⟨e15_1, e15_3, e15_5, e15_6, e15_7⟩ := rows15 hP hF15
  obtain ⟨e16_0, e16_6, e16_8⟩ := rows16 hP hF16
  obtain ⟨e17_1, e17_4, e17_5, e17_8⟩ := rows17 hP hF17
  obtain ⟨e18_4, e18_6, e18_7⟩ := rows18 hP hF18
  obtain e20_5 := rows20 hP hF20
  obtain ⟨e23_0, e23_1, e23_3, e23_8, e23_9⟩ := rows23 hP hF23
  obtain ⟨e24_0, e24_1, e24_3, e24_5, e24_6, e24_9⟩ := rows24 hP hF24
  obtain ⟨e25_3, e25_4, e25_5, e25_8⟩ := rows25 hP hF25
  obtain ⟨e26_1, e26_3⟩ := rows26 hP hF26
  obtain ⟨e27_3, e27_5, e27_6, e27_7, e27_8⟩ := rows27 hP hF27
  obtain ⟨e28_1, e28_5, e28_6, e28_8⟩ := rows28 hP hF28
  obtain ⟨e29_3, e29_8⟩ := rows29 hP hF29
  obtain ⟨e31_1, e31_2, e31_3, e31_6, e31_9⟩ := rows31 hP hF31
  obtain ⟨e32_0, e32_5, e32_7, e32_9⟩ := rows32 hP hF32
  obtain ⟨e34_0, e34_2, e34_4, e34_5, e34_7, e34_8⟩ := rows34 hP hF34
  exact core (C ρ) (C_ne_zero.2 hρ0) (C_sub_one_ne hρ1) (C_add_one_ne hρm1) (T3 P)
    e1_0 e1_1 e1_2 e1_4 e1_5 e1_7 e1_8 e1_9 e3_0 e3_1 e3_2 e3_3 e3_5 e3_6 e3_7 e3_9 e4_0 e4_1 e4_4 e4_5 e4_6 e4_7 e4_8 e5_0 e5_1 e5_2 e5_3 e5_6 e5_7 e5_9 e6_0 e6_3 e6_4 e6_5 e6_6 e6_7 e6_8 e6_9 e7_1 e7_2 e7_3 e7_6 e7_7 e7_9 e8_0 e8_4 e8_5 e8_7 e13_0 e13_1 e13_2 e13_7 e13_8 e13_9 e14_0 e14_2 e14_3 e14_4 e14_5 e14_8 e14_9 e15_1 e15_3 e15_5 e15_6 e15_7 e16_0 e16_6 e16_8 e17_1 e17_4 e17_5 e17_8 e18_4 e18_6 e18_7 e20_5 e23_0 e23_1 e23_3 e23_8 e23_9 e24_0 e24_1 e24_3 e24_5 e24_6 e24_9 e25_3 e25_4 e25_5 e25_8 e26_1 e26_3 e27_3 e27_5 e27_6 e27_7 e27_8 e28_1 e28_5 e28_6 e28_8 e29_3 e29_8 e31_1 e31_2 e31_3 e31_6 e31_9 e32_0 e32_5 e32_7 e32_9 e34_0 e34_2 e34_4 e34_5 e34_7 e34_8

-- END GENERATED

theorem T3_all {P : MvPolynomial (Fin 10) K} (hP : IsMA P)
    (hs : ∀ a b c : Fin 10, a < b → b < c → T3 P a b c = 0) : ∀ i a b, T3 P i a b = 0 := by
  have s12 : ∀ i a b, T3 P i a b = T3 P a i b := fun i a b => pderiv_comm i a _
  have s23 : ∀ i a b, T3 P i a b = T3 P i b a := fun i a b => by
    unfold T3; rw [pderiv_comm a b]
  have d1 : ∀ i b, T3 P i i b = 0 := fun i b => pderiv_pderiv_self' hP i b
  have d2 : ∀ i a, T3 P i a a = 0 := fun i a => by
    unfold T3; rw [pderiv_pderiv_self hP, map_zero]
  intro i a b
  rcases lt_trichotomy i a with h1 | rfl | h1
  · rcases lt_trichotomy a b with h2 | rfl | h2
    · exact hs _ _ _ h1 h2
    · exact d2 _ _
    · rcases lt_trichotomy i b with h3 | rfl | h3
      · rw [s23]; exact hs _ _ _ h3 h2
      · rw [s23]; exact d1 _ _
      · rw [s23, s12]; exact hs _ _ _ h3 h1
  · exact d1 _ _
  · rcases lt_trichotomy i b with h2 | rfl | h2
    · rw [s12]; exact hs _ _ _ h1 h2
    · rw [s12]; exact d2 _ _
    · rcases lt_trichotomy a b with h3 | rfl | h3
      · rw [s12, s23]; exact hs _ _ _ h3 h2
      · exact d2 _ _
      · rw [s23, s12, s23]; exact hs _ _ _ h3 h1

theorem eq_zero_of_nsmul [CharZero K] {n : ℕ} (hn : n ≠ 0) {Q : MvPolynomial (Fin 10) K}
    (h : n • Q = 0) : Q = 0 := by
  rw [nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.2 hn)

/-- **No multiaffine semi-invariant of degree `≥ 3`** for `ρ ∉ {0, 1, -1}`: all third partial
derivatives of such a `P` vanish (flatness along the `M`-orbits of the basis vectors and an exact
elimination certificate), and Euler's identity then gives `P = 0`. -/
theorem noHighSemiInv [CharZero K] {ρ : K} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) (hρm1 : ρ ≠ -1) :
    NoHighSemiInv ρ := by
  intro κ P d hd hhom hMA hSI
  have hT := T3_all hMA (allT3 hρ0 hρ1 hρm1 hMA hSI)
  have hQ : ∀ a b : Fin 10, pderiv a (pderiv b P) = 0 := by
    intro a b
    have hh := ((hhom.pderiv (i := b)).pderiv (i := a)).sum_X_mul_pderiv
    simp only [show ∀ i, pderiv i (pderiv a (pderiv b P)) = 0 from fun i => hT i a b,
      mul_zero, Finset.sum_const_zero] at hh
    exact eq_zero_of_nsmul (by omega) hh.symm
  have hL : ∀ b : Fin 10, pderiv b P = 0 := by
    intro b
    have hh := (hhom.pderiv (i := b)).sum_X_mul_pderiv
    simp only [hQ, mul_zero, Finset.sum_const_zero] at hh
    exact eq_zero_of_nsmul (by omega) hh.symm
  have hh := hhom.sum_X_mul_pderiv
  simp only [hL, mul_zero, Finset.sum_const_zero] at hh
  exact eq_zero_of_nsmul (by omega) hh.symm

end IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03LO04
