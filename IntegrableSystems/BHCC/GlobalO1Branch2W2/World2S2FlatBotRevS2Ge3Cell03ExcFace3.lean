/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03ExcKill
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03ExcBase

/-!
# The DPV cell `{0,3}`, `a = 0`: no semi-invariant of `M` vanishes on the image of the middle face `3`

`eq_zero_of_aeval_m3Sub`: for `ρ ∉ {0, -1}` in characteristic zero, a multiaffine homogeneous
semi-invariant `P` of `M = mSub ρ` with `P ∘ M₃ = 0` (`M₃ = m3Sub ρ`) is zero.

Proof.
* The zero set of `P` contains the image of `M₃` and is closed under `M` (`eval_m3Vec_eq_zero`,
  `eval_mVec_eq_zero`).
* Degree one and two, every `ρ ≠ 0`: the evaluations at explicit points `M^k M₃ u` determine all
  coefficients (generated certificates `lin_core3`, `quad_core3`; divisors `n ρ^a` only).
* Degree `≥ 3`, `ρ ∉ {1, -1}`: `Cell03LO04.noHighSemiInv`.
* Degree `≥ 3`, `ρ = 1`: the vector `p* = (1, …, 1, 1 + ρ, …, 1 + ρ)` is fixed by `M` and by `M₃`,
  so `∂_{p*} P` is again a multiaffine semi-invariant that vanishes on the image of `M₃`, of degree
  one less; by induction `∂_{p*} P = 0`. The 45 rows `∂_b ∂_c ∂_{p*} P = 0` and the 120 flatness
  rows of `…Cell03LO04Cubic` at `ρ = 1` have rank 120 in the sorted third derivatives (generated
  certificate `cubic_core_one`, integer divisors), so all third derivatives vanish and Euler's
  identity gives `P = 0`.

The blocks marked `GENERATED` are written by `scripts/cas/o1-cell03-exc-lean/gen_face3.py`, which
also checks every step exactly.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03Exc

open MvPolynomial
open IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03LO04

variable {K : Type*} [Field K]

/-- Cancel a nonzero natural number in a domain of characteristic zero. -/
theorem cancel_nat {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (n : ℕ) (hn : n ≠ 0) {S : A}
    (h : (n : A) * S = 0) : S = 0 :=
  (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.2 hn)

/-! ### The zero set of a semi-invariant that vanishes on the image of `M₃` -/

/-- The action of `M₃` on vectors: `(M₃ p)_i` is the linear form `m3Sub ρ i` at `p`. -/
def m3Vec (ρ : K) (p : Fin 10 → K) : Fin 10 → K :=
  ![p 1, p 3, p 5, p 9 - ρ * p 0, p 7 - ρ * p 1, p 6 - ρ * p 3,
    p 6 - ρ * p 3 + ρ * p 9 - ρ ^ 2 * p 0, p 6, p 7, p 9]

theorem eval_mSub (ρ : K) (w : Fin 10 → K) (i : Fin 10) : eval w (mSub ρ i) = mVec ρ w i := by
  fin_cases i <;> simp [mSub, mVec]

theorem eval_m3Sub (ρ : K) (w : Fin 10 → K) (i : Fin 10) : eval w (m3Sub ρ i) = m3Vec ρ w i := by
  fin_cases i <;> simp [m3Sub, m3Vec]

theorem eval_aeval_fin10 (f : Fin 10 → MvPolynomial (Fin 10) K) (w : Fin 10 → K)
    (P : MvPolynomial (Fin 10) K) : eval w (aeval f P) = eval (fun i ↦ eval w (f i)) P := by
  have h := congrArg (fun φ ↦ φ P) (MvPolynomial.comp_aeval (R := K) f (aeval w))
  simp only [AlgHom.comp_apply] at h
  change aeval w (aeval f P) = aeval (fun i ↦ eval w (f i)) P
  exact h

theorem eval_mVec_eq_zero {ρ κ : K} {P : MvPolynomial (Fin 10) K} (hP : SemiInv ρ κ P)
    {w : Fin 10 → K} (h : eval w P = 0) : eval (mVec ρ w) P = 0 := by
  have h1 := eval_aeval_fin10 (mSub ρ) w P
  rw [hP, map_mul, eval_C, h, mul_zero] at h1
  rw [show mVec ρ w = fun i ↦ eval w (mSub ρ i) from funext fun i ↦ (eval_mSub ρ w i).symm]
  exact h1.symm

theorem eval_m3Vec_eq_zero {ρ : K} {P : MvPolynomial (Fin 10) K} (h3 : aeval (m3Sub ρ) P = 0)
    (u : Fin 10 → K) : eval (m3Vec ρ u) P = 0 := by
  have h1 := eval_aeval_fin10 (m3Sub ρ) u P
  rw [h3, map_zero] at h1
  rw [show m3Vec ρ u = fun i ↦ eval u (m3Sub ρ i) from funext fun i ↦ (eval_m3Sub ρ u i).symm]
  exact h1.symm

theorem eval_lin (w : Fin 10 → K) (a : Fin 10 → K) :
    eval w (lin a) = a 0 * w 0 + a 1 * w 1 + a 2 * w 2 + a 3 * w 3 + a 4 * w 4 + a 5 * w 5 +
      a 6 * w 6 + a 7 * w 7 + a 8 * w 8 + a 9 * w 9 := by
  simp [lin]

theorem eval_quad (w : Fin 10 → K) (c : Fin 10 → Fin 10 → K) :
    eval w (quad c) =
      c 0 1 * w 0 * w 1 + c 0 2 * w 0 * w 2 + c 0 3 * w 0 * w 3 + c 0 4 * w 0 * w 4 + c 0 5 * w 0 *
            w 5 + c 0 6 * w 0 * w 6 + c 0 7 * w 0 * w 7 + c 0 8 * w 0 * w 8 + c 0 9 * w 0 * w 9 + c
            1 2 * w 1 * w 2 + c 1 3 * w 1 * w 3 + c 1 4 * w 1 * w 4 + c 1 5 * w 1 * w 5 + c 1 6 * w
            1 * w 6 + c 1 7 * w 1 * w 7 + c 1 8 * w 1 * w 8 + c 1 9 * w 1 * w 9 + c 2 3 * w 2 * w 3
            + c 2 4 * w 2 * w 4 + c 2 5 * w 2 * w 5 + c 2 6 * w 2 * w 6 + c 2 7 * w 2 * w 7 + c 2 8
            * w 2 * w 8 + c 2 9 * w 2 * w 9 + c 3 4 * w 3 * w 4 + c 3 5 * w 3 * w 5 + c 3 6 * w 3 *
            w 6 + c 3 7 * w 3 * w 7 + c 3 8 * w 3 * w 8 + c 3 9 * w 3 * w 9 + c 4 5 * w 4 * w 5 + c
            4 6 * w 4 * w 6 + c 4 7 * w 4 * w 7 + c 4 8 * w 4 * w 8 + c 4 9 * w 4 * w 9 + c 5 6 * w
            5 * w 6 + c 5 7 * w 5 * w 7 + c 5 8 * w 5 * w 8 + c 5 9 * w 5 * w 9 + c 6 7 * w 6 * w 7
            + c 6 8 * w 6 * w 8 + c 6 9 * w 6 * w 9 + c 7 8 * w 7 * w 8 + c 7 9 * w 7 * w 9 + c 8 9
            * w 8 * w 9
    := by
  simp [quad]

/-- From `P(w) = 0` at an explicit point `w`, the linear relation between the coefficients. -/
macro "erow_tac " h:term:max : tactic => `(tactic| (
  have h1 := $h
  simp only [eval_lin, eval_quad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
  linear_combination h1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- Certificate in degree one (generated). -/
theorem lin_core3 {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (r : A) (h0 : r ≠ 0)
    (a : Fin 10 → A)
    (e1 : (-r*r) * a 7 = 0)
    (e13 : r * a 6 + r * a 7 = 0)
    (e0 : (-r) * a 3 + (-r*r) * a 6 = 0)
    (e12 : a 3 + r * a 6 + a 9 = 0)
    (e11 : a 1 + a 3 + a 9 = 0)
    (e4 : a 1 + (-r) * a 5 + (-r) * a 6 = 0)
    (e6 : a 2 = 0)
    (e5 : (-r) * a 2 + (-r) * a 4 + (-r) * a 5 + (-r) * a 6 + (-r) * a 7 = 0)
    (e10 : a 4 + a 8 = 0)
    (e2 : a 0 + (-r) * a 4 = 0)
    :
    a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 0 ∧ a 8 = 0 ∧ a 9 =
          0 := by
  have z7 : a 7 = 0 := cancel_pow h0 1 2 (by norm_num) (by linear_combination (-1) * e1)
  have z6 : a 6 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination 1 * e13 + (-r) * z7)
  have z3 : a 3 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination (-1) * e0 + (-r*r) * z6)
  have z9 : a 9 = 0 := by linear_combination 1 * e12 + (-1) * z3 + (-r) * z6
  have z1 : a 1 = 0 := by linear_combination 1 * e11 + (-1) * z3 + (-1) * z9
  have z5 : a 5 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination (-1) * e4 + 1 * z1 + (-r) * z6)
  have z2 : a 2 = 0 := by linear_combination 1 * e6
  have z4 : a 4 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination (-1) * e5 + (-r) * z2 + (-r) * z5 + (-r) * z6 + (-r) * z7)
  have z8 : a 8 = 0 := by linear_combination 1 * e10 + (-1) * z4
  have z0 : a 0 = 0 := by linear_combination 1 * e2 + r * z4
  exact ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9⟩

theorem lin_eq_zero_of_aeval_m3Sub {ρ κ : K} [CharZero K] (hρ : ρ ≠ 0) {a : Fin 10 → K}
    (hSI : SemiInv ρ κ (lin a)) (h3 : aeval (m3Sub ρ) (lin a) = 0) : lin a = 0 := by
  have hp0_0 : eval ![0, 0, 0, -ρ, 0, 0, -ρ*ρ, 0, 0, 0] (lin a) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    rwa [show m3Vec ρ ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0] = ![0, 0, 0, -ρ, 0, 0, -ρ*ρ, 0, 0, 0] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp0_1 : eval ![0, 0, 0, 0, 0, 0, 0, -ρ*ρ, 0, 0] (lin a) = 0 := by
    have h := eval_mVec_eq_zero hSI hp0_0
    rwa [show mVec ρ ![0, 0, 0, -ρ, 0, 0, -ρ*ρ, 0, 0, 0] = ![0, 0, 0, 0, 0, 0, 0, -ρ*ρ, 0, 0] from
          by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp1_0 : eval ![1, 0, 0, 0, -ρ, 0, 0, 0, 0, 0] (lin a) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
    rwa [show m3Vec ρ ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0] = ![1, 0, 0, 0, -ρ, 0, 0, 0, 0, 0] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp3_0 : eval ![0, 1, 0, 0, 0, -ρ, -ρ, 0, 0, 0] (lin a) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
    rwa [show m3Vec ρ ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0] = ![0, 1, 0, 0, 0, -ρ, -ρ, 0, 0, 0] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp3_1 : eval ![0, 0, -ρ, 0, -ρ, -ρ, -ρ, -ρ, 0, 0] (lin a) = 0 := by
    have h := eval_mVec_eq_zero hSI hp3_0
    rwa [show mVec ρ ![0, 1, 0, 0, 0, -ρ, -ρ, 0, 0, 0] = ![0, 0, -ρ, 0, -ρ, -ρ, -ρ, -ρ, 0, 0] from
          by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp5_0 : eval ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0] (lin a) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
    rwa [show m3Vec ρ ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0] = ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp7_0 : eval ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0] (lin a) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
    rwa [show m3Vec ρ ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0] = ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp7_1 : eval ![0, 1, 0, 1, 0, 0, 0, 0, 0, 1] (lin a) = 0 := by
    have h := eval_mVec_eq_zero hSI hp7_0
    rwa [show mVec ρ ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0] = ![0, 1, 0, 1, 0, 0, 0, 0, 0, 1] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp9_0 : eval ![0, 0, 0, 1, 0, 0, ρ, 0, 0, 1] (lin a) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    rwa [show m3Vec ρ ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1] = ![0, 0, 0, 1, 0, 0, ρ, 0, 0, 1] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp9_1 : eval ![0, 0, 0, 0, 0, 0, ρ, ρ, 0, 0] (lin a) = 0 := by
    have h := eval_mVec_eq_zero hSI hp9_0
    rwa [show mVec ρ ![0, 0, 0, 1, 0, 0, ρ, 0, 0, 1] = ![0, 0, 0, 0, 0, 0, ρ, ρ, 0, 0] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have e1 : (-ρ*ρ) * a 7 = 0 := by erow_tac hp0_1
  have e13 : ρ * a 6 + ρ * a 7 = 0 := by erow_tac hp9_1
  have e0 : (-ρ) * a 3 + (-ρ*ρ) * a 6 = 0 := by erow_tac hp0_0
  have e12 : a 3 + ρ * a 6 + a 9 = 0 := by erow_tac hp9_0
  have e11 : a 1 + a 3 + a 9 = 0 := by erow_tac hp7_1
  have e4 : a 1 + (-ρ) * a 5 + (-ρ) * a 6 = 0 := by erow_tac hp3_0
  have e6 : a 2 = 0 := by erow_tac hp5_0
  have e5 : (-ρ) * a 2 + (-ρ) * a 4 + (-ρ) * a 5 + (-ρ) * a 6 + (-ρ) * a 7 = 0 := by erow_tac hp3_1
  have e10 : a 4 + a 8 = 0 := by erow_tac hp7_0
  have e2 : a 0 + (-ρ) * a 4 = 0 := by erow_tac hp1_0
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9⟩ := lin_core3 ρ hρ a e1 e13 e0 e12 e11 e4 e6 e5 e10
        e2
  simp only [lin, z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, C_0, zero_mul, add_zero]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem quad_core3_0 {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (r : A) (h0 : r ≠ 0)
    (c : Fin 10 → Fin 10 → A)
    (e0 : r*r*r * c 3 6 = 0)
    (e18 : c 4 8 = 0)
    (e20 : r*r * c 4 5 = 0)
    (e21 : r*r * c 1 2 = 0)
    (e23 : r*r * c 6 7 = 0)
    (e28 : r*r*r*r * c 7 8 = 0)
    (e108 : r*r * c 6 7 + r*r * c 6 8 + r*r * c 7 8 = 0)
    (e35 : (-r*r) * c 0 7 = 0)
    (e4 : (-r) * c 0 4 = 0)
    (e44 : (r*r*r + r*r) * c 4 5 + (r*r*r*r + r*r*r) * c 4 8 + r*r*r * c 5 8 = 0)
    (e6 : (-r*r*r*r) * c 4 7 = 0)
    (e62 : (-r + 1) * c 0 4 + c 0 8 + (-r + 1) * c 4 8 = 0)
    (e64 : (-r*r*r + r*r) * c 4 5 + (-r*r*r*r + r*r*r) * c 4 7 + r*r*r * c 5 7 = 0)
    (e14 : c 5 6 + c 5 7 + c 6 7 = 0)
    (e24 : r*r * c 4 5 + r*r * c 4 6 + r*r * c 4 7 + r*r * c 4 8 + r*r * c 5 6 + r*r * c 5 7 + r*r *
          c 5 8 + r*r * c 6 7 + r*r * c 6 8 + r*r * c 7 8 = 0)
    (e95 : r * c 0 6 + r * c 0 7 + r*r * c 6 7 = 0)
    (e58 : (-r) * c 0 4 + c 0 5 + c 0 6 + c 0 7 + (-r) * c 4 5 + (-r) * c 4 6 + (-r) * c 4 7 + c 5 6
          + c 5 7 + c 6 7 = 0)
    (e100 : c 0 1 + c 0 2 + c 0 3 + (-r + 1) * c 0 4 + (-r + 1) * c 0 5 + c 0 6 + c 0 7 + c 0 8 + c
          0 9 + c 1 2 + c 1 3 + (-r + 1) * c 1 4 + (-r + 1) * c 1 5 + c 1 6 + c 1 7 + c 1 8 + c 1 9
          + c 2 3 + (-r + 1) * c 2 4 + (-r + 1) * c 2 5 + c 2 6 + c 2 7 + c 2 8 + c 2 9 + (-r + 1) *
          c 3 4 + (-r + 1) * c 3 5 + c 3 6 + c 3 7 + c 3 8 + c 3 9 + (r*r - 2*r + 1) * c 4 5 + (-r +
          1) * c 4 6 + (-r + 1) * c 4 7 + (-r + 1) * c 4 8 + (-r + 1) * c 4 9 + (-r + 1) * c 5 6 +
          (-r + 1) * c 5 7 + (-r + 1) * c 5 8 + (-r + 1) * c 5 9 + c 6 7 + c 6 8 + c 6 9 + c 7 8 + c
          7 9 + c 8 9 = 0)
    (e26 : (-r) * c 0 3 + (-r) * c 0 4 + (-r*r) * c 0 6 + r*r * c 3 4 + r*r*r * c 3 6 + r*r*r * c 4
          6 = 0)
    (e55 : (-r) * c 0 1 + (-r) * c 0 3 + (-r*r) * c 0 6 + r*r * c 1 3 + r*r*r * c 1 6 + r*r*r * c 3
          6 = 0)
    (e66 : c 0 3 + (-r) * c 0 4 + r * c 0 6 + c 0 9 + (-r) * c 3 4 + r * c 3 6 + c 3 9 + (-r*r) * c
          4 6 + (-r) * c 4 9 + r * c 6 9 = 0)
    (e91 : c 0 1 + c 0 3 + c 0 9 + c 1 3 + c 1 9 + c 3 9 = 0)
    (e84 : r*r * c 0 1 + r*r * c 0 2 + r*r * c 1 2 = 0)
    (e54 : c 0 2 + (-r) * c 0 4 + (-r) * c 2 4 = 0)
    (e50 : c 0 1 + (-r) * c 0 4 + (-r) * c 0 5 + (-r) * c 0 6 + (-r) * c 1 4 + (-r) * c 1 5 + (-r) *
          c 1 6 + r*r * c 4 5 + r*r * c 4 6 + r*r * c 5 6 = 0)
    (e45 : (r*r*r + r*r) * c 1 2 + (r*r*r*r + r*r*r) * c 1 3 + (r*r*r*r + r*r*r) * c 1 9 + r*r*r * c
          2 3 + r*r*r * c 2 9 + r*r*r*r * c 3 9 = 0)
    (e34 : (-r) * c 2 3 + (-r*r) * c 2 6 + r*r*r * c 3 6 = 0)
    (e94 : c 2 3 + r * c 2 6 + c 2 9 + r * c 3 6 + c 3 9 + r * c 6 9 = 0)
    (e106 : c 3 4 + r * c 3 6 + c 3 8 + c 3 9 + r * c 4 6 + c 4 8 + c 4 9 + r * c 6 8 + r * c 6 9 +
          c 8 9 = 0)
    (e42 : (-r) * c 3 4 + r*r*r * c 3 6 + (-r) * c 3 8 + (-r*r) * c 4 6 + c 4 8 + (-r*r) * c 6 8 =
          0)
    (e29 : r*r*r*r * c 3 4 + r*r*r*r * c 3 8 + r*r*r*r * c 3 9 + r*r*r*r * c 4 8 + r*r*r*r * c 4 9 +
          r*r*r*r * c 8 9 = 0)
    (e96 : (-r*r) * c 3 4 + (-r*r) * c 3 5 + (r*r*r - r*r) * c 3 6 + (-r*r) * c 3 7 + (-r*r) * c 3 8
          + r*r * c 4 5 + (-r*r*r + r*r) * c 4 6 + r*r * c 4 7 + r*r * c 4 8 + (-r*r*r + r*r) * c 5
          6 + r*r * c 5 7 + r*r * c 5 8 + (-r*r*r + r*r) * c 6 7 + (-r*r*r + r*r) * c 6 8 + r*r * c
          7 8 = 0)
    (e92 : r*r * c 3 4 + r*r * c 3 5 + r*r*r * c 3 6 + r*r * c 4 5 + r*r*r * c 4 6 + r*r*r * c 5 6 =
          0)
    (e22 : r * c 3 6 + c 3 9 + r * c 6 9 = 0)
    (e102 : c 3 5 + (r + 1) * c 3 6 + c 3 7 + c 3 9 + (r + 1) * c 5 6 + c 5 7 + c 5 9 + (r + 1) * c
          6 7 + (r + 1) * c 6 9 + c 7 9 = 0)
    (e107 : c 1 3 + r * c 1 6 + r * c 1 7 + c 1 9 + r * c 3 6 + r * c 3 7 + c 3 9 + r*r * c 6 7 + r
          * c 6 9 + r * c 7 9 = 0)
    (e19 : c 1 3 + c 1 9 + c 3 9 = 0)
    (e37 : r*r*r*r * c 1 3 + r*r*r*r * c 1 7 + r*r*r*r * c 1 9 + r*r*r*r * c 3 7 + r*r*r*r * c 3 9 +
          r*r*r*r * c 7 9 = 0)
    (e82 : c 1 3 + (-r) * c 1 5 + c 1 9 + (-r) * c 3 5 + c 3 9 + (-r) * c 5 9 = 0)
    :
    (c 3 6 = 0) ∧ (c 4 8 = 0) ∧ (c 4 5 = 0) ∧ (c 1 2 = 0) ∧ (c 6 7 = 0) ∧ (c 7 8 = 0) ∧ (c 6 8 = 0)
          ∧ (c 0 7 = 0) ∧ (c 0 4 = 0) ∧ (c 5 8 = 0) ∧ (c 4 7 = 0) ∧ (c 0 8 = 0) ∧ (c 5 7 = 0) ∧ (c 5
          6 = 0) ∧ (c 4 6 = 0) ∧ (c 0 6 = 0) ∧ (c 0 5 = 0) ∧ ((-1) * c 0 1 + (-1) * c 0 2 + (-1) * c
          0 9 + (-1) * c 1 3 + (r - 1) * c 1 4 + (r - 1) * c 1 5 + (-1) * c 1 6 + (-1) * c 1 7 +
          (-1) * c 1 8 + (-1) * c 1 9 + (-1) * c 2 3 + (r - 1) * c 2 4 + (r - 1) * c 2 5 + (-1) * c
          2 6 + (-1) * c 2 7 + (-1) * c 2 8 + (-1) * c 2 9 + (-1) * c 3 4 + (r - 1) * c 3 5 + (-1) *
          c 3 7 + (-1) * c 3 8 + (-1) * c 3 9 + (r - 1) * c 4 9 + (r - 1) * c 5 9 + (-1) * c 6 9 +
          (-1) * c 7 9 + (-1) * c 8 9 = 0) ∧ (c 0 1 + (-r) * c 1 3 + (-r*r) * c 1 6 + r * c 3 4 = 0)
          ∧ ((-1) * c 0 9 + (-1) * c 3 9 + r * c 4 9 + (-r) * c 6 9 = 0) ∧ (c 0 1 + r * c 2 4 = 0) ∧
          ((-1) * c 1 4 + (-1) * c 1 5 + (-1) * c 1 6 + (-1) * c 2 4 = 0) ∧ ((-1) * c 3 9 + (-1) * c
          4 9 + (-r) * c 6 9 + (-1) * c 8 9 = 0) ∧ (c 3 5 + c 3 7 = 0) ∧ ((-1) * c 1 3 + (-r) * c 1
          6 + (-1) * c 2 4 + (-1) * c 3 5 = 0) ∧ ((-1) * c 0 9 + (-1) * c 1 3 + (-1) * c 1 9 + r * c
          2 4 + r * c 3 5 + (-1) * c 3 9 = 0) ∧ (r * c 3 5 + r * c 3 7 + (-1) * c 3 9 + r * c 5 9 +
          r * c 7 9 = 0) ∧ (c 1 3 + r * c 1 6 + r * c 1 7 + c 1 9 + r * c 3 7 + r * c 7 9 = 0) ∧ (c
          2 9 = 0) ∧ (c 3 9 = 0) ∧ (c 6 9 = 0) ∧ (c 1 6 + c 1 7 + c 3 7 + c 7 9 = 0) ∧ (c 1 7 + c 3
          7 + c 7 9 = 0) ∧ ((-1) * c 1 5 + (-1) * c 3 5 + (-1) * c 5 9 = 0) ∧ (c 2 6 = 0) := by
  have z36 : c 3 6 = 0 := cancel_pow h0 1 3 (by norm_num) (by linear_combination 1 * e0)
  have z48 : c 4 8 = 0 := by linear_combination 1 * e18
  have z45 : c 4 5 = 0 := cancel_pow h0 1 2 (by norm_num) (by linear_combination 1 * e20)
  have z12 : c 1 2 = 0 := cancel_pow h0 1 2 (by norm_num) (by linear_combination 1 * e21)
  have z67 : c 6 7 = 0 := cancel_pow h0 1 2 (by norm_num) (by linear_combination 1 * e23)
  have z78 : c 7 8 = 0 := cancel_pow h0 1 4 (by norm_num) (by linear_combination 1 * e28)
  have z68 : c 6 8 = 0 := cancel_pow h0 1 2 (by norm_num) (by linear_combination 1 * e108 + (-r*r) * z67 + (-r*r) * z78)
  have z07 : c 0 7 = 0 := cancel_pow h0 1 2 (by norm_num) (by linear_combination (-1) * e35)
  have z04 : c 0 4 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination (-1) * e4)
  have z58 : c 5 8 = 0 := cancel_pow h0 1 3 (by norm_num) (by linear_combination 1 * e44 + (-r*r*r - r*r) * z45 + (-r*r*r*r - r*r*r) * z48)
  have z47 : c 4 7 = 0 := cancel_pow h0 1 4 (by norm_num) (by linear_combination (-1) * e6)
  have z08 : c 0 8 = 0 := by linear_combination 1 * e62 + (r - 1) * z04 + (r - 1) * z48
  have z57 : c 5 7 = 0 := cancel_pow h0 1 3 (by norm_num) (by linear_combination 1 * e64 + (r*r*r - r*r) * z45 + (r*r*r*r - r*r*r) * z47)
  have z56 : c 5 6 = 0 := by linear_combination 1 * e14 + (-1) * z57 + (-1) * z67
  have z46 : c 4 6 = 0 := cancel_pow h0 1 2 (by norm_num) (by linear_combination 1 * e24 + (-r*r) * z45 + (-r*r) * z47 + (-r*r) * z48 + (-r*r) * z56 + (-r*r) * z57 + (-r*r) * z58 + (-r*r) * z67 + (-r*r) * z68 + (-r*r) * z78)
  have z06 : c 0 6 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination 1 * e95 + (-r) * z07 + (-r*r) * z67)
  have z05 : c 0 5 = 0 := by linear_combination 1 * e58 + r * z04 + (-1) * z06 + (-1) * z07 + r * z45 + r * z46 + r * z47 + (-1) * z56 + (-1) * z57 + (-1) * z67
  have d1 : (-1) * c 0 1 + (-1) * c 0 2 + (-1) * c 0 9 + (-1) * c 1 3 + (r - 1) * c 1 4 + (r - 1) * c 1 5 + (-1) * c 1 6 + (-1) * c 1 7 + (-1) * c 1 8 + (-1) * c 1 9 + (-1) * c 2 3 + (r - 1) * c 2 4 + (r - 1) * c 2 5 + (-1) * c 2 6 + (-1) * c 2 7 + (-1) * c 2 8 + (-1) * c 2 9 + (-1) * c 3 4 + (r - 1) * c 3 5 + (-1) * c 3 7 + (-1) * c 3 8 + (-1) * c 3 9 + (r - 1) * c 4 9 + (r - 1) * c 5 9 + (-1) * c 6 9 + (-1) * c 7 9 + (-1) * c 8 9 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination (-r) * e100 + (-1) * e26 + (-r*r) * z04 + (-r*r + r) * z05 + (-r*r + r) * z06 + r * z07 + r * z08 + r * z12 + (r*r*r + r) * z36 + (r*r*r - 2*r*r + r) * z45 + (r*r*r - r*r + r) * z46 + (-r*r + r) * z47 + (-r*r + r) * z48 + (-r*r + r) * z56 + (-r*r + r) * z57 + (-r*r + r) * z58 + r * z67 + r * z68 + r * z78)
  have d12 : c 0 1 + (-r) * c 1 3 + (-r*r) * c 1 6 + r * c 3 4 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination (-1) * e55 + 1 * e26 + r * z04 + (-r*r*r) * z46)
  have d15 : (-1) * c 0 9 + (-1) * c 3 9 + r * c 4 9 + (-r) * c 6 9 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination (-r) * e66 + (-1) * e26 + (-r*r - r) * z04 + (r*r*r + r*r) * z36)
  have d23 : (-1) * c 0 1 + (-1) * c 0 9 + (-1) * c 1 3 + (-1) * c 1 9 + (-r) * c 3 4 + (-1) * c 3 9 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination (-r) * e91 + (-1) * e26 + (-r) * z04 + (-r*r) * z06 + r*r*r * z36 + r*r*r * z46)
  have d49 : c 0 1 + r * c 2 4 = 0 := cancel_pow h0 1 2 (by norm_num) (by linear_combination 1 * e84 + (-r*r) * e54 + (-r*r) * z12 + (-r*r*r) * z04)
  have d51 : (-1) * c 1 3 + (-r) * c 1 6 + (-1) * c 2 4 + c 3 4 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination 1 * d12 + (-1) * d49)
  have d52 : (-1) * c 0 9 + (-1) * c 1 3 + (-1) * c 1 9 + r * c 2 4 + (-r) * c 3 4 + (-1) * c 3 9 = 0 := by linear_combination 1 * d23 + 1 * d49
  have d77 : (-1) * c 1 4 + (-1) * c 1 5 + (-1) * c 1 6 + (-1) * c 2 4 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination 1 * e50 + (-1) * d49 + r * z04 + r * z05 + r * z06 + (-r*r) * z45 + (-r*r) * z46 + (-r*r) * z56)
  have d99 : (-r - 1) * c 1 3 + (-r - 1) * c 1 9 + r * c 2 6 + (-1) * c 2 9 + (-r) * c 3 9 = 0 := cancel_pow h0 1 3 (by norm_num) (by linear_combination (-1) * e45 + (-r*r) * e34 + (r*r*r + r*r) * z12 + r*r*r*r*r * z36)
  have d105 : (-1) * c 2 9 + (-1) * c 3 9 + (-r) * c 6 9 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination (-r) * e94 + (-1) * e34 + (r*r*r + r*r) * z36)
  have d134 : (-1) * c 3 9 + (-1) * c 4 9 + (-r) * c 6 9 + (-1) * c 8 9 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination (-r) * e106 + (-1) * e42 + (r*r*r + r*r) * z36 + (r + 1) * z48)
  have d136 : (-1) * c 3 9 + (-1) * c 4 9 + (-1) * c 8 9 = 0 := cancel_pow h0 1 4 (by norm_num) (by linear_combination (-1) * e29 + (-r*r*r) * e42 + (r*r*r*r + r*r*r) * z48 + r*r*r*r*r*r * z36 + (-r*r*r*r*r) * z46 + (-r*r*r*r*r) * z68)
  have d137 : c 3 5 + c 3 7 = 0 := cancel_pow h0 1 2 (by norm_num) (by linear_combination (-1) * e96 + r * e42 + (-r*r*r*r + r*r*r - r*r) * z36 + r*r * z45 + r*r * z46 + r*r * z47 + (r*r - r) * z48 + (-r*r*r + r*r) * z56 + r*r * z57 + r*r * z58 + (-r*r*r + r*r) * z67 + r*r * z68 + r*r * z78)
  have d147 : (-1) * c 1 3 + (-r) * c 1 6 + (-1) * c 2 4 + (-1) * c 3 5 = 0 := cancel_pow h0 1 2 (by norm_num) (by linear_combination r*r * d51 + (-1) * e92 + r*r*r * z36 + r*r * z45 + r*r*r * z46 + r*r*r * z56)
  have d148 : (-1) * c 0 9 + (-1) * c 1 3 + (-1) * c 1 9 + r * c 2 4 + r * c 3 5 + (-1) * c 3 9 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination r * d52 + 1 * e92 + (-r*r*r) * z36 + (-r*r) * z45 + (-r*r*r) * z46 + (-r*r*r) * z56)
  have d150 : (-1) * c 2 9 = 0 := by linear_combination 1 * d105 + 1 * e22 + (-r) * z36
  have d169 : (-1) * c 4 9 + (-1) * c 8 9 = 0 := by linear_combination 1 * d134 + 1 * e22 + (-r) * z36
  have d179 : r * c 3 5 + r * c 3 7 + (-1) * c 3 9 + r * c 5 9 + r * c 7 9 = 0 := by linear_combination r * e102 + (-r - 1) * e22 + (-r*r - r) * z56 + (-r) * z57 + (-r*r - r) * z67
  have d180 : c 1 3 + r * c 1 6 + r * c 1 7 + c 1 9 + r * c 3 7 + r * c 7 9 = 0 := by linear_combination 1 * e107 + (-1) * e22 + (-r*r) * z67
  have z29 : c 2 9 = 0 := by linear_combination (-1) * d150
  have d202 : c 3 9 = 0 := by linear_combination (-1) * d136 + 1 * d169
  have z39 : c 3 9 = 0 := by linear_combination 1 * d202
  have z69 : c 6 9 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination (-1) * d105 + (-1) * z29 + (-1) * z39)
  have d235 : c 1 6 + c 1 7 + c 3 7 + c 7 9 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination 1 * d180 + (-1) * e19 + 1 * z39)
  have d257 : c 2 6 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination 1 * d99 + (r + 1) * e19 + 1 * z29 + (-1) * z39)
  have d258 : c 1 7 + c 3 7 + c 7 9 = 0 := cancel_pow h0 1 4 (by norm_num) (by linear_combination 1 * e37 + (-r*r*r*r) * e19)
  have d260 : (-1) * c 1 5 + (-1) * c 3 5 + (-1) * c 5 9 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination 1 * e82 + (-1) * e19)
  have z26 : c 2 6 = 0 := by linear_combination 1 * d257
  exact ⟨z36, z48, z45, z12, z67, z78, z68, z07, z04, z58, z47, z08, z57, z56, z46, z06, z05, d1,
        d12, d15, d49, d77, d134, d137, d147, d148, d179, d180, z29, z39, z69, d235, d258, d260,
        z26⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem quad_core3_1 {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (r : A) (h0 : r ≠ 0)
    (c : Fin 10 → Fin 10 → A)
    (e34 : (-r) * c 2 3 + (-r*r) * c 2 6 + r*r*r * c 3 6 = 0)
    (z26 : c 2 6 = 0)
    (z36 : c 3 6 = 0)
    (d147 : (-1) * c 1 3 + (-r) * c 1 6 + (-1) * c 2 4 + (-1) * c 3 5 = 0)
    (e5 : r*r * c 1 3 + r*r*r * c 1 6 + r*r*r * c 3 6 = 0)
    (e27 : r*r * c 1 3 + r*r*r * c 1 6 + r*r*r * c 1 7 + r*r*r * c 3 6 + r*r*r * c 3 7 + r*r*r*r * c
          6 7 = 0)
    (z67 : c 6 7 = 0)
    (e57 : (-r*r*r*r) * c 1 4 + (-r*r*r*r) * c 1 7 + (-r*r*r*r) * c 1 8 + r*r*r*r * c 4 7 + r*r*r*r
          * c 4 8 + r*r*r*r * c 7 8 = 0)
    (e7 : (-r*r*r*r) * c 1 4 + (-r*r*r*r) * c 1 8 + r*r*r*r * c 4 8 = 0)
    (z47 : c 4 7 = 0)
    (z78 : c 7 8 = 0)
    (e65 : (-r*r*r + r*r) * c 1 2 + (-r*r*r*r + r*r*r) * c 1 4 + (-r*r*r*r + r*r*r) * c 1 8 + r*r*r
          * c 2 4 + r*r*r * c 2 8 + r*r*r*r * c 4 8 = 0)
    (z12 : c 1 2 = 0)
    (z48 : c 4 8 = 0)
    (d137 : c 3 5 + c 3 7 = 0)
    (d258 : c 1 7 + c 3 7 + c 7 9 = 0)
    (d179 : r * c 3 5 + r * c 3 7 + (-1) * c 3 9 + r * c 5 9 + r * c 7 9 = 0)
    (z39 : c 3 9 = 0)
    (d235 : c 1 6 + c 1 7 + c 3 7 + c 7 9 = 0)
    (d260 : (-1) * c 1 5 + (-1) * c 3 5 + (-1) * c 5 9 = 0)
    (d180 : c 1 3 + r * c 1 6 + r * c 1 7 + c 1 9 + r * c 3 7 + r * c 7 9 = 0)
    (d148 : (-1) * c 0 9 + (-1) * c 1 3 + (-1) * c 1 9 + r * c 2 4 + r * c 3 5 + (-1) * c 3 9 = 0)
    (d15 : (-1) * c 0 9 + (-1) * c 3 9 + r * c 4 9 + (-r) * c 6 9 = 0)
    (z69 : c 6 9 = 0)
    (d134 : (-1) * c 3 9 + (-1) * c 4 9 + (-r) * c 6 9 + (-1) * c 8 9 = 0)
    (d49 : c 0 1 + r * c 2 4 = 0)
    (d12 : c 0 1 + (-r) * c 1 3 + (-r*r) * c 1 6 + r * c 3 4 = 0)
    (d77 : (-1) * c 1 4 + (-1) * c 1 5 + (-1) * c 1 6 + (-1) * c 2 4 = 0)
    (e106 : c 3 4 + r * c 3 6 + c 3 8 + c 3 9 + r * c 4 6 + c 4 8 + c 4 9 + r * c 6 8 + r * c 6 9 +
          c 8 9 = 0)
    (z46 : c 4 6 = 0)
    (z68 : c 6 8 = 0)
    (e26 : (-r) * c 0 3 + (-r) * c 0 4 + (-r*r) * c 0 6 + r*r * c 3 4 + r*r*r * c 3 6 + r*r*r * c 4
          6 = 0)
    (z04 : c 0 4 = 0)
    (z06 : c 0 6 = 0)
    (e54 : c 0 2 + (-r) * c 0 4 + (-r) * c 2 4 = 0)
    (e70 : c 1 2 + (-r) * c 1 5 + (-r) * c 1 6 + (-r) * c 2 5 + (-r) * c 2 6 + r*r * c 5 6 = 0)
    (z56 : c 5 6 = 0)
    (d1 : (-1) * c 0 1 + (-1) * c 0 2 + (-1) * c 0 9 + (-1) * c 1 3 + (r - 1) * c 1 4 + (r - 1) * c
          1 5 + (-1) * c 1 6 + (-1) * c 1 7 + (-1) * c 1 8 + (-1) * c 1 9 + (-1) * c 2 3 + (r - 1) *
          c 2 4 + (r - 1) * c 2 5 + (-1) * c 2 6 + (-1) * c 2 7 + (-1) * c 2 8 + (-1) * c 2 9 + (-1)
          * c 3 4 + (r - 1) * c 3 5 + (-1) * c 3 7 + (-1) * c 3 8 + (-1) * c 3 9 + (r - 1) * c 4 9 +
          (r - 1) * c 5 9 + (-1) * c 6 9 + (-1) * c 7 9 + (-1) * c 8 9 = 0)
    (z29 : c 2 9 = 0)
    :
    (c 2 3 = 0) ∧ (c 1 7 = 0) ∧ (c 3 7 = 0) ∧ (c 3 5 = 0) ∧ (c 7 9 = 0) ∧ (c 5 9 = 0) ∧ (c 1 6 = 0)
          ∧ (c 1 5 = 0) ∧ (c 2 4 = 0) ∧ (c 1 3 = 0) ∧ (c 1 9 = 0) ∧ (c 0 9 = 0) ∧ (c 4 9 = 0) ∧ (c 8
          9 = 0) ∧ (c 2 8 = 0) ∧ (c 0 1 = 0) ∧ (c 3 4 = 0) ∧ (c 1 4 = 0) ∧ (c 3 8 = 0) ∧ (c 0 3 = 0)
          ∧ (c 0 2 = 0) ∧ (c 1 8 = 0) ∧ (c 2 5 = 0) ∧ (c 2 7 = 0) := by
  have z23 : c 2 3 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination (-1) * e34 + (-r*r) * z26 + r*r*r * z36)
  have d264 : (-1) * c 2 4 + (-1) * c 3 5 = 0 := cancel_pow h0 1 2 (by norm_num) (by linear_combination r*r * d147 + 1 * e5 + (-r*r*r) * z36)
  have d278 : c 1 7 + c 3 7 = 0 := cancel_pow h0 1 3 (by norm_num) (by linear_combination 1 * e27 + (-1) * e5 + (-r*r*r*r) * z67)
  have d311 : c 1 7 = 0 := cancel_pow h0 1 4 (by norm_num) (by linear_combination (-1) * e57 + 1 * e7 + r*r*r*r * z47 + r*r*r*r * z78)
  have d312 : (-1) * c 2 4 + (-1) * c 2 8 = 0 := cancel_pow h0 1 4 (by norm_num) (by linear_combination (-r) * e65 + (r - 1) * e7 + (-r*r*r*r + r*r*r) * z12 + r*r*r*r * z48)
  have z17 : c 1 7 = 0 := by linear_combination 1 * d311
  have z37 : c 3 7 = 0 := by linear_combination 1 * d278 + (-1) * z17
  have z35 : c 3 5 = 0 := by linear_combination 1 * d137 + (-1) * z37
  have z79 : c 7 9 = 0 := by linear_combination 1 * d258 + (-1) * z17 + (-1) * z37
  have z59 : c 5 9 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination 1 * d179 + (-r) * z79 + 1 * z39 + (-r) * z37 + (-r) * z35)
  have z16 : c 1 6 = 0 := by linear_combination 1 * d235 + (-1) * z79 + (-1) * z17 + (-1) * z37
  have z15 : c 1 5 = 0 := by linear_combination (-1) * d260 + (-1) * z59 + (-1) * z35
  have z24 : c 2 4 = 0 := by linear_combination (-1) * d264 + (-1) * z35
  have z13 : c 1 3 = 0 := by linear_combination (-1) * d147 + (-1) * z24 + (-r) * z16 + (-1) * z35
  have z19 : c 1 9 = 0 := by linear_combination 1 * d180 + (-r) * z37 + (-r) * z79 + (-r) * z17 + (-r) * z16 + (-1) * z13
  have z09 : c 0 9 = 0 := by linear_combination (-1) * d148 + (-1) * z13 + r * z24 + (-1) * z39 + (-1) * z19 + r * z35
  have z49 : c 4 9 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination 1 * d15 + 1 * z39 + r * z69 + 1 * z09)
  have z89 : c 8 9 = 0 := by linear_combination (-1) * d134 + (-1) * z39 + (-1) * z49 + (-r) * z69
  have z28 : c 2 8 = 0 := by linear_combination (-1) * d312 + (-1) * z24
  have z01 : c 0 1 = 0 := by linear_combination 1 * d49 + (-r) * z24
  have z34 : c 3 4 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination 1 * d12 + (-1) * z01 + r*r * z16 + r * z13)
  have z14 : c 1 4 = 0 := by linear_combination (-1) * d77 + (-1) * z24 + (-1) * z15 + (-1) * z16
  have z38 : c 3 8 = 0 := by linear_combination 1 * e106 + (-1) * z34 + (-r) * z36 + (-1) * z39 + (-r) * z46 + (-1) * z48 + (-1) * z49 + (-r) * z68 + (-r) * z69 + (-1) * z89
  have z03 : c 0 3 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination (-1) * e26 + (-r) * z04 + (-r*r) * z06 + r*r * z34 + r*r*r * z36 + r*r*r * z46)
  have z02 : c 0 2 = 0 := by linear_combination 1 * e54 + r * z04 + r * z24
  have z18 : c 1 8 = 0 := cancel_pow h0 1 4 (by norm_num) (by linear_combination (-1) * e57 + (-r*r*r*r) * z14 + (-r*r*r*r) * z17 + r*r*r*r * z47 + r*r*r*r * z48 + r*r*r*r * z78)
  have z25 : c 2 5 = 0 := cancel_pow h0 1 1 (by norm_num) (by linear_combination (-1) * e70 + 1 * z12 + (-r) * z15 + (-r) * z16 + (-r) * z26 + r*r * z56)
  have z27 : c 2 7 = 0 := by linear_combination (-1) * d1 + (-1) * z01 + (r - 1) * z24 + (-1) * z34 + (r - 1) * z15 + (r - 1) * z49 + (-1) * z37 + (-1) * z18 + (-1) * z79 + (-1) * z02 + (-1) * z89 + (-1) * z16 + (r - 1) * z25 + (-1) * z13 + (-1) * z19 + (r - 1) * z35 + (-1) * z28 + (-1) * z38 + (-1) * z09 + (r - 1) * z14 + (-1) * z23 + (-1) * z29 + (-1) * z17 + (-1) * z26 + (-1) * z39 + (r - 1) * z59 + (-1) * z69
  exact ⟨z23, z17, z37, z35, z79, z59, z16, z15, z24, z13, z19, z09, z49, z89, z28, z01, z34, z14,
        z38, z03, z02, z18, z25, z27⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- Certificate in degree two (generated). -/
theorem quad_core3 {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (r : A) (h0 : r ≠ 0)
    (c : Fin 10 → Fin 10 → A)
    (e0 : r*r*r * c 3 6 = 0)
    (e18 : c 4 8 = 0)
    (e20 : r*r * c 4 5 = 0)
    (e21 : r*r * c 1 2 = 0)
    (e23 : r*r * c 6 7 = 0)
    (e28 : r*r*r*r * c 7 8 = 0)
    (e108 : r*r * c 6 7 + r*r * c 6 8 + r*r * c 7 8 = 0)
    (e35 : (-r*r) * c 0 7 = 0)
    (e4 : (-r) * c 0 4 = 0)
    (e44 : (r*r*r + r*r) * c 4 5 + (r*r*r*r + r*r*r) * c 4 8 + r*r*r * c 5 8 = 0)
    (e6 : (-r*r*r*r) * c 4 7 = 0)
    (e62 : (-r + 1) * c 0 4 + c 0 8 + (-r + 1) * c 4 8 = 0)
    (e64 : (-r*r*r + r*r) * c 4 5 + (-r*r*r*r + r*r*r) * c 4 7 + r*r*r * c 5 7 = 0)
    (e14 : c 5 6 + c 5 7 + c 6 7 = 0)
    (e24 : r*r * c 4 5 + r*r * c 4 6 + r*r * c 4 7 + r*r * c 4 8 + r*r * c 5 6 + r*r * c 5 7 + r*r *
          c 5 8 + r*r * c 6 7 + r*r * c 6 8 + r*r * c 7 8 = 0)
    (e95 : r * c 0 6 + r * c 0 7 + r*r * c 6 7 = 0)
    (e58 : (-r) * c 0 4 + c 0 5 + c 0 6 + c 0 7 + (-r) * c 4 5 + (-r) * c 4 6 + (-r) * c 4 7 + c 5 6
          + c 5 7 + c 6 7 = 0)
    (e100 : c 0 1 + c 0 2 + c 0 3 + (-r + 1) * c 0 4 + (-r + 1) * c 0 5 + c 0 6 + c 0 7 + c 0 8 + c
          0 9 + c 1 2 + c 1 3 + (-r + 1) * c 1 4 + (-r + 1) * c 1 5 + c 1 6 + c 1 7 + c 1 8 + c 1 9
          + c 2 3 + (-r + 1) * c 2 4 + (-r + 1) * c 2 5 + c 2 6 + c 2 7 + c 2 8 + c 2 9 + (-r + 1) *
          c 3 4 + (-r + 1) * c 3 5 + c 3 6 + c 3 7 + c 3 8 + c 3 9 + (r*r - 2*r + 1) * c 4 5 + (-r +
          1) * c 4 6 + (-r + 1) * c 4 7 + (-r + 1) * c 4 8 + (-r + 1) * c 4 9 + (-r + 1) * c 5 6 +
          (-r + 1) * c 5 7 + (-r + 1) * c 5 8 + (-r + 1) * c 5 9 + c 6 7 + c 6 8 + c 6 9 + c 7 8 + c
          7 9 + c 8 9 = 0)
    (e26 : (-r) * c 0 3 + (-r) * c 0 4 + (-r*r) * c 0 6 + r*r * c 3 4 + r*r*r * c 3 6 + r*r*r * c 4
          6 = 0)
    (e55 : (-r) * c 0 1 + (-r) * c 0 3 + (-r*r) * c 0 6 + r*r * c 1 3 + r*r*r * c 1 6 + r*r*r * c 3
          6 = 0)
    (e66 : c 0 3 + (-r) * c 0 4 + r * c 0 6 + c 0 9 + (-r) * c 3 4 + r * c 3 6 + c 3 9 + (-r*r) * c
          4 6 + (-r) * c 4 9 + r * c 6 9 = 0)
    (e91 : c 0 1 + c 0 3 + c 0 9 + c 1 3 + c 1 9 + c 3 9 = 0)
    (e84 : r*r * c 0 1 + r*r * c 0 2 + r*r * c 1 2 = 0)
    (e54 : c 0 2 + (-r) * c 0 4 + (-r) * c 2 4 = 0)
    (e50 : c 0 1 + (-r) * c 0 4 + (-r) * c 0 5 + (-r) * c 0 6 + (-r) * c 1 4 + (-r) * c 1 5 + (-r) *
          c 1 6 + r*r * c 4 5 + r*r * c 4 6 + r*r * c 5 6 = 0)
    (e45 : (r*r*r + r*r) * c 1 2 + (r*r*r*r + r*r*r) * c 1 3 + (r*r*r*r + r*r*r) * c 1 9 + r*r*r * c
          2 3 + r*r*r * c 2 9 + r*r*r*r * c 3 9 = 0)
    (e34 : (-r) * c 2 3 + (-r*r) * c 2 6 + r*r*r * c 3 6 = 0)
    (e94 : c 2 3 + r * c 2 6 + c 2 9 + r * c 3 6 + c 3 9 + r * c 6 9 = 0)
    (e106 : c 3 4 + r * c 3 6 + c 3 8 + c 3 9 + r * c 4 6 + c 4 8 + c 4 9 + r * c 6 8 + r * c 6 9 +
          c 8 9 = 0)
    (e42 : (-r) * c 3 4 + r*r*r * c 3 6 + (-r) * c 3 8 + (-r*r) * c 4 6 + c 4 8 + (-r*r) * c 6 8 =
          0)
    (e29 : r*r*r*r * c 3 4 + r*r*r*r * c 3 8 + r*r*r*r * c 3 9 + r*r*r*r * c 4 8 + r*r*r*r * c 4 9 +
          r*r*r*r * c 8 9 = 0)
    (e96 : (-r*r) * c 3 4 + (-r*r) * c 3 5 + (r*r*r - r*r) * c 3 6 + (-r*r) * c 3 7 + (-r*r) * c 3 8
          + r*r * c 4 5 + (-r*r*r + r*r) * c 4 6 + r*r * c 4 7 + r*r * c 4 8 + (-r*r*r + r*r) * c 5
          6 + r*r * c 5 7 + r*r * c 5 8 + (-r*r*r + r*r) * c 6 7 + (-r*r*r + r*r) * c 6 8 + r*r * c
          7 8 = 0)
    (e92 : r*r * c 3 4 + r*r * c 3 5 + r*r*r * c 3 6 + r*r * c 4 5 + r*r*r * c 4 6 + r*r*r * c 5 6 =
          0)
    (e22 : r * c 3 6 + c 3 9 + r * c 6 9 = 0)
    (e102 : c 3 5 + (r + 1) * c 3 6 + c 3 7 + c 3 9 + (r + 1) * c 5 6 + c 5 7 + c 5 9 + (r + 1) * c
          6 7 + (r + 1) * c 6 9 + c 7 9 = 0)
    (e107 : c 1 3 + r * c 1 6 + r * c 1 7 + c 1 9 + r * c 3 6 + r * c 3 7 + c 3 9 + r*r * c 6 7 + r
          * c 6 9 + r * c 7 9 = 0)
    (e19 : c 1 3 + c 1 9 + c 3 9 = 0)
    (e37 : r*r*r*r * c 1 3 + r*r*r*r * c 1 7 + r*r*r*r * c 1 9 + r*r*r*r * c 3 7 + r*r*r*r * c 3 9 +
          r*r*r*r * c 7 9 = 0)
    (e82 : c 1 3 + (-r) * c 1 5 + c 1 9 + (-r) * c 3 5 + c 3 9 + (-r) * c 5 9 = 0)
    (e5 : r*r * c 1 3 + r*r*r * c 1 6 + r*r*r * c 3 6 = 0)
    (e27 : r*r * c 1 3 + r*r*r * c 1 6 + r*r*r * c 1 7 + r*r*r * c 3 6 + r*r*r * c 3 7 + r*r*r*r * c
          6 7 = 0)
    (e57 : (-r*r*r*r) * c 1 4 + (-r*r*r*r) * c 1 7 + (-r*r*r*r) * c 1 8 + r*r*r*r * c 4 7 + r*r*r*r
          * c 4 8 + r*r*r*r * c 7 8 = 0)
    (e7 : (-r*r*r*r) * c 1 4 + (-r*r*r*r) * c 1 8 + r*r*r*r * c 4 8 = 0)
    (e65 : (-r*r*r + r*r) * c 1 2 + (-r*r*r*r + r*r*r) * c 1 4 + (-r*r*r*r + r*r*r) * c 1 8 + r*r*r
          * c 2 4 + r*r*r * c 2 8 + r*r*r*r * c 4 8 = 0)
    (e70 : c 1 2 + (-r) * c 1 5 + (-r) * c 1 6 + (-r) * c 2 5 + (-r) * c 2 6 + r*r * c 5 6 = 0)
    :
    c 0 1 = 0 ∧ c 0 2 = 0 ∧ c 0 3 = 0 ∧ c 0 4 = 0 ∧ c 0 5 = 0 ∧ c 0 6 = 0 ∧ c 0 7 = 0 ∧ c 0 8 = 0 ∧
          c 0 9 = 0 ∧ c 1 2 = 0 ∧ c 1 3 = 0 ∧ c 1 4 = 0 ∧ c 1 5 = 0 ∧ c 1 6 = 0 ∧ c 1 7 = 0 ∧ c 1 8
          = 0 ∧ c 1 9 = 0 ∧ c 2 3 = 0 ∧ c 2 4 = 0 ∧ c 2 5 = 0 ∧ c 2 6 = 0 ∧ c 2 7 = 0 ∧ c 2 8 = 0 ∧
          c 2 9 = 0 ∧ c 3 4 = 0 ∧ c 3 5 = 0 ∧ c 3 6 = 0 ∧ c 3 7 = 0 ∧ c 3 8 = 0 ∧ c 3 9 = 0 ∧ c 4 5
          = 0 ∧ c 4 6 = 0 ∧ c 4 7 = 0 ∧ c 4 8 = 0 ∧ c 4 9 = 0 ∧ c 5 6 = 0 ∧ c 5 7 = 0 ∧ c 5 8 = 0 ∧
          c 5 9 = 0 ∧ c 6 7 = 0 ∧ c 6 8 = 0 ∧ c 6 9 = 0 ∧ c 7 8 = 0 ∧ c 7 9 = 0 ∧ c 8 9 = 0 := by
  obtain ⟨z36, z48, z45, z12, z67, z78, z68, z07, z04, z58, z47, z08, z57, z56, z46, z06, z05, d1,
        d12, d15, d49, d77, d134, d137, d147, d148, d179, d180, z29, z39, z69, d235, d258, d260,
        z26⟩ := quad_core3_0 r h0 c e0 e18 e20 e21 e23 e28 e108 e35 e4 e44 e6 e62 e64 e14 e24 e95
        e58 e100 e26 e55 e66 e91 e84 e54 e50 e45 e34 e94 e106 e42 e29 e96 e92 e22 e102 e107 e19 e37
        e82
  obtain ⟨z23, z17, z37, z35, z79, z59, z16, z15, z24, z13, z19, z09, z49, z89, z28, z01, z34, z14,
        z38, z03, z02, z18, z25, z27⟩ := quad_core3_1 r h0 c e34 z26 z36 d147 e5 e27 z67 e57 e7 z47
        z78 e65 z12 z48 d137 d258 d179 z39 d235 d260 d180 d148 d15 z69 d134 d49 d12 d77 e106 z46 z68
        e26 z04 z06 e54 e70 z56 d1 z29
  exact ⟨z01, z02, z03, z04, z05, z06, z07, z08, z09, z12, z13, z14, z15, z16, z17, z18, z19, z23,
        z24, z25, z26, z27, z28, z29, z34, z35, z36, z37, z38, z39, z45, z46, z47, z48, z49, z56,
        z57, z58, z59, z67, z68, z69, z78, z79, z89⟩

set_option maxHeartbeats 1000000 in
theorem quad_eq_zero_of_aeval_m3Sub {ρ κ : K} [CharZero K] (hρ : ρ ≠ 0) {c : Fin 10 → Fin 10 → K}
    (hSI : SemiInv ρ κ (quad c)) (h3 : aeval (m3Sub ρ) (quad c) = 0) : quad c = 0 := by
  have hp0_0 : eval ![0, 0, 0, -ρ, 0, 0, -ρ*ρ, 0, 0, 0] (quad c) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    rwa [show m3Vec ρ ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0] = ![0, 0, 0, -ρ, 0, 0, -ρ*ρ, 0, 0, 0] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp1_0 : eval ![1, 0, 0, 0, -ρ, 0, 0, 0, 0, 0] (quad c) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
    rwa [show m3Vec ρ ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0] = ![1, 0, 0, 0, -ρ, 0, 0, 0, 0, 0] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp1_1 : eval ![0, -ρ, 0, -ρ, 0, 0, -ρ*ρ, 0, 0, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp1_0
    rwa [show mVec ρ ![1, 0, 0, 0, -ρ, 0, 0, 0, 0, 0] = ![0, -ρ, 0, -ρ, 0, 0, -ρ*ρ, 0, 0, 0] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp1_2 : eval ![0, 0, 0, 0, ρ*ρ, 0, 0, -ρ*ρ, 0, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp1_1
    rwa [show mVec ρ ![0, -ρ, 0, -ρ, 0, 0, -ρ*ρ, 0, 0, 0] = ![0, 0, 0, 0, ρ*ρ, 0, 0, -ρ*ρ, 0, 0]
          from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp1_3 : eval ![0, ρ*ρ, 0, 0, -ρ*ρ, 0, 0, 0, -ρ*ρ, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp1_2
    rwa [show mVec ρ ![0, 0, 0, 0, ρ*ρ, 0, 0, -ρ*ρ, 0, 0] = ![0, ρ*ρ, 0, 0, -ρ*ρ, 0, 0, 0, -ρ*ρ, 0]
          from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp6_0 : eval ![0, 0, 0, 0, 0, 1, 1, 1, 0, 0] (quad c) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
    rwa [show m3Vec ρ ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0] = ![0, 0, 0, 0, 0, 1, 1, 1, 0, 0] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp7_0 : eval ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0] (quad c) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
    rwa [show m3Vec ρ ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0] = ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp7_1 : eval ![0, 1, 0, 1, 0, 0, 0, 0, 0, 1] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp7_0
    rwa [show mVec ρ ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0] = ![0, 1, 0, 1, 0, 0, 0, 0, 0, 1] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp7_2 : eval ![0, 0, 0, 0, -ρ, -ρ, 0, 0, 0, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp7_1
    rwa [show mVec ρ ![0, 1, 0, 1, 0, 0, 0, 0, 0, 1] = ![0, 0, 0, 0, -ρ, -ρ, 0, 0, 0, 0] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp7_3 : eval ![0, -ρ, -ρ, 0, 0, 0, 0, 0, 0, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp7_2
    rwa [show mVec ρ ![0, 0, 0, 0, -ρ, -ρ, 0, 0, 0, 0] = ![0, -ρ, -ρ, 0, 0, 0, 0, 0, 0, 0] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp9_0 : eval ![0, 0, 0, 1, 0, 0, ρ, 0, 0, 1] (quad c) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    rwa [show m3Vec ρ ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1] = ![0, 0, 0, 1, 0, 0, ρ, 0, 0, 1] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp9_1 : eval ![0, 0, 0, 0, 0, 0, ρ, ρ, 0, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp9_0
    rwa [show mVec ρ ![0, 0, 0, 1, 0, 0, ρ, 0, 0, 1] = ![0, 0, 0, 0, 0, 0, ρ, ρ, 0, 0] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp9_2 : eval ![0, 0, 0, 0, ρ, ρ, ρ, ρ, ρ, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp9_1
    rwa [show mVec ρ ![0, 0, 0, 0, 0, 0, ρ, ρ, 0, 0] = ![0, 0, 0, 0, ρ, ρ, ρ, ρ, ρ, 0] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp10_0 : eval ![1, 0, 0, -ρ, -ρ, 0, -ρ*ρ, 0, 0, 0] (quad c) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
    rwa [show m3Vec ρ ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0] = ![1, 0, 0, -ρ, -ρ, 0, -ρ*ρ, 0, 0, 0] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp10_1 : eval ![0, -ρ, 0, -ρ, 0, 0, -ρ*ρ, -ρ*ρ, 0, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp10_0
    rwa [show mVec ρ ![1, 0, 0, -ρ, -ρ, 0, -ρ*ρ, 0, 0, 0] = ![0, -ρ, 0, -ρ, 0, 0, -ρ*ρ, -ρ*ρ, 0, 0]
          from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp10_2 : eval ![0, 0, 0, 0, 0, 0, 0, -ρ*ρ, -ρ*ρ, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp10_1
    rwa [show mVec ρ ![0, -ρ, 0, -ρ, 0, 0, -ρ*ρ, -ρ*ρ, 0, 0] = ![0, 0, 0, 0, 0, 0, 0, -ρ*ρ, -ρ*ρ, 0]
          from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp10_3 : eval ![0, 0, 0, -ρ*ρ, -ρ*ρ, 0, 0, 0, -ρ*ρ, -ρ*ρ] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp10_2
    rwa [show mVec ρ ![0, 0, 0, 0, 0, 0, 0, -ρ*ρ, -ρ*ρ, 0] = ![0, 0, 0, -ρ*ρ, -ρ*ρ, 0, 0, 0, -ρ*ρ,
          -ρ*ρ] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp14_0 : eval ![0, 0, 1, -ρ, 0, 0, -ρ*ρ, 0, 0, 0] (quad c) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0]
    rwa [show m3Vec ρ ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0] = ![0, 0, 1, -ρ, 0, 0, -ρ*ρ, 0, 0, 0] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp14_1 : eval ![1, 0, 0, 0, 0, 0, 0, -ρ*ρ, 0, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp14_0
    rwa [show mVec ρ ![0, 0, 1, -ρ, 0, 0, -ρ*ρ, 0, 0, 0] = ![1, 0, 0, 0, 0, 0, 0, -ρ*ρ, 0, 0] from
          by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp14_2 : eval ![0, 0, 0, -ρ, -ρ*ρ, 0, -ρ*ρ, 0, -ρ*ρ, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp14_1
    rwa [show mVec ρ ![1, 0, 0, 0, 0, 0, 0, -ρ*ρ, 0, 0] = ![0, 0, 0, -ρ, -ρ*ρ, 0, -ρ*ρ, 0, -ρ*ρ, 0]
          from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp14_3 : eval ![0, -ρ*ρ, 0, -ρ*ρ, 0, 0, 0, -ρ*ρ, 0, -ρ*ρ] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp14_2
    rwa [show mVec ρ ![0, 0, 0, -ρ, -ρ*ρ, 0, -ρ*ρ, 0, -ρ*ρ, 0] = ![0, -ρ*ρ, 0, -ρ*ρ, 0, 0, 0, -ρ*ρ,
          0, -ρ*ρ] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp16_0 : eval ![0, 0, 0, -ρ, 1, 0, -ρ*ρ, 0, 1, 0] (quad c) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![1, 0, 0, 0, 0, 0, 0, 1, 0, 0]
    rwa [show m3Vec ρ ![1, 0, 0, 0, 0, 0, 0, 1, 0, 0] = ![0, 0, 0, -ρ, 1, 0, -ρ*ρ, 0, 1, 0] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp16_1 : eval ![0, 1, 0, 1, 0, 0, 0, -ρ*ρ, 0, 1] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp16_0
    rwa [show mVec ρ ![0, 0, 0, -ρ, 1, 0, -ρ*ρ, 0, 1, 0] = ![0, 1, 0, 1, 0, 0, 0, -ρ*ρ, 0, 1] from
          by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp16_2 : eval ![0, 0, 0, 0, -ρ*ρ - ρ, -ρ, 0, 0, -ρ*ρ, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp16_1
    rwa [show mVec ρ ![0, 1, 0, 1, 0, 0, 0, -ρ*ρ, 0, 1] = ![0, 0, 0, 0, -ρ*ρ - ρ, -ρ, 0, 0, -ρ*ρ, 0]
          from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp16_3 : eval ![0, -ρ*ρ - ρ, -ρ, -ρ*ρ, 0, 0, 0, 0, 0, -ρ*ρ] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp16_2
    rwa [show mVec ρ ![0, 0, 0, 0, -ρ*ρ - ρ, -ρ, 0, 0, -ρ*ρ, 0] = ![0, -ρ*ρ - ρ, -ρ, -ρ*ρ, 0, 0, 0,
          0, 0, -ρ*ρ] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp20_0 : eval ![1, 1, 0, 0, -ρ, -ρ, -ρ, 0, 0, 0] (quad c) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0]
    rwa [show m3Vec ρ ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0] = ![1, 1, 0, 0, -ρ, -ρ, -ρ, 0, 0, 0] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp22_0 : eval ![1, 0, 1, 0, -ρ, 0, 0, 0, 0, 0] (quad c) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![0, 1, 0, 0, 0, 1, 0, 0, 0, 0]
    rwa [show m3Vec ρ ![0, 1, 0, 0, 0, 1, 0, 0, 0, 0] = ![1, 0, 1, 0, -ρ, 0, 0, 0, 0, 0] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp22_1 : eval ![1, -ρ, 0, -ρ, 0, 0, -ρ*ρ, 0, 0, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp22_0
    rwa [show mVec ρ ![1, 0, 1, 0, -ρ, 0, 0, 0, 0, 0] = ![1, -ρ, 0, -ρ, 0, 0, -ρ*ρ, 0, 0, 0] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp22_2 : eval ![0, 0, 0, -ρ, ρ*ρ, 0, -ρ*ρ, -ρ*ρ, 0, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp22_1
    rwa [show mVec ρ ![1, -ρ, 0, -ρ, 0, 0, -ρ*ρ, 0, 0, 0] = ![0, 0, 0, -ρ, ρ*ρ, 0, -ρ*ρ, -ρ*ρ, 0, 0]
          from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp22_3 : eval ![0, ρ*ρ, 0, 0, -ρ*ρ, 0, 0, -ρ*ρ, -ρ*ρ, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp22_2
    rwa [show mVec ρ ![0, 0, 0, -ρ, ρ*ρ, 0, -ρ*ρ, -ρ*ρ, 0, 0] = ![0, ρ*ρ, 0, 0, -ρ*ρ, 0, 0, -ρ*ρ,
          -ρ*ρ, 0] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp23_0 : eval ![1, 0, 0, 0, -ρ, 1, 1, 1, 0, 0] (quad c) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![0, 1, 0, 0, 0, 0, 1, 0, 0, 0]
    rwa [show m3Vec ρ ![0, 1, 0, 0, 0, 0, 1, 0, 0, 0] = ![1, 0, 0, 0, -ρ, 1, 1, 1, 0, 0] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp24_0 : eval ![1, 0, 0, 0, -ρ + 1, 0, 0, 0, 1, 0] (quad c) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![0, 1, 0, 0, 0, 0, 0, 1, 0, 0]
    rwa [show m3Vec ρ ![0, 1, 0, 0, 0, 0, 0, 1, 0, 0] = ![1, 0, 0, 0, -ρ + 1, 0, 0, 0, 1, 0] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp24_1 : eval ![0, -ρ + 1, 0, -ρ + 1, 0, 0, -ρ*ρ, 0, 0, 1] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp24_0
    rwa [show mVec ρ ![1, 0, 0, 0, -ρ + 1, 0, 0, 0, 1, 0] = ![0, -ρ + 1, 0, -ρ + 1, 0, 0, -ρ*ρ, 0,
          0, 1] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp24_2 : eval ![0, 0, 0, 0, ρ*ρ - ρ, -ρ, 0, -ρ*ρ, 0, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp24_1
    rwa [show mVec ρ ![0, -ρ + 1, 0, -ρ + 1, 0, 0, -ρ*ρ, 0, 0, 1] = ![0, 0, 0, 0, ρ*ρ - ρ, -ρ, 0,
          -ρ*ρ, 0, 0] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp24_3 : eval ![0, ρ*ρ - ρ, -ρ, 0, -ρ*ρ, 0, 0, 0, -ρ*ρ, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp24_2
    rwa [show mVec ρ ![0, 0, 0, 0, ρ*ρ - ρ, -ρ, 0, -ρ*ρ, 0, 0] = ![0, ρ*ρ - ρ, -ρ, 0, -ρ*ρ, 0, 0, 0,
          -ρ*ρ, 0] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp26_0 : eval ![1, 0, 0, 1, -ρ, 0, ρ, 0, 0, 1] (quad c) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
    rwa [show m3Vec ρ ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1] = ![1, 0, 0, 1, -ρ, 0, ρ, 0, 0, 1] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp35_0 : eval ![0, 1, 1, 0, 0, -ρ, -ρ, 0, 0, 0] (quad c) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![0, 0, 0, 1, 0, 1, 0, 0, 0, 0]
    rwa [show m3Vec ρ ![0, 0, 0, 1, 0, 1, 0, 0, 0, 0] = ![0, 1, 1, 0, 0, -ρ, -ρ, 0, 0, 0] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp39_0 : eval ![0, 1, 0, 1, 0, -ρ, 0, 0, 0, 1] (quad c) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1]
    rwa [show m3Vec ρ ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1] = ![0, 1, 0, 1, 0, -ρ, 0, 0, 0, 1] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp39_1 : eval ![0, 0, -ρ, 0, -ρ, -ρ, 0, 0, 0, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp39_0
    rwa [show mVec ρ ![0, 1, 0, 1, 0, -ρ, 0, 0, 0, 1] = ![0, 0, -ρ, 0, -ρ, -ρ, 0, 0, 0, 0] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp39_2 : eval ![-ρ, -ρ, -ρ, 0, 0, 0, 0, 0, 0, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp39_1
    rwa [show mVec ρ ![0, 0, -ρ, 0, -ρ, -ρ, 0, 0, 0, 0] = ![-ρ, -ρ, -ρ, 0, 0, 0, 0, 0, 0, 0] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp46_0 : eval ![0, 0, 1, 0, 1, 0, 0, 0, 1, 0] (quad c) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0]
    rwa [show m3Vec ρ ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0] = ![0, 0, 1, 0, 1, 0, 0, 0, 1, 0] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp46_1 : eval ![1, 1, 0, 1, 0, 0, 0, 0, 0, 1] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp46_0
    rwa [show mVec ρ ![0, 0, 1, 0, 1, 0, 0, 0, 1, 0] = ![1, 1, 0, 1, 0, 0, 0, 0, 0, 1] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp46_2 : eval ![0, 0, 0, -ρ, -ρ, -ρ, -ρ*ρ, 0, 0, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp46_1
    rwa [show mVec ρ ![1, 1, 0, 1, 0, 0, 0, 0, 0, 1] = ![0, 0, 0, -ρ, -ρ, -ρ, -ρ*ρ, 0, 0, 0] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp48_0 : eval ![0, 0, 1, 1, 0, 0, ρ, 0, 0, 1] (quad c) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![0, 0, 0, 0, 0, 1, 0, 0, 0, 1]
    rwa [show m3Vec ρ ![0, 0, 0, 0, 0, 1, 0, 0, 0, 1] = ![0, 0, 1, 1, 0, 0, ρ, 0, 0, 1] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp48_1 : eval ![1, 0, 0, 0, 0, 0, ρ, ρ, 0, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp48_0
    rwa [show mVec ρ ![0, 0, 1, 1, 0, 0, ρ, 0, 0, 1] = ![1, 0, 0, 0, 0, 0, ρ, ρ, 0, 0] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp48_2 : eval ![0, 0, 0, -ρ, ρ, ρ, -ρ*ρ + ρ, ρ, ρ, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp48_1
    rwa [show mVec ρ ![1, 0, 0, 0, 0, 0, ρ, ρ, 0, 0] = ![0, 0, 0, -ρ, ρ, ρ, -ρ*ρ + ρ, ρ, ρ, 0] from
          by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp49_0 : eval ![0, 0, 0, 0, 1, 1, 1, 1, 1, 0] (quad c) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0]
    rwa [show m3Vec ρ ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0] = ![0, 0, 0, 0, 1, 1, 1, 1, 1, 0] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp49_1 : eval ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp49_0
    rwa [show mVec ρ ![0, 0, 0, 0, 1, 1, 1, 1, 1, 0] = ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp49_2 : eval ![1, 1, 1, 1, -ρ + 1, -ρ + 1, 1, 1, 1, 1] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp49_1
    rwa [show mVec ρ ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1] = ![1, 1, 1, 1, -ρ + 1, -ρ + 1, 1, 1, 1, 1]
          from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp51_0 : eval ![0, 0, 0, 1, 0, 1, ρ + 1, 1, 0, 1] (quad c) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1]
    rwa [show m3Vec ρ ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1] = ![0, 0, 0, 1, 0, 1, ρ + 1, 1, 0, 1] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp53_0 : eval ![0, 0, 0, 1, 1, 0, ρ, 0, 1, 1] (quad c) = 0 := by
    have h := eval_m3Vec_eq_zero h3 ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1]
    rwa [show m3Vec ρ ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1] = ![0, 0, 0, 1, 1, 0, ρ, 0, 1, 1] from by
      funext i; fin_cases i <;> (simp [m3Vec]; try ring)] at h
  have hp53_1 : eval ![0, 1, 0, 1, 0, 0, ρ, ρ, 0, 1] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp53_0
    rwa [show mVec ρ ![0, 0, 0, 1, 1, 0, ρ, 0, 1, 1] = ![0, 1, 0, 1, 0, 0, ρ, ρ, 0, 1] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have hp53_2 : eval ![0, 0, 0, 0, 0, 0, ρ, ρ, ρ, 0] (quad c) = 0 := by
    have h := eval_mVec_eq_zero hSI hp53_1
    rwa [show mVec ρ ![0, 1, 0, 1, 0, 0, ρ, ρ, 0, 1] = ![0, 0, 0, 0, 0, 0, ρ, ρ, ρ, 0] from by
      funext i; fin_cases i <;> (simp [mVec]; try ring)] at h
  have e0 : ρ*ρ*ρ * c 3 6 = 0 := by erow_tac hp0_0
  have e18 : c 4 8 = 0 := by erow_tac hp7_0
  have e20 : ρ*ρ * c 4 5 = 0 := by erow_tac hp7_2
  have e21 : ρ*ρ * c 1 2 = 0 := by erow_tac hp7_3
  have e23 : ρ*ρ * c 6 7 = 0 := by erow_tac hp9_1
  have e28 : ρ*ρ*ρ*ρ * c 7 8 = 0 := by erow_tac hp10_2
  have e108 : ρ*ρ * c 6 7 + ρ*ρ * c 6 8 + ρ*ρ * c 7 8 = 0 := by erow_tac hp53_2
  have e35 : (-ρ*ρ) * c 0 7 = 0 := by erow_tac hp14_1
  have e4 : (-ρ) * c 0 4 = 0 := by erow_tac hp1_0
  have e44 : (ρ*ρ*ρ + ρ*ρ) * c 4 5 + (ρ*ρ*ρ*ρ + ρ*ρ*ρ) * c 4 8 + ρ*ρ*ρ * c 5 8 = 0 := by erow_tac
        hp16_2
  have e6 : (-ρ*ρ*ρ*ρ) * c 4 7 = 0 := by erow_tac hp1_2
  have e62 : (-ρ + 1) * c 0 4 + c 0 8 + (-ρ + 1) * c 4 8 = 0 := by erow_tac hp24_0
  have e64 : (-ρ*ρ*ρ + ρ*ρ) * c 4 5 + (-ρ*ρ*ρ*ρ + ρ*ρ*ρ) * c 4 7 + ρ*ρ*ρ * c 5 7 = 0 := by erow_tac
        hp24_2
  have e14 : c 5 6 + c 5 7 + c 6 7 = 0 := by erow_tac hp6_0
  have e24 : ρ*ρ * c 4 5 + ρ*ρ * c 4 6 + ρ*ρ * c 4 7 + ρ*ρ * c 4 8 + ρ*ρ * c 5 6 + ρ*ρ * c 5 7 + ρ*ρ
        * c 5 8 + ρ*ρ * c 6 7 + ρ*ρ * c 6 8 + ρ*ρ * c 7 8 = 0 := by erow_tac hp9_2
  have e95 : ρ * c 0 6 + ρ * c 0 7 + ρ*ρ * c 6 7 = 0 := by erow_tac hp48_1
  have e58 : (-ρ) * c 0 4 + c 0 5 + c 0 6 + c 0 7 + (-ρ) * c 4 5 + (-ρ) * c 4 6 + (-ρ) * c 4 7 + c 5
        6 + c 5 7 + c 6 7 = 0 := by erow_tac hp23_0
  have e100 : c 0 1 + c 0 2 + c 0 3 + (-ρ + 1) * c 0 4 + (-ρ + 1) * c 0 5 + c 0 6 + c 0 7 + c 0 8 +
        c 0 9 + c 1 2 + c 1 3 + (-ρ + 1) * c 1 4 + (-ρ + 1) * c 1 5 + c 1 6 + c 1 7 + c 1 8 + c 1 9
        + c 2 3 + (-ρ + 1) * c 2 4 + (-ρ + 1) * c 2 5 + c 2 6 + c 2 7 + c 2 8 + c 2 9 + (-ρ + 1) * c
        3 4 + (-ρ + 1) * c 3 5 + c 3 6 + c 3 7 + c 3 8 + c 3 9 + (ρ*ρ - 2*ρ + 1) * c 4 5 + (-ρ + 1)
        * c 4 6 + (-ρ + 1) * c 4 7 + (-ρ + 1) * c 4 8 + (-ρ + 1) * c 4 9 + (-ρ + 1) * c 5 6 + (-ρ +
        1) * c 5 7 + (-ρ + 1) * c 5 8 + (-ρ + 1) * c 5 9 + c 6 7 + c 6 8 + c 6 9 + c 7 8 + c 7 9 + c
        8 9 = 0 := by erow_tac hp49_2
  have e26 : (-ρ) * c 0 3 + (-ρ) * c 0 4 + (-ρ*ρ) * c 0 6 + ρ*ρ * c 3 4 + ρ*ρ*ρ * c 3 6 + ρ*ρ*ρ * c
        4 6 = 0 := by erow_tac hp10_0
  have e55 : (-ρ) * c 0 1 + (-ρ) * c 0 3 + (-ρ*ρ) * c 0 6 + ρ*ρ * c 1 3 + ρ*ρ*ρ * c 1 6 + ρ*ρ*ρ * c
        3 6 = 0 := by erow_tac hp22_1
  have e66 : c 0 3 + (-ρ) * c 0 4 + ρ * c 0 6 + c 0 9 + (-ρ) * c 3 4 + ρ * c 3 6 + c 3 9 + (-ρ*ρ) *
        c 4 6 + (-ρ) * c 4 9 + ρ * c 6 9 = 0 := by erow_tac hp26_0
  have e91 : c 0 1 + c 0 3 + c 0 9 + c 1 3 + c 1 9 + c 3 9 = 0 := by erow_tac hp46_1
  have e84 : ρ*ρ * c 0 1 + ρ*ρ * c 0 2 + ρ*ρ * c 1 2 = 0 := by erow_tac hp39_2
  have e54 : c 0 2 + (-ρ) * c 0 4 + (-ρ) * c 2 4 = 0 := by erow_tac hp22_0
  have e50 : c 0 1 + (-ρ) * c 0 4 + (-ρ) * c 0 5 + (-ρ) * c 0 6 + (-ρ) * c 1 4 + (-ρ) * c 1 5 + (-ρ)
        * c 1 6 + ρ*ρ * c 4 5 + ρ*ρ * c 4 6 + ρ*ρ * c 5 6 = 0 := by erow_tac hp20_0
  have e45 : (ρ*ρ*ρ + ρ*ρ) * c 1 2 + (ρ*ρ*ρ*ρ + ρ*ρ*ρ) * c 1 3 + (ρ*ρ*ρ*ρ + ρ*ρ*ρ) * c 1 9 + ρ*ρ*ρ *
        c 2 3 + ρ*ρ*ρ * c 2 9 + ρ*ρ*ρ*ρ * c 3 9 = 0 := by erow_tac hp16_3
  have e34 : (-ρ) * c 2 3 + (-ρ*ρ) * c 2 6 + ρ*ρ*ρ * c 3 6 = 0 := by erow_tac hp14_0
  have e94 : c 2 3 + ρ * c 2 6 + c 2 9 + ρ * c 3 6 + c 3 9 + ρ * c 6 9 = 0 := by erow_tac hp48_0
  have e106 : c 3 4 + ρ * c 3 6 + c 3 8 + c 3 9 + ρ * c 4 6 + c 4 8 + c 4 9 + ρ * c 6 8 + ρ * c 6 9
        + c 8 9 = 0 := by erow_tac hp53_0
  have e42 : (-ρ) * c 3 4 + ρ*ρ*ρ * c 3 6 + (-ρ) * c 3 8 + (-ρ*ρ) * c 4 6 + c 4 8 + (-ρ*ρ) * c 6 8 =
        0 := by erow_tac hp16_0
  have e29 : ρ*ρ*ρ*ρ * c 3 4 + ρ*ρ*ρ*ρ * c 3 8 + ρ*ρ*ρ*ρ * c 3 9 + ρ*ρ*ρ*ρ * c 4 8 + ρ*ρ*ρ*ρ * c 4 9
        + ρ*ρ*ρ*ρ * c 8 9 = 0 := by erow_tac hp10_3
  have e96 : (-ρ*ρ) * c 3 4 + (-ρ*ρ) * c 3 5 + (ρ*ρ*ρ - ρ*ρ) * c 3 6 + (-ρ*ρ) * c 3 7 + (-ρ*ρ) * c 3
        8 + ρ*ρ * c 4 5 + (-ρ*ρ*ρ + ρ*ρ) * c 4 6 + ρ*ρ * c 4 7 + ρ*ρ * c 4 8 + (-ρ*ρ*ρ + ρ*ρ) * c 5
        6 + ρ*ρ * c 5 7 + ρ*ρ * c 5 8 + (-ρ*ρ*ρ + ρ*ρ) * c 6 7 + (-ρ*ρ*ρ + ρ*ρ) * c 6 8 + ρ*ρ * c 7
        8 = 0 := by erow_tac hp48_2
  have e92 : ρ*ρ * c 3 4 + ρ*ρ * c 3 5 + ρ*ρ*ρ * c 3 6 + ρ*ρ * c 4 5 + ρ*ρ*ρ * c 4 6 + ρ*ρ*ρ * c 5 6
        = 0 := by erow_tac hp46_2
  have e22 : ρ * c 3 6 + c 3 9 + ρ * c 6 9 = 0 := by erow_tac hp9_0
  have e102 : c 3 5 + (ρ + 1) * c 3 6 + c 3 7 + c 3 9 + (ρ + 1) * c 5 6 + c 5 7 + c 5 9 + (ρ + 1) *
        c 6 7 + (ρ + 1) * c 6 9 + c 7 9 = 0 := by erow_tac hp51_0
  have e107 : c 1 3 + ρ * c 1 6 + ρ * c 1 7 + c 1 9 + ρ * c 3 6 + ρ * c 3 7 + c 3 9 + ρ*ρ * c 6 7 +
        ρ * c 6 9 + ρ * c 7 9 = 0 := by erow_tac hp53_1
  have e19 : c 1 3 + c 1 9 + c 3 9 = 0 := by erow_tac hp7_1
  have e37 : ρ*ρ*ρ*ρ * c 1 3 + ρ*ρ*ρ*ρ * c 1 7 + ρ*ρ*ρ*ρ * c 1 9 + ρ*ρ*ρ*ρ * c 3 7 + ρ*ρ*ρ*ρ * c 3 9
        + ρ*ρ*ρ*ρ * c 7 9 = 0 := by erow_tac hp14_3
  have e82 : c 1 3 + (-ρ) * c 1 5 + c 1 9 + (-ρ) * c 3 5 + c 3 9 + (-ρ) * c 5 9 = 0 := by erow_tac
        hp39_0
  have e5 : ρ*ρ * c 1 3 + ρ*ρ*ρ * c 1 6 + ρ*ρ*ρ * c 3 6 = 0 := by erow_tac hp1_1
  have e27 : ρ*ρ * c 1 3 + ρ*ρ*ρ * c 1 6 + ρ*ρ*ρ * c 1 7 + ρ*ρ*ρ * c 3 6 + ρ*ρ*ρ * c 3 7 + ρ*ρ*ρ*ρ *
        c 6 7 = 0 := by erow_tac hp10_1
  have e57 : (-ρ*ρ*ρ*ρ) * c 1 4 + (-ρ*ρ*ρ*ρ) * c 1 7 + (-ρ*ρ*ρ*ρ) * c 1 8 + ρ*ρ*ρ*ρ * c 4 7 +
        ρ*ρ*ρ*ρ * c 4 8 + ρ*ρ*ρ*ρ * c 7 8 = 0 := by erow_tac hp22_3
  have e7 : (-ρ*ρ*ρ*ρ) * c 1 4 + (-ρ*ρ*ρ*ρ) * c 1 8 + ρ*ρ*ρ*ρ * c 4 8 = 0 := by erow_tac hp1_3
  have e65 : (-ρ*ρ*ρ + ρ*ρ) * c 1 2 + (-ρ*ρ*ρ*ρ + ρ*ρ*ρ) * c 1 4 + (-ρ*ρ*ρ*ρ + ρ*ρ*ρ) * c 1 8 +
        ρ*ρ*ρ * c 2 4 + ρ*ρ*ρ * c 2 8 + ρ*ρ*ρ*ρ * c 4 8 = 0 := by erow_tac hp24_3
  have e70 : c 1 2 + (-ρ) * c 1 5 + (-ρ) * c 1 6 + (-ρ) * c 2 5 + (-ρ) * c 2 6 + ρ*ρ * c 5 6 = 0 :=
        by erow_tac hp35_0
  obtain ⟨z01, z02, z03, z04, z05, z06, z07, z08, z09, z12, z13, z14, z15, z16, z17, z18, z19, z23,
        z24, z25, z26, z27, z28, z29, z34, z35, z36, z37, z38, z39, z45, z46, z47, z48, z49, z56,
        z57, z58, z59, z67, z68, z69, z78, z79, z89⟩ := quad_core3 ρ hρ c e0 e18 e20 e21 e23 e28
        e108 e35 e4 e44 e6 e62 e64 e14 e24 e95 e58 e100 e26 e55 e66 e91 e84 e54 e50 e45 e34 e94 e106
        e42 e29 e96 e92 e22 e102 e107 e19 e37 e82 e5 e27 e57 e7 e65 e70
  simp only [quad, z01, z02, z03, z04, z05, z06, z07, z08, z09, z12, z13, z14, z15, z16, z17, z18,
        z19, z23, z24, z25, z26, z27, z28, z29, z34, z35, z36, z37, z38, z39, z45, z46, z47, z48,
        z49, z56, z57, z58, z59, z67, z68, z69, z78, z79, z89, C_0, zero_mul, add_zero]


/-- Degrees `0`, `1`, `2`, every `ρ ≠ 0`. -/
theorem eq_zero_of_aeval_m3Sub_low [CharZero K] {ρ κ : K} (hρ : ρ ≠ 0)
    {P : MvPolynomial (Fin 10) K} {n : ℕ} (hn : n ≤ 2) (hhom : P.IsHomogeneous n) (hMA : IsMA P)
    (hSI : SemiInv ρ κ P) (h3 : aeval (m3Sub ρ) P = 0) : P = 0 := by
  interval_cases n
  · obtain ⟨c, rfl⟩ := exists_eq_C_of_isHomogeneous_zero hhom
    rwa [aeval_C] at h3
  · obtain ⟨a, rfl⟩ : ∃ a, P = lin a := ⟨_, eq_lin_of_isHomogeneous hhom⟩
    exact lin_eq_zero_of_aeval_m3Sub hρ hSI h3
  · obtain ⟨c, rfl⟩ := eq_quad_of_isHomogeneous hhom hMA
    exact quad_eq_zero_of_aeval_m3Sub hρ hSI h3

/-! ### The fixed vector `p*` and degree `≥ 3` at `ρ = 1` -/

/-- The vector `p* = P_i (1, …, 1)`, fixed by `M` and by `M₃`. -/
def pstar (ρ : K) : Fin 10 → K := ![1, 1, 1, 1, 1, 1, ρ + 1, ρ + 1, ρ + 1, ρ + 1]

theorem mVec_pstar (ρ : K) : mVec ρ (pstar ρ) = pstar ρ := by
  funext i; fin_cases i <;> simp [mVec, pstar] <;> ring

theorem m3Vec_pstar (ρ : K) : m3Vec ρ (pstar ρ) = pstar ρ := by
  funext i; fin_cases i <;> simp [m3Vec, pstar] <;> ring

theorem dd_m3Sub (ρ : K) (p : Fin 10 → K) (i : Fin 10) :
    dd p (m3Sub ρ i) = C (m3Vec ρ p i) := by
  fin_cases i <;>
    simp [m3Sub, m3Vec, dd_X, Derivation.leibniz, map_sub, map_add, map_mul, map_pow]

theorem dd_aeval_m3Sub (ρ : K) (p : Fin 10 → K) (f : MvPolynomial (Fin 10) K) :
    dd p (aeval (m3Sub ρ) f) = aeval (m3Sub ρ) (dd (m3Vec ρ p) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f i hf =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, dd_m3Sub, hf, dd_X, map_add]
    simp

theorem semiInv_dd_pstar {ρ κ : K} {P : MvPolynomial (Fin 10) K} (hP : SemiInv ρ κ P) :
    SemiInv ρ κ (dd (pstar ρ) P) := by
  unfold SemiInv at *
  have h := dd_aeval_mSub ρ (pstar ρ) P
  rw [mVec_pstar, hP, dd_C_mul] at h
  exact h.symm

theorem aeval_m3Sub_dd_pstar {ρ : K} {P : MvPolynomial (Fin 10) K}
    (h3 : aeval (m3Sub ρ) P = 0) : aeval (m3Sub ρ) (dd (pstar ρ) P) = 0 := by
  have h := dd_aeval_m3Sub ρ (pstar ρ) P
  rw [m3Vec_pstar, h3, map_zero] at h
  exact h.symm

theorem degreeOf_pderiv_le_fin10 (i j : Fin 10) (p : MvPolynomial (Fin 10) K) :
    degreeOf j (pderiv i p) ≤ degreeOf j p := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  have hc := coeff_pderiv (i := i) p m
  have hm' : m + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff] at hm ⊢
    intro h0
    rw [hc, h0, zero_mul] at hm
    exact hm rfl
  calc m j ≤ (m + Finsupp.single i 1 : Fin 10 →₀ ℕ) j := by simp
    _ ≤ degreeOf j p := monomial_le_degreeOf j hm'

theorem isMA_dd {P : MvPolynomial (Fin 10) K} (hP : IsMA P) (p : Fin 10 → K) : IsMA (dd p P) := by
  intro j
  rw [dd_apply]
  refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun a _ ↦ ?_)
  exact (degreeOf_C_mul_le _ j _).trans ((degreeOf_pderiv_le_fin10 a j P).trans (hP j))

theorem isHomogeneous_dd {P : MvPolynomial (Fin 10) K} {n : ℕ} (hP : P.IsHomogeneous n)
    (p : Fin 10 → K) : (dd p P).IsHomogeneous (n - 1) := by
  rw [dd_apply]
  refine IsHomogeneous.sum _ _ _ fun a _ ↦ ?_
  have := (isHomogeneous_C (Fin 10) (p a)).mul (hP.pderiv (i := a))
  simpa using this

theorem pderiv_pderiv_dd (p : Fin 10 → K) (b c : Fin 10) (P : MvPolynomial (Fin 10) K) :
    pderiv b (pderiv c (dd p P)) = ∑ a, C (p a) * pderiv b (pderiv c (pderiv a P)) := by
  simp [dd_apply, map_sum]

theorem prow_aux {P : MvPolynomial (Fin 10) K} {p : Fin 10 → K} (hD : dd p P = 0) (b c : Fin 10) :
    ∑ a, C (p a) * pderiv b (pderiv c (pderiv a P)) = 0 := by
  rw [← pderiv_pderiv_dd, hD, map_zero, map_zero]

/-- From `∂_{p*} P = 0`, the row `Σ_a p*_a T3(a, b, c) = 0` in sorted third derivatives. -/
macro "prow_tac " hP:term:max hD:term:max b:num c:num : tactic => `(tactic| (
  have h1 := prow_aux $hD $b $c
  simp only [sum10, pstar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_one,
    one_mul, map_add] at h1
  simp (disch := decide) only [pderiv_swap, pderiv_pderiv_self $hP, pderiv_pderiv_self' $hP,
    map_zero, mul_zero, add_zero, zero_add] at h1
  unfold T3
  linear_combination h1))

/-- A multiaffine homogeneous polynomial of degree `≥ 3` whose sorted third derivatives vanish is
zero. -/
theorem eq_zero_of_T3 [CharZero K] {P : MvPolynomial (Fin 10) K} {d : ℕ} (hd : 3 ≤ d)
    (hhom : P.IsHomogeneous d) (hMA : IsMA P)
    (hs : ∀ a b c : Fin 10, a < b → b < c → T3 P a b c = 0) : P = 0 := by
  have hT := T3_all hMA hs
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

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem cubic_core_one_0 {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (r : A) (hr : r = 1)
    (t : Fin 10 → Fin 10 → Fin 10 → A)
    (e1_0 : E1_0 r t)
    (e1_1 : E1_1 r t)
    (e1_2 : E1_2 r t)
    (e1_4 : E1_4 r t)
    (e1_5 : E1_5 r t)
    (e1_7 : E1_7 r t)
    (e1_8 : E1_8 r t)
    (e1_9 : E1_9 r t)
    (e13_0 : E13_0 r t)
    (e13_1 : E13_1 r t)
    (e13_2 : E13_2 r t)
    (e13_7 : E13_7 r t)
    (e13_8 : E13_8 r t)
    (e13_9 : E13_9 r t)
    (e14_5 : E14_5 r t)
    (e14_2 : E14_2 r t)
    (e18_4 : E18_4 r t)
    (e20_5 : E20_5 r t)
    (e23_3 : E23_3 r t)
    (e27_8 : E27_8 r t)
    (e3_0 : E3_0 r t)
    (e3_1 : E3_1 r t)
    (e3_2 : E3_2 r t)
    (e3_3 : E3_3 r t)
    (e3_5 : E3_5 r t)
    (e3_6 : E3_6 r t)
    (e3_7 : E3_7 r t)
    (e3_9 : E3_9 r t)
    (e31_1 : E31_1 r t)
    (e31_2 : E31_2 r t)
    (e31_3 : E31_3 r t)
    (e31_6 : E31_6 r t)
    (e31_9 : E31_9 r t)
    (e32_7 : E32_7 r t)
    (e34_0 : E34_0 r t)
    (e34_2 : E34_2 r t)
    (e34_4 : E34_4 r t)
    (e34_5 : E34_5 r t)
    (e34_7 : E34_7 r t)
    (e34_8 : E34_8 r t)
    :
    (t 0 3 6 = 0) ∧ (t 1 3 6 = 0) ∧ (t 2 3 6 = 0) ∧ (t 3 4 6 = 0) ∧ (t 3 5 6 = 0) ∧ (t 3 6 7 = 0) ∧
          (t 3 6 8 = 0) ∧ (t 3 6 9 = 0) ∧ (t 0 5 6 = 0) ∧ (t 1 5 6 = 0) ∧ (t 2 5 6 = 0) ∧ (t 5 6 7 =
          0) ∧ (t 5 6 8 = 0) ∧ (t 5 6 9 = 0) ∧ (t 2 5 7 = 0) ∧ (t 2 6 7 = 0) ∧ (t 0 4 9 = 0) ∧ (t 4
          5 6 = 0) ∧ (t 3 5 7 = 0) ∧ (t 0 8 9 = 0) ∧ (t 0 4 8 = 0) ∧ (t 1 4 8 = 0) ∧ (t 2 4 8 = 0) ∧
          (t 3 4 8 = 0) ∧ (t 4 5 8 = 0) ∧ (t 4 6 8 = 0) ∧ (t 4 7 8 = 0) ∧ (t 4 8 9 = 0) ∧ (t 1 4 7 =
          0) ∧ (t 2 4 7 = 0) ∧ (t 3 4 7 = 0) ∧ (t 4 6 7 = 0) ∧ (t 4 7 9 = 0) ∧ (t 1 7 8 = 0) ∧ (t 0
          3 9 = 0) ∧ (t 2 3 9 = 0) ∧ (t 3 4 9 = 0) ∧ (t 3 5 9 = 0) ∧ (t 3 7 9 = 0) ∧ (t 3 8 9 = 0)
          := by
  subst hr
  unfold E1_0 at e1_0
  unfold E1_1 at e1_1
  unfold E1_2 at e1_2
  unfold E1_4 at e1_4
  unfold E1_5 at e1_5
  unfold E1_7 at e1_7
  unfold E1_8 at e1_8
  unfold E1_9 at e1_9
  unfold E13_0 at e13_0
  unfold E13_1 at e13_1
  unfold E13_2 at e13_2
  unfold E13_7 at e13_7
  unfold E13_8 at e13_8
  unfold E13_9 at e13_9
  unfold E14_5 at e14_5
  unfold E14_2 at e14_2
  unfold E18_4 at e18_4
  unfold E20_5 at e20_5
  unfold E23_3 at e23_3
  unfold E27_8 at e27_8
  unfold E3_0 at e3_0
  unfold E3_1 at e3_1
  unfold E3_2 at e3_2
  unfold E3_3 at e3_3
  unfold E3_5 at e3_5
  unfold E3_6 at e3_6
  unfold E3_7 at e3_7
  unfold E3_9 at e3_9
  unfold E31_1 at e31_1
  unfold E31_2 at e31_2
  unfold E31_3 at e31_3
  unfold E31_6 at e31_6
  unfold E31_9 at e31_9
  unfold E32_7 at e32_7
  unfold E34_0 at e34_0
  unfold E34_2 at e34_2
  unfold E34_4 at e34_4
  unfold E34_5 at e34_5
  unfold E34_7 at e34_7
  unfold E34_8 at e34_8
  have z036 : t 0 3 6 = 0 := by linear_combination 1 * e1_0
  have z136 : t 1 3 6 = 0 := by linear_combination 1 * e1_1
  have z236 : t 2 3 6 = 0 := by linear_combination 1 * e1_2
  have z346 : t 3 4 6 = 0 := by linear_combination 1 * e1_4
  have z356 : t 3 5 6 = 0 := by linear_combination 1 * e1_5
  have z367 : t 3 6 7 = 0 := by linear_combination 1 * e1_7
  have z368 : t 3 6 8 = 0 := by linear_combination 1 * e1_8
  have z369 : t 3 6 9 = 0 := by linear_combination 1 * e1_9
  have z056 : t 0 5 6 = 0 := by linear_combination 1 * e13_0
  have z156 : t 1 5 6 = 0 := by linear_combination 1 * e13_1
  have z256 : t 2 5 6 = 0 := by linear_combination 1 * e13_2
  have z567 : t 5 6 7 = 0 := by linear_combination 1 * e13_7
  have z568 : t 5 6 8 = 0 := by linear_combination 1 * e13_8
  have z569 : t 5 6 9 = 0 := by linear_combination 1 * e13_9
  have z257 : t 2 5 7 = 0 := by linear_combination 1 * e14_5 + (-1) * z256 + (-1) * z567
  have z267 : t 2 6 7 = 0 := by linear_combination 1 * e14_2 + (-1) * z256 + (-1) * z257
  have z049 : t 0 4 9 = 0 := by linear_combination 1 * e18_4
  have z456 : t 4 5 6 = 0 := by linear_combination 1 * e20_5
  have z357 : t 3 5 7 = 0 := by linear_combination 1 * e23_3 + (-1) * z356 + (-1) * z367
  have z089 : t 0 8 9 = 0 := by linear_combination 1 * e27_8
  have z048 : t 0 4 8 = 0 := by linear_combination 1 * e3_0
  have z148 : t 1 4 8 = 0 := by linear_combination 1 * e3_1
  have z248 : t 2 4 8 = 0 := by linear_combination 1 * e3_2
  have z348 : t 3 4 8 = 0 := by linear_combination 1 * e3_3
  have z458 : t 4 5 8 = 0 := by linear_combination 1 * e3_5
  have z468 : t 4 6 8 = 0 := by linear_combination 1 * e3_6
  have z478 : t 4 7 8 = 0 := by linear_combination 1 * e3_7
  have z489 : t 4 8 9 = 0 := by linear_combination 1 * e3_9
  have z147 : t 1 4 7 = 0 := by linear_combination (-1) * e31_1
  have z247 : t 2 4 7 = 0 := by linear_combination (-1) * e31_2
  have z347 : t 3 4 7 = 0 := by linear_combination (-1) * e31_3
  have z467 : t 4 6 7 = 0 := by linear_combination (-1) * e31_6
  have z479 : t 4 7 9 = 0 := by linear_combination (-1) * e31_9
  have z178 : t 1 7 8 = 0 := by linear_combination (-1) * e32_7 + (-1) * z147 + 1 * z478
  have z039 : t 0 3 9 = 0 := by linear_combination 1 * e34_0
  have z239 : t 2 3 9 = 0 := by linear_combination 1 * e34_2
  have z349 : t 3 4 9 = 0 := by linear_combination 1 * e34_4
  have z359 : t 3 5 9 = 0 := by linear_combination 1 * e34_5
  have z379 : t 3 7 9 = 0 := by linear_combination 1 * e34_7
  have z389 : t 3 8 9 = 0 := by linear_combination 1 * e34_8
  exact ⟨z036, z136, z236, z346, z356, z367, z368, z369, z056, z156, z256, z567, z568, z569, z257,
        z267, z049, z456, z357, z089, z048, z148, z248, z348, z458, z468, z478, z489, z147, z247,
        z347, z467, z479, z178, z039, z239, z349, z359, z379, z389⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem cubic_core_one_1 {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (r : A) (hr : r = 1)
    (t : Fin 10 → Fin 10 → Fin 10 → A)
    (e27_3 : E27_3 r t)
    (z039 : t 0 3 9 = 0)
    (z389 : t 3 8 9 = 0)
    (e4_1 : E4_1 r t)
    (e4_6 : E4_6 r t)
    (z136 : t 1 3 6 = 0)
    (z369 : t 3 6 9 = 0)
    (e5_0 : E5_0 r t)
    (e5_1 : E5_1 r t)
    (e32_5 : E32_5 r t)
    (z458 : t 4 5 8 = 0)
    (e5_2 : E5_2 r t)
    (e5_3 : E5_3 r t)
    (e5_7 : E5_7 r t)
    (e14_4 : E14_4 r t)
    (z247 : t 2 4 7 = 0)
    (z456 : t 4 5 6 = 0)
    (z467 : t 4 6 7 = 0)
    (e5_9 : E5_9 r t)
    (e6_0 : E6_0 r t)
    (e6_3 : E6_3 r t)
    (e6_4 : E6_4 r t)
    (e6_5 : E6_5 r t)
    (e6_6 : E6_6 r t)
    (e6_7 : E6_7 r t)
    (e6_8 : E6_8 r t)
    (e6_9 : E6_9 r t)
    (e7_1 : E7_1 r t)
    (e32_0 : E32_0 r t)
    (z048 : t 0 4 8 = 0)
    (e7_2 : E7_2 r t)
    (e7_3 : E7_3 r t)
    (e7_6 : E7_6 r t)
    (e7_7 : E7_7 r t)
    (e18_7 : E18_7 r t)
    (z479 : t 4 7 9 = 0)
    (e8_5 : E8_5 r t)
    (z156 : t 1 5 6 = 0)
    (z356 : t 3 5 6 = 0)
    (e4_5 : E4_5 r t)
    (z359 : t 3 5 9 = 0)
    (p1_9 : t 0 1 9 + t 1 2 9 + t 1 3 9 + t 1 4 9 + t 1 5 9 + 2 * t 1 6 9 + 2 * t 1 7 9 + 2 * t 1 8
          9 = 0)
    (e4_7 : E4_7 r t)
    (z379 : t 3 7 9 = 0)
    (e24_9 : E24_9 r t)
    (e17_4 : E17_4 r t)
    (z569 : t 5 6 9 = 0)
    (z049 : t 0 4 9 = 0)
    (z148 : t 1 4 8 = 0)
    (z248 : t 2 4 8 = 0)
    (p4_9 : t 0 4 9 + t 1 4 9 + t 2 4 9 + t 3 4 9 + t 4 5 9 + 2 * t 4 6 9 + 2 * t 4 7 9 + 2 * t 4 8
          9 = 0)
    (z349 : t 3 4 9 = 0)
    (z489 : t 4 8 9 = 0)
    (e18_6 : E18_6 r t)
    (p4_6 : t 0 4 6 + t 1 4 6 + t 2 4 6 + t 3 4 6 + t 4 5 6 + 2 * t 4 6 7 + 2 * t 4 6 8 + 2 * t 4 6
          9 = 0)
    (z346 : t 3 4 6 = 0)
    (z468 : t 4 6 8 = 0)
    (e8_4 : E8_4 r t)
    (e4_4 : E4_4 r t)
    (e25_4 : E25_4 r t)
    (z147 : t 1 4 7 = 0)
    (z347 : t 3 4 7 = 0)
    (z348 : t 3 4 8 = 0)
    (z478 : t 4 7 8 = 0)
    (e32_9 : E32_9 r t)
    (e17_1 : E17_1 r t)
    :
    (t 0 3 8 = 0) ∧ (t 1 3 9 = 0) ∧ (t 1 6 9 = 0) ∧ (t 0 4 5 = 0) ∧ (t 1 4 5 = 0) ∧ (t 1 5 8 = 0) ∧
          (t 2 4 5 = 0) ∧ (t 3 4 5 = 0) ∧ (t 4 5 7 = 0) ∧ (t 2 4 6 = 0) ∧ (t 4 5 9 = 0) ∧ (t 0 1 2 =
          0) ∧ (t 1 2 3 = 0) ∧ (t 1 2 4 = 0) ∧ (t 1 2 5 = 0) ∧ (t 1 2 6 = 0) ∧ (t 1 2 7 = 0) ∧ (t 1
          2 8 = 0) ∧ (t 1 2 9 = 0) ∧ (t 0 1 4 = 0) ∧ (t 0 1 8 = 0) ∧ (t 0 2 4 = 0) ∧ (t 0 3 4 = 0) ∧
          (t 0 4 6 = 0) ∧ (t 0 4 7 = 0) ∧ (t 0 7 9 = 0) ∧ (t 1 3 5 = 0) ∧ (t 1 5 9 = 0) ∧ (t 0 1 9 +
          (-2) * t 1 3 7 + t 1 4 9 + 2 * t 1 8 9 = 0) ∧ ((-1) * t 1 4 9 + t 2 5 9 + t 2 6 9 + t 2 7
          9 + t 2 8 9 + t 4 6 9 + t 5 7 9 + t 5 8 9 + t 6 7 9 + t 6 8 9 + t 7 8 9 = 0) ∧ (t 4 6 9 =
          0) ∧ (t 0 6 9 = 0) ∧ (t 1 4 6 = 0) ∧ (t 1 3 4 = 0) ∧ (t 1 4 9 = 0) ∧ (t 2 4 9 = 0) ∧ (t 2
          3 4 = 0) ∧ (t 1 8 9 = 0) ∧ (t 0 1 9 = 0) := by
  subst hr
  unfold E27_3 at e27_3
  unfold E4_1 at e4_1
  unfold E4_6 at e4_6
  unfold E5_0 at e5_0
  unfold E5_1 at e5_1
  unfold E32_5 at e32_5
  unfold E5_2 at e5_2
  unfold E5_3 at e5_3
  unfold E5_7 at e5_7
  unfold E14_4 at e14_4
  unfold E5_9 at e5_9
  unfold E6_0 at e6_0
  unfold E6_3 at e6_3
  unfold E6_4 at e6_4
  unfold E6_5 at e6_5
  unfold E6_6 at e6_6
  unfold E6_7 at e6_7
  unfold E6_8 at e6_8
  unfold E6_9 at e6_9
  unfold E7_1 at e7_1
  unfold E32_0 at e32_0
  unfold E7_2 at e7_2
  unfold E7_3 at e7_3
  unfold E7_6 at e7_6
  unfold E7_7 at e7_7
  unfold E18_7 at e18_7
  unfold E8_5 at e8_5
  unfold E4_5 at e4_5
  unfold E4_7 at e4_7
  unfold E24_9 at e24_9
  unfold E17_4 at e17_4
  unfold E18_6 at e18_6
  unfold E8_4 at e8_4
  unfold E4_4 at e4_4
  unfold E25_4 at e25_4
  unfold E32_9 at e32_9
  unfold E17_1 at e17_1
  have z038 : t 0 3 8 = 0 := by linear_combination 1 * e27_3 + (-1) * z039 + (-1) * z389
  have z139 : t 1 3 9 = 0 := by linear_combination 1 * e4_1
  have z169 : t 1 6 9 = 0 := by linear_combination 1 * e4_6 + (-1) * z136 + (-1) * z369
  have z045 : t 0 4 5 = 0 := by linear_combination 1 * e5_0
  have z145 : t 1 4 5 = 0 := by linear_combination 1 * e5_1
  have z158 : t 1 5 8 = 0 := by linear_combination (-1) * e32_5 + (-1) * z145 + 1 * z458
  have z245 : t 2 4 5 = 0 := by linear_combination 1 * e5_2
  have z345 : t 3 4 5 = 0 := by linear_combination 1 * e5_3
  have z457 : t 4 5 7 = 0 := by linear_combination 1 * e5_7
  have z246 : t 2 4 6 = 0 := by linear_combination 1 * e14_4 + (-1) * z245 + (-1) * z247 + (-1) * z456 + (-1) * z457 + (-1) * z467
  have z459 : t 4 5 9 = 0 := by linear_combination 1 * e5_9
  have z012 : t 0 1 2 = 0 := by linear_combination 1 * e6_0
  have z123 : t 1 2 3 = 0 := by linear_combination 1 * e6_3
  have z124 : t 1 2 4 = 0 := by linear_combination 1 * e6_4
  have z125 : t 1 2 5 = 0 := by linear_combination 1 * e6_5
  have z126 : t 1 2 6 = 0 := by linear_combination 1 * e6_6
  have z127 : t 1 2 7 = 0 := by linear_combination 1 * e6_7
  have z128 : t 1 2 8 = 0 := by linear_combination 1 * e6_8
  have z129 : t 1 2 9 = 0 := by linear_combination 1 * e6_9
  have z014 : t 0 1 4 = 0 := by linear_combination (-1) * e7_1
  have z018 : t 0 1 8 = 0 := by linear_combination (-1) * e32_0 + (-1) * z014 + 1 * z048
  have z024 : t 0 2 4 = 0 := by linear_combination (-1) * e7_2
  have z034 : t 0 3 4 = 0 := by linear_combination (-1) * e7_3
  have z046 : t 0 4 6 = 0 := by linear_combination (-1) * e7_6
  have z047 : t 0 4 7 = 0 := by linear_combination (-1) * e7_7
  have z079 : t 0 7 9 = 0 := by linear_combination 1 * e18_7 + 1 * z047 + 1 * z479
  have z135 : t 1 3 5 = 0 := by linear_combination 1 * e8_5 + (-1) * z156 + (-1) * z356
  have z159 : t 1 5 9 = 0 := by linear_combination 1 * e4_5 + (-1) * z135 + (-1) * z359
  have d3 : t 0 1 9 + (-2) * t 1 3 7 + t 1 4 9 + 2 * t 1 8 9 = 0 := by linear_combination 1 * p1_9 + (-2) * e4_7 + (-1) * z129 + (-1) * z139 + (-1) * z159 + (-2) * z169 + 2 * z379
  have d5 : (-1) * t 1 4 9 + t 2 5 9 + t 2 6 9 + t 2 7 9 + t 2 8 9 + t 4 6 9 + t 5 7 9 + t 5 8 9 + t 6 7 9 + t 6 8 9 + t 7 8 9 = 0 := by linear_combination 1 * e24_9 + (-1) * e17_4 + (-1) * z459 + (-1) * z479 + (-1) * z569 + 1 * z014 + 1 * z024 + 1 * z048 + 1 * z049 + 1 * z124 + 1 * z148 + 1 * z248
  have d9 : t 4 6 9 = 0 := cancel_nat 2 (by norm_num) (by linear_combination 1 * p4_9 + (-1) * e17_4 + (-1) * z349 + (-1) * z459 + (-2) * z479 + (-1) * z489 + 1 * z014 + 1 * z024 + 1 * z048 + 1 * z124 + 1 * z148 + 1 * z248)
  have z469 : t 4 6 9 = 0 := by linear_combination 1 * d9
  have z069 : t 0 6 9 = 0 := by linear_combination 1 * e18_6 + 1 * z046 + 1 * z469
  have z146 : t 1 4 6 = 0 := by linear_combination 1 * p4_6 + (-1) * z046 + (-1) * z246 + (-1) * z346 + (-1) * z456 + (-2) * z467 + (-2) * z468 + (-2) * z469
  have z134 : t 1 3 4 = 0 := by linear_combination 1 * e8_4 + (-1) * z146 + (-1) * z346
  have z149 : t 1 4 9 = 0 := by linear_combination 1 * e4_4 + (-1) * z134 + (-1) * z349
  have z249 : t 2 4 9 = 0 := by linear_combination 1 * e17_4 + (-1) * z014 + (-1) * z024 + (-1) * z048 + (-1) * z049 + (-1) * z124 + (-1) * z148 + (-1) * z149 + (-1) * z248 + (-1) * z489
  have z234 : t 2 3 4 = 0 := by linear_combination 1 * e25_4 + (-1) * z014 + (-1) * z024 + (-1) * z034 + (-1) * z045 + (-1) * z046 + (-1) * z047 + (-1) * z048 + (-1) * z049 + (-1) * z124 + (-1) * z134 + (-1) * z145 + (-1) * z146 + (-1) * z147 + (-1) * z148 + (-1) * z149 + (-1) * z245 + (-1) * z246 + (-1) * z247 + (-1) * z248 + (-1) * z249 + (-1) * z345 + (-1) * z346 + (-1) * z347 + (-1) * z348 + (-1) * z349 + (-1) * z456 + (-1) * z457 + (-1) * z458 + (-1) * z459 + (-1) * z467 + (-1) * z468 + (-1) * z469 + (-1) * z478 + (-1) * z479 + (-1) * z489
  have z189 : t 1 8 9 = 0 := by linear_combination (-1) * e32_9 + (-1) * z149 + 1 * z489
  have z019 : t 0 1 9 = 0 := by linear_combination 1 * e17_1 + (-1) * z012 + (-1) * z018 + (-1) * z128 + (-1) * z129 + (-1) * z189
  exact ⟨z038, z139, z169, z045, z145, z158, z245, z345, z457, z246, z459, z012, z123, z124, z125,
        z126, z127, z128, z129, z014, z018, z024, z034, z046, z047, z079, z135, z159, d3, d5, z469,
        z069, z146, z134, z149, z249, z234, z189, z019⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem cubic_core_one_2 {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (r : A) (hr : r = 1)
    (t : Fin 10 → Fin 10 → Fin 10 → A)
    (e4_0 : E4_0 r t)
    (z019 : t 0 1 9 = 0)
    (z039 : t 0 3 9 = 0)
    (e4_8 : E4_8 r t)
    (z189 : t 1 8 9 = 0)
    (z389 : t 3 8 9 = 0)
    (e8_0 : E8_0 r t)
    (z036 : t 0 3 6 = 0)
    (d3 : t 0 1 9 + (-2) * t 1 3 7 + t 1 4 9 + 2 * t 1 8 9 = 0)
    (z149 : t 1 4 9 = 0)
    (e4_7 : E4_7 r t)
    (z379 : t 3 7 9 = 0)
    (e26_1 : E26_1 r t)
    (z012 : t 0 1 2 = 0)
    (z018 : t 0 1 8 = 0)
    (z127 : t 1 2 7 = 0)
    (z128 : t 1 2 8 = 0)
    (z129 : t 1 2 9 = 0)
    (z178 : t 1 7 8 = 0)
    (e8_7 : E8_7 r t)
    (z367 : t 3 6 7 = 0)
    (e23_1 : E23_1 r t)
    (z156 : t 1 5 6 = 0)
    (e24_1 : E24_1 r t)
    (z124 : t 1 2 4 = 0)
    (z125 : t 1 2 5 = 0)
    (z126 : t 1 2 6 = 0)
    (z145 : t 1 4 5 = 0)
    (z146 : t 1 4 6 = 0)
    (z147 : t 1 4 7 = 0)
    (z148 : t 1 4 8 = 0)
    (z158 : t 1 5 8 = 0)
    (e15_1 : E15_1 r t)
    (z014 : t 0 1 4 = 0)
    (e16_0 : E16_0 r t)
    (p0_9 : t 0 1 9 + t 0 2 9 + t 0 3 9 + t 0 4 9 + t 0 5 9 + 2 * t 0 6 9 + 2 * t 0 7 9 + 2 * t 0 8
          9 = 0)
    (z024 : t 0 2 4 = 0)
    (z045 : t 0 4 5 = 0)
    (z047 : t 0 4 7 = 0)
    (z048 : t 0 4 8 = 0)
    (z079 : t 0 7 9 = 0)
    (z089 : t 0 8 9 = 0)
    (z069 : t 0 6 9 = 0)
    (e16_8 : E16_8 r t)
    (e17_8 : E17_8 r t)
    (z248 : t 2 4 8 = 0)
    (z458 : t 4 5 8 = 0)
    (z478 : t 4 7 8 = 0)
    (z489 : t 4 8 9 = 0)
    (e25_8 : E25_8 r t)
    (z038 : t 0 3 8 = 0)
    (z348 : t 3 4 8 = 0)
    (z368 : t 3 6 8 = 0)
    (z468 : t 4 6 8 = 0)
    (z568 : t 5 6 8 = 0)
    (d5 : (-1) * t 1 4 9 + t 2 5 9 + t 2 6 9 + t 2 7 9 + t 2 8 9 + t 4 6 9 + t 5 7 9 + t 5 8 9 + t 6
          7 9 + t 6 8 9 + t 7 8 9 = 0)
    (z469 : t 4 6 9 = 0)
    (e14_9 : E14_9 r t)
    (e23_9 : E23_9 r t)
    (z569 : t 5 6 9 = 0)
    (e27_6 : E27_6 r t)
    (p6_8 : t 0 6 8 + t 1 6 8 + t 2 6 8 + t 3 6 8 + t 4 6 8 + t 5 6 8 + 2 * t 6 7 8 + 2 * t 6 8 9 =
          0)
    (e27_7 : E27_7 r t)
    (e15_3 : E15_3 r t)
    (e14_3 : E14_3 r t)
    (z034 : t 0 3 4 = 0)
    (z234 : t 2 3 4 = 0)
    (z345 : t 3 4 5 = 0)
    (z346 : t 3 4 6 = 0)
    (z347 : t 3 4 7 = 0)
    (p2_3 : t 0 2 3 + t 1 2 3 + t 2 3 4 + t 2 3 5 + 2 * t 2 3 6 + 2 * t 2 3 7 + 2 * t 2 3 8 + 2 * t
          2 3 9 = 0)
    (z123 : t 1 2 3 = 0)
    (z236 : t 2 3 6 = 0)
    (z239 : t 2 3 9 = 0)
    (z356 : t 3 5 6 = 0)
    (z357 : t 3 5 7 = 0)
    (p3_5 : t 0 3 5 + t 1 3 5 + t 2 3 5 + t 3 4 5 + 2 * t 3 5 6 + 2 * t 3 5 7 + 2 * t 3 5 8 + 2 * t
          3 5 9 = 0)
    (z135 : t 1 3 5 = 0)
    (z359 : t 3 5 9 = 0)
    (e14_8 : E14_8 r t)
    (e24_6 : E24_6 r t)
    (z246 : t 2 4 6 = 0)
    (z256 : t 2 5 6 = 0)
    (z267 : t 2 6 7 = 0)
    (z456 : t 4 5 6 = 0)
    (z467 : t 4 6 7 = 0)
    (z567 : t 5 6 7 = 0)
    (e15_7 : E15_7 r t)
    (e23_8 : E23_8 r t)
    (z247 : t 2 4 7 = 0)
    (z257 : t 2 5 7 = 0)
    (z457 : t 4 5 7 = 0)
    (p0_8 : t 0 1 8 + t 0 2 8 + t 0 3 8 + t 0 4 8 + t 0 5 8 + 2 * t 0 6 8 + 2 * t 0 7 8 + 2 * t 0 8
          9 = 0)
    (e23_0 : E23_0 r t)
    (z056 : t 0 5 6 = 0)
    (p0_7 : t 0 1 7 + t 0 2 7 + t 0 3 7 + t 0 4 7 + t 0 5 7 + 2 * t 0 6 7 + 2 * t 0 7 8 + 2 * t 0 7
          9 = 0)
    (e15_5 : E15_5 r t)
    (e24_5 : E24_5 r t)
    (z245 : t 2 4 5 = 0)
    (p5_8 : t 0 5 8 + t 1 5 8 + t 2 5 8 + t 3 5 8 + t 4 5 8 + 2 * t 5 6 8 + 2 * t 5 7 8 + 2 * t 5 8
          9 = 0)
    :
    (t 0 1 3 = 0) ∧ (t 1 3 8 = 0) ∧ (t 0 1 6 = 0) ∧ (t 1 3 7 = 0) ∧ (t 1 7 9 = 0) ∧ (t 0 1 7 = 0) ∧
          (t 1 6 7 = 0) ∧ (t 1 5 7 = 0) ∧ (t 1 6 8 = 0) ∧ (t 0 1 5 = 0) ∧ (t 0 2 5 + t 0 2 7 + t 0 2
          8 + t 0 5 7 + t 0 5 8 + t 0 7 8 = 0) ∧ (t 0 2 3 + t 0 3 5 + t 0 3 7 + t 2 3 8 + t 3 5 8 +
          t 3 7 8 = 0) ∧ (t 0 2 3 + t 2 3 7 + 2 * t 2 3 8 = 0) ∧ (t 0 3 5 + (-1) * t 2 3 7 + 2 * t 3
          5 8 = 0) ∧ ((-1) * t 0 2 8 + (-1) * t 0 5 8 + (-2) * t 0 7 8 + 2 * t 5 7 8 = 0) ∧ (t 0 2 7
          + t 0 7 8 + t 2 7 8 = 0) ∧ (t 0 2 7 + t 0 3 7 + (-1) * t 0 5 7 + 2 * t 0 7 8 = 0) ∧ (t 0 2
          8 + t 0 7 8 + (-1) * t 5 7 8 + (-1) * t 5 8 9 = 0) ∧ (t 0 2 5 + t 0 5 7 + t 0 5 8 = 0) ∧
          (t 0 5 8 + t 2 7 8 + t 5 8 9 = 0) ∧ (t 2 7 8 = 0) ∧ (t 0 5 8 + t 2 3 8 + t 2 7 8 + t 3 5 8
          + t 3 7 8 + t 5 8 9 = 0) ∧ (t 0 5 8 + t 3 5 8 + t 5 7 8 + 2 * t 5 8 9 = 0) := by
  subst hr
  unfold E4_0 at e4_0
  unfold E4_8 at e4_8
  unfold E8_0 at e8_0
  unfold E4_7 at e4_7
  unfold E26_1 at e26_1
  unfold E8_7 at e8_7
  unfold E23_1 at e23_1
  unfold E24_1 at e24_1
  unfold E15_1 at e15_1
  unfold E16_0 at e16_0
  unfold E16_8 at e16_8
  unfold E17_8 at e17_8
  unfold E25_8 at e25_8
  unfold E14_9 at e14_9
  unfold E23_9 at e23_9
  unfold E27_6 at e27_6
  unfold E27_7 at e27_7
  unfold E15_3 at e15_3
  unfold E14_3 at e14_3
  unfold E14_8 at e14_8
  unfold E24_6 at e24_6
  unfold E15_7 at e15_7
  unfold E23_8 at e23_8
  unfold E23_0 at e23_0
  unfold E15_5 at e15_5
  unfold E24_5 at e24_5
  have z013 : t 0 1 3 = 0 := by linear_combination 1 * e4_0 + (-1) * z019 + (-1) * z039
  have z138 : t 1 3 8 = 0 := by linear_combination 1 * e4_8 + (-1) * z189 + (-1) * z389
  have z016 : t 0 1 6 = 0 := by linear_combination 1 * e8_0 + (-1) * z013 + (-1) * z036
  have z137 : t 1 3 7 = 0 := cancel_nat 2 (by norm_num) (by linear_combination (-1) * d3 + 1 * z149 + 1 * z019 + 2 * z189)
  have z179 : t 1 7 9 = 0 := by linear_combination 1 * e4_7 + (-1) * z137 + (-1) * z379
  have z017 : t 0 1 7 = 0 := by linear_combination 1 * e26_1 + (-1) * z012 + (-1) * z018 + (-1) * z019 + (-1) * z127 + (-1) * z128 + (-1) * z129 + (-1) * z178 + (-1) * z179 + (-1) * z189
  have z167 : t 1 6 7 = 0 := by linear_combination 1 * e8_7 + (-1) * z137 + (-1) * z367
  have z157 : t 1 5 7 = 0 := by linear_combination 1 * e23_1 + (-1) * z156 + (-1) * z167
  have z168 : t 1 6 8 = 0 := by linear_combination 1 * e24_1 + (-1) * z124 + (-1) * z125 + (-1) * z126 + (-1) * z127 + (-1) * z128 + (-1) * z145 + (-1) * z146 + (-1) * z147 + (-1) * z148 + (-1) * z156 + (-1) * z157 + (-1) * z158 + (-1) * z167 + (-1) * z178
  have z015 : t 0 1 5 = 0 := by linear_combination 1 * e15_1 + (-1) * z012 + (-1) * z014 + (-1) * z016 + (-1) * z017 + (-1) * z018 + (-1) * z124 + (-1) * z125 + (-1) * z126 + (-1) * z127 + (-1) * z128 + (-1) * z145 + (-1) * z146 + (-1) * z147 + (-1) * z148 + (-1) * z156 + (-1) * z157 + (-1) * z158 + (-1) * z167 + (-1) * z168 + (-1) * z178
  have d10 : t 0 2 5 + t 0 2 7 + t 0 2 8 + t 0 5 7 + t 0 5 8 + t 0 7 8 = 0 := by linear_combination 1 * e16_0 + (-1) * p0_9 + (-1) * z012 + (-1) * z014 + (-1) * z015 + (-1) * z017 + (-1) * z018 + (-1) * z024 + (-1) * z045 + (-1) * z047 + (-1) * z048 + 1 * z079 + 1 * z089 + 1 * z039 + 2 * z069
  have d13 : t 0 5 8 + t 0 7 8 + t 2 5 8 + t 2 7 8 + t 5 7 8 + t 5 8 9 + t 7 8 9 = 0 := by linear_combination 1 * e16_8 + (-1) * e17_8 + (-1) * z048 + (-1) * z148 + (-1) * z158 + (-1) * z178 + (-1) * z248 + (-1) * z458 + (-1) * z478 + (-1) * z489
  have d14 : t 0 5 8 + t 0 6 8 + t 0 7 8 + t 2 3 8 + t 2 5 8 + t 2 6 8 + t 2 7 8 + t 3 5 8 + t 3 7 8 + t 5 7 8 + t 5 8 9 + t 6 7 8 + t 6 8 9 + t 7 8 9 = 0 := by linear_combination 1 * e25_8 + (-1) * e17_8 + (-1) * z038 + (-1) * z048 + (-1) * z138 + (-1) * z148 + (-1) * z158 + (-1) * z168 + (-1) * z178 + (-1) * z248 + (-1) * z348 + (-1) * z368 + (-1) * z389 + (-1) * z458 + (-1) * z468 + (-1) * z478 + (-1) * z489 + (-1) * z568
  have d16 : (-1) * t 0 2 8 + t 2 5 9 + t 2 6 9 + t 2 7 9 + t 5 7 9 + t 5 8 9 + t 6 7 9 + t 6 8 9 + t 7 8 9 = 0 := by linear_combination 1 * d5 + (-1) * e17_8 + (-1) * z469 + 1 * z149 + 1 * z018 + 1 * z089 + 1 * z128 + 1 * z189
  have d19 : t 2 5 9 + t 2 6 9 + t 2 7 9 = 0 := by linear_combination 1 * e14_9 + (-1) * e23_9
  have d21 : (-1) * t 0 2 8 + t 2 5 9 + t 2 6 9 + t 2 7 9 + t 5 8 9 + t 6 8 9 + t 7 8 9 = 0 := by linear_combination 1 * d16 + (-1) * e23_9 + 1 * z569
  have d26 : t 0 5 8 + t 0 7 8 + t 2 3 8 + t 2 5 8 + t 2 6 8 + t 2 7 8 + t 3 5 8 + t 3 7 8 + t 5 7 8 + t 5 8 9 + t 6 7 8 + t 7 8 9 = 0 := by linear_combination 1 * d14 + (-1) * e27_6 + 1 * z069
  have d28 : (-1) * t 0 2 8 + (-1) * t 0 6 8 + t 2 5 9 + t 2 6 9 + t 2 7 9 + t 5 8 9 + t 7 8 9 = 0 := by linear_combination 1 * d21 + (-1) * e27_6 + 1 * z069
  have d29 : (-1) * t 0 6 8 + t 2 6 8 + 2 * t 6 7 8 = 0 := by linear_combination 1 * p6_8 + (-2) * e27_6 + (-1) * z168 + (-1) * z368 + (-1) * z468 + (-1) * z568 + 2 * z069
  have d31 : t 0 5 8 + t 2 5 8 + t 2 7 8 + t 5 7 8 + t 5 8 9 = 0 := by linear_combination 1 * d13 + (-1) * e27_7 + 1 * z079
  have d33 : t 0 5 8 + t 2 3 8 + t 2 5 8 + t 2 6 8 + t 2 7 8 + t 3 5 8 + t 3 7 8 + t 5 7 8 + t 5 8 9 + t 6 7 8 = 0 := by linear_combination 1 * d26 + (-1) * e27_7 + 1 * z079
  have d35 : (-1) * t 0 2 8 + (-1) * t 0 6 8 + (-1) * t 0 7 8 + t 2 5 9 + t 2 6 9 + t 2 7 9 + t 5 8 9 = 0 := by linear_combination 1 * d28 + (-1) * e27_7 + 1 * z079
  have d37 : t 0 2 3 + t 0 3 5 + t 0 3 7 + t 2 3 8 + t 3 5 8 + t 3 7 8 = 0 := by linear_combination 1 * e15_3 + (-1) * e14_3 + (-1) * z034 + (-1) * z036 + (-1) * z038 + (-1) * z234 + (-1) * z345 + (-1) * z346 + (-1) * z347 + (-1) * z348 + (-1) * z368
  have d41 : t 0 2 3 + t 2 3 7 + 2 * t 2 3 8 = 0 := by linear_combination 1 * p2_3 + (-1) * e14_3 + (-1) * z123 + (-1) * z234 + (-1) * z236 + (-2) * z239 + 1 * z356 + 1 * z357 + 1 * z367
  have d43 : t 0 3 5 + (-1) * t 2 3 7 + 2 * t 3 5 8 = 0 := by linear_combination 1 * p3_5 + (-1) * e14_3 + (-1) * z135 + (-1) * z345 + (-1) * z356 + (-1) * z357 + (-2) * z359 + 1 * z236 + 1 * z367
  have d44 : t 2 5 8 + t 2 7 8 + t 5 7 8 = 0 := by linear_combination 1 * e14_8 + (-1) * e24_6 + 1 * z246 + 1 * z256 + 1 * z267 + 1 * z456 + 1 * z467 + 1 * z468 + 1 * z567
  have d48 : (-1) * t 0 6 8 + t 6 7 8 = 0 := by linear_combination 1 * d29 + (-1) * e24_6 + 1 * z246 + 1 * z256 + 1 * z267 + 1 * z456 + 1 * z467 + 1 * z468 + 1 * z567 + 1 * z568
  have d49 : t 0 5 8 + t 2 3 8 + t 2 5 8 + t 2 7 8 + t 3 5 8 + t 3 7 8 + t 5 7 8 + t 5 8 9 = 0 := by linear_combination 1 * d33 + (-1) * e24_6 + 1 * z246 + 1 * z256 + 1 * z267 + 1 * z456 + 1 * z467 + 1 * z468 + 1 * z567 + 1 * z568
  have d51 : t 0 2 7 + t 0 5 7 + t 0 6 7 + t 0 7 8 + t 2 7 8 = 0 := by linear_combination 1 * e15_7 + (-1) * e23_8 + (-1) * z047 + (-1) * z247 + (-1) * z257 + (-1) * z267 + (-1) * z457 + (-1) * z467 + (-1) * z478 + (-1) * z567 + 1 * z568
  have d54 : (-1) * t 0 6 8 + (-1) * t 5 7 8 = 0 := by linear_combination 1 * d48 + (-1) * e23_8 + 1 * z568
  have d60 : t 0 2 8 + t 0 7 8 + (-1) * t 2 5 9 + (-1) * t 2 6 9 + (-1) * t 2 7 9 + (-1) * t 5 7 8 + (-1) * t 5 8 9 = 0 := by linear_combination (-1) * d35 + 1 * d54
  have d63 : (-1) * t 0 2 8 + (-1) * t 0 5 8 + (-2) * t 0 7 8 + 2 * t 5 7 8 = 0 := by linear_combination (-1) * p0_8 + (-2) * d54 + 1 * z018 + 1 * z038 + 1 * z048 + 2 * z089
  have d66 : t 0 2 7 + t 0 7 8 + t 2 7 8 = 0 := by linear_combination 1 * d51 + (-1) * e23_0 + 1 * z056
  have d71 : t 0 2 7 + t 0 3 7 + (-1) * t 0 5 7 + 2 * t 0 7 8 = 0 := by linear_combination 1 * p0_7 + (-2) * e23_0 + (-1) * z017 + (-1) * z047 + (-2) * z079 + 2 * z056
  have d74 : t 0 2 8 + t 0 7 8 + (-1) * t 5 7 8 + (-1) * t 5 8 9 = 0 := by linear_combination 1 * d60 + 1 * d19
  have d80 : t 0 2 5 + t 0 5 7 + t 0 5 8 = 0 := by linear_combination 1 * e15_5 + (-1) * e24_5 + (-1) * z045 + (-1) * z056
  have d82 : t 0 5 8 + t 2 7 8 + t 5 8 9 = 0 := by linear_combination 1 * d31 + (-1) * e24_5 + 1 * z245 + 1 * z256 + 1 * z257 + 1 * z456 + 1 * z457 + 1 * z458 + 1 * z567 + 1 * z568
  have d85 : t 2 7 8 = 0 := by linear_combination 1 * d44 + (-1) * e24_5 + 1 * z245 + 1 * z256 + 1 * z257 + 1 * z456 + 1 * z457 + 1 * z458 + 1 * z567 + 1 * z568
  have d86 : t 0 5 8 + t 2 3 8 + t 2 7 8 + t 3 5 8 + t 3 7 8 + t 5 8 9 = 0 := by linear_combination 1 * d49 + (-1) * e24_5 + 1 * z245 + 1 * z256 + 1 * z257 + 1 * z456 + 1 * z457 + 1 * z458 + 1 * z567 + 1 * z568
  have d88 : t 0 5 8 + t 3 5 8 + t 5 7 8 + 2 * t 5 8 9 = 0 := by linear_combination 1 * p5_8 + (-1) * e24_5 + (-1) * z158 + (-1) * z568 + 1 * z245 + 1 * z256 + 1 * z257 + 1 * z456 + 1 * z457 + 1 * z567
  exact ⟨z013, z138, z016, z137, z179, z017, z167, z157, z168, z015, d10, d37, d41, d43, d63, d66,
        d71, d74, d80, d82, d85, d86, d88⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem cubic_core_one_3 {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (r : A) (hr : r = 1)
    (t : Fin 10 → Fin 10 → Fin 10 → A)
    (d85 : t 2 7 8 = 0)
    (d10 : t 0 2 5 + t 0 2 7 + t 0 2 8 + t 0 5 7 + t 0 5 8 + t 0 7 8 = 0)
    (d66 : t 0 2 7 + t 0 7 8 + t 2 7 8 = 0)
    (d71 : t 0 2 7 + t 0 3 7 + (-1) * t 0 5 7 + 2 * t 0 7 8 = 0)
    (e27_5 : E27_5 r t)
    (d82 : t 0 5 8 + t 2 7 8 + t 5 8 9 = 0)
    (d74 : t 0 2 8 + t 0 7 8 + (-1) * t 5 7 8 + (-1) * t 5 8 9 = 0)
    (d86 : t 0 5 8 + t 2 3 8 + t 2 7 8 + t 3 5 8 + t 3 7 8 + t 5 8 9 = 0)
    (d88 : t 0 5 8 + t 3 5 8 + t 5 7 8 + 2 * t 5 8 9 = 0)
    (p0_9 : t 0 1 9 + t 0 2 9 + t 0 3 9 + t 0 4 9 + t 0 5 9 + 2 * t 0 6 9 + 2 * t 0 7 9 + 2 * t 0 8
          9 = 0)
    (z019 : t 0 1 9 = 0)
    (z039 : t 0 3 9 = 0)
    (z049 : t 0 4 9 = 0)
    (z069 : t 0 6 9 = 0)
    (z079 : t 0 7 9 = 0)
    (z089 : t 0 8 9 = 0)
    (e26_3 : E26_3 r t)
    (d41 : t 0 2 3 + t 2 3 7 + 2 * t 2 3 8 = 0)
    (z013 : t 0 1 3 = 0)
    (z038 : t 0 3 8 = 0)
    (z123 : t 1 2 3 = 0)
    (z137 : t 1 3 7 = 0)
    (z138 : t 1 3 8 = 0)
    (z139 : t 1 3 9 = 0)
    (z239 : t 2 3 9 = 0)
    (z379 : t 3 7 9 = 0)
    (z389 : t 3 8 9 = 0)
    (d37 : t 0 2 3 + t 0 3 5 + t 0 3 7 + t 2 3 8 + t 3 5 8 + t 3 7 8 = 0)
    (p0_3 : t 0 1 3 + t 0 2 3 + t 0 3 4 + t 0 3 5 + 2 * t 0 3 6 + 2 * t 0 3 7 + 2 * t 0 3 8 + 2 * t
          0 3 9 = 0)
    (z034 : t 0 3 4 = 0)
    (z036 : t 0 3 6 = 0)
    (p3_7 : t 0 3 7 + t 1 3 7 + t 2 3 7 + t 3 4 7 + t 3 5 7 + 2 * t 3 6 7 + 2 * t 3 7 8 + 2 * t 3 7
          9 = 0)
    (z347 : t 3 4 7 = 0)
    (z357 : t 3 5 7 = 0)
    (z367 : t 3 6 7 = 0)
    (d43 : t 0 3 5 + (-1) * t 2 3 7 + 2 * t 3 5 8 = 0)
    (e14_3 : E14_3 r t)
    (z236 : t 2 3 6 = 0)
    (z356 : t 3 5 6 = 0)
    (e15_3 : E15_3 r t)
    (z234 : t 2 3 4 = 0)
    (z345 : t 3 4 5 = 0)
    (z346 : t 3 4 6 = 0)
    (z348 : t 3 4 8 = 0)
    (z368 : t 3 6 8 = 0)
    (d63 : (-1) * t 0 2 8 + (-1) * t 0 5 8 + (-2) * t 0 7 8 + 2 * t 5 7 8 = 0)
    (d80 : t 0 2 5 + t 0 5 7 + t 0 5 8 = 0)
    (e23_0 : E23_0 r t)
    (z056 : t 0 5 6 = 0)
    (e27_7 : E27_7 r t)
    (e17_8 : E17_8 r t)
    (z018 : t 0 1 8 = 0)
    (z128 : t 1 2 8 = 0)
    (z189 : t 1 8 9 = 0)
    :
    (t 2 7 8 = 0) ∧ ((-1) * t 0 5 8 + t 3 5 8 + t 5 7 8 = 0) ∧ (t 0 5 9 = 0) ∧ (t 0 2 9 = 0) ∧ (t 3
          5 8 = 0) ∧ (t 3 7 8 = 0) ∧ (t 2 3 8 = 0) ∧ (t 0 3 7 = 0) ∧ (t 2 3 7 = 0) ∧ (t 2 3 5 = 0) ∧
          (t 0 2 3 = 0) ∧ (t 0 3 5 = 0) ∧ (t 0 5 7 = 0) ∧ (t 0 6 7 = 0) ∧ (t 0 7 8 = 0) ∧ (t 7 8 9 =
          0) ∧ (t 0 2 8 = 0) ∧ (t 2 8 9 = 0) ∧ (t 5 7 8 = 0) := by
  subst hr
  unfold E27_5 at e27_5
  unfold E26_3 at e26_3
  unfold E14_3 at e14_3
  unfold E15_3 at e15_3
  unfold E23_0 at e23_0
  unfold E27_7 at e27_7
  unfold E17_8 at e17_8
  have z278 : t 2 7 8 = 0 := by linear_combination 1 * d85
  have d89 : t 0 2 5 + t 0 2 8 + t 0 5 7 + t 0 5 8 = 0 := by linear_combination 1 * d10 + (-1) * d66 + 1 * z278
  have d93 : t 0 3 7 + (-1) * t 0 5 7 + t 0 7 8 = 0 := by linear_combination 1 * d71 + (-1) * d66 + 1 * z278
  have d95 : t 0 5 9 = 0 := by linear_combination 1 * e27_5 + (-1) * d82 + 1 * z278
  have d98 : t 0 2 8 + t 0 5 8 + t 0 7 8 + (-1) * t 5 7 8 = 0 := by linear_combination 1 * d74 + 1 * d82 + (-1) * z278
  have d101 : t 2 3 8 + t 3 5 8 + t 3 7 8 = 0 := by linear_combination 1 * d86 + (-1) * d82
  have d102 : (-1) * t 0 5 8 + t 3 5 8 + t 5 7 8 = 0 := by linear_combination 1 * d88 + (-2) * d82 + 2 * z278
  have z059 : t 0 5 9 = 0 := by linear_combination 1 * d95
  have z029 : t 0 2 9 = 0 := by linear_combination 1 * p0_9 + (-1) * z019 + (-1) * z039 + (-1) * z049 + (-1) * z059 + (-2) * z069 + (-2) * z079 + (-2) * z089
  have d109 : t 0 3 7 + (-1) * t 2 3 8 + t 3 7 8 = 0 := by linear_combination 1 * e26_3 + (-1) * d41 + (-1) * z013 + (-1) * z038 + (-1) * z039 + (-1) * z123 + (-1) * z137 + (-1) * z138 + (-1) * z139 + (-1) * z239 + (-1) * z379 + (-1) * z389
  have d110 : t 0 3 5 + t 0 3 7 + (-1) * t 2 3 7 + (-1) * t 2 3 8 + t 3 5 8 + t 3 7 8 = 0 := by linear_combination 1 * d37 + (-1) * d41
  have d113 : t 0 3 5 + 2 * t 0 3 7 + (-1) * t 2 3 7 + (-2) * t 2 3 8 = 0 := by linear_combination 1 * p0_3 + (-1) * d41 + (-1) * z013 + (-1) * z034 + (-2) * z036 + (-2) * z038 + (-2) * z039
  have d114 : t 0 3 5 + (-1) * t 2 3 7 + t 3 5 8 = 0 := by linear_combination 1 * d110 + (-1) * d109
  have d116 : t 0 3 5 + (-1) * t 2 3 7 + (-2) * t 3 7 8 = 0 := by linear_combination 1 * d113 + (-2) * d109
  have d117 : (-1) * t 0 5 7 + t 0 7 8 + t 2 3 8 + (-1) * t 3 7 8 = 0 := by linear_combination 1 * d93 + (-1) * d109
  have d118 : t 2 3 7 + t 2 3 8 + t 3 7 8 = 0 := by linear_combination 1 * p3_7 + (-1) * d109 + (-1) * z137 + (-1) * z347 + (-1) * z357 + (-2) * z367 + (-2) * z379
  have d120 : (-1) * t 3 5 8 + (-2) * t 3 7 8 = 0 := by linear_combination 1 * d116 + (-1) * d114
  have d121 : t 3 5 8 = 0 := by linear_combination 1 * d43 + (-1) * d114
  have z358 : t 3 5 8 = 0 := by linear_combination 1 * d121
  have z378 : t 3 7 8 = 0 := cancel_nat 2 (by norm_num) (by linear_combination (-1) * d120 + (-1) * z358)
  have z238 : t 2 3 8 = 0 := by linear_combination 1 * d101 + (-1) * z358 + (-1) * z378
  have z037 : t 0 3 7 = 0 := by linear_combination 1 * d109 + 1 * z238 + (-1) * z378
  have z237 : t 2 3 7 = 0 := by linear_combination 1 * d118 + (-1) * z238 + (-1) * z378
  have z235 : t 2 3 5 = 0 := by linear_combination 1 * e14_3 + (-1) * z236 + (-1) * z237 + (-1) * z356 + (-1) * z357 + (-1) * z367
  have z023 : t 0 2 3 = 0 := by linear_combination 1 * e26_3 + (-1) * z013 + (-1) * z037 + (-1) * z038 + (-1) * z039 + (-1) * z123 + (-1) * z137 + (-1) * z138 + (-1) * z139 + (-1) * z237 + (-1) * z238 + (-1) * z239 + (-1) * z378 + (-1) * z379 + (-1) * z389
  have z035 : t 0 3 5 = 0 := by linear_combination 1 * e15_3 + (-1) * z023 + (-1) * z034 + (-1) * z036 + (-1) * z037 + (-1) * z038 + (-1) * z234 + (-1) * z235 + (-1) * z236 + (-1) * z237 + (-1) * z238 + (-1) * z345 + (-1) * z346 + (-1) * z347 + (-1) * z348 + (-1) * z356 + (-1) * z357 + (-1) * z358 + (-1) * z367 + (-1) * z368 + (-1) * z378
  have d125 : t 0 2 8 + 2 * t 0 7 8 + (-1) * t 5 7 8 = 0 := by linear_combination (-1) * d63 + 1 * d102 + (-1) * z358
  have d126 : (-1) * t 0 2 5 + (-1) * t 0 5 7 + (-1) * t 5 7 8 = 0 := by linear_combination (-1) * d80 + (-1) * d102 + 1 * z358
  have d127 : (-1) * t 0 2 5 + (-1) * t 0 2 8 + (-1) * t 0 5 7 + (-1) * t 5 7 8 = 0 := by linear_combination (-1) * d89 + (-1) * d102 + 1 * z358
  have d130 : (-1) * t 0 2 8 + (-1) * t 0 7 8 = 0 := by linear_combination (-1) * d98 + (-1) * d102 + 1 * z358
  have d136 : (-1) * t 0 2 8 + (-1) * t 0 5 7 = 0 := by linear_combination 1 * d130 + 1 * d117 + (-1) * z238 + 1 * z378
  have d147 : t 0 2 5 + t 5 7 8 = 0 := by linear_combination (-1) * d127 + 1 * d136
  have d161 : (-1) * t 0 5 7 = 0 := by linear_combination 1 * d126 + 1 * d147
  have z057 : t 0 5 7 = 0 := by linear_combination (-1) * d161
  have z067 : t 0 6 7 = 0 := by linear_combination 1 * e23_0 + (-1) * z056 + (-1) * z057
  have z078 : t 0 7 8 = 0 := by linear_combination 1 * d117 + (-1) * z238 + 1 * z057 + 1 * z378
  have z789 : t 7 8 9 = 0 := by linear_combination 1 * e27_7 + (-1) * z078 + (-1) * z079
  have z028 : t 0 2 8 = 0 := by linear_combination (-1) * d130 + (-1) * z078
  have z289 : t 2 8 9 = 0 := by linear_combination 1 * e17_8 + (-1) * z018 + (-1) * z028 + (-1) * z089 + (-1) * z128 + (-1) * z189
  have z578 : t 5 7 8 = 0 := by linear_combination (-1) * d125 + 2 * z078 + 1 * z028
  exact ⟨z278, d102, z059, z029, z358, z378, z238, z037, z237, z235, z023, z035, z057, z067, z078,
        z789, z028, z289, z578⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem cubic_core_one_4 {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (r : A) (hr : r = 1)
    (t : Fin 10 → Fin 10 → Fin 10 → A)
    (e23_8 : E23_8 r t)
    (z568 : t 5 6 8 = 0)
    (z578 : t 5 7 8 = 0)
    (e15_7 : E15_7 r t)
    (z047 : t 0 4 7 = 0)
    (z057 : t 0 5 7 = 0)
    (z067 : t 0 6 7 = 0)
    (z078 : t 0 7 8 = 0)
    (z247 : t 2 4 7 = 0)
    (z257 : t 2 5 7 = 0)
    (z267 : t 2 6 7 = 0)
    (z278 : t 2 7 8 = 0)
    (z457 : t 4 5 7 = 0)
    (z467 : t 4 6 7 = 0)
    (z478 : t 4 7 8 = 0)
    (z567 : t 5 6 7 = 0)
    (e24_5 : E24_5 r t)
    (z245 : t 2 4 5 = 0)
    (z256 : t 2 5 6 = 0)
    (z456 : t 4 5 6 = 0)
    (z458 : t 4 5 8 = 0)
    (e14_8 : E14_8 r t)
    (d102 : (-1) * t 0 5 8 + t 3 5 8 + t 5 7 8 = 0)
    (z358 : t 3 5 8 = 0)
    (e15_5 : E15_5 r t)
    (z045 : t 0 4 5 = 0)
    (z056 : t 0 5 6 = 0)
    (e14_0 : E14_0 r t)
    (e15_6 : E15_6 r t)
    (z046 : t 0 4 6 = 0)
    (z246 : t 2 4 6 = 0)
    (z468 : t 4 6 8 = 0)
    (e16_8 : E16_8 r t)
    (z018 : t 0 1 8 = 0)
    (z028 : t 0 2 8 = 0)
    (z048 : t 0 4 8 = 0)
    (z089 : t 0 8 9 = 0)
    (z128 : t 1 2 8 = 0)
    (z148 : t 1 4 8 = 0)
    (z158 : t 1 5 8 = 0)
    (z178 : t 1 7 8 = 0)
    (z189 : t 1 8 9 = 0)
    (z248 : t 2 4 8 = 0)
    (z289 : t 2 8 9 = 0)
    (z489 : t 4 8 9 = 0)
    (z789 : t 7 8 9 = 0)
    (e17_5 : E17_5 r t)
    (z015 : t 0 1 5 = 0)
    (z059 : t 0 5 9 = 0)
    (z125 : t 1 2 5 = 0)
    (z159 : t 1 5 9 = 0)
    (e25_5 : E25_5 r t)
    (z035 : t 0 3 5 = 0)
    (z135 : t 1 3 5 = 0)
    (z145 : t 1 4 5 = 0)
    (z156 : t 1 5 6 = 0)
    (z157 : t 1 5 7 = 0)
    (z235 : t 2 3 5 = 0)
    (z345 : t 3 4 5 = 0)
    (z356 : t 3 5 6 = 0)
    (z357 : t 3 5 7 = 0)
    (z359 : t 3 5 9 = 0)
    (z459 : t 4 5 9 = 0)
    (z569 : t 5 6 9 = 0)
    (e23_9 : E23_9 r t)
    (e25_8 : E25_8 r t)
    (z038 : t 0 3 8 = 0)
    (z138 : t 1 3 8 = 0)
    (z168 : t 1 6 8 = 0)
    (z238 : t 2 3 8 = 0)
    (z348 : t 3 4 8 = 0)
    (z368 : t 3 6 8 = 0)
    (z378 : t 3 7 8 = 0)
    (z389 : t 3 8 9 = 0)
    (e16_6 : E16_6 r t)
    (z016 : t 0 1 6 = 0)
    (z069 : t 0 6 9 = 0)
    (z126 : t 1 2 6 = 0)
    (z146 : t 1 4 6 = 0)
    (z167 : t 1 6 7 = 0)
    (z169 : t 1 6 9 = 0)
    (z469 : t 4 6 9 = 0)
    (e14_9 : E14_9 r t)
    :
    (t 6 7 8 = 0) ∧ (t 0 2 7 = 0) ∧ (t 2 5 8 = 0) ∧ (t 2 6 8 = 0) ∧ (t 0 5 8 = 0) ∧ (t 0 2 5 = 0) ∧
          (t 0 2 6 = 0) ∧ (t 0 6 8 = 0) ∧ (t 5 8 9 = 0) ∧ (t 2 5 9 = 0) ∧ (t 5 7 9 = 0) ∧ (t 6 7 9 =
          0) ∧ (t 6 8 9 = 0) ∧ (t 2 6 9 = 0) ∧ (t 2 7 9 = 0) := by
  subst hr
  unfold E23_8 at e23_8
  unfold E15_7 at e15_7
  unfold E24_5 at e24_5
  unfold E14_8 at e14_8
  unfold E15_5 at e15_5
  unfold E14_0 at e14_0
  unfold E15_6 at e15_6
  unfold E16_8 at e16_8
  unfold E17_5 at e17_5
  unfold E25_5 at e25_5
  unfold E23_9 at e23_9
  unfold E25_8 at e25_8
  unfold E16_6 at e16_6
  unfold E14_9 at e14_9
  have z678 : t 6 7 8 = 0 := by linear_combination 1 * e23_8 + (-1) * z568 + (-1) * z578
  have z027 : t 0 2 7 = 0 := by linear_combination 1 * e15_7 + (-1) * z047 + (-1) * z057 + (-1) * z067 + (-1) * z078 + (-1) * z247 + (-1) * z257 + (-1) * z267 + (-1) * z278 + (-1) * z457 + (-1) * z467 + (-1) * z478 + (-1) * z567 + (-1) * z578 + (-1) * z678
  have z258 : t 2 5 8 = 0 := by linear_combination 1 * e24_5 + (-1) * z245 + (-1) * z256 + (-1) * z257 + (-1) * z456 + (-1) * z457 + (-1) * z458 + (-1) * z567 + (-1) * z568 + (-1) * z578
  have z268 : t 2 6 8 = 0 := by linear_combination 1 * e14_8 + (-1) * z258 + (-1) * z278 + (-1) * z568 + (-1) * z578 + (-1) * z678
  have z058 : t 0 5 8 = 0 := by linear_combination (-1) * d102 + 1 * z358 + 1 * z578
  have z025 : t 0 2 5 = 0 := by linear_combination 1 * e15_5 + (-1) * z045 + (-1) * z056 + (-1) * z057 + (-1) * z058 + (-1) * z245 + (-1) * z256 + (-1) * z257 + (-1) * z258 + (-1) * z456 + (-1) * z457 + (-1) * z458 + (-1) * z567 + (-1) * z568 + (-1) * z578
  have z026 : t 0 2 6 = 0 := by linear_combination 1 * e14_0 + (-1) * z025 + (-1) * z027 + (-1) * z056 + (-1) * z057 + (-1) * z067
  have z068 : t 0 6 8 = 0 := by linear_combination 1 * e15_6 + (-1) * z026 + (-1) * z046 + (-1) * z056 + (-1) * z067 + (-1) * z246 + (-1) * z256 + (-1) * z267 + (-1) * z268 + (-1) * z456 + (-1) * z467 + (-1) * z468 + (-1) * z567 + (-1) * z568 + (-1) * z678
  have z589 : t 5 8 9 = 0 := by linear_combination 1 * e16_8 + (-1) * z018 + (-1) * z028 + (-1) * z048 + (-1) * z058 + (-1) * z078 + (-1) * z089 + (-1) * z128 + (-1) * z148 + (-1) * z158 + (-1) * z178 + (-1) * z189 + (-1) * z248 + (-1) * z258 + (-1) * z278 + (-1) * z289 + (-1) * z458 + (-1) * z478 + (-1) * z489 + (-1) * z578 + (-1) * z789
  have z259 : t 2 5 9 = 0 := by linear_combination 1 * e17_5 + (-1) * z015 + (-1) * z025 + (-1) * z058 + (-1) * z059 + (-1) * z125 + (-1) * z158 + (-1) * z159 + (-1) * z258 + (-1) * z589
  have z579 : t 5 7 9 = 0 := by linear_combination 1 * e25_5 + (-1) * z015 + (-1) * z025 + (-1) * z035 + (-1) * z045 + (-1) * z056 + (-1) * z057 + (-1) * z058 + (-1) * z059 + (-1) * z125 + (-1) * z135 + (-1) * z145 + (-1) * z156 + (-1) * z157 + (-1) * z158 + (-1) * z159 + (-1) * z235 + (-1) * z245 + (-1) * z256 + (-1) * z257 + (-1) * z258 + (-1) * z259 + (-1) * z345 + (-1) * z356 + (-1) * z357 + (-1) * z358 + (-1) * z359 + (-1) * z456 + (-1) * z457 + (-1) * z458 + (-1) * z459 + (-1) * z567 + (-1) * z568 + (-1) * z569 + (-1) * z578 + (-1) * z589
  have z679 : t 6 7 9 = 0 := by linear_combination 1 * e23_9 + (-1) * z569 + (-1) * z579
  have z689 : t 6 8 9 = 0 := by linear_combination 1 * e25_8 + (-1) * z018 + (-1) * z028 + (-1) * z038 + (-1) * z048 + (-1) * z058 + (-1) * z068 + (-1) * z078 + (-1) * z089 + (-1) * z128 + (-1) * z138 + (-1) * z148 + (-1) * z158 + (-1) * z168 + (-1) * z178 + (-1) * z189 + (-1) * z238 + (-1) * z248 + (-1) * z258 + (-1) * z268 + (-1) * z278 + (-1) * z289 + (-1) * z348 + (-1) * z358 + (-1) * z368 + (-1) * z378 + (-1) * z389 + (-1) * z458 + (-1) * z468 + (-1) * z478 + (-1) * z489 + (-1) * z568 + (-1) * z578 + (-1) * z589 + (-1) * z678 + (-1) * z789
  have z269 : t 2 6 9 = 0 := by linear_combination 1 * e16_6 + (-1) * z016 + (-1) * z026 + (-1) * z046 + (-1) * z056 + (-1) * z067 + (-1) * z068 + (-1) * z069 + (-1) * z126 + (-1) * z146 + (-1) * z156 + (-1) * z167 + (-1) * z168 + (-1) * z169 + (-1) * z246 + (-1) * z256 + (-1) * z267 + (-1) * z268 + (-1) * z456 + (-1) * z467 + (-1) * z468 + (-1) * z469 + (-1) * z567 + (-1) * z568 + (-1) * z569 + (-1) * z678 + (-1) * z679 + (-1) * z689
  have z279 : t 2 7 9 = 0 := by linear_combination 1 * e14_9 + (-1) * z259 + (-1) * z269 + (-1) * z569 + (-1) * z579 + (-1) * z679
  exact ⟨z678, z027, z258, z268, z058, z025, z026, z068, z589, z259, z579, z679, z689, z269, z279⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- Certificate for the sorted third derivatives at `ρ = 1` (generated). -/
theorem cubic_core_one {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (r : A) (hr : r = 1)
    (t : Fin 10 → Fin 10 → Fin 10 → A)
    (e1_0 : E1_0 r t)
    (e1_1 : E1_1 r t)
    (e1_2 : E1_2 r t)
    (e1_4 : E1_4 r t)
    (e1_5 : E1_5 r t)
    (e1_7 : E1_7 r t)
    (e1_8 : E1_8 r t)
    (e1_9 : E1_9 r t)
    (e13_0 : E13_0 r t)
    (e13_1 : E13_1 r t)
    (e13_2 : E13_2 r t)
    (e13_7 : E13_7 r t)
    (e13_8 : E13_8 r t)
    (e13_9 : E13_9 r t)
    (e14_5 : E14_5 r t)
    (e14_2 : E14_2 r t)
    (e18_4 : E18_4 r t)
    (e20_5 : E20_5 r t)
    (e23_3 : E23_3 r t)
    (e27_8 : E27_8 r t)
    (e3_0 : E3_0 r t)
    (e3_1 : E3_1 r t)
    (e3_2 : E3_2 r t)
    (e3_3 : E3_3 r t)
    (e3_5 : E3_5 r t)
    (e3_6 : E3_6 r t)
    (e3_7 : E3_7 r t)
    (e3_9 : E3_9 r t)
    (e31_1 : E31_1 r t)
    (e31_2 : E31_2 r t)
    (e31_3 : E31_3 r t)
    (e31_6 : E31_6 r t)
    (e31_9 : E31_9 r t)
    (e32_7 : E32_7 r t)
    (e34_0 : E34_0 r t)
    (e34_2 : E34_2 r t)
    (e34_4 : E34_4 r t)
    (e34_5 : E34_5 r t)
    (e34_7 : E34_7 r t)
    (e34_8 : E34_8 r t)
    (e27_3 : E27_3 r t)
    (e4_1 : E4_1 r t)
    (e4_6 : E4_6 r t)
    (e5_0 : E5_0 r t)
    (e5_1 : E5_1 r t)
    (e32_5 : E32_5 r t)
    (e5_2 : E5_2 r t)
    (e5_3 : E5_3 r t)
    (e5_7 : E5_7 r t)
    (e14_4 : E14_4 r t)
    (e5_9 : E5_9 r t)
    (e6_0 : E6_0 r t)
    (e6_3 : E6_3 r t)
    (e6_4 : E6_4 r t)
    (e6_5 : E6_5 r t)
    (e6_6 : E6_6 r t)
    (e6_7 : E6_7 r t)
    (e6_8 : E6_8 r t)
    (e6_9 : E6_9 r t)
    (e7_1 : E7_1 r t)
    (e32_0 : E32_0 r t)
    (e7_2 : E7_2 r t)
    (e7_3 : E7_3 r t)
    (e7_6 : E7_6 r t)
    (e7_7 : E7_7 r t)
    (e18_7 : E18_7 r t)
    (e8_5 : E8_5 r t)
    (e4_5 : E4_5 r t)
    (p1_9 : t 0 1 9 + t 1 2 9 + t 1 3 9 + t 1 4 9 + t 1 5 9 + 2 * t 1 6 9 + 2 * t 1 7 9 + 2 * t 1 8
          9 = 0)
    (e4_7 : E4_7 r t)
    (e24_9 : E24_9 r t)
    (e17_4 : E17_4 r t)
    (p4_9 : t 0 4 9 + t 1 4 9 + t 2 4 9 + t 3 4 9 + t 4 5 9 + 2 * t 4 6 9 + 2 * t 4 7 9 + 2 * t 4 8
          9 = 0)
    (e18_6 : E18_6 r t)
    (p4_6 : t 0 4 6 + t 1 4 6 + t 2 4 6 + t 3 4 6 + t 4 5 6 + 2 * t 4 6 7 + 2 * t 4 6 8 + 2 * t 4 6
          9 = 0)
    (e8_4 : E8_4 r t)
    (e4_4 : E4_4 r t)
    (e25_4 : E25_4 r t)
    (e32_9 : E32_9 r t)
    (e17_1 : E17_1 r t)
    (e4_0 : E4_0 r t)
    (e4_8 : E4_8 r t)
    (e8_0 : E8_0 r t)
    (e26_1 : E26_1 r t)
    (e8_7 : E8_7 r t)
    (e23_1 : E23_1 r t)
    (e24_1 : E24_1 r t)
    (e15_1 : E15_1 r t)
    (e16_0 : E16_0 r t)
    (p0_9 : t 0 1 9 + t 0 2 9 + t 0 3 9 + t 0 4 9 + t 0 5 9 + 2 * t 0 6 9 + 2 * t 0 7 9 + 2 * t 0 8
          9 = 0)
    (e16_8 : E16_8 r t)
    (e17_8 : E17_8 r t)
    (e25_8 : E25_8 r t)
    (e14_9 : E14_9 r t)
    (e23_9 : E23_9 r t)
    (e27_6 : E27_6 r t)
    (p6_8 : t 0 6 8 + t 1 6 8 + t 2 6 8 + t 3 6 8 + t 4 6 8 + t 5 6 8 + 2 * t 6 7 8 + 2 * t 6 8 9 =
          0)
    (e27_7 : E27_7 r t)
    (e15_3 : E15_3 r t)
    (e14_3 : E14_3 r t)
    (p2_3 : t 0 2 3 + t 1 2 3 + t 2 3 4 + t 2 3 5 + 2 * t 2 3 6 + 2 * t 2 3 7 + 2 * t 2 3 8 + 2 * t
          2 3 9 = 0)
    (p3_5 : t 0 3 5 + t 1 3 5 + t 2 3 5 + t 3 4 5 + 2 * t 3 5 6 + 2 * t 3 5 7 + 2 * t 3 5 8 + 2 * t
          3 5 9 = 0)
    (e14_8 : E14_8 r t)
    (e24_6 : E24_6 r t)
    (e15_7 : E15_7 r t)
    (e23_8 : E23_8 r t)
    (p0_8 : t 0 1 8 + t 0 2 8 + t 0 3 8 + t 0 4 8 + t 0 5 8 + 2 * t 0 6 8 + 2 * t 0 7 8 + 2 * t 0 8
          9 = 0)
    (e23_0 : E23_0 r t)
    (p0_7 : t 0 1 7 + t 0 2 7 + t 0 3 7 + t 0 4 7 + t 0 5 7 + 2 * t 0 6 7 + 2 * t 0 7 8 + 2 * t 0 7
          9 = 0)
    (e15_5 : E15_5 r t)
    (e24_5 : E24_5 r t)
    (p5_8 : t 0 5 8 + t 1 5 8 + t 2 5 8 + t 3 5 8 + t 4 5 8 + 2 * t 5 6 8 + 2 * t 5 7 8 + 2 * t 5 8
          9 = 0)
    (e27_5 : E27_5 r t)
    (e26_3 : E26_3 r t)
    (p0_3 : t 0 1 3 + t 0 2 3 + t 0 3 4 + t 0 3 5 + 2 * t 0 3 6 + 2 * t 0 3 7 + 2 * t 0 3 8 + 2 * t
          0 3 9 = 0)
    (p3_7 : t 0 3 7 + t 1 3 7 + t 2 3 7 + t 3 4 7 + t 3 5 7 + 2 * t 3 6 7 + 2 * t 3 7 8 + 2 * t 3 7
          9 = 0)
    (e14_0 : E14_0 r t)
    (e15_6 : E15_6 r t)
    (e17_5 : E17_5 r t)
    (e25_5 : E25_5 r t)
    (e16_6 : E16_6 r t)
    :
    t 0 1 2 = 0 ∧ t 0 1 3 = 0 ∧ t 0 1 4 = 0 ∧ t 0 1 5 = 0 ∧ t 0 1 6 = 0 ∧ t 0 1 7 = 0 ∧ t 0 1 8 = 0
          ∧ t 0 1 9 = 0 ∧ t 0 2 3 = 0 ∧ t 0 2 4 = 0 ∧ t 0 2 5 = 0 ∧ t 0 2 6 = 0 ∧ t 0 2 7 = 0 ∧ t 0
          2 8 = 0 ∧ t 0 2 9 = 0 ∧ t 0 3 4 = 0 ∧ t 0 3 5 = 0 ∧ t 0 3 6 = 0 ∧ t 0 3 7 = 0 ∧ t 0 3 8 =
          0 ∧ t 0 3 9 = 0 ∧ t 0 4 5 = 0 ∧ t 0 4 6 = 0 ∧ t 0 4 7 = 0 ∧ t 0 4 8 = 0 ∧ t 0 4 9 = 0 ∧ t
          0 5 6 = 0 ∧ t 0 5 7 = 0 ∧ t 0 5 8 = 0 ∧ t 0 5 9 = 0 ∧ t 0 6 7 = 0 ∧ t 0 6 8 = 0 ∧ t 0 6 9
          = 0 ∧ t 0 7 8 = 0 ∧ t 0 7 9 = 0 ∧ t 0 8 9 = 0 ∧ t 1 2 3 = 0 ∧ t 1 2 4 = 0 ∧ t 1 2 5 = 0 ∧
          t 1 2 6 = 0 ∧ t 1 2 7 = 0 ∧ t 1 2 8 = 0 ∧ t 1 2 9 = 0 ∧ t 1 3 4 = 0 ∧ t 1 3 5 = 0 ∧ t 1 3
          6 = 0 ∧ t 1 3 7 = 0 ∧ t 1 3 8 = 0 ∧ t 1 3 9 = 0 ∧ t 1 4 5 = 0 ∧ t 1 4 6 = 0 ∧ t 1 4 7 = 0
          ∧ t 1 4 8 = 0 ∧ t 1 4 9 = 0 ∧ t 1 5 6 = 0 ∧ t 1 5 7 = 0 ∧ t 1 5 8 = 0 ∧ t 1 5 9 = 0 ∧ t 1
          6 7 = 0 ∧ t 1 6 8 = 0 ∧ t 1 6 9 = 0 ∧ t 1 7 8 = 0 ∧ t 1 7 9 = 0 ∧ t 1 8 9 = 0 ∧ t 2 3 4 =
          0 ∧ t 2 3 5 = 0 ∧ t 2 3 6 = 0 ∧ t 2 3 7 = 0 ∧ t 2 3 8 = 0 ∧ t 2 3 9 = 0 ∧ t 2 4 5 = 0 ∧ t
          2 4 6 = 0 ∧ t 2 4 7 = 0 ∧ t 2 4 8 = 0 ∧ t 2 4 9 = 0 ∧ t 2 5 6 = 0 ∧ t 2 5 7 = 0 ∧ t 2 5 8
          = 0 ∧ t 2 5 9 = 0 ∧ t 2 6 7 = 0 ∧ t 2 6 8 = 0 ∧ t 2 6 9 = 0 ∧ t 2 7 8 = 0 ∧ t 2 7 9 = 0 ∧
          t 2 8 9 = 0 ∧ t 3 4 5 = 0 ∧ t 3 4 6 = 0 ∧ t 3 4 7 = 0 ∧ t 3 4 8 = 0 ∧ t 3 4 9 = 0 ∧ t 3 5
          6 = 0 ∧ t 3 5 7 = 0 ∧ t 3 5 8 = 0 ∧ t 3 5 9 = 0 ∧ t 3 6 7 = 0 ∧ t 3 6 8 = 0 ∧ t 3 6 9 = 0
          ∧ t 3 7 8 = 0 ∧ t 3 7 9 = 0 ∧ t 3 8 9 = 0 ∧ t 4 5 6 = 0 ∧ t 4 5 7 = 0 ∧ t 4 5 8 = 0 ∧ t 4
          5 9 = 0 ∧ t 4 6 7 = 0 ∧ t 4 6 8 = 0 ∧ t 4 6 9 = 0 ∧ t 4 7 8 = 0 ∧ t 4 7 9 = 0 ∧ t 4 8 9 =
          0 ∧ t 5 6 7 = 0 ∧ t 5 6 8 = 0 ∧ t 5 6 9 = 0 ∧ t 5 7 8 = 0 ∧ t 5 7 9 = 0 ∧ t 5 8 9 = 0 ∧ t
          6 7 8 = 0 ∧ t 6 7 9 = 0 ∧ t 6 8 9 = 0 ∧ t 7 8 9 = 0 := by
  obtain ⟨z036, z136, z236, z346, z356, z367, z368, z369, z056, z156, z256, z567, z568, z569, z257,
        z267, z049, z456, z357, z089, z048, z148, z248, z348, z458, z468, z478, z489, z147, z247,
        z347, z467, z479, z178, z039, z239, z349, z359, z379, z389⟩ := cubic_core_one_0 r hr t e1_0
        e1_1 e1_2 e1_4 e1_5 e1_7 e1_8 e1_9 e13_0 e13_1 e13_2 e13_7 e13_8 e13_9 e14_5 e14_2 e18_4
        e20_5 e23_3 e27_8 e3_0 e3_1 e3_2 e3_3 e3_5 e3_6 e3_7 e3_9 e31_1 e31_2 e31_3 e31_6 e31_9
        e32_7 e34_0 e34_2 e34_4 e34_5 e34_7 e34_8
  obtain ⟨z038, z139, z169, z045, z145, z158, z245, z345, z457, z246, z459, z012, z123, z124, z125,
        z126, z127, z128, z129, z014, z018, z024, z034, z046, z047, z079, z135, z159, d3, d5, z469,
        z069, z146, z134, z149, z249, z234, z189, z019⟩ := cubic_core_one_1 r hr t e27_3 z039 z389
        e4_1 e4_6 z136 z369 e5_0 e5_1 e32_5 z458 e5_2 e5_3 e5_7 e14_4 z247 z456 z467 e5_9 e6_0 e6_3
        e6_4 e6_5 e6_6 e6_7 e6_8 e6_9 e7_1 e32_0 z048 e7_2 e7_3 e7_6 e7_7 e18_7 z479 e8_5 z156 z356
        e4_5 z359 p1_9 e4_7 z379 e24_9 e17_4 z569 z049 z148 z248 p4_9 z349 z489 e18_6 p4_6 z346 z468
        e8_4 e4_4 e25_4 z147 z347 z348 z478 e32_9 e17_1
  obtain ⟨z013, z138, z016, z137, z179, z017, z167, z157, z168, z015, d10, d37, d41, d43, d63, d66,
        d71, d74, d80, d82, d85, d86, d88⟩ := cubic_core_one_2 r hr t e4_0 z019 z039 e4_8 z189 z389
        e8_0 z036 d3 z149 e4_7 z379 e26_1 z012 z018 z127 z128 z129 z178 e8_7 z367 e23_1 z156 e24_1
        z124 z125 z126 z145 z146 z147 z148 z158 e15_1 z014 e16_0 p0_9 z024 z045 z047 z048 z079 z089
        z069 e16_8 e17_8 z248 z458 z478 z489 e25_8 z038 z348 z368 z468 z568 d5 z469 e14_9 e23_9 z569
        e27_6 p6_8 e27_7 e15_3 e14_3 z034 z234 z345 z346 z347 p2_3 z123 z236 z239 z356 z357 p3_5
        z135 z359 e14_8 e24_6 z246 z256 z267 z456 z467 z567 e15_7 e23_8 z247 z257 z457 p0_8 e23_0
        z056 p0_7 e15_5 e24_5 z245 p5_8
  obtain ⟨z278, d102, z059, z029, z358, z378, z238, z037, z237, z235, z023, z035, z057, z067, z078,
        z789, z028, z289, z578⟩ := cubic_core_one_3 r hr t d85 d10 d66 d71 e27_5 d82 d74 d86 d88
        p0_9 z019 z039 z049 z069 z079 z089 e26_3 d41 z013 z038 z123 z137 z138 z139 z239 z379 z389
        d37 p0_3 z034 z036 p3_7 z347 z357 z367 d43 e14_3 z236 z356 e15_3 z234 z345 z346 z348 z368
        d63 d80 e23_0 z056 e27_7 e17_8 z018 z128 z189
  obtain ⟨z678, z027, z258, z268, z058, z025, z026, z068, z589, z259, z579, z679, z689, z269, z279⟩
        := cubic_core_one_4 r hr t e23_8 z568 z578 e15_7 z047 z057 z067 z078 z247 z257 z267 z278
        z457 z467 z478 z567 e24_5 z245 z256 z456 z458 e14_8 d102 z358 e15_5 z045 z056 e14_0 e15_6
        z046 z246 z468 e16_8 z018 z028 z048 z089 z128 z148 z158 z178 z189 z248 z289 z489 z789 e17_5
        z015 z059 z125 z159 e25_5 z035 z135 z145 z156 z157 z235 z345 z356 z357 z359 z459 z569 e23_9
        e25_8 z038 z138 z168 z238 z348 z368 z378 z389 e16_6 z016 z069 z126 z146 z167 z169 z469 e14_9
  exact ⟨z012, z013, z014, z015, z016, z017, z018, z019, z023, z024, z025, z026, z027, z028, z029,
        z034, z035, z036, z037, z038, z039, z045, z046, z047, z048, z049, z056, z057, z058, z059,
        z067, z068, z069, z078, z079, z089, z123, z124, z125, z126, z127, z128, z129, z134, z135,
        z136, z137, z138, z139, z145, z146, z147, z148, z149, z156, z157, z158, z159, z167, z168,
        z169, z178, z179, z189, z234, z235, z236, z237, z238, z239, z245, z246, z247, z248, z249,
        z256, z257, z258, z259, z267, z268, z269, z278, z279, z289, z345, z346, z347, z348, z349,
        z356, z357, z358, z359, z367, z368, z369, z378, z379, z389, z456, z457, z458, z459, z467,
        z468, z469, z478, z479, z489, z567, z568, z569, z578, z579, z589, z678, z679, z689, z789⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- At `ρ = 1`: a multiaffine semi-invariant killed by `∂_{p*}` has all sorted third derivatives zero. -/
theorem cubic_zero_one_of_dd [CharZero K] {κ : K} {P : MvPolynomial (Fin 10) K} (hMA : IsMA P)
    (hSI : SemiInv 1 κ P) (hD : dd (pstar 1) P = 0) :
    ∀ a b c : Fin 10, a < b → b < c → T3 P a b c = 0 := by
  obtain ⟨hF1, hF3, hF4, hF5, hF6, hF7, hF8, hF13, hF14, hF15, hF16, hF17, hF18, hF20, hF23, hF24,
        hF25, hF26, hF27, hF28, hF29, hF31, hF32, hF34⟩ := flats (ρ := 1) one_ne_zero hMA hSI
  obtain ⟨e1_0, e1_1, e1_2, e1_4, e1_5, e1_7, e1_8, e1_9⟩ := rows1 (ρ := 1) hMA hF1
  obtain ⟨e3_0, e3_1, e3_2, e3_3, e3_5, e3_6, e3_7, e3_9⟩ := rows3 (ρ := 1) hMA hF3
  obtain ⟨e4_0, e4_1, e4_4, e4_5, e4_6, e4_7, e4_8⟩ := rows4 (ρ := 1) hMA hF4
  obtain ⟨e5_0, e5_1, e5_2, e5_3, e5_6, e5_7, e5_9⟩ := rows5 (ρ := 1) hMA hF5
  obtain ⟨e6_0, e6_3, e6_4, e6_5, e6_6, e6_7, e6_8, e6_9⟩ := rows6 (ρ := 1) hMA hF6
  obtain ⟨e7_1, e7_2, e7_3, e7_6, e7_7, e7_9⟩ := rows7 (ρ := 1) hMA hF7
  obtain ⟨e8_0, e8_4, e8_5, e8_7⟩ := rows8 (ρ := 1) hMA hF8
  obtain ⟨e13_0, e13_1, e13_2, e13_7, e13_8, e13_9⟩ := rows13 (ρ := 1) hMA hF13
  obtain ⟨e14_0, e14_2, e14_3, e14_4, e14_5, e14_8, e14_9⟩ := rows14 (ρ := 1) hMA hF14
  obtain ⟨e15_1, e15_3, e15_5, e15_6, e15_7⟩ := rows15 (ρ := 1) hMA hF15
  obtain ⟨e16_0, e16_6, e16_8⟩ := rows16 (ρ := 1) hMA hF16
  obtain ⟨e17_1, e17_4, e17_5, e17_8⟩ := rows17 (ρ := 1) hMA hF17
  obtain ⟨e18_4, e18_6, e18_7⟩ := rows18 (ρ := 1) hMA hF18
  obtain e20_5 := rows20 (ρ := 1) hMA hF20
  obtain ⟨e23_0, e23_1, e23_3, e23_8, e23_9⟩ := rows23 (ρ := 1) hMA hF23
  obtain ⟨e24_0, e24_1, e24_3, e24_5, e24_6, e24_9⟩ := rows24 (ρ := 1) hMA hF24
  obtain ⟨e25_3, e25_4, e25_5, e25_8⟩ := rows25 (ρ := 1) hMA hF25
  obtain ⟨e26_1, e26_3⟩ := rows26 (ρ := 1) hMA hF26
  obtain ⟨e27_3, e27_5, e27_6, e27_7, e27_8⟩ := rows27 (ρ := 1) hMA hF27
  obtain ⟨e31_1, e31_2, e31_3, e31_6, e31_9⟩ := rows31 (ρ := 1) hMA hF31
  obtain ⟨e32_0, e32_5, e32_7, e32_9⟩ := rows32 (ρ := 1) hMA hF32
  obtain ⟨e34_0, e34_2, e34_4, e34_5, e34_7, e34_8⟩ := rows34 (ρ := 1) hMA hF34
  have p1_9 : T3 P 0 1 9 + T3 P 1 2 9 + T3 P 1 3 9 + T3 P 1 4 9 + T3 P 1 5 9 + 2 * T3 P 1 6 9 + 2 *
        T3 P 1 7 9 + 2 * T3 P 1 8 9 = 0 := by
    prow_tac hMA hD 1 9
  have p4_9 : T3 P 0 4 9 + T3 P 1 4 9 + T3 P 2 4 9 + T3 P 3 4 9 + T3 P 4 5 9 + 2 * T3 P 4 6 9 + 2 *
        T3 P 4 7 9 + 2 * T3 P 4 8 9 = 0 := by
    prow_tac hMA hD 4 9
  have p4_6 : T3 P 0 4 6 + T3 P 1 4 6 + T3 P 2 4 6 + T3 P 3 4 6 + T3 P 4 5 6 + 2 * T3 P 4 6 7 + 2 *
        T3 P 4 6 8 + 2 * T3 P 4 6 9 = 0 := by
    prow_tac hMA hD 4 6
  have p0_9 : T3 P 0 1 9 + T3 P 0 2 9 + T3 P 0 3 9 + T3 P 0 4 9 + T3 P 0 5 9 + 2 * T3 P 0 6 9 + 2 *
        T3 P 0 7 9 + 2 * T3 P 0 8 9 = 0 := by
    prow_tac hMA hD 0 9
  have p6_8 : T3 P 0 6 8 + T3 P 1 6 8 + T3 P 2 6 8 + T3 P 3 6 8 + T3 P 4 6 8 + T3 P 5 6 8 + 2 * T3 P
        6 7 8 + 2 * T3 P 6 8 9 = 0 := by
    prow_tac hMA hD 6 8
  have p2_3 : T3 P 0 2 3 + T3 P 1 2 3 + T3 P 2 3 4 + T3 P 2 3 5 + 2 * T3 P 2 3 6 + 2 * T3 P 2 3 7 +
        2 * T3 P 2 3 8 + 2 * T3 P 2 3 9 = 0 := by
    prow_tac hMA hD 2 3
  have p3_5 : T3 P 0 3 5 + T3 P 1 3 5 + T3 P 2 3 5 + T3 P 3 4 5 + 2 * T3 P 3 5 6 + 2 * T3 P 3 5 7 +
        2 * T3 P 3 5 8 + 2 * T3 P 3 5 9 = 0 := by
    prow_tac hMA hD 3 5
  have p0_8 : T3 P 0 1 8 + T3 P 0 2 8 + T3 P 0 3 8 + T3 P 0 4 8 + T3 P 0 5 8 + 2 * T3 P 0 6 8 + 2 *
        T3 P 0 7 8 + 2 * T3 P 0 8 9 = 0 := by
    prow_tac hMA hD 0 8
  have p0_7 : T3 P 0 1 7 + T3 P 0 2 7 + T3 P 0 3 7 + T3 P 0 4 7 + T3 P 0 5 7 + 2 * T3 P 0 6 7 + 2 *
        T3 P 0 7 8 + 2 * T3 P 0 7 9 = 0 := by
    prow_tac hMA hD 0 7
  have p5_8 : T3 P 0 5 8 + T3 P 1 5 8 + T3 P 2 5 8 + T3 P 3 5 8 + T3 P 4 5 8 + 2 * T3 P 5 6 8 + 2 *
        T3 P 5 7 8 + 2 * T3 P 5 8 9 = 0 := by
    prow_tac hMA hD 5 8
  have p0_3 : T3 P 0 1 3 + T3 P 0 2 3 + T3 P 0 3 4 + T3 P 0 3 5 + 2 * T3 P 0 3 6 + 2 * T3 P 0 3 7 +
        2 * T3 P 0 3 8 + 2 * T3 P 0 3 9 = 0 := by
    prow_tac hMA hD 0 3
  have p3_7 : T3 P 0 3 7 + T3 P 1 3 7 + T3 P 2 3 7 + T3 P 3 4 7 + T3 P 3 5 7 + 2 * T3 P 3 6 7 + 2 *
        T3 P 3 7 8 + 2 * T3 P 3 7 9 = 0 := by
    prow_tac hMA hD 3 7
  obtain ⟨z012, z013, z014, z015, z016, z017, z018, z019, z023, z024, z025, z026, z027, z028, z029,
        z034, z035, z036, z037, z038, z039, z045, z046, z047, z048, z049, z056, z057, z058, z059,
        z067, z068, z069, z078, z079, z089, z123, z124, z125, z126, z127, z128, z129, z134, z135,
        z136, z137, z138, z139, z145, z146, z147, z148, z149, z156, z157, z158, z159, z167, z168,
        z169, z178, z179, z189, z234, z235, z236, z237, z238, z239, z245, z246, z247, z248, z249,
        z256, z257, z258, z259, z267, z268, z269, z278, z279, z289, z345, z346, z347, z348, z349,
        z356, z357, z358, z359, z367, z368, z369, z378, z379, z389, z456, z457, z458, z459, z467,
        z468, z469, z478, z479, z489, z567, z568, z569, z578, z579, z589, z678, z679, z689, z789⟩ :=
        cubic_core_one (C (1 : K)) C_1 (T3 P) e1_0 e1_1 e1_2 e1_4 e1_5 e1_7 e1_8 e1_9 e13_0 e13_1
        e13_2 e13_7 e13_8 e13_9 e14_5 e14_2 e18_4 e20_5 e23_3 e27_8 e3_0 e3_1 e3_2 e3_3 e3_5 e3_6
        e3_7 e3_9 e31_1 e31_2 e31_3 e31_6 e31_9 e32_7 e34_0 e34_2 e34_4 e34_5 e34_7 e34_8 e27_3 e4_1
        e4_6 e5_0 e5_1 e32_5 e5_2 e5_3 e5_7 e14_4 e5_9 e6_0 e6_3 e6_4 e6_5 e6_6 e6_7 e6_8 e6_9 e7_1
        e32_0 e7_2 e7_3 e7_6 e7_7 e18_7 e8_5 e4_5 p1_9 e4_7 e24_9 e17_4 p4_9 e18_6 p4_6 e8_4 e4_4
        e25_4 e32_9 e17_1 e4_0 e4_8 e8_0 e26_1 e8_7 e23_1 e24_1 e15_1 e16_0 p0_9 e16_8 e17_8 e25_8
        e14_9 e23_9 e27_6 p6_8 e27_7 e15_3 e14_3 p2_3 p3_5 e14_8 e24_6 e15_7 e23_8 p0_8 e23_0 p0_7
        e15_5 e24_5 p5_8 e27_5 e26_3 p0_3 p3_7 e14_0 e15_6 e17_5 e25_5 e16_6
  intro a b c hab hbc
  fin_cases a <;> fin_cases b <;> try (exact absurd hab (by decide))
  all_goals fin_cases c <;> try (exact absurd hbc (by decide))
  exacts [z012, z013, z014, z015, z016, z017, z018, z019, z023, z024, z025, z026, z027, z028, z029,
        z034, z035, z036, z037, z038, z039, z045, z046, z047, z048, z049, z056, z057, z058, z059,
        z067, z068, z069, z078, z079, z089, z123, z124, z125, z126, z127, z128, z129, z134, z135,
        z136, z137, z138, z139, z145, z146, z147, z148, z149, z156, z157, z158, z159, z167, z168,
        z169, z178, z179, z189, z234, z235, z236, z237, z238, z239, z245, z246, z247, z248, z249,
        z256, z257, z258, z259, z267, z268, z269, z278, z279, z289, z345, z346, z347, z348, z349,
        z356, z357, z358, z359, z367, z368, z369, z378, z379, z389, z456, z457, z458, z459, z467,
        z468, z469, z478, z479, z489, z567, z568, z569, z578, z579, z589, z678, z679, z689, z789]


/-- `ρ = 1`, every degree, by induction on the degree with `∂_{p*}`. -/
theorem eq_zero_of_aeval_m3Sub_one [CharZero K] : ∀ (n : ℕ) {κ : K} {P : MvPolynomial (Fin 10) K},
    P.IsHomogeneous n → IsMA P → SemiInv 1 κ P → aeval (m3Sub (1 : K)) P = 0 → P = 0 := by
  intro n
  induction n with
  | zero =>
    intro κ P hhom hMA hSI h3
    exact eq_zero_of_aeval_m3Sub_low one_ne_zero (by omega) hhom hMA hSI h3
  | succ m ih =>
    intro κ P hhom hMA hSI h3
    by_cases hm : m + 1 ≤ 2
    · exact eq_zero_of_aeval_m3Sub_low one_ne_zero hm hhom hMA hSI h3
    · have hD : dd (pstar 1) P = 0 :=
        ih (isHomogeneous_dd hhom _) (isMA_dd hMA _) (semiInv_dd_pstar hSI)
          (aeval_m3Sub_dd_pstar h3)
      exact eq_zero_of_T3 (by omega) hhom hMA (cubic_zero_one_of_dd hMA hSI hD)

/-- **No semi-invariant of `M` vanishes on the image of the middle face `3`**, for
`ρ ∉ {0, -1}`. -/
theorem eq_zero_of_aeval_m3Sub [CharZero K] {ρ κ : K} (hρ0 : ρ ≠ 0) (hρm1 : ρ ≠ -1)
    {P : MvPolynomial (Fin 10) K} {n : ℕ} (hhom : P.IsHomogeneous n) (hMA : IsMA P)
    (hSI : SemiInv ρ κ P) (h3 : aeval (m3Sub ρ) P = 0) : P = 0 := by
  by_cases hρ1 : ρ = 1
  · subst hρ1
    exact eq_zero_of_aeval_m3Sub_one n hhom hMA hSI h3
  · by_cases hn : n ≤ 2
    · exact eq_zero_of_aeval_m3Sub_low hρ0 hn hhom hMA hSI h3
    · exact noHighSemiInv hρ0 hρ1 hρm1 κ P n (by omega) hhom hMA hSI

end IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03Exc
