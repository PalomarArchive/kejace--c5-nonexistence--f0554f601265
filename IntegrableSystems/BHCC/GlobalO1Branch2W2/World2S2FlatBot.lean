module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatOrder2

/-!
# World II, Subcase S2, case (A), proportional stratum: blow-up along `x₀ + ε²` (lane S2Y)

**Subcase S2 is OPEN.** This module shrinks the residual `HypWorldIIS2FifthFlatProp` of lane S2X.

In the proportional stratum of case (A), at a generic pole triple `(x₀, x₁, x₂)` the weight-3
restrictions are `topA = p_A b₁ + q_A b₂`, `topB = p_B b₁ + q_B b₂` with proportional coordinate
vectors, so the order-2 blow-up of S2X at `x₀` gives five equal lower limits. Here the bottom value
moves with the weight-3 data: initial data `(x₀ + ε²; x₁⁵; x₂¹⁰; x₃ + ε u)`. On lower face `j` the
slope and the constant term are `ε² (ρ_A + Ω_A(u⁽ʲ⁾)) + O(ε³)` and `ε² (ρ_B + Ω_B(u⁽ʲ⁾)) + O(ε³)`,
with `ρ_A = α(x₁, x₂, x₃)`, `ρ_B = β(x₁, x₂, x₃)` (the bottom derivatives of the layer slope and
constant term). The Jacobian of the five limits `−(ρ_B + Ω_B)/(ρ_A + Ω_A)` is the Jacobian of the
five quadrics `D₁ b₁(u⁽ʲ⁾) + D₂ b₂(u⁽ʲ⁾)`, `D₁ = p_A ρ_B − p_B ρ_A`, `D₂ = q_A ρ_B − q_B ρ_A`; two
explicit integer witnesses show that it has full rank whenever `(D₁, D₂) ≠ 0`
(`algIndep_order2_bot`).

* `topPropAt_of_poleTriple_of_order2_bot`: at a pole triple with `topA`, `topB` of order 2 on the
  diagonal and proportional, if `β(x₁,x₂,x₃)·topA ≠ α(x₁,x₂,x₃)·topB` (as functions on `K⁴`), then
  `TopPropAt P x₁ x₂ x₃`.
* `HypWorldIIS2FifthFlatPropBot` (**OPEN**, strictly narrower than `HypWorldIIS2FifthFlatProp`):
  additionally `β(x₁,x₂,x₃)·topA = α(x₁,x₂,x₃)·topB` at every generic pole point, i.e. `Q`
  vanishes on the whole pole profile `(ψ(x₁,x₂); x₁⁴; x₂⁶; y; φ(x₂,x₃))` for every `x₃`.
* `hypWorldIIS2FifthFlatProp_of_top_of_bot`: `HypWorldIIS2FifthTop K →
  HypWorldIIS2FifthFlatPropBot K → HypWorldIIS2FifthFlatProp K`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section Jacobian

variable {K : Type*} [Field K]

private theorem eval_pderiv_b1Face_fb (i : Fin 5) (e : Edge5) (u : Edge5 → K) :
    MvPolynomial.eval u (pderiv e (b1Face i)) =
      (if e = edge5Of i 0 then u (edge5Of i 2) - u (edge5Of i 3) else 0) +
      (if e = edge5Of i 1 then -(u (edge5Of i 2) - u (edge5Of i 3)) else 0) +
      (if e = edge5Of i 2 then u (edge5Of i 0) - u (edge5Of i 1) else 0) +
      (if e = edge5Of i 3 then -(u (edge5Of i 0) - u (edge5Of i 1)) else 0) := by
  simp only [b1Face, Derivation.leibniz, map_sub, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X]
  have hpi (m : Fin 4) : MvPolynomial.eval u
      (Pi.single (M := fun _ ↦ MvPolynomial Edge5 K) e 1 (edge5Of i m)) =
      if e = edge5Of i m then 1 else 0 := by
    by_cases he : e = edge5Of i m
    · subst he; simp
    · simp [Ne.symm he, he]
  rw [hpi 0, hpi 1, hpi 2, hpi 3]
  split_ifs <;> ring

private theorem eval_pderiv_b2Face_fb (i : Fin 5) (e : Edge5) (u : Edge5 → K) :
    MvPolynomial.eval u (pderiv e (b2Face i)) =
      (if e = edge5Of i 0 then u (edge5Of i 1) - u (edge5Of i 3) else 0) +
      (if e = edge5Of i 1 then u (edge5Of i 0) - u (edge5Of i 2) else 0) +
      (if e = edge5Of i 2 then -(u (edge5Of i 1) - u (edge5Of i 3)) else 0) +
      (if e = edge5Of i 3 then -(u (edge5Of i 0) - u (edge5Of i 2)) else 0) := by
  simp only [b2Face, Derivation.leibniz, map_sub, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X]
  have hpi (m : Fin 4) : MvPolynomial.eval u
      (Pi.single (M := fun _ ↦ MvPolynomial Edge5 K) e 1 (edge5Of i m)) =
      if e = edge5Of i m then 1 else 0 := by
    by_cases he : e = edge5Of i m
    · subst he; simp
    · simp [Ne.symm he, he]
  rw [hpi 0, hpi 1, hpi 2, hpi 3]
  split_ifs <;> ring

/-- Integer `∂_e b₁(u⁽ⁱ⁾)` at an integer point. -/
private def d1Int (v : Edge5 → ℤ) (i : Fin 5) (e : Edge5) : ℤ :=
  (if e = edge5Of i 0 then v (edge5Of i 2) - v (edge5Of i 3) else 0) +
  (if e = edge5Of i 1 then -(v (edge5Of i 2) - v (edge5Of i 3)) else 0) +
  (if e = edge5Of i 2 then v (edge5Of i 0) - v (edge5Of i 1) else 0) +
  (if e = edge5Of i 3 then -(v (edge5Of i 0) - v (edge5Of i 1)) else 0)

/-- Integer `∂_e b₂(u⁽ⁱ⁾)` at an integer point. -/
private def d2Int (v : Edge5 → ℤ) (i : Fin 5) (e : Edge5) : ℤ :=
  (if e = edge5Of i 0 then v (edge5Of i 1) - v (edge5Of i 3) else 0) +
  (if e = edge5Of i 1 then v (edge5Of i 0) - v (edge5Of i 2) else 0) +
  (if e = edge5Of i 2 then -(v (edge5Of i 1) - v (edge5Of i 3)) else 0) +
  (if e = edge5Of i 3 then -(v (edge5Of i 0) - v (edge5Of i 2)) else 0)

private theorem eval_pderiv_b1Face_int (v : Edge5 → ℤ) (i : Fin 5) (e : Edge5) :
    MvPolynomial.eval (fun e ↦ (v e : K)) (pderiv e (b1Face i)) = (d1Int v i e : K) := by
  rw [eval_pderiv_b1Face_fb, d1Int]
  push_cast
  rfl

private theorem eval_pderiv_b2Face_int (v : Edge5 → ℤ) (i : Fin 5) (e : Edge5) :
    MvPolynomial.eval (fun e ↦ (v e : K)) (pderiv e (b2Face i)) = (d2Int v i e : K) := by
  rw [eval_pderiv_b2Face_fb, d2Int]
  push_cast
  rfl

/-- Second integer witness `(0,1)↦0, (0,2)↦1, (0,3)↦2, (0,4)↦1, (1,2)↦2, (1,3)↦0, (1,4)↦2,
(2,3)↦2, (2,4)↦1, (3,4)↦2`. -/
private def wit2 (e : Edge5) : ℤ :=
  match e.1.1.val, e.1.2.val with
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 1
  | 1, 2 => 2 | 1, 3 => 0 | 1, 4 => 2
  | 2, 3 => 2 | 2, 4 => 1
  | _, _ => 2

/-- Columns `(0,4), (1,2), (1,3), (2,3), (2,4)` for the second witness. -/
private def cols2 : Fin 5 → Edge5
  | 0 => ⟨(0, 4), by decide⟩
  | 1 => ⟨(1, 2), by decide⟩
  | 2 => ⟨(1, 3), by decide⟩
  | 3 => ⟨(2, 3), by decide⟩
  | 4 => ⟨(2, 4), by decide⟩

private theorem d1_wit1 : (Matrix.of fun i k ↦ d1Int w3WitnessInt i (w3WitnessCols k)) =
    !![1, -1, -2, 2, 0; 4, 0, 0, 0, -4; 0, -3, 0, 0, 3; 0, 0, -2, 0, 0; 0, 0, 0, 1, 0] := by
  decide

private theorem d2_wit1 : (Matrix.of fun i k ↦ d2Int w3WitnessInt i (w3WitnessCols k)) =
    !![1, -2, -1, 2, 0; 3, 0, 0, 0, -4; 0, -1, 0, 0, 1; 0, 0, 1, 0, 0; 0, 0, 0, -3, 0] := by
  decide

private theorem d1_wit2 : (Matrix.of fun i k ↦ d1Int wit2 i (cols2 k)) =
    !![1, 0, 0, 0, 0; 0, 2, -2, 0, 0; 0, -1, 0, -1, 1; 0, 0, 0, 2, 0; -1, 0, 0, 0, -1] := by
  decide

private theorem d2_wit2 : (Matrix.of fun i k ↦ d2Int wit2 i (cols2 k)) =
    !![2, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, -1, 0, -1, 1; 0, 0, 0, 2, 0; 0, 0, 0, 0, 0] := by
  decide

private theorem det_wit1 (D₁ D₂ : K) :
    (Matrix.of fun i k : Fin 5 ↦
      -(D₁ * ((!![1, -1, -2, 2, 0; 4, 0, 0, 0, -4; 0, -3, 0, 0, 3; 0, 0, -2, 0, 0;
          0, 0, 0, 1, 0] : Matrix (Fin 5) (Fin 5) ℤ) i k : K) +
        D₂ * ((!![1, -2, -1, 2, 0; 3, 0, 0, 0, -4; 0, -1, 0, 0, 1; 0, 0, 1, 0, 0;
          0, 0, 0, -3, 0] : Matrix (Fin 5) (Fin 5) ℤ) i k : K))).det =
      D₂ * (D₁ - 3 * D₂) * (2 * D₁ - D₂) * (3 * D₁ + D₂) * (3 * D₁ + 2 * D₂) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

private theorem det_wit2 (D₁ D₂ : K) :
    (Matrix.of fun i k : Fin 5 ↦
      -(D₁ * ((!![1, 0, 0, 0, 0; 0, 2, -2, 0, 0; 0, -1, 0, -1, 1; 0, 0, 0, 2, 0;
          -1, 0, 0, 0, -1] : Matrix (Fin 5) (Fin 5) ℤ) i k : K) +
        D₂ * ((!![2, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, -1, 0, -1, 1; 0, 0, 0, 2, 0;
          0, 0, 0, 0, 0] : Matrix (Fin 5) (Fin 5) ℤ) i k : K))).det =
      -4 * D₁ ^ 2 * (D₁ + D₂) ^ 2 * (D₁ + 2 * D₂) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The slope polynomial `p b₁ + q b₂ + ρ` of lower face `j` is nonzero unless `p = q = ρ = 0`. -/
private theorem faceQuad_eq_zero {p q ρ : K} {j : Fin 5}
    (h0 : (C p * b1Face j + C q * b2Face j + C ρ : MvPolynomial Edge5 K) = 0) :
    p = 0 ∧ q = 0 ∧ ρ = 0 := by
  have hρ : ρ = 0 := by
    have hev := congrArg (MvPolynomial.eval (0 : Edge5 → K)) h0
    simpa [b1Face, b2Face] using hev
  have hp : p = 0 := by
    let u : Edge5 → K := fun e ↦ if e = edge5Of j 1 ∨ e = edge5Of j 3 then 1 else 0
    have hev := congrArg (MvPolynomial.eval u) h0
    rw [map_zero, map_add, map_add, map_mul, map_mul, eval_C, eval_C, eval_C, eval_b1Face,
      eval_b2Face, eval_b1Poly, eval_b2Poly, hρ] at hev
    have h01 : edge5Of j 0 ≠ edge5Of j 1 := fun h ↦
      absurd (edge5Of_injective_right j h) (by decide)
    have h03 : edge5Of j 0 ≠ edge5Of j 3 := fun h ↦
      absurd (edge5Of_injective_right j h) (by decide)
    have h21 : edge5Of j 2 ≠ edge5Of j 1 := fun h ↦
      absurd (edge5Of_injective_right j h) (by decide)
    have h23 : edge5Of j 2 ≠ edge5Of j 3 := fun h ↦
      absurd (edge5Of_injective_right j h) (by decide)
    simp only [u, h01, h03, h21, h23, or_self, ↓reduceIte, true_or, or_true] at hev
    linear_combination hev
  have hq : q = 0 := by
    let u : Edge5 → K := fun e ↦ if e = edge5Of j 2 ∨ e = edge5Of j 3 then 1 else 0
    have hev := congrArg (MvPolynomial.eval u) h0
    rw [map_zero, map_add, map_add, map_mul, map_mul, eval_C, eval_C, eval_C, eval_b1Face,
      eval_b2Face, eval_b1Poly, eval_b2Poly, hρ] at hev
    have h02 : edge5Of j 0 ≠ edge5Of j 2 := fun h ↦
      absurd (edge5Of_injective_right j h) (by decide)
    have h03 : edge5Of j 0 ≠ edge5Of j 3 := fun h ↦
      absurd (edge5Of_injective_right j h) (by decide)
    have h12 : edge5Of j 1 ≠ edge5Of j 2 := fun h ↦
      absurd (edge5Of_injective_right j h) (by decide)
    have h13 : edge5Of j 1 ≠ edge5Of j 3 := fun h ↦
      absurd (edge5Of_injective_right j h) (by decide)
    simp only [u, h02, h03, h12, h13, or_self, ↓reduceIte, true_or, or_true] at hev
    linear_combination hev
  exact ⟨hp, hq, hρ⟩

/-- **Algebraic independence for the moving bottom.** Let `p_A q_B = q_A p_B` and
`(D₁, D₂) ≠ 0`, `D₁ = p_A ρ_B − p_B ρ_A`, `D₂ = q_A ρ_B − q_B ρ_A`. Then the five ratios
`−(p_B b₁ + q_B b₂ + ρ_B)/(p_A b₁ + q_A b₂ + ρ_A)` on the lower faces are algebraically
independent over `K`. -/
theorem algIndep_order2_bot [CharZero K] {pA qA pB qB ρA ρB : K}
    (hE : pA * qB - qA * pB = 0)
    (hD : pA * ρB - pB * ρA ≠ 0 ∨ qA * ρB - qB * ρA ≠ 0) :
    Function.Injective
      (aeval (fun j : Fin 5 ↦
        -(algebraMap (MvPolynomial Edge5 K) (FractionRing (MvPolynomial Edge5 K))
            (C pB * b1Face j + C qB * b2Face j + C ρB)) /
          algebraMap (MvPolynomial Edge5 K) (FractionRing (MvPolynomial Edge5 K))
            (C pA * b1Face j + C qA * b2Face j + C ρA)) :
        MvPolynomial (Fin 5) K →ₐ[K] FractionRing (MvPolynomial Edge5 K)) := by
  classical
  set D₁ := pA * ρB - pB * ρA with hD₁
  set D₂ := qA * ρB - qB * ρA with hD₂
  have hpa_ne : ∀ j : Fin 5,
      (C pA * b1Face j + C qA * b2Face j + C ρA : MvPolynomial Edge5 K) ≠ 0 := by
    intro j h0
    obtain ⟨h1, h2, h3⟩ := faceQuad_eq_zero h0
    rcases hD with h | h <;> apply h <;> simp [hD₁, hD₂, h1, h2, h3]
  have hentry : ∀ (v : Edge5 → K) (i : Fin 5) (e : Edge5),
      eval v ((C pA * b1Face i + C qA * b2Face i + C ρA) *
          pderiv e (C pB * b1Face i + C qB * b2Face i + C ρB) -
        (C pB * b1Face i + C qB * b2Face i + C ρB) *
          pderiv e (C pA * b1Face i + C qA * b2Face i + C ρA)) =
      -(D₁ * eval v (pderiv e (b1Face i)) + D₂ * eval v (pderiv e (b2Face i))) := by
    intro v i e
    simp only [map_add, pderiv_C_mul, pderiv_C, add_zero, map_sub, map_mul, eval_C]
    linear_combination (eval v (b1Face i) * eval v (pderiv e (b2Face i)) -
      eval v (b2Face i) * eval v (pderiv e (b1Face i))) * hE
  by_cases h1 : D₂ * (D₁ - 3 * D₂) * (2 * D₁ - D₂) * (3 * D₁ + D₂) * (3 * D₁ + 2 * D₂) ≠ 0
  · refine algIndep_neg_div_poly_of_jacobian _ _ hpa_ne (fun e ↦ (w3WitnessInt e : K))
      w3WitnessCols ?_
    have hmat : (Matrix.of fun i k : Fin 5 ↦ MvPolynomial.eval (fun e ↦ (w3WitnessInt e : K))
        ((C pA * b1Face i + C qA * b2Face i + C ρA) *
          pderiv (w3WitnessCols k) (C pB * b1Face i + C qB * b2Face i + C ρB) -
        (C pB * b1Face i + C qB * b2Face i + C ρB) *
          pderiv (w3WitnessCols k) (C pA * b1Face i + C qA * b2Face i + C ρA))) =
        Matrix.of fun i k : Fin 5 ↦
          -(D₁ * ((!![1, -1, -2, 2, 0; 4, 0, 0, 0, -4; 0, -3, 0, 0, 3; 0, 0, -2, 0, 0;
              0, 0, 0, 1, 0] : Matrix (Fin 5) (Fin 5) ℤ) i k : K) +
            D₂ * ((!![1, -2, -1, 2, 0; 3, 0, 0, 0, -4; 0, -1, 0, 0, 1; 0, 0, 1, 0, 0;
              0, 0, 0, -3, 0] : Matrix (Fin 5) (Fin 5) ℤ) i k : K)) := by
      ext i k
      have e1 := congrFun (congrFun d1_wit1 i) k
      have e2 := congrFun (congrFun d2_wit1 i) k
      simp only [Matrix.of_apply] at e1 e2 ⊢
      rw [hentry, eval_pderiv_b1Face_int, eval_pderiv_b2Face_int, e1, e2]
    rw [hmat, det_wit1]
    exact h1
  · push Not at h1
    refine algIndep_neg_div_poly_of_jacobian _ _ hpa_ne (fun e ↦ (wit2 e : K)) cols2 ?_
    have hmat : (Matrix.of fun i k : Fin 5 ↦ MvPolynomial.eval (fun e ↦ (wit2 e : K))
        ((C pA * b1Face i + C qA * b2Face i + C ρA) *
          pderiv (cols2 k) (C pB * b1Face i + C qB * b2Face i + C ρB) -
        (C pB * b1Face i + C qB * b2Face i + C ρB) *
          pderiv (cols2 k) (C pA * b1Face i + C qA * b2Face i + C ρA))) =
        Matrix.of fun i k : Fin 5 ↦
          -(D₁ * ((!![1, 0, 0, 0, 0; 0, 2, -2, 0, 0; 0, -1, 0, -1, 1; 0, 0, 0, 2, 0;
              -1, 0, 0, 0, -1] : Matrix (Fin 5) (Fin 5) ℤ) i k : K) +
            D₂ * ((!![2, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, -1, 0, -1, 1; 0, 0, 0, 2, 0;
              0, 0, 0, 0, 0] : Matrix (Fin 5) (Fin 5) ℤ) i k : K)) := by
      ext i k
      have e1 := congrFun (congrFun d1_wit2 i) k
      have e2 := congrFun (congrFun d2_wit2 i) k
      simp only [Matrix.of_apply] at e1 e2 ⊢
      rw [hentry, eval_pderiv_b1Face_int, eval_pderiv_b2Face_int, e1, e2]
    rw [hmat, det_wit2]
    intro h2
    have hD₂0 : D₂ = 0 := by
      have hc : D₁ = 0 ∨ D₁ + D₂ = 0 ∨ D₁ + 2 * D₂ = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · rcases mul_eq_zero.mp h with h | h
          · left
            have := (mul_eq_zero.mp h).resolve_left (by norm_num)
            exact pow_eq_zero_iff (two_ne_zero) |>.mp this
          · right; left; exact pow_eq_zero_iff (two_ne_zero) |>.mp h
        · right; right; exact h
      rcases hc with h | h | h
      · have h' : D₁ = 0 := h
        rw [h'] at h1
        have : 6 * D₂ ^ 5 = 0 := by linear_combination h1
        exact pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))
      · have h' : D₁ = -D₂ := by linear_combination h
        rw [h'] at h1
        have : 24 * D₂ ^ 5 = 0 := by linear_combination h1
        exact pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))
      · have h' : D₁ = -2 * D₂ := by linear_combination h
        rw [h'] at h1
        have : 500 * D₂ ^ 5 = 0 := by linear_combination h1
        exact pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))
    have hD₁0 : D₁ = 0 := by
      rw [hD₂0] at h2
      have : -4 * D₁ ^ 5 = 0 := by linear_combination h2
      exact pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))
    rcases hD with h | h
    · exact h hD₁0
    · exact h hD₂0

end Jacobian

section Pointwise

variable {K : Type*} [Field K]

private theorem eval_aeval_poly_fb {σ : Type*} (f : σ → Polynomial K) (p : MvPolynomial σ K)
    (t : K) : (aeval f p).eval t = eval (fun i ↦ (f i).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => simp [ih]

private theorem exists_linePoly_fb (F : MvPolynomial (Fin 4) K) (t : K) (u : Fin 4 → K) :
    ∃ q : Polynomial K, ∀ ε : K, eval (fun m ↦ t + ε * u m) F = q.eval ε := by
  refine ⟨aeval (fun m ↦ Polynomial.C t + Polynomial.C (u m) * Polynomial.X) F, fun ε ↦ ?_⟩
  rw [eval_aeval_poly_fb]
  refine congrArg (fun f ↦ eval f F) (funext fun m ↦ ?_)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- Expansion of a span-form restriction along the path `(x₀ + ε², x₃ + ε u)`. -/
private theorem exp_order2_bot (topF : K → MvPolynomial (Fin 4) K) (x₀ x₃ p q : K)
    (haff : ∀ y : Fin 4 → K, ∃ D E : K, ∀ c : K, eval y (topF c) = c * D + E)
    (hspan : topF x₀ = C p * b1Poly + C q * b2Poly) (u : Edge5 → K) (j : Fin 5) :
    ∃ qq : Polynomial K,
      qq.eval 0 = eval u (C p * b1Face j + C q * b2Face j +
        C (MvPolynomial.eval (fun _ ↦ x₃) (topF (x₀ + 1)))) ∧
      ∀ ε : K, eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topF (x₀ + ε ^ 2)) =
        ε ^ 2 * qq.eval ε := by
  obtain ⟨q1, hq1⟩ := exists_linePoly_fb (topF (x₀ + 1)) x₃ (fun m ↦ u (edge5Of j m))
  set Ω : K := eval u (C p * b1Face j + C q * b2Face j) with hΩ
  have hΩ' : Ω = p * eval (fun m ↦ u (edge5Of j m)) (b1Poly : MvPolynomial (Fin 4) K) +
      q * eval (fun m ↦ u (edge5Of j m)) (b2Poly : MvPolynomial (Fin 4) K) := by
    rw [hΩ, map_add, map_mul, map_mul, eval_C, eval_C, eval_b1Face, eval_b2Face]
  refine ⟨Polynomial.C Ω + q1 - Polynomial.C Ω * Polynomial.X ^ 2, ?_, fun ε ↦ ?_⟩
  · have h1 := hq1 0
    simp only [zero_mul, add_zero] at h1
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, ← h1]
    rw [map_add (MvPolynomial.eval u), eval_C, ← hΩ]
    ring
  · obtain ⟨D, E, hDE⟩ := haff (fun m ↦ x₃ + ε * u (edge5Of j m))
    have e0 := hDE x₀
    have e1 := hDE (x₀ + 1)
    have eε := hDE (x₀ + ε ^ 2)
    rw [hq1 ε] at e1
    have h0 : eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topF x₀) = ε ^ 2 * Ω := by
      rw [hspan, map_add, map_mul, map_mul, eval_C, eval_C, eval_b1Poly_shift x₃
        (fun m ↦ ε * u (edge5Of j m)), eval_b2Poly_shift x₃ (fun m ↦ ε * u (edge5Of j m)),
        eval_b1Poly_smul, eval_b2Poly_smul, hΩ']
      ring
    rw [h0] at e0
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [eε]
    linear_combination -(1 - ε ^ 2) * e0 - ε ^ 2 * e1

/-- **Blow-up at a pole triple along `(x₀ + ε², x₃ + ε u)` in the proportional stratum.** Let `P`
be multiaffine with vanishing cross polynomials, `(x₀, x₁, x₂)` a pole triple at which `topA`,
`topB` vanish to order 2 on the diagonal and are proportional on `K⁴`. Write
`ρ_A = topA P (x₀ + 1) x₁ x₂ (x₃, …, x₃)`, `ρ_B = topB P (x₀ + 1) x₁ x₂ (x₃, …, x₃)` (the layer
slope and constant term at bottom `x₀ + 1`). If `ρ_B · topA ≠ ρ_A · topB` somewhere on `K⁴`, then
`TopPropAt P x₁ x₂ x₃`. -/
theorem topPropAt_of_poleTriple_of_order2_bot [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0)
    {x₀ x₁ x₂ : K} (hpole : PoleTriple P x₀ x₁ x₂)
    (hA1 : ∀ (t : K) (m : Fin 4), diagTaylor1Vec t (topA P x₀ x₁ x₂) m = 0)
    (hB1 : ∀ (t : K) (m : Fin 4), diagTaylor1Vec t (topB P x₀ x₁ x₂) m = 0)
    (hprop : ∀ y w : Fin 4 → K, eval y (topB P x₀ x₁ x₂) * eval w (topA P x₀ x₁ x₂) =
      eval w (topB P x₀ x₁ x₂) * eval y (topA P x₀ x₁ x₂))
    (x₃ : K)
    (hne : ∃ y : Fin 4 → K,
      eval (fun _ ↦ x₃) (topB P (x₀ + 1) x₁ x₂) * eval y (topA P x₀ x₁ x₂) ≠
        eval (fun _ ↦ x₃) (topA P (x₀ + 1) x₁ x₂) * eval y (topB P x₀ x₁ x₂)) :
    TopPropAt P x₁ x₂ x₃ := by
  classical
  have hA_span : topA P x₀ x₁ x₂ =
      C ((topA P x₀ x₁ x₂).coeff (sqExp4 {0, 2})) * b1Poly +
        C ((topA P x₀ x₁ x₂).coeff (sqExp4 {0, 1})) * b2Poly :=
    eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topA hMA x₀ x₁ x₂) hpole.1 hA1
  have hB_span : topB P x₀ x₁ x₂ =
      C ((topB P x₀ x₁ x₂).coeff (sqExp4 {0, 2})) * b1Poly +
        C ((topB P x₀ x₁ x₂).coeff (sqExp4 {0, 1})) * b2Poly :=
    eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topB hMA x₀ x₁ x₂) hpole.2 hB1
  set pA := (topA P x₀ x₁ x₂).coeff (sqExp4 {0, 2})
  set qA := (topA P x₀ x₁ x₂).coeff (sqExp4 {0, 1})
  set pB := (topB P x₀ x₁ x₂).coeff (sqExp4 {0, 2})
  set qB := (topB P x₀ x₁ x₂).coeff (sqExp4 {0, 1})
  set ρA := eval (fun _ ↦ x₃) (topA P (x₀ + 1) x₁ x₂)
  set ρB := eval (fun _ ↦ x₃) (topB P (x₀ + 1) x₁ x₂)
  have hevA : ∀ y : Fin 4 → K, eval y (topA P x₀ x₁ x₂) =
      pA * ((y 0 - y 1) * (y 2 - y 3)) + qA * ((y 0 - y 2) * (y 1 - y 3)) := by
    intro y; rw [hA_span]; simp [b1Poly, b2Poly]
  have hevB : ∀ y : Fin 4 → K, eval y (topB P x₀ x₁ x₂) =
      pB * ((y 0 - y 1) * (y 2 - y 3)) + qB * ((y 0 - y 2) * (y 1 - y 3)) := by
    intro y; rw [hB_span]; simp [b1Poly, b2Poly]
  have hE : pA * qB - qA * pB = 0 := by
    have h := hprop ![1, 0, 1, 0] ![1, 1, 0, 0]
    rw [hevA, hevA, hevB, hevB] at h
    simp at h
    linear_combination -h
  have hD : pA * ρB - pB * ρA ≠ 0 ∨ qA * ρB - qB * ρA ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy⟩ := hne
    apply hy
    rw [hevA, hevB]
    linear_combination ((y 0 - y 1) * (y 2 - y 3)) * hcon.1 +
      ((y 0 - y 2) * (y 1 - y 3)) * hcon.2
  let pa : Fin 5 → MvPolynomial Edge5 K := fun j ↦ C pA * b1Face j + C qA * b2Face j + C ρA
  let pb : Fin 5 → MvPolynomial Edge5 K := fun j ↦ C pB * b1Face j + C qB * b2Face j + C ρB
  have hpa_ne : ∀ j : Fin 5, pa j ≠ 0 := by
    intro j h0
    obtain ⟨h1, h2, h3⟩ := faceQuad_eq_zero h0
    rcases hD with h | h <;> apply h <;> simp [h1, h2, h3]
  have hind := algIndep_order2_bot hE hD
  unfold TopPropAt
  refine proportional_of_algIndep_cross hpa_ne hind fun u hu ↦ ?_
  have hA_exp (j : Fin 5) : ∃ qA' : Polynomial K, qA'.eval 0 = eval u (pa j) ∧
      ∀ ε : K, eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topA P (x₀ + ε ^ 2) x₁ x₂) =
        ε ^ 2 * qA'.eval ε :=
    exp_order2_bot (fun c ↦ topA P c x₁ x₂) x₀ x₃ pA qA (eval_topA_bot_affine hMA x₁ x₂)
      hA_span u j
  have hB_exp (j : Fin 5) : ∃ qB' : Polynomial K, qB'.eval 0 = eval u (pb j) ∧
      ∀ ε : K, eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topB P (x₀ + ε ^ 2) x₁ x₂) =
        ε ^ 2 * qB'.eval ε :=
    exp_order2_bot (fun c ↦ topB P c x₁ x₂) x₀ x₃ pB qB (eval_topB_bot_affine hMA x₁ x₂)
      hB_span u j
  exact crossPoly4_w3_limit_botPath hMA hcross (fun ε ↦ x₀ + ε ^ 2) x₁ x₂ x₃ u 2
    (fun j ↦ eval u (pa j)) (fun j ↦ eval u (pb j)) hu hA_exp hB_exp 4

end Pointwise

section Global

variable {K : Type*} [Field K]

private theorem eval_allDegA_fb (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegA P) =
      eval ![x₁, x₂, t] (allDegAlpha P) * x₀ + eval ![x₁, x₂, t] (allDegGamma P) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

private theorem eval_allDegB_fb (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegB P) =
      eval ![x₁, x₂, t] (allDegBeta P) * x₀ + eval ![x₁, x₂, t] (allDegDelta P) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

/-- At a generic pole triple the diagonal values of `topA`, `topB` at bottom `x₀ + 1` are
`α(x₁, x₂, x₃)` and `β(x₁, x₂, x₃)`. -/
theorem eval_diag_topAB_succ_of_genericPoleTriple [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    {x₀ x₁ x₂ : K} (hgen : GenericPoleTriple P x₀ x₁ x₂) (x₃ : K) :
    eval (fun _ ↦ x₃) (topA P (x₀ + 1) x₁ x₂) = eval ![x₁, x₂, x₃] (allDegAlpha P) ∧
      eval (fun _ ↦ x₃) (topB P (x₀ + 1) x₁ x₂) = eval ![x₁, x₂, x₃] (allDegBeta P) := by
  obtain ⟨hA0, hB0⟩ := allDegA_allDegB_eq_zero_of_genericPoleTriple hΔ hW0R hgen x₃
  obtain ⟨h1, h2⟩ := eval_diag_topA_topB_eq_allDeg hMA (x₀ + 1) x₁ x₂ x₃
  rw [eval_allDegA_fb] at hA0 h1
  rw [eval_allDegB_fb] at hB0 h2
  exact ⟨by rw [h1]; linear_combination hA0, by rw [h2]; linear_combination hB0⟩

/-- **OPEN residual of S2, case (A), proportional stratum, after the moving-bottom blow-up.**
`Q` is in S2, in case (A), `topB ∥ topA` at every generic pole triple, and moreover
`β(x₁,x₂,x₃) · topA Q x₀ x₁ x₂ = α(x₁,x₂,x₃) · topB Q x₀ x₁ x₂` on `K⁴` at every generic pole
point `(x₀, x₁, x₂, x₃)`: `Q` vanishes on the whole pole profile `(x₀; x₁⁴; x₂⁶; y; φ(x₂, x₃))`
wherever `α(x₁, x₂, x₃) ≠ 0` (`φ = −β/α`). Strictly narrower than `HypWorldIIS2FifthFlatProp`. -/
def HypWorldIIS2FifthFlatPropBot (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0) →
    (∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y w : Fin 4 → K,
      eval y (topB Q x₀ x₁ x₂) * eval w (topA Q x₀ x₁ x₂) =
        eval w (topB Q x₀ x₁ x₂) * eval y (topA Q x₀ x₁ x₂)) →
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂)) →
    False

/-- **The proportional stratum of case (A) off the residual gives case (T).** In World II, under
case (A) and proportionality at generic pole triples, if at one generic pole point
`β · topA ≠ α · topB`, then `TopPropAt P p q r` at every triple. -/
theorem topPropAt_all_of_flatProp_of_not_bot [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0)
    (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    (hflat : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA P x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB P x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (hprop : ∀ x₀ x₁ x₂ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ y w : Fin 4 → K,
      eval y (topB P x₀ x₁ x₂) * eval w (topA P x₀ x₁ x₂) =
        eval w (topB P x₀ x₁ x₂) * eval y (topA P x₀ x₁ x₂))
    {x₀ x₁ x₂ x₃ : K} (hgen : GenericPoleTriple P x₀ x₁ x₂) (y : Fin 4 → K)
    (hy : eval ![x₁, x₂, x₃] (allDegBeta P) * eval y (topA P x₀ x₁ x₂) ≠
      eval ![x₁, x₂, x₃] (allDegAlpha P) * eval y (topB P x₀ x₁ x₂))
    (p q r : K) : TopPropAt P p q r := by
  classical
  -- the two polynomial conditions `D₁`, `D₂` in `(x₀, x₁, x₂, x₃)`
  let α' : MvPolynomial (Fin 4) K := rename Fin.succ (allDegAlpha P)
  let β' : MvPolynomial (Fin 4) K := rename Fin.succ (allDegBeta P)
  let cs : MvPolynomial (Fin 3) K → MvPolynomial (Fin 4) K := rename Fin.castSucc
  let M₁ : MvPolynomial (Fin 4) K :=
    cs (topAB1CoeffPoly P) * β' - cs (topBB1CoeffPoly P) * α'
  let M₂ : MvPolynomial (Fin 4) K :=
    cs (topAB2CoeffPoly P) * β' - cs (topBB2CoeffPoly P) * α'
  have hcs : ∀ (F : MvPolynomial (Fin 3) K) (z₀ z₁ z₂ z₃ : K),
      eval ![z₀, z₁, z₂, z₃] (cs F) = eval ![z₀, z₁, z₂] F := by
    intro F z₀ z₁ z₂ z₃
    have hcomp : ((![z₀, z₁, z₂, z₃] : Fin 4 → K) ∘ Fin.castSucc) = ![z₀, z₁, z₂] := by
      funext i; fin_cases i <;> rfl
    simp only [cs, eval_rename, hcomp]
  have hsc : ∀ (F : MvPolynomial (Fin 3) K) (z₀ z₁ z₂ z₃ : K),
      eval ![z₀, z₁, z₂, z₃] (rename Fin.succ F) = eval ![z₁, z₂, z₃] F := by
    intro F z₀ z₁ z₂ z₃
    have hcomp : ((![z₀, z₁, z₂, z₃] : Fin 4 → K) ∘ Fin.succ) = ![z₁, z₂, z₃] := by
      funext i; fin_cases i <;> rfl
    simp only [eval_rename, hcomp]
  -- at a generic pole point, span form and the values of `M₁`, `M₂`
  have hspanAt : ∀ z₀ z₁ z₂ : K, GenericPoleTriple P z₀ z₁ z₂ →
      (∀ w : Fin 4 → K, eval w (topA P z₀ z₁ z₂) =
        (topA P z₀ z₁ z₂).coeff (sqExp4 {0, 2}) * ((w 0 - w 1) * (w 2 - w 3)) +
          (topA P z₀ z₁ z₂).coeff (sqExp4 {0, 1}) * ((w 0 - w 2) * (w 1 - w 3))) ∧
      (∀ w : Fin 4 → K, eval w (topB P z₀ z₁ z₂) =
        (topB P z₀ z₁ z₂).coeff (sqExp4 {0, 2}) * ((w 0 - w 1) * (w 2 - w 3)) +
          (topB P z₀ z₁ z₂).coeff (sqExp4 {0, 1}) * ((w 0 - w 2) * (w 1 - w 3))) := by
    intro z₀ z₁ z₂ hz
    obtain ⟨hA1, hB1⟩ := diagTaylor1Vec_eq_zero_of_flat hMA (hflat z₀ z₁ z₂ · hz)
    have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hz
    have hA_span := eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topA hMA z₀ z₁ z₂)
      hpole.1 hA1
    have hB_span := eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topB hMA z₀ z₁ z₂)
      hpole.2 hB1
    refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
    · conv_lhs => rw [hA_span]
      simp [b1Poly, b2Poly]
    · conv_lhs => rw [hB_span]
      simp [b1Poly, b2Poly]
  have hevM₁ : ∀ z₀ z₁ z₂ z₃ : K, eval ![z₀, z₁, z₂, z₃] M₁ =
      (topA P z₀ z₁ z₂).coeff (sqExp4 {0, 2}) * eval ![z₁, z₂, z₃] (allDegBeta P) -
        (topB P z₀ z₁ z₂).coeff (sqExp4 {0, 2}) * eval ![z₁, z₂, z₃] (allDegAlpha P) := by
    intro z₀ z₁ z₂ z₃
    simp only [M₁, map_sub, map_mul, hcs, α', β', hsc, eval_topAB1CoeffPoly hMA,
      eval_topBB1CoeffPoly hMA]
    rfl
  have hevM₂ : ∀ z₀ z₁ z₂ z₃ : K, eval ![z₀, z₁, z₂, z₃] M₂ =
      (topA P z₀ z₁ z₂).coeff (sqExp4 {0, 1}) * eval ![z₁, z₂, z₃] (allDegBeta P) -
        (topB P z₀ z₁ z₂).coeff (sqExp4 {0, 1}) * eval ![z₁, z₂, z₃] (allDegAlpha P) := by
    intro z₀ z₁ z₂ z₃
    simp only [M₂, map_sub, map_mul, hcs, α', β', hsc, eval_topAB2CoeffPoly hMA,
      eval_topBB2CoeffPoly hMA]
    rfl
  -- the pointwise blow-up at a generic pole point with `M₁ ≠ 0` or `M₂ ≠ 0`
  have hpt : ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple P z₀ z₁ z₂ →
      (eval ![z₀, z₁, z₂, z₃] M₁ ≠ 0 ∨ eval ![z₀, z₁, z₂, z₃] M₂ ≠ 0) →
      TopPropAt P z₁ z₂ z₃ := by
    intro z₀ z₁ z₂ z₃ hz hM
    obtain ⟨hA1, hB1⟩ := diagTaylor1Vec_eq_zero_of_flat hMA (hflat z₀ z₁ z₂ · hz)
    have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hz
    obtain ⟨hρA, hρB⟩ := eval_diag_topAB_succ_of_genericPoleTriple hMA hΔ hW0R hz z₃
    obtain ⟨hsA, hsB⟩ := hspanAt z₀ z₁ z₂ hz
    refine topPropAt_of_poleTriple_of_order2_bot hMA hcross hpole hA1 hB1 (hprop z₀ z₁ z₂ hz)
      z₃ ?_
    rw [hρA, hρB]
    rcases hM with h | h
    · refine ⟨![1, 0, 1, 0], fun h0 ↦ h ?_⟩
      rw [hsA, hsB] at h0
      rw [hevM₁]
      simp at h0
      linear_combination h0
    · refine ⟨![1, 1, 0, 0], fun h0 ↦ h ?_⟩
      rw [hsA, hsB] at h0
      rw [hevM₂]
      simp at h0
      linear_combination h0
  -- the given point has `M₁ ≠ 0` or `M₂ ≠ 0`
  have hM : eval ![x₀, x₁, x₂, x₃] M₁ ≠ 0 ∨ eval ![x₀, x₁, x₂, x₃] M₂ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hsA, hsB⟩ := hspanAt x₀ x₁ x₂ hgen
    apply hy
    rw [hsA, hsB]
    rw [hevM₁, hevM₂] at hcon
    linear_combination ((y 0 - y 1) * (y 2 - y 3)) * hcon.1 +
      ((y 0 - y 2) * (y 1 - y 3)) * hcon.2
  refine topPropAt_of_topSlotPropAt fun m ↦ ?_
  rcases hM with h | h
  · exact topSlotPropAt_all_of_genericPole m M₁
      (fun z₀ z₁ z₂ z₃ hz hMz ↦ (hpt z₀ z₁ z₂ z₃ hz (Or.inl hMz)).topSlotPropAt m) hgen h p q r
  · exact topSlotPropAt_all_of_genericPole m M₂
      (fun z₀ z₁ z₂ z₃ hz hMz ↦ (hpt z₀ z₁ z₂ z₃ hz (Or.inr hMz)).topSlotPropAt m) hgen h p q r

/-- **The proportional stratum of case (A) reduced to case (T) and the narrower residual.** -/
theorem hypWorldIIS2FifthFlatProp_of_top_of_bot [IsAlgClosed K] [CharZero K]
    (hT : HypWorldIIS2FifthTop K) (hR : HypWorldIIS2FifthFlatPropBot K) :
    HypWorldIIS2FifthFlatProp K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hflat hprop
  have hC : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hcross : ∀ i : Fin 5, crossPoly4 (polyFn Q) i 0 = 0 := fun i ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hC.multiAffine) hC.consistent i 0
  by_cases hres : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂)
  · exact hR Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hflat hprop hres
  · push Not at hres
    obtain ⟨x₀, x₁, x₂, x₃, hgen, y, hy⟩ := hres
    have hTop := topPropAt_all_of_flatProp_of_not_bot hC.multiAffine hcross hΔ hW0R hflat hprop
      hgen y hy
    exact hT Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hTop
      (wronskian2_eq_zero_of_topPropAt hC.multiAffine hTop)

/-- `HypWorldIIS2` from the residuals (G), the (T)-pole-line residual and the narrower residual
of the proportional stratum of (A). -/
theorem hypWorldIIS2_of_sing_poleLine_flatPropBot [IsAlgClosed K] [CharZero K]
    (hG : HypWorldIIS2FifthSing K) (hPL : HypWorldIIS2FifthTopPoleLine K)
    (hR : HypWorldIIS2FifthFlatPropBot K) : HypWorldIIS2 K :=
  hypWorldIIS2_of_sing_poleLine_flatProp hG hPL
    (hypWorldIIS2FifthFlatProp_of_top_of_bot (hypWorldIIS2FifthTop_of_sing_of_poleLine hG hPL) hR)

end Global

end IntegrableSystems.BHCC.GlobalO1Branch2W2
