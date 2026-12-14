/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1TP0
public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepRank2AllDeg
public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepWorldIRank2AllDeg

/-!
# World II, Subcase S2, `Sing {1}`: Theorem B1 — Unconditional Exclusion of `H ≡ 0`

Pure-kernel Lean 4 formalization of **Theorem B1** (`H = (h₀₂, h₀₃, h₂₃) ≡ 0` excluded
unconditionally on `O1SingCell1` / `SingW3SuppEq Q {1}`, including all four `Dom = ∅` strata
`core`, `w02`, `w01`, `cancel`):

## Proof Architecture
1. **Section 1 — Exact Multiaffine Expansion `(A16)` & Polynomial Adjugate Identity `(A18)`:**
   - `multiaffine_A16_expansion`: For multiaffine `A, B` in `(l₀, l₁, l₂, l₃)` whose combination
     `F = S(v) B + P(v) A` has vanishing diagonal value, vanishing inactive first derivatives
     (`i ∈ {0, 2, 3}`), and vanishing inactive mixed second derivatives (`(i, j) ∈ {(0,2),(0,3),(2,3)}`),
     `S(v) B(l₀, v, l₂, l₃) + P(v) A(l₀, v, l₂, l₃) = T(v) (l₀ - v)(l₂ - v)(l₃ - v)`.
   - `sylvesterDet2_ne_zero_of_coprime`: For coprime `P, S : Polynomial E` with `max(deg P, deg S) = 2`,
     `Δ := det[S, vS, P, vP] ≠ 0`.
   - `adjugate_A18_of_cubic_eq` & `diag_adjugate_A18_of_A16`: If `T ≠ 0` in `(A16)` with coprime
     `P, S`, then `T = C t₀` (`t₀ ≠ 0`), `max(deg P, deg S) = 2`, `Δ ≠ 0`, and for all `z`:
     `Δ · A(z,z,z,z) = t₀ · S(z) · W(z)` and `Δ · B(z,z,z,z) = -t₀ · P(z) · W(z)` where `W = P' S - P S'`.
2. **Section 2 — Coprime Rational Representation & Bézout Specialization:**
   - From `allDegAlpha Q ≠ 0` and `wronskian0 Q = 0` over `[CharZero K]`, factors
     `allDegAlpha Q = d * S₃`, `-allDegBeta Q = d * P₃` with coprime `S₃, P₃` independent of `x₁`,
     plus the bivariate Bézout identity `u * P₂ + v * S₂ = C R` (`R : Polynomial K`, `R ≠ 0`)
     in `K[x₂][z]`, ensuring coprime univariate specializations `P_{x₂}, S_{x₂}` for all `R(x₂) ≠ 0`.
3. **Section 3 — Theorem B1 (`false_of_allDeg_sing1_hZero`, `false_of_sing1_hZero`) & All Four Strata:**
   - Case `T = 0`: forces `rename topProfCollapse (wronskianSub Q (w3Sub 0)) = 0`, contradicting
     **Theorem TP0** (`World2S2ZSing1TP0.tpAlive_y0_of_allDeg_clearedGradX`).
   - Case `T ≠ 0`: evaluates `(A18)` at the upper layered point `U(x) = shift4Val Q x` where
     `SingData.hA1` kills `A(U(x))`, contradicting nonvanishing of `T₀ · S · W` in both regimes:
     - `wronskian1 Q = 0` (`core`, `cancel`): `φ = φ(x₃)` non-constant (`wronskian2 Q ≠ 0`);
     - `wronskian1 Q ≠ 0` (`w02`, `w01`): `∂_{x₂} φ ≠ 0`, varying `x₂` at generic fixed `(x₁, x₃)`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Cube
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelInf
open IntegrableSystems.BHCC.GlobalO1Branch2W2

/-! ## Section 1. Multiaffine Taylor Expansion `(A16)` & Polynomial Adjugate Identity `(A18)` -/

section PureAlgebraA16A18

variable {E : Type*} [Field E]

private theorem notMem_vars_pderiv_of_deg_le_one {σ : Type*} [DecidableEq σ]
    {F : MvPolynomial σ E} {i : σ} (hdeg : F.degreeOf i ≤ 1) :
    i ∉ (pderiv i F).vars := by
  intro hi
  obtain ⟨m, hm_supp, hmi⟩ := (mem_vars_iff_mem_support i).mp hi
  have hmi_pos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmi)
  have hcoeff_ne : (pderiv i F).coeff m ≠ 0 := mem_support_iff.mp hm_supp
  rw [coeff_pderiv] at hcoeff_ne
  have hm1_ne : F.coeff (m + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hcoeff_ne
  have hm1_le : (m + Finsupp.single i 1 : σ →₀ ℕ) i ≤ F.degreeOf i :=
    MvPolynomial.le_degreeOf_of_mem_support i (mem_support_iff.mpr hm1_ne)
  rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_left rfl] at hm1_le
  omega

private theorem eval_update_lin_any [Infinite E] {σ : Type*} [DecidableEq σ] [Fintype σ]
    {F : MvPolynomial σ E} {i : σ}
    (hdeg : F.degreeOf i ≤ 1) (g : σ → E) (t : E) :
    eval (update g i t) F = eval g (evalZeroVar i F) + t * eval g (pderiv i F) := by
  have hlin : F = X i * pderiv i F + evalZeroVar i F := eq_X_mul_pderiv_add_evalZeroVar hdeg
  conv_lhs => rw [hlin]
  rw [map_add, map_mul, eval_X, update_self]
  have h1 : eval (update g i t) (pderiv i F) = eval g (pderiv i F) :=
    eval_congr_vars fun j hj ↦ update_of_ne (fun hji ↦ notMem_vars_pderiv_of_deg_le_one hdeg (by subst hji; exact hj)) t g
  have h2 : eval (update g i t) (evalZeroVar i F) = eval g (evalZeroVar i F) :=
    eval_congr_vars fun j hj ↦ update_of_ne (fun hji ↦ notMem_vars_evalZeroVar i F (by subst hji; exact hj)) t g
  rw [h1, h2]; ring

/-- 1-variable multiaffine Taylor identity: for `F` of degree `≤ 1` in variable `i`,
`F(update g i u) = F(update g i v) + (∂_i F)(update g i v) * (u - v)`. -/
theorem multiaffine_taylor1 [Infinite E] {σ : Type*} [DecidableEq σ] [Fintype σ]
    {F : MvPolynomial σ E} {i : σ}
    (hdeg : F.degreeOf i ≤ 1) (g : σ → E) (u v : E) :
    eval (update g i u) F = eval (update g i v) F + eval (update g i v) (pderiv i F) * (u - v) := by
  have hu := eval_update_lin_any hdeg g u
  have hv := eval_update_lin_any hdeg g v
  have hpd_indep : eval (update g i v) (pderiv i F) = eval g (pderiv i F) :=
    eval_congr_vars fun j hj ↦ update_of_ne (fun hji ↦ notMem_vars_pderiv_of_deg_le_one hdeg (by subst hji; exact hj)) v g
  rw [hu, hv, hpd_indep]; ring

/-- 3-variable multiaffine Taylor identity in `(l₀, l₂, l₃)` around `(v, v, v, v)`:
if `F : MvPolynomial (Fin 4) E` is multiaffine in `0, 2, 3`, then `F(l₀, v, l₂, l₃)` equals its
exact 8-term expansion in `(l₀ - v)`, `(l₂ - v)`, `(l₃ - v)`. -/
theorem multiaffine_taylor3 [Infinite E] {F : MvPolynomial (Fin 4) E}
    (h0 : F.degreeOf 0 ≤ 1) (h2 : F.degreeOf 2 ≤ 1) (h3 : F.degreeOf 3 ≤ 1)
    (l₀ v l₂ l₃ : E) :
    let d : Fin 4 → E := fun _ ↦ v
    eval ![l₀, v, l₂, l₃] F =
      eval d F +
      eval d (pderiv 0 F) * (l₀ - v) +
      eval d (pderiv 2 F) * (l₂ - v) +
      eval d (pderiv 3 F) * (l₃ - v) +
      eval d (pderiv 0 (pderiv 2 F)) * (l₀ - v) * (l₂ - v) +
      eval d (pderiv 0 (pderiv 3 F)) * (l₀ - v) * (l₃ - v) +
      eval d (pderiv 2 (pderiv 3 F)) * (l₂ - v) * (l₃ - v) +
      eval d (pderiv 0 (pderiv 2 (pderiv 3 F))) * (l₀ - v) * (l₂ - v) * (l₃ - v) := by
  intro d
  have hdeg_pd {G : MvPolynomial (Fin 4) E} (i j : Fin 4) (hG : G.degreeOf j ≤ 1) :
      (pderiv i G).degreeOf j ≤ 1 := (degreeOf_pderiv_le' i j G).trans hG
  have hu3 : ![l₀, v, l₂, l₃] = update ![l₀, v, l₂, v] 3 l₃ := by
    funext i; fin_cases i <;> rfl
  have hu3v : update ![l₀, v, l₂, v] 3 v = ![l₀, v, l₂, v] := by
    funext i; fin_cases i <;> rfl
  have hu2 : ![l₀, v, l₂, v] = update ![l₀, v, v, v] 2 l₂ := by
    funext i; fin_cases i <;> rfl
  have hu2v : update ![l₀, v, v, v] 2 v = ![l₀, v, v, v] := by
    funext i; fin_cases i <;> rfl
  have hu0 : ![l₀, v, v, v] = update d 0 l₀ := by
    funext i; fin_cases i <;> rfl
  have hu0v : update d 0 v = d := by
    funext i; fin_cases i <;> rfl
  rw [hu3, multiaffine_taylor1 h3 _ l₃ v, hu3v]
  rw [hu2, multiaffine_taylor1 h2 _ l₂ v, multiaffine_taylor1 (hdeg_pd 3 2 h2) _ l₂ v, hu2v]
  rw [hu0, multiaffine_taylor1 h0 _ l₀ v, multiaffine_taylor1 (hdeg_pd 2 0 h0) _ l₀ v,
    multiaffine_taylor1 (hdeg_pd 3 0 h0) _ l₀ v,
    multiaffine_taylor1 (hdeg_pd 2 0 (hdeg_pd 3 0 h0)) _ l₀ v, hu0v]
  ring

/-- **Exact Multiaffine Expansion `(A16)`:**
If `A, B : MvPolynomial (Fin 4) E` have degree `≤ 1` in `0, 2, 3` and `S, P : Polynomial E` satisfy
vanishing of `S(v) B + P(v) A` along with its first partials in `{0, 2, 3}` and mixed second
partials in `{(0,2), (0,3), (2,3)}` on the diagonal `(v, v, v, v)`, then
```
  S(v) B(l₀, v, l₂, l₃) + P(v) A(l₀, v, l₂, l₃) = T(v) (l₀ - v)(l₂ - v)(l₃ - v),
```
where `T(v) = S(v) (∂₀∂₂∂₃ B)(v,v,v,v) + P(v) (∂₀∂₂∂₃ A)(v,v,v,v)`. -/
theorem multiaffine_A16_expansion [Infinite E] {A B : MvPolynomial (Fin 4) E}
    (hA0 : A.degreeOf 0 ≤ 1) (hA2 : A.degreeOf 2 ≤ 1) (hA3 : A.degreeOf 3 ≤ 1)
    (hB0 : B.degreeOf 0 ≤ 1) (hB2 : B.degreeOf 2 ≤ 1) (hB3 : B.degreeOf 3 ≤ 1)
    (S P : Polynomial E) (v : E)
    (hval : S.eval v * eval (fun _ ↦ v) B + P.eval v * eval (fun _ ↦ v) A = 0)
    (hd0 : S.eval v * eval (fun _ ↦ v) (pderiv 0 B) + P.eval v * eval (fun _ ↦ v) (pderiv 0 A) = 0)
    (hd2 : S.eval v * eval (fun _ ↦ v) (pderiv 2 B) + P.eval v * eval (fun _ ↦ v) (pderiv 2 A) = 0)
    (hd3 : S.eval v * eval (fun _ ↦ v) (pderiv 3 B) + P.eval v * eval (fun _ ↦ v) (pderiv 3 A) = 0)
    (hd02 : S.eval v * eval (fun _ ↦ v) (pderiv 0 (pderiv 2 B)) +
      P.eval v * eval (fun _ ↦ v) (pderiv 0 (pderiv 2 A)) = 0)
    (hd03 : S.eval v * eval (fun _ ↦ v) (pderiv 0 (pderiv 3 B)) +
      P.eval v * eval (fun _ ↦ v) (pderiv 0 (pderiv 3 A)) = 0)
    (hd23 : S.eval v * eval (fun _ ↦ v) (pderiv 2 (pderiv 3 B)) +
      P.eval v * eval (fun _ ↦ v) (pderiv 2 (pderiv 3 A)) = 0)
    (l₀ l₂ l₃ : E) :
    S.eval v * eval ![l₀, v, l₂, l₃] B + P.eval v * eval ![l₀, v, l₂, l₃] A =
      (S.eval v * eval (fun _ ↦ v) (pderiv 0 (pderiv 2 (pderiv 3 B))) +
        P.eval v * eval (fun _ ↦ v) (pderiv 0 (pderiv 2 (pderiv 3 A)))) *
        (l₀ - v) * (l₂ - v) * (l₃ - v) := by
  have hA := multiaffine_taylor3 hA0 hA2 hA3 l₀ v l₂ l₃
  have hB := multiaffine_taylor3 hB0 hB2 hB3 l₀ v l₂ l₃
  dsimp only at hA hB
  rw [hA, hB]
  linear_combination
    hval + (l₀ - v) * hd0 + (l₂ - v) * hd2 + (l₃ - v) * hd3 +
    (l₀ - v) * (l₂ - v) * hd02 + (l₀ - v) * (l₃ - v) * hd03 + (l₂ - v) * (l₃ - v) * hd23

/-- Formal degree-2 Sylvester determinant `Δ = det[S, vS, P, vP]` for polynomials `S, P` of degree `≤ 2`. -/
def sylvesterDet2 (S P : Polynomial E) : E :=
  (S.coeff 0 * P.coeff 2 - S.coeff 2 * P.coeff 0) ^ 2 -
    (S.coeff 0 * P.coeff 1 - S.coeff 1 * P.coeff 0) *
      (S.coeff 1 * P.coeff 2 - S.coeff 2 * P.coeff 1)

/-- The 4×4 Sylvester matrix `[S, vS, P, vP]` in the monomial basis `(1, v, v², v³)`. -/
private def sylvesterMat2 (S P : Polynomial E) : Matrix (Fin 4) (Fin 4) E :=
  !![S.coeff 0, 0,         P.coeff 0, 0;
     S.coeff 1, S.coeff 0, P.coeff 1, P.coeff 0;
     S.coeff 2, S.coeff 1, P.coeff 2, P.coeff 1;
     0,         S.coeff 2, 0,         P.coeff 2]

private theorem det_sylvesterMat2 (S P : Polynomial E) :
    (sylvesterMat2 S P).det = sylvesterDet2 S P := by
  unfold sylvesterMat2 sylvesterDet2
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val, Fin.succAbove]
  norm_num
  ring

private theorem poly_eq_quad_of_natDegree_le_two {f : Polynomial E} (hf : f.natDegree ≤ 2) :
    f = Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X +
      Polynomial.C (f.coeff 2) * Polynomial.X ^ 2 := by
  ext n
  match n with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | n + 3 =>
    have hgt : f.natDegree < n + 3 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    simp

private theorem poly_eq_lin_of_natDegree_le_one {f : Polynomial E} (hf : f.natDegree ≤ 1) :
    f = Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X := by
  ext n
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    have hgt : f.natDegree < n + 2 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    simp

/-- Expand `(s₀ + s₁ X + s₂ X²)(u₀ + u₁ X) + (p₀ + p₁ X + p₂ X²)(w₀ + w₁ X)` explicitly in `1, X, X², X³`. -/
private theorem quad_lin_comb_eq (s₀ s₁ s₂ p₀ p₁ p₂ u₀ u₁ w₀ w₁ : E) :
    (Polynomial.C s₀ + Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ * Polynomial.X ^ 2) *
        (Polynomial.C u₀ + Polynomial.C u₁ * Polynomial.X) +
      (Polynomial.C p₀ + Polynomial.C p₁ * Polynomial.X + Polynomial.C p₂ * Polynomial.X ^ 2) *
        (Polynomial.C w₀ + Polynomial.C w₁ * Polynomial.X) =
      Polynomial.C (s₀ * u₀ + p₀ * w₀) +
      Polynomial.C (s₁ * u₀ + s₀ * u₁ + p₁ * w₀ + p₀ * w₁) * Polynomial.X +
      Polynomial.C (s₂ * u₀ + s₁ * u₁ + p₂ * w₀ + p₁ * w₁) * Polynomial.X ^ 2 +
      Polynomial.C (s₂ * u₁ + p₂ * w₁) * Polynomial.X ^ 3 := by
  simp only [map_add, map_mul]
  ring

/-- For coprime `P, S : Polynomial E` of degree `≤ 2` with `max(deg P, deg S) = 2`,
the Sylvester determinant `sylvesterDet2 S P` is nonzero. -/
theorem sylvesterDet2_ne_zero_of_coprime {S P : Polynomial E}
    (hcop : ∀ r : Polynomial E, r ∣ P → r ∣ S → IsUnit r)
    (hS2 : S.natDegree ≤ 2) (hP2 : P.natDegree ≤ 2)
    (hmax : S.natDegree = 2 ∨ P.natDegree = 2) :
    sylvesterDet2 S P ≠ 0 := by
  intro hΔ0
  rw [← det_sylvesterMat2] at hΔ0
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hΔ0
  let u : Polynomial E := Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X
  let w : Polynomial E := Polynomial.C (v 2) + Polynomial.C (v 3) * Polynomial.X
  have hu_deg : u.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hw_deg : w.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hS_eq := poly_eq_quad_of_natDegree_le_two hS2
  have hP_eq := poly_eq_quad_of_natDegree_le_two hP2
  have hrel : S * u + P * w = 0 := by
    have hr (k : Fin 4) : (sylvesterMat2 S P).mulVec v k = 0 := congrFun hv_mul k
    have r0 := hr 0; have r1 := hr 1; have r2 := hr 2; have r3 := hr 3
    simp only [sylvesterMat2, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at r0 r1 r2 r3
    rw [hS_eq, hP_eq]
    dsimp only [u, w]
    rw [quad_lin_comb_eq]
    have e0 : S.coeff 0 * v 0 + P.coeff 0 * v 2 = 0 := by linear_combination r0
    have e1 : S.coeff 1 * v 0 + S.coeff 0 * v 1 + P.coeff 1 * v 2 + P.coeff 0 * v 3 = 0 := by
      linear_combination r1
    have e2 : S.coeff 2 * v 0 + S.coeff 1 * v 1 + P.coeff 2 * v 2 + P.coeff 1 * v 3 = 0 := by
      linear_combination r2
    have e3 : S.coeff 2 * v 1 + P.coeff 2 * v 3 = 0 := by linear_combination r3
    rw [e0, e1, e2, e3]; simp
  have hcop_rel : IsRelPrime P S := fun r hrP hrS ↦ hcop r hrP hrS
  have hS_dvd_w : S ∣ w := by
    have h1 : S ∣ P * w := ⟨-u, by linear_combination hrel⟩
    exact hcop_rel.symm.dvd_of_dvd_mul_left h1
  have hP_dvd_u : P ∣ u := by
    have h1 : P ∣ S * u := ⟨-w, by linear_combination hrel⟩
    exact hcop_rel.dvd_of_dvd_mul_left h1
  have huw0 : u = 0 ∧ w = 0 := by
    rcases hmax with hS_eq2 | hP_eq2
    · have hw0 : w = 0 := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hS_dvd_w hne
        omega
      have hS_ne : S ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hS_eq2; omega
      have hu0 : u = 0 := by
        rw [hw0, mul_zero, add_zero] at hrel
        exact (mul_eq_zero.mp hrel).resolve_left hS_ne
      exact ⟨hu0, hw0⟩
    · have hu0 : u = 0 := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hP_dvd_u hne
        omega
      have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hP_eq2; omega
      have hw0 : w = 0 := by
        rw [hu0, mul_zero, zero_add] at hrel
        exact (mul_eq_zero.mp hrel).resolve_left hP_ne
      exact ⟨hu0, hw0⟩
  apply hv_ne; funext i
  have cu0 := congrArg (fun f : Polynomial E ↦ f.coeff 0) huw0.1
  have cu1 := congrArg (fun f : Polynomial E ↦ f.coeff 1) huw0.1
  have cw0 := congrArg (fun f : Polynomial E ↦ f.coeff 0) huw0.2
  have cw1 := congrArg (fun f : Polynomial E ↦ f.coeff 1) huw0.2
  simp [u, w] at cu0 cu1 cw0 cw1
  fin_cases i <;> assumption

/-- **Exact Polynomial Adjugate Identity `(A18)` (cubic form):**
For any `S, P : Polynomial E` of degree `≤ 2`, `u, w : Polynomial E` of degree `≤ 1`, and `t₀, z : E`,
if `S * u + P * w = C t₀ * (C z - X)^3`, then:
```
  sylvesterDet2 S P * w.eval z =  t₀ * S.eval z * (P'.eval z * S.eval z - P.eval z * S'.eval z)
  sylvesterDet2 S P * u.eval z = -t₀ * P.eval z * (P'.eval z * S.eval z - P.eval z * S'.eval z)
``` -/
theorem adjugate_A18_of_cubic_eq {S P u w : Polynomial E}
    (hS2 : S.natDegree ≤ 2) (hP2 : P.natDegree ≤ 2)
    (hu1 : u.natDegree ≤ 1) (hw1 : w.natDegree ≤ 1)
    (t₀ z : E)
    (heq : S * u + P * w = Polynomial.C t₀ * (Polynomial.C z - Polynomial.X) ^ 3) :
    sylvesterDet2 S P * w.eval z =
      t₀ * S.eval z * (P.derivative.eval z * S.eval z - P.eval z * S.derivative.eval z) ∧
    sylvesterDet2 S P * u.eval z =
      -t₀ * P.eval z * (P.derivative.eval z * S.eval z - P.eval z * S.derivative.eval z) := by
  have hS := poly_eq_quad_of_natDegree_le_two hS2
  have hP := poly_eq_quad_of_natDegree_le_two hP2
  have hu := poly_eq_lin_of_natDegree_le_one hu1
  have hw := poly_eq_lin_of_natDegree_le_one hw1
  set s₀ := S.coeff 0; set s₁ := S.coeff 1; set s₂ := S.coeff 2
  set p₀ := P.coeff 0; set p₁ := P.coeff 1; set p₂ := P.coeff 2
  set u₀ := u.coeff 0; set u₁ := u.coeff 1
  set w₀ := w.coeff 0; set w₁ := w.coeff 1
  have hS_ev : S.eval z = s₀ + s₁ * z + s₂ * z ^ 2 := by
    conv_lhs => rw [hS]
    simp [s₀, s₁, s₂]
  have hP_ev : P.eval z = p₀ + p₁ * z + p₂ * z ^ 2 := by
    conv_lhs => rw [hP]
    simp [p₀, p₁, p₂]
  have hSd_ev : S.derivative.eval z = s₁ + 2 * s₂ * z := by
    conv_lhs => rw [hS]
    simp [s₀, s₁, s₂, Polynomial.derivative_pow]; ring
  have hPd_ev : P.derivative.eval z = p₁ + 2 * p₂ * z := by
    conv_lhs => rw [hP]
    simp [p₀, p₁, p₂, Polynomial.derivative_pow]; ring
  have hu_ev : u.eval z = u₀ + u₁ * z := by
    conv_lhs => rw [hu]; simp [u₀, u₁]
  have hw_ev : w.eval z = w₀ + w₁ * z := by
    conv_lhs => rw [hw]; simp [w₀, w₁]
  have hcub : Polynomial.C t₀ * (Polynomial.C z - Polynomial.X) ^ 3 =
      Polynomial.C (t₀ * z ^ 3) + Polynomial.C (-3 * t₀ * z ^ 2) * Polynomial.X +
      Polynomial.C (3 * t₀ * z) * Polynomial.X ^ 2 + Polynomial.C (-t₀) * Polynomial.X ^ 3 := by
    simp only [map_mul, map_neg, map_pow, map_ofNat]
    ring
  rw [hS, hP, hu, hw, quad_lin_comb_eq, hcub] at heq
  have e0 : s₀ * u₀ + p₀ * w₀ - t₀ * z ^ 3 = 0 := by
    have hc := congrArg (fun f : Polynomial E ↦ f.coeff 0) heq
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C_zero] at hc
    norm_num at hc; linear_combination hc
  have e1 : s₁ * u₀ + s₀ * u₁ + p₁ * w₀ + p₀ * w₁ + 3 * t₀ * z ^ 2 = 0 := by
    have hc := congrArg (fun f : Polynomial E ↦ f.coeff 1) heq
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C_succ] at hc
    norm_num at hc; linear_combination hc
  have e2 : s₂ * u₀ + s₁ * u₁ + p₂ * w₀ + p₁ * w₁ - 3 * t₀ * z = 0 := by
    have hc := congrArg (fun f : Polynomial E ↦ f.coeff 2) heq
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C_succ] at hc
    norm_num at hc; linear_combination hc
  have e3 : s₂ * u₁ + p₂ * w₁ + t₀ = 0 := by
    have hc := congrArg (fun f : Polynomial E ↦ f.coeff 3) heq
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C_succ] at hc
    norm_num at hc; linear_combination hc
  rw [hS_ev, hP_ev, hSd_ev, hPd_ev, hu_ev, hw_ev]
  unfold sylvesterDet2
  change ((s₀ * p₂ - s₂ * p₀) ^ 2 - (s₀ * p₁ - s₁ * p₀) * (s₁ * p₂ - s₂ * p₁)) * (w₀ + w₁ * z) = _ ∧
    ((s₀ * p₂ - s₂ * p₀) ^ 2 - (s₀ * p₁ - s₁ * p₀) * (s₁ * p₂ - s₂ * p₁)) * (u₀ + u₁ * z) = _
  constructor
  · linear_combination
      (p₀ * s₂ ^ 2 - p₁ * s₁ * s₂ - p₁ * s₂ ^ 2 * z - p₂ * s₀ * s₂ + p₂ * s₁ ^ 2 + p₂ * s₁ * s₂ * z) * e0 +
      (p₀ * s₂ ^ 2 * z + p₁ * s₀ * s₂ - p₂ * s₀ * s₁ - p₂ * s₀ * s₂ * z) * e1 +
      (-p₀ * s₀ * s₂ - p₀ * s₁ * s₂ * z + p₁ * s₀ * s₂ * z + p₂ * s₀ ^ 2) * e2 +
      (p₀ * s₀ * s₁ - p₀ * s₀ * s₂ * z + p₀ * s₁ ^ 2 * z - p₁ * s₀ ^ 2 - p₁ * s₀ * s₁ * z + p₂ * s₀ ^ 2 * z) * e3
  · linear_combination
      (-p₀ * p₂ * s₂ + p₁ ^ 2 * s₂ - p₁ * p₂ * s₁ + p₁ * p₂ * s₂ * z + p₂ ^ 2 * s₀ - p₂ ^ 2 * s₁ * z) * e0 +
      (-p₀ * p₁ * s₂ + p₀ * p₂ * s₁ - p₀ * p₂ * s₂ * z + p₂ ^ 2 * s₀ * z) * e1 +
      (p₀ ^ 2 * s₂ - p₀ * p₂ * s₀ + p₀ * p₂ * s₁ * z - p₁ * p₂ * s₀ * z) * e2 +
      (-p₀ ^ 2 * s₁ + p₀ ^ 2 * s₂ * z + p₀ * p₁ * s₀ - p₀ * p₁ * s₁ * z - p₀ * p₂ * s₀ * z + p₁ ^ 2 * s₀ * z) * e3

/-- Polynomial specialization of a multiaffine `F : MvPolynomial (Fin 4) E` in slot `1` (`v = l₁`),
fixing `(l₀, l₂, l₃)` to scalars `(a₀, a₂, a₃)`. Has `natDegree ≤ 1`. -/
private def slot1Poly (F : MvPolynomial (Fin 4) E) (a₀ a₂ a₃ : E) : Polynomial E :=
  MvPolynomial.aeval ![Polynomial.C a₀, Polynomial.X, Polynomial.C a₂, Polynomial.C a₃] F

private theorem eval_slot1Poly (F : MvPolynomial (Fin 4) E) (a₀ a₂ a₃ v : E) :
    (slot1Poly F a₀ a₂ a₃).eval v = eval ![a₀, v, a₂, a₃] F := by
  unfold slot1Poly
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]
    fin_cases i <;> simp

private theorem aeval_congr_vars {σ : Type*} [DecidableEq σ] {R : Type*} [CommSemiring R] [Algebra E R]
    {f g : σ → R} {P : MvPolynomial σ E} (h : ∀ i ∈ P.vars, f i = g i) :
    MvPolynomial.aeval f P = MvPolynomial.aeval g P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  congr 1
  refine Finsupp.prod_congr fun i hi ↦ ?_
  rw [h i ((mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩)]

private theorem natDegree_slot1Poly_le_one [Infinite E] {F : MvPolynomial (Fin 4) E} (h1 : F.degreeOf 1 ≤ 1)
    (a₀ a₂ a₃ : E) : (slot1Poly F a₀ a₂ a₃).natDegree ≤ 1 := by
  have hlin := eq_X_mul_pderiv_add_evalZeroVar h1
  have hdeg0 (G : MvPolynomial (Fin 4) E) (hnot : (1 : Fin 4) ∉ G.vars) :
      (slot1Poly G a₀ a₂ a₃).natDegree = 0 := by
    have heq : slot1Poly G a₀ a₂ a₃ = Polynomial.C (eval ![a₀, 0, a₂, a₃] G) := by
      unfold slot1Poly
      have h1' : MvPolynomial.aeval ![Polynomial.C a₀, Polynomial.X, Polynomial.C a₂, Polynomial.C a₃] G =
          MvPolynomial.aeval ![Polynomial.C a₀, (0 : Polynomial E), Polynomial.C a₂, Polynomial.C a₃] G := by
        refine aeval_congr_vars fun i hi ↦ ?_
        fin_cases i
        · rfl
        · exact absurd hi hnot
        · rfl
        · rfl
      rw [h1']
      clear hnot h1'
      induction G using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p i ih =>
        rw [map_mul, map_mul, map_mul, ih, aeval_X, eval_X]
        congr 1; fin_cases i <;> simp
    rw [heq, Polynomial.natDegree_C]
  have hnot_pd : (1 : Fin 4) ∉ (pderiv 1 F).vars := notMem_vars_pderiv_of_deg_le_one h1
  have hnot_ez : (1 : Fin 4) ∉ (evalZeroVar 1 F).vars := notMem_vars_evalZeroVar 1 F
  have hsp : slot1Poly F a₀ a₂ a₃ =
      Polynomial.X * slot1Poly (pderiv 1 F) a₀ a₂ a₃ + slot1Poly (evalZeroVar 1 F) a₀ a₂ a₃ := by
    conv_lhs => rw [hlin]
    simp [slot1Poly]
  rw [hsp]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by rw [hdeg0 _ hnot_ez]; omega))
  exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_X, hdeg0 _ hnot_pd])

private theorem poly_eq_of_eval_eq_inf [Infinite E] {f g : Polynomial E}
    (h : ∀ v : E, f.eval v = g.eval v) : f = g := by
  classical
  by_contra hne
  have hsub : f - g ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (f - g).roots.toFinset
  apply hv
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub).mpr (by simp [h v]))

/-- **Master Algebraic Theorem `(A16) → (A18)`:**
Over any infinite field `E`, let `A, B : MvPolynomial (Fin 4) E` have degree `≤ 1` in slot `1`,
let `P, S : Polynomial E` be coprime with `S ≠ 0`, and let `T : Polynomial E` be nonzero,
satisfying `(A16)`:
```
  ∀ l₀ v l₂ l₃ : E,
    S.eval v * eval ![l₀, v, l₂, l₃] B + P.eval v * eval ![l₀, v, l₂, l₃] A =
      T.eval v * (l₀ - v) * (l₂ - v) * (l₃ - v).
```
Then:
1. `T` is a nonzero constant: `T = Polynomial.C (T.coeff 0)` with `T.coeff 0 ≠ 0`;
2. `S.natDegree ≤ 2`, `P.natDegree ≤ 2`, and `S.natDegree = 2 ∨ P.natDegree = 2`;
3. `sylvesterDet2 S P ≠ 0`;
4. For every `z : E`, `(A18)` holds:
   `sylvesterDet2 S P * eval (fun _ ↦ z) A = T.coeff 0 * S.eval z * (P'.eval z * S.eval z - P.eval z * S'.eval z)`
   and
   `sylvesterDet2 S P * eval (fun _ ↦ z) B = -T.coeff 0 * P.eval z * (P'.eval z * S.eval z - P.eval z * S'.eval z)`. -/
theorem diag_adjugate_A18_of_A16 [Infinite E] {A B : MvPolynomial (Fin 4) E}
    (hA1 : A.degreeOf 1 ≤ 1) (hB1 : B.degreeOf 1 ≤ 1)
    {P S T : Polynomial E} (hS_ne : S ≠ 0) (hT_ne : T ≠ 0)
    (hcop : ∀ r : Polynomial E, r ∣ P → r ∣ S → IsUnit r)
    (hA16 : ∀ l₀ v l₂ l₃ : E,
      S.eval v * eval ![l₀, v, l₂, l₃] B + P.eval v * eval ![l₀, v, l₂, l₃] A =
        T.eval v * (l₀ - v) * (l₂ - v) * (l₃ - v)) :
    T.natDegree = 0 ∧ T.coeff 0 ≠ 0 ∧
      S.natDegree ≤ 2 ∧ P.natDegree ≤ 2 ∧ (S.natDegree = 2 ∨ P.natDegree = 2) ∧
      sylvesterDet2 S P ≠ 0 ∧
      ∀ z : E,
        sylvesterDet2 S P * eval (fun _ ↦ z) A =
          T.coeff 0 * S.eval z * (P.derivative.eval z * S.eval z - P.eval z * S.derivative.eval z) ∧
        sylvesterDet2 S P * eval (fun _ ↦ z) B =
          -T.coeff 0 * P.eval z * (P.derivative.eval z * S.eval z - P.eval z * S.derivative.eval z) := by
  classical
  -- Step 1: Extract the 4 polynomials `X^k * T` (`k = 0..3`) in `V = span_E (range gV)`.
  let gV : Fin 4 → Polynomial E := ![S, Polynomial.X * S, P, Polynomial.X * P]
  let V : Submodule E (Polynomial E) := Submodule.span E (Set.range gV)
  have hmem_gV (i : Fin 4) : gV i ∈ V := Submodule.subset_span ⟨i, rfl⟩
  have hmemV (u w : Polynomial E) (hu : u.natDegree ≤ 1) (hw : w.natDegree ≤ 1) :
      S * u + P * w ∈ V := by
    rw [poly_eq_lin_of_natDegree_le_one hu, poly_eq_lin_of_natDegree_le_one hw]
    have hrew : S * (Polynomial.C (u.coeff 0) + Polynomial.C (u.coeff 1) * Polynomial.X) +
          P * (Polynomial.C (w.coeff 0) + Polynomial.C (w.coeff 1) * Polynomial.X) =
        u.coeff 0 • gV 0 + u.coeff 1 • gV 1 + w.coeff 0 • gV 2 + w.coeff 1 • gV 3 := by
      simp only [gV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Polynomial.smul_eq_C_mul]
      ring
    rw [hrew]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (hmem_gV 0)
    · exact Submodule.smul_mem _ _ (hmem_gV 1)
    · exact Submodule.smul_mem _ _ (hmem_gV 2)
    · exact Submodule.smul_mem _ _ (hmem_gV 3)
  have hF_in_V (a₀ a₂ a₃ : E) :
      T * (Polynomial.C a₀ - Polynomial.X) * (Polynomial.C a₂ - Polynomial.X) *
        (Polynomial.C a₃ - Polynomial.X) ∈ V := by
    have heq : S * slot1Poly B a₀ a₂ a₃ + P * slot1Poly A a₀ a₂ a₃ =
        T * (Polynomial.C a₀ - Polynomial.X) * (Polynomial.C a₂ - Polynomial.X) *
          (Polynomial.C a₃ - Polynomial.X) := by
      refine poly_eq_of_eval_eq_inf fun v ↦ ?_
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X, eval_slot1Poly]
      exact hA16 a₀ v a₂ a₃
    rw [← heq]
    exact hmemV _ _ (natDegree_slot1Poly_le_one hB1 a₀ a₂ a₃) (natDegree_slot1Poly_le_one hA1 a₀ a₂ a₃)
  have hX3T : Polynomial.X ^ 3 * T ∈ V := by
    have h0 := hF_in_V 0 0 0
    have heq : Polynomial.X ^ 3 * T =
        -(T * (Polynomial.C 0 - Polynomial.X) * (Polynomial.C 0 - Polynomial.X) *
          (Polynomial.C 0 - Polynomial.X)) := by simp; ring
    rw [heq]; exact Submodule.neg_mem _ h0
  have hX2T : Polynomial.X ^ 2 * T ∈ V := by
    have h1 := Submodule.sub_mem V (hF_in_V 1 0 0) (hF_in_V 0 0 0)
    have heq : Polynomial.X ^ 2 * T =
        T * (Polynomial.C 1 - Polynomial.X) * (Polynomial.C 0 - Polynomial.X) *
          (Polynomial.C 0 - Polynomial.X) -
        T * (Polynomial.C 0 - Polynomial.X) * (Polynomial.C 0 - Polynomial.X) *
          (Polynomial.C 0 - Polynomial.X) := by simp; ring
    rw [heq]; exact h1
  have hX1T : Polynomial.X * T ∈ V := by
    have h1 := Submodule.sub_mem V (Submodule.sub_mem V (hF_in_V 1 1 0) (hF_in_V 1 0 0))
      (Submodule.sub_mem V (hF_in_V 0 1 0) (hF_in_V 0 0 0))
    have heq : Polynomial.X * T =
        -((T * (Polynomial.C 1 - Polynomial.X) * (Polynomial.C 1 - Polynomial.X) *
            (Polynomial.C 0 - Polynomial.X) -
          T * (Polynomial.C 1 - Polynomial.X) * (Polynomial.C 0 - Polynomial.X) *
            (Polynomial.C 0 - Polynomial.X)) -
         (T * (Polynomial.C 0 - Polynomial.X) * (Polynomial.C 1 - Polynomial.X) *
            (Polynomial.C 0 - Polynomial.X) -
          T * (Polynomial.C 0 - Polynomial.X) * (Polynomial.C 0 - Polynomial.X) *
            (Polynomial.C 0 - Polynomial.X))) := by simp; ring
    rw [heq]; exact Submodule.neg_mem _ h1
  have hX0T : T ∈ V := by
    have h1 := Submodule.sub_mem V
      (Submodule.sub_mem V (Submodule.sub_mem V (hF_in_V 1 1 1) (hF_in_V 1 1 0))
        (Submodule.sub_mem V (hF_in_V 1 0 1) (hF_in_V 1 0 0)))
      (Submodule.sub_mem V (Submodule.sub_mem V (hF_in_V 0 1 1) (hF_in_V 0 1 0))
        (Submodule.sub_mem V (hF_in_V 0 0 1) (hF_in_V 0 0 0)))
    have heq : T =
        ((T * (Polynomial.C 1 - Polynomial.X) * (Polynomial.C 1 - Polynomial.X) *
            (Polynomial.C 1 - Polynomial.X) -
          T * (Polynomial.C 1 - Polynomial.X) * (Polynomial.C 1 - Polynomial.X) *
            (Polynomial.C 0 - Polynomial.X)) -
         (T * (Polynomial.C 1 - Polynomial.X) * (Polynomial.C 0 - Polynomial.X) *
            (Polynomial.C 1 - Polynomial.X) -
          T * (Polynomial.C 1 - Polynomial.X) * (Polynomial.C 0 - Polynomial.X) *
            (Polynomial.C 0 - Polynomial.X))) -
        ((T * (Polynomial.C 0 - Polynomial.X) * (Polynomial.C 1 - Polynomial.X) *
            (Polynomial.C 1 - Polynomial.X) -
          T * (Polynomial.C 0 - Polynomial.X) * (Polynomial.C 1 - Polynomial.X) *
            (Polynomial.C 0 - Polynomial.X)) -
         (T * (Polynomial.C 0 - Polynomial.X) * (Polynomial.C 0 - Polynomial.X) *
            (Polynomial.C 1 - Polynomial.X) -
          T * (Polynomial.C 0 - Polynomial.X) * (Polynomial.C 0 - Polynomial.X) *
            (Polynomial.C 0 - Polynomial.X))) := by simp; ring
    rw [heq]; exact h1
  -- Step 2: `U = span_E {T, X*T, X²*T, X³*T} ≤ V`, `finrank U = 4 ≥ finrank V`, so `U = V`!
  let bU : Fin 4 → Polynomial E := fun i ↦ Polynomial.X ^ (i : ℕ) * T
  let U : Submodule E (Polynomial E) := Submodule.span E (Set.range bU)
  have hUV : U ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simpa [bU] using hX0T
    · simpa [bU] using hX1T
    · simpa [bU] using hX2T
    · simpa [bU] using hX3T
  have hbU_li : LinearIndependent E bU := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (∑ i : Fin 4, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) * T = 0 := by
      rw [Finset.sum_mul]
      simpa [bU, Polynomial.smul_eq_C_mul, mul_assoc] using hc
    have hpoly0 : (∑ i : Fin 4, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) = 0 :=
      (mul_eq_zero.mp hsum).resolve_right hT_ne
    intro i
    have hci := congrArg (fun f : Polynomial E ↦ f.coeff (i : ℕ)) hpoly0
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hci
    rw [Finset.sum_eq_single i] at hci
    · simpa using hci
    · intro j _ hji
      exact ite_eq_right (Fin.val_ne_of_ne hji.symm)
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hV_fg : FiniteDimensional E V :=
    FiniteDimensional.span_of_finite E (Set.finite_range gV)
  have hU_fg : FiniteDimensional E U :=
    FiniteDimensional.span_of_finite E (Set.finite_range bU)
  have hfinU : Module.finrank E U = 4 := by
    rw [finrank_span_eq_card hbU_li, Fintype.card_fin]
  have hfinV_le : Module.finrank E V ≤ 4 := by
    have hV_rng : V = LinearMap.range (Fintype.linearCombination E gV) := by
      rw [Fintype.range_linearCombination]
    rw [hV_rng]
    exact (LinearMap.finrank_range_le _).trans (by simp)
  have hU_eq_V : U = V := by
    have hle := Submodule.finrank_mono hUV
    exact Submodule.eq_of_le_of_finrank_eq hUV (by omega)
  -- Step 3: Every `f ∈ U` has the form `q * T` with `q.natDegree ≤ 3`.
  have hU_form : ∀ f ∈ U, ∃ q : Polynomial E, q.natDegree ≤ 3 ∧ f = q * T := by
    intro f hf
    rw [Submodule.mem_span_range_iff_exists_fun] at hf
    obtain ⟨c, rfl⟩ := hf
    refine ⟨∑ i : Fin 4, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ), ?_, ?_⟩
    · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]; exact Nat.le_of_lt_succ i.isLt
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [bU, Polynomial.smul_eq_C_mul, mul_assoc]
  have hS_in_U : S ∈ U := hU_eq_V.symm ▸ hmem_gV 0
  have hXS_in_U : Polynomial.X * S ∈ U := hU_eq_V.symm ▸ hmem_gV 1
  have hP_in_U : P ∈ U := hU_eq_V.symm ▸ hmem_gV 2
  have hXP_in_U : Polynomial.X * P ∈ U := hU_eq_V.symm ▸ hmem_gV 3
  obtain ⟨qS, _, hqS⟩ := hU_form S hS_in_U
  obtain ⟨qP, _, hqP⟩ := hU_form P hP_in_U
  have hT_unit : IsUnit T := hcop T ⟨qP, by rw [hqP, mul_comm]⟩ ⟨qS, by rw [hqS, mul_comm]⟩
  have hT_deg0 : T.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hT_unit
  have hT_eqC : T = Polynomial.C (T.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hT_deg0
  have ht0_ne : T.coeff 0 ≠ 0 := fun h0 ↦ hT_ne (by rw [hT_eqC, h0, map_zero])
  have hS_deg2 : S.natDegree ≤ 2 := by
    obtain ⟨q, hq3, hq⟩ := hU_form (Polynomial.X * S) hXS_in_U
    have hdeg_XS : (Polynomial.X * S).natDegree ≤ 3 := by
      rw [hq, hT_eqC]
      exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C]; omega)
    rw [Polynomial.natDegree_X_mul hS_ne] at hdeg_XS
    omega
  have hP_deg2 : P.natDegree ≤ 2 := by
    by_cases hP0 : P = 0
    · simp [hP0]
    · obtain ⟨q, hq3, hq⟩ := hU_form (Polynomial.X * P) hXP_in_U
      have hdeg_XP : (Polynomial.X * P).natDegree ≤ 3 := by
        rw [hq, hT_eqC]
        exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C]; omega)
      rw [Polynomial.natDegree_X_mul hP0] at hdeg_XP
      omega
  have hmax2 : S.natDegree = 2 ∨ P.natDegree = 2 := by
    by_contra hnot
    push Not at hnot
    have hS1 : S.natDegree ≤ 1 := by omega
    have hP1 : P.natDegree ≤ 1 := by omega
    have hV_deg2 : ∀ f ∈ V, f.natDegree ≤ 2 := by
      intro f hf
      refine Submodule.span_induction (p := fun g _ ↦ g.natDegree ≤ 2) ?_ (by simp)
        (fun x y _ _ hx hy ↦ (Polynomial.natDegree_add_le _ _).trans (max_le hx hy))
        (fun a x _ hx ↦ (Polynomial.natDegree_smul_le _ _).trans hx) hf
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> dsimp only [gV]
      · exact hS1.trans (by decide)
      · exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_X]; omega)
      · exact hP1.trans (by decide)
      · exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_X]; omega)
    have h3le2 := hV_deg2 (Polynomial.X ^ 3 * T) hX3T
    rw [hT_eqC, Polynomial.natDegree_mul (pow_ne_zero 3 Polynomial.X_ne_zero)
      (Polynomial.C_ne_zero.mpr ht0_ne), Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at h3le2
    omega
  have hΔ_ne : sylvesterDet2 S P ≠ 0 := sylvesterDet2_ne_zero_of_coprime hcop hS_deg2 hP_deg2 hmax2
  refine ⟨hT_deg0, ht0_ne, hS_deg2, hP_deg2, hmax2, hΔ_ne, fun z ↦ ?_⟩
  -- Step 4: Set `l₀ = l₂ = l₃ = z` in `(A16)` and apply `adjugate_A18_of_cubic_eq`!
  have hcub : S * slot1Poly B z z z + P * slot1Poly A z z z =
      Polynomial.C (T.coeff 0) * (Polynomial.C z - Polynomial.X) ^ 3 := by
    refine poly_eq_of_eval_eq_inf fun v ↦ ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, eval_slot1Poly]
    have h := hA16 z v z z
    have hTv : T.eval v = T.coeff 0 := by rw [hT_eqC, Polynomial.eval_C, Polynomial.coeff_C_zero]
    rw [hTv] at h
    linear_combination h
  have hadj := adjugate_A18_of_cubic_eq hS_deg2 hP_deg2
    (natDegree_slot1Poly_le_one hB1 z z z) (natDegree_slot1Poly_le_one hA1 z z z)
    (T.coeff 0) z hcub
  have hAz : (slot1Poly A z z z).eval z = eval (fun _ ↦ z) A := by
    rw [eval_slot1Poly]
    exact congrArg (fun f ↦ eval f A) (funext fun i ↦ by fin_cases i <;> rfl)
  have hBz : (slot1Poly B z z z).eval z = eval (fun _ ↦ z) B := by
    rw [eval_slot1Poly]
    exact congrArg (fun f ↦ eval f B) (funext fun i ↦ by fin_cases i <;> rfl)
  rwa [hAz, hBz] at hadj

end PureAlgebraA16A18

/-! ## Section 2. Coprime Bivariate Representation & Bézout Specialization -/

section BivariateRatPhi

variable {K : Type*} [Field K]

private theorem polyInVar_pderiv_eq_derivative_h0 {σ : Type*} [DecidableEq σ] (k : σ)
    (g : σ → K) (f : MvPolynomial σ K) :
    polyInVar k g (pderiv k f) = (polyInVar k g f).derivative := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [polyInVar]
  | add p q hp hq =>
    unfold polyInVar at hp hq ⊢
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j ih =>
    unfold polyInVar at ih ⊢
    rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      map_mul, Polynomial.derivative_mul, ih]
    by_cases hjk : j = k
    · subst hjk
      simp only [Pi.single_eq_same, map_one, aeval_X, update_self, Polynomial.derivative_X]
      ring
    · simp only [Pi.single_eq_of_ne hjk, map_zero, mul_zero, aeval_X, update_of_ne hjk,
        Polynomial.derivative_C]
      ring

private theorem pderiv_eq_zero_of_dvd_pderiv_h0 [CharZero K] {σ : Type*} [DecidableEq σ]
    [Fintype σ] (k : σ) {f : MvPolynomial σ K} (hf : f ≠ 0) (hdvd : f ∣ pderiv k f) :
    pderiv k f = 0 := by
  by_contra hne
  obtain ⟨c, hc⟩ := hdvd
  have hc_ne : c ≠ 0 := fun h0 ↦ hne (by rw [hc, h0, mul_zero])
  obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hf hc_ne)
  rw [map_mul] at hg
  have hfg : eval g f ≠ 0 := left_ne_zero_of_mul hg
  have hcg : eval g c ≠ 0 := right_ne_zero_of_mul hg
  have hP_ne : polyInVar k g f ≠ 0 := fun h0 ↦ hfg (by
    have := congrArg (fun r : Polynomial K ↦ r.eval (g k)) h0
    rwa [Polynomial.eval_zero, eval_polyInVar, update_eq_self] at this)
  have hC_ne : polyInVar k g c ≠ 0 := fun h0 ↦ hcg (by
    have := congrArg (fun r : Polynomial K ↦ r.eval (g k)) h0
    rwa [Polynomial.eval_zero, eval_polyInVar, update_eq_self] at this)
  have hmul_poly : (polyInVar k g f).derivative = polyInVar k g f * polyInVar k g c := by
    rw [← polyInVar_pderiv_eq_derivative_h0, hc, polyInVar, map_mul]; rfl
  have hder_ne : (polyInVar k g f).derivative ≠ 0 := by
    rw [hmul_poly]; exact mul_ne_zero hP_ne hC_ne
  have hlt : (polyInVar k g f).derivative.natDegree < (polyInVar k g f).natDegree :=
    Polynomial.natDegree_derivative_lt (fun h0 ↦ hder_ne (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]))
  rw [hmul_poly, Polynomial.natDegree_mul hP_ne hC_ne] at hlt
  omega

private theorem notMem_vars_of_pderiv_eq_zero_h0 [CharZero K] {σ : Type*} [DecidableEq σ]
    (k : σ) {f : MvPolynomial σ K} (h0 : pderiv k f = 0) : k ∉ f.vars := by
  intro hk
  obtain ⟨m, hm_supp, hmk⟩ := (mem_vars_iff_mem_support k).mp hk
  have hm_ne : f.coeff m ≠ 0 := mem_support_iff.mp hm_supp
  have hmk_pos : 0 < m k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmk)
  let m' : σ →₀ ℕ := m - Finsupp.single k 1
  have hm_eq : m' + Finsupp.single k 1 = m := by
    ext j; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hj
    · subst hj; omega
    · omega
  have hc := congrArg (fun r ↦ r.coeff m') h0
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_pderiv, hm_eq] at hc
  have hnat : ((m' k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hmk_eq : m k = m' k + 1 := by
    have := congrArg (fun (s : σ →₀ ℕ) ↦ s k) hm_eq
    simpa [Finsupp.add_apply, Finsupp.single_apply] using this.symm
  rw [← hmk_eq] at hnat
  rcases mul_eq_zero.mp hc with h1 | h2
  · exact hm_ne h1
  · exact hnat (by simpa [hmk_eq] using h2)

/-- Clear denominators of a polynomial over `FractionRing (Polynomial K)`. -/
private theorem clear_denom_poly_frac (f : Polynomial (FractionRing (Polynomial K))) :
    ∃ (d : Polynomial K) (g : Polynomial (Polynomial K)),
      d ≠ 0 ∧ Polynomial.C (algebraMap (Polynomial K) (FractionRing (Polynomial K)) d) * f =
        Polynomial.map (algebraMap (Polynomial K) (FractionRing (Polynomial K))) g := by
  let ι := algebraMap (Polynomial K) (FractionRing (Polynomial K))
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨dp, gp, hdp, hpe⟩ := hp
    obtain ⟨dq, gq, hdq, hqe⟩ := hq
    refine ⟨dp * dq, Polynomial.C dq * gp + Polynomial.C dp * gq, mul_ne_zero hdp hdq, ?_⟩
    simp only [map_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
    calc Polynomial.C (ι dp) * Polynomial.C (ι dq) * (p + q)
        = Polynomial.C (ι dq) * (Polynomial.C (ι dp) * p) +
          Polynomial.C (ι dp) * (Polynomial.C (ι dq) * q) := by ring
      _ = Polynomial.C (ι dq) * Polynomial.map ι gp +
          Polynomial.C (ι dp) * Polynomial.map ι gq := by rw [hpe, hqe]
  | monomial n a =>
    obtain ⟨num, den, hden, ha⟩ := IsFractionRing.div_surjective (A := Polynomial K) a
    have hden_ne : den ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hden
    refine ⟨den, Polynomial.monomial n num, hden_ne, ?_⟩
    rw [Polynomial.map_monomial, ← ha, Polynomial.C_mul_monomial]
    have hι_ne : ι den ≠ 0 := by
      intro h0
      exact hden_ne (IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))
        (h0.trans (map_zero ι).symm))
    rw [mul_div_cancel₀ _ hι_ne]

/-- Convert `F : MvPolynomial (Fin 3) K` independent of variable `0` to `Polynomial (Polynomial K)`
(outer variable = `2 : Fin 3`, inner variable = `1 : Fin 3`). -/
private def toBivar : MvPolynomial (Fin 3) K →ₐ[K] Polynomial (Polynomial K) :=
  MvPolynomial.aeval ![0, Polynomial.C Polynomial.X, Polynomial.X]

/-- Embed `Polynomial (Polynomial K)` back into `MvPolynomial (Fin 3) K`
(outer `X ↦ X 2`, inner `X ↦ X 1`). -/
private def fromBivar (f : Polynomial (Polynomial K)) : MvPolynomial (Fin 3) K :=
  Polynomial.eval₂ (Polynomial.aeval (X (1 : Fin 3) : MvPolynomial (Fin 3) K)).toRingHom
    (X (2 : Fin 3)) f

private theorem fromBivar_add (f g : Polynomial (Polynomial K)) :
    fromBivar (f + g) = fromBivar f + fromBivar g := Polynomial.eval₂_add _ _

private theorem fromBivar_mul (f g : Polynomial (Polynomial K)) :
    fromBivar (f * g) = fromBivar f * fromBivar g := Polynomial.eval₂_mul _ _

private theorem fromBivar_C (c : Polynomial K) :
    fromBivar (Polynomial.C c) = Polynomial.aeval (X (1 : Fin 3) : MvPolynomial (Fin 3) K) c :=
  Polynomial.eval₂_C _ _

private theorem eval_fromBivar (f : Polynomial (Polynomial K)) (m : Fin 3 → K) :
    eval m (fromBivar f) = (f.map (Polynomial.evalRingHom (m 1))).eval (m 2) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [fromBivar_add, map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, fromBivar_mul, fromBivar_C, map_mul,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.coe_evalRingHom]
    have hpow : eval m (fromBivar (Polynomial.X ^ n : Polynomial (Polynomial K))) = m 2 ^ n := by
      unfold fromBivar
      rw [Polynomial.eval₂_pow, Polynomial.eval₂_X, map_pow, eval_X]
    have hc : eval m (Polynomial.aeval (X (1 : Fin 3) : MvPolynomial (Fin 3) K) c) = c.eval (m 1) := by
      induction c using Polynomial.induction_on' with
      | add a b ha hb => simp [ha, hb]
      | monomial k r => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    rw [hpow, hc]

private theorem fromBivar_toBivar [Infinite K] {F : MvPolynomial (Fin 3) K}
    (h0 : (0 : Fin 3) ∉ F.vars) : fromBivar (toBivar F) = F := by
  refine sub_eq_zero.mp ?_
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial (Fin 3) K)) one_ne_zero fun m _ ↦ ?_
  rw [map_sub, eval_fromBivar]
  have hev : ∀ G : MvPolynomial (Fin 3) K,
      ((toBivar G).map (Polynomial.evalRingHom (m 1))).eval (m 2) =
        eval ![0, m 1, m 2] G := fun G ↦ by
    induction G using MvPolynomial.induction_on with
    | C a =>
      have hC : toBivar (C a) = Polynomial.C (Polynomial.C a) := by
        unfold toBivar
        rw [MvPolynomial.aeval_C]
        rfl
      rw [hC, Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, eval_C]
    | add p q hp hq =>
      rw [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq, map_add]
    | mul_X p i ih =>
      rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, ih, map_mul, eval_X]
      apply congrArg (fun x : K ↦ eval ![0, m 1, m 2] p * x)
      unfold toBivar; rw [MvPolynomial.aeval_X]
      fin_cases i <;> simp [Polynomial.map_C]
  rw [hev F]
  have hcongr : eval ![0, m 1, m 2] F = eval m F := by
    refine eval_congr_vars fun i hi ↦ ?_
    fin_cases i
    · exact absurd hi h0
    · rfl
    · rfl
  rw [hcongr, sub_self]

private theorem notMem_vars_fromBivar_C (c : Polynomial K) :
    (2 : Fin 3) ∉ (fromBivar (Polynomial.C c)).vars := by
  rw [fromBivar_C]
  induction c using Polynomial.induction_on' with
  | add a b ha hb =>
    intro hm; rw [map_add] at hm
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm) with h1 | h2
    · exact ha h1
    · exact hb h2
  | monomial n r =>
    intro hm; rw [Polynomial.aeval_monomial] at hm
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
    · rw [MvPolynomial.algebraMap_eq, MvPolynomial.vars_C] at h1
      exact Finset.notMem_empty _ h1
    · have h3 := MvPolynomial.vars_pow (X (1 : Fin 3) : MvPolynomial (Fin 3) K) n h2
      rw [MvPolynomial.vars_X] at h3
      exact (by decide : (2 : Fin 3) ≠ 1) (Finset.mem_singleton.mp h3)

private theorem dvd_not_of_var_notMem [Infinite K] {σ : Type*} [DecidableEq σ] [Fintype σ]
    (k : σ) {r c : MvPolynomial σ K} (hc_ne : c ≠ 0) (hc_not : k ∉ c.vars) (hr_in : k ∈ r.vars) :
    ¬ (r ∣ c) := by
  classical
  rintro ⟨t, hrt⟩
  have ht_ne : t ≠ 0 := fun h0 ↦ hc_ne (by rw [hrt, h0, mul_zero])
  have hr_ne : r ≠ 0 := fun h0 ↦ by rw [h0, MvPolynomial.vars_0] at hr_in; exact Finset.notMem_empty _ hr_in
  obtain ⟨m0, hm0_supp, hm0_k⟩ := (mem_vars_iff_mem_support k).mp hr_in
  have hr_deg_pos : 0 < r.degreeOf k :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm0_k))
      (MvPolynomial.le_degreeOf_of_mem_support k hm0_supp)
  obtain ⟨m, hm_supp, hmk⟩ : ∃ m ∈ r.support, m k = r.degreeOf k := by
    have hne : r.support.Nonempty := MvPolynomial.support_nonempty.mpr hr_ne
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image r.support (fun s ↦ s k) hne
    refine ⟨m, hm, le_antisymm (MvPolynomial.le_degreeOf_of_mem_support k hm) ?_⟩
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_le fun s hs ↦ hmax s hs
  let d := r.degreeOf k
  let lc : MvPolynomial σ K :=
    ∑ s ∈ r.support.filter (fun s ↦ s k = d), monomial (s - Finsupp.single k d) (r.coeff s)
  have hlc_ne : lc ≠ 0 := by
    intro h0
    have hm_mem : m ∈ r.support.filter (fun s ↦ s k = d) := Finset.mem_filter.mpr ⟨hm_supp, hmk⟩
    have hc0 := congrArg (fun p : MvPolynomial σ K ↦ p.coeff (m - Finsupp.single k d)) h0
    rw [AddMonoidAlgebra.coeff_zero, coeff_sum] at hc0
    rw [Finset.sum_eq_single m] at hc0
    · rw [coeff_monomial, ite_eq_left rfl] at hc0
      exact (mem_support_iff.mp hm_supp) hc0
    · intro s hs hsm
      rw [coeff_monomial, ite_eq_right]
      intro heq; apply hsm
      have hsd : s k = d := (Finset.mem_filter.mp hs).2
      ext j
      have hj := congrArg (fun f : σ →₀ ℕ ↦ f j) heq
      simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hj
      by_cases hjk : j = k
      · subst hjk; rw [hsd, hmk]
      · rw [ite_eq_right (Ne.symm hjk), Nat.sub_zero, Nat.sub_zero] at hj; exact hj
    · intro hm'; exact absurd hm_mem hm'
  obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hlc_ne ht_ne)
  rw [map_mul] at hg
  have hlc_g : eval g lc ≠ 0 := left_ne_zero_of_mul hg
  have ht_g : eval g t ≠ 0 := right_ne_zero_of_mul hg
  have hpt_ne : polyInVar k g t ≠ 0 := fun h0 ↦ ht_g (by
    have := congrArg (fun q : Polynomial K ↦ q.eval (g k)) h0
    rwa [Polynomial.eval_zero, eval_polyInVar, update_eq_self] at this)
  have hpr_coeff : (polyInVar k g r).coeff d = eval g lc := by
    have hpr_sum : polyInVar k g r =
        ∑ s ∈ r.support, Polynomial.C (r.coeff s * ∏ j ∈ s.support.erase k, g j ^ s j) *
          Polynomial.X ^ s k := by
      conv_lhs => rw [r.as_sum]
      rw [polyInVar, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq, Polynomial.C_mul, Finsupp.prod]
      by_cases hsk : k ∈ s.support
      · rw [← Finset.mul_prod_erase s.support _ hsk, update_self]
        have hprod : ∏ x ∈ s.support.erase k,
              (update (fun u ↦ Polynomial.C (g u)) k Polynomial.X x) ^ s x =
            Polynomial.C (∏ x ∈ s.support.erase k, g x ^ s x) := by
          rw [map_prod]
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          rw [update_of_ne (Finset.mem_erase.mp hx).1, map_pow]
        rw [hprod]; ring
      · have hs0 : s k = 0 := Finsupp.notMem_support_iff.mp hsk
        have herase : s.support.erase k = s.support := Finset.erase_eq_of_notMem hsk
        rw [hs0, pow_zero, mul_one, herase]
        have hprod : ∏ x ∈ s.support,
              (update (fun u ↦ Polynomial.C (g u)) k Polynomial.X x) ^ s x =
            Polynomial.C (∏ x ∈ s.support, g x ^ s x) := by
          rw [map_prod]
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          rw [update_of_ne (fun hxk ↦ hsk (by rwa [← hxk])), map_pow]
        rw [hprod]
    rw [hpr_sum, Polynomial.finsetSum_coeff]
    dsimp only [lc]; rw [map_sum]
    rw [← Finset.sum_filter_add_sum_filter_not r.support (fun s ↦ s k = d)]
    have hrest : ∑ s ∈ r.support.filter (fun s ↦ ¬ s k = d),
        (Polynomial.C (r.coeff s * ∏ j ∈ s.support.erase k, g j ^ s j) * Polynomial.X ^ s k).coeff d = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm (Finset.mem_filter.mp hs).2)]
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsd : s k = d := (Finset.mem_filter.mp hs).2
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left hsd.symm, eval_monomial, Finsupp.prod]
    congr 1
    have hsupp_sub : (s - Finsupp.single k d).support = s.support.erase k := by
      ext j
      simp only [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply,
        Finset.mem_erase, ne_eq]
      by_cases hjk : j = k
      · subst hjk; simp [hsd]
      · simp [hjk, Ne.symm hjk]
    rw [hsupp_sub]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [Finsupp.tsub_apply, Ne.symm hjk]
  have hpr_ne : polyInVar k g r ≠ 0 := fun h0 ↦ hlc_g (by rw [← hpr_coeff, h0, Polynomial.coeff_zero])
  have hpr_deg : d ≤ (polyInVar k g r).natDegree := Polynomial.le_natDegree_of_ne_zero (hpr_coeff ▸ hlc_g)
  have hpc_eq : polyInVar k g c = Polynomial.C (eval g c) := by
    refine poly_eq_of_eval_eq_inf fun x ↦ ?_
    rw [eval_polyInVar, Polynomial.eval_C]
    exact eval_congr_vars fun j hj ↦ update_of_ne (fun hjk ↦ hc_not (by rwa [← hjk])) x g
  have hpc_mul : polyInVar k g c = polyInVar k g r * polyInVar k g t := by
    rw [hrt, polyInVar, map_mul]; rfl
  have hdeg_c : (polyInVar k g c).natDegree = 0 := by rw [hpc_eq, Polynomial.natDegree_C]
  rw [hpc_mul, Polynomial.natDegree_mul hpr_ne hpt_ne] at hdeg_c
  omega

/-- **Bivariate Bézout Theorem:** If `P₃, S₃ : MvPolynomial (Fin 3) K` are coprime, `S₃ ≠ 0`,
and neither depends on `0 : Fin 3`, then their bivariate forms `P₂ = toBivar P₃`, `S₂ = toBivar S₃`
in `Polynomial (Polynomial K)` satisfy `P₂ * u + S₂ * v = Polynomial.C R` for some nonzero `R : Polynomial K`. -/
private theorem exists_bivar_bezout [Infinite K] {P₃ S₃ : MvPolynomial (Fin 3) K}
    (hS3 : S₃ ≠ 0) (hP0 : (0 : Fin 3) ∉ P₃.vars) (hS0 : (0 : Fin 3) ∉ S₃.vars)
    (hcop : ∀ r : MvPolynomial (Fin 3) K, r ∣ P₃ → r ∣ S₃ → IsUnit r) :
    ∃ (u v : Polynomial (Polynomial K)) (R : Polynomial K),
      R ≠ 0 ∧ toBivar P₃ * u + toBivar S₃ * v = Polynomial.C R := by
  classical
  let L := FractionRing (Polynomial K)
  let ι : Polynomial K →+* L := algebraMap (Polynomial K) L
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial K) L
  let P₂ := toBivar P₃
  let S₂ := toBivar S₃
  have hS2_ne : S₂ ≠ 0 := fun h0 ↦ hS3 (by
    rw [← fromBivar_toBivar hS0]; change fromBivar S₂ = 0; rw [h0]; simp [fromBivar])
  let P_L : Polynomial L := Polynomial.map ι P₂
  let S_L : Polynomial L := Polynomial.map ι S₂
  have hSL_ne : S_L ≠ 0 := fun h0 ↦ hS2_ne (Polynomial.map_injective ι hι_inj (by rwa [Polynomial.map_zero]))
  let g := EuclideanDomain.gcd P_L S_L
  have hg_ne : g ≠ 0 := fun h0 ↦ hSL_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right P_L S_L))
  by_cases hg0 : g.natDegree = 0
  · have hg_eqC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg0
    have hc_ne : g.coeff 0 ≠ 0 := fun h0 ↦ hg_ne (by rw [hg_eqC, h0, map_zero])
    obtain ⟨c_num, c_den, hc_den, hc_eq⟩ := IsFractionRing.div_surjective (A := Polynomial K) (g.coeff 0)
    have hc_den_ne : c_den ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc_den
    have hc_num_ne : c_num ≠ 0 := fun h0 ↦ hc_ne (by rw [← hc_eq, h0, map_zero, zero_div])
    obtain ⟨du, u₀, hdu_ne, hu_eq⟩ := clear_denom_poly_frac (EuclideanDomain.gcdA P_L S_L)
    obtain ⟨dv, v₀, hdv_ne, hv_eq⟩ := clear_denom_poly_frac (EuclideanDomain.gcdB P_L S_L)
    have hbez := EuclideanDomain.gcd_eq_gcd_ab P_L S_L
    have hmul : Polynomial.map ι (P₂ * (Polynomial.C (c_den * dv) * u₀) +
          S₂ * (Polynomial.C (c_den * du) * v₀)) =
        Polynomial.map ι (Polynomial.C (c_num * du * dv)) := by
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_mul]
      change P_L * (Polynomial.C (ι c_den) * Polynomial.C (ι dv) * Polynomial.map ι u₀) +
        S_L * (Polynomial.C (ι c_den) * Polynomial.C (ι du) * Polynomial.map ι v₀) =
        Polynomial.C (ι c_num) * Polynomial.C (ι du) * Polynomial.C (ι dv)
      rw [← hu_eq, ← hv_eq]
      have hstep : P_L * (Polynomial.C (ι c_den) * Polynomial.C (ι dv) * (Polynomial.C (ι du) * EuclideanDomain.gcdA P_L S_L)) +
          S_L * (Polynomial.C (ι c_den) * Polynomial.C (ι du) * (Polynomial.C (ι dv) * EuclideanDomain.gcdB P_L S_L)) =
          Polynomial.C (ι c_den) * Polynomial.C (ι du) * Polynomial.C (ι dv) *
            (P_L * EuclideanDomain.gcdA P_L S_L + S_L * EuclideanDomain.gcdB P_L S_L) := by ring
      rw [hstep, ← hbez]
      change Polynomial.C (ι c_den) * Polynomial.C (ι du) * Polynomial.C (ι dv) * g = _
      rw [hg_eqC, ← hc_eq]
      have hι_cden : ι c_den ≠ 0 := fun h0 ↦ hc_den_ne (hι_inj (h0.trans (map_zero ι).symm))
      rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_mul,
        ← Polynomial.C_mul]
      congr 1
      change ι c_den * ι du * ι dv * (ι c_num / ι c_den) = ι c_num * ι du * ι dv
      calc ι c_den * ι du * ι dv * (ι c_num / ι c_den)
          = (ι c_den * (ι c_num / ι c_den)) * ι du * ι dv := by ring
        _ = ι c_num * ι du * ι dv := by rw [mul_div_cancel₀ _ hι_cden]
    exact ⟨Polynomial.C (c_den * dv) * u₀, Polynomial.C (c_den * du) * v₀, c_num * du * dv,
      mul_ne_zero (mul_ne_zero hc_num_ne hdu_ne) hdv_ne,
      Polynomial.map_injective ι hι_inj hmul⟩
  · exfalso
    obtain ⟨qP_L, hqP_L⟩ := EuclideanDomain.gcd_dvd_left P_L S_L
    obtain ⟨qS_L, hqS_L⟩ := EuclideanDomain.gcd_dvd_right P_L S_L
    obtain ⟨dg, g₀, hdg_ne, hg₀⟩ := clear_denom_poly_frac g
    obtain ⟨dP, qP₀, hdP_ne, hqP₀⟩ := clear_denom_poly_frac qP_L
    obtain ⟨dS, qS₀, hdS_ne, hqS₀⟩ := clear_denom_poly_frac qS_L
    have hP_eq : Polynomial.C (dg * dP) * P₂ = g₀ * qP₀ := by
      refine Polynomial.map_injective ι hι_inj ?_
      simp only [Polynomial.map_mul, Polynomial.map_C, map_mul]
      change Polynomial.C (ι dg) * Polynomial.C (ι dP) * P_L = Polynomial.map ι g₀ * Polynomial.map ι qP₀
      rw [← hg₀, ← hqP₀, hqP_L]; ring
    have hS_eq : Polynomial.C (dg * dS) * S₂ = g₀ * qS₀ := by
      refine Polynomial.map_injective ι hι_inj ?_
      simp only [Polynomial.map_mul, Polynomial.map_C, map_mul]
      change Polynomial.C (ι dg) * Polynomial.C (ι dS) * S_L = Polynomial.map ι g₀ * Polynomial.map ι qS₀
      rw [← hg₀, ← hqS₀, hqS_L]; ring
    let g₃ := fromBivar g₀
    let c₁ := fromBivar (Polynomial.C (dg * dP))
    let c₂ := fromBivar (Polynomial.C (dg * dS))
    have hP3_eq : c₁ * P₃ = g₃ * fromBivar qP₀ := by
      rw [← fromBivar_toBivar hP0]
      change fromBivar (Polynomial.C (dg * dP)) * fromBivar P₂ = fromBivar g₀ * fromBivar qP₀
      rw [← fromBivar_mul, ← fromBivar_mul, hP_eq]
    have hS3_eq : c₂ * S₃ = g₃ * fromBivar qS₀ := by
      rw [← fromBivar_toBivar hS0]
      change fromBivar (Polynomial.C (dg * dS)) * fromBivar S₂ = fromBivar g₀ * fromBivar qS₀
      rw [← fromBivar_mul, ← fromBivar_mul, hS_eq]
    have hfromC_ne : ∀ d : Polynomial K, d ≠ 0 → fromBivar (Polynomial.C d) ≠ 0 := by
      intro d hd h0
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset d.roots.toFinset
      have hdx : d.eval x ≠ 0 := fun h ↦ hx (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hd).mpr h))
      have hev := congrArg (MvPolynomial.eval ![0, x, 0]) h0
      rw [map_zero, eval_fromBivar, Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom] at hev
      exact hdx hev
    have hc₁_ne : c₁ ≠ 0 := hfromC_ne _ (mul_ne_zero hdg_ne hdP_ne)
    have hc₂_ne : c₂ ≠ 0 := hfromC_ne _ (mul_ne_zero hdg_ne hdS_ne)
    have hg₀_deg : 0 < g₀.natDegree := by
      have h1 : (Polynomial.map ι g₀).natDegree = g₀.natDegree :=
        Polynomial.natDegree_map_eq_of_injective hι_inj g₀
      rw [← hg₀, Polynomial.natDegree_C_mul (fun h0 ↦ hdg_ne (hι_inj (h0.trans (map_zero ι).symm)))] at h1
      omega
    have hg₃_has2 : (2 : Fin 3) ∈ g₃.vars := by
      by_contra hnot
      have hlc_ne : g₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by
        rw [h0, Polynomial.natDegree_zero] at hg₀_deg; omega)
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset g₀.leadingCoeff.roots.toFinset
      have hlcx : g₀.leadingCoeff.eval x ≠ 0 := fun h ↦
        hx (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlc_ne).mpr h))
      let gx : Polynomial K := g₀.map (Polynomial.evalRingHom x)
      have hgx_deg : gx.natDegree = g₀.natDegree := by
        refine le_antisymm Polynomial.natDegree_map_le ?_
        refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
        exact hlcx
      have hgx_const : gx = Polynomial.C (eval ![0, x, 0] g₃) := by
        refine poly_eq_of_eval_eq_inf fun y ↦ ?_
        rw [Polynomial.eval_C]
        change (g₀.map (Polynomial.evalRingHom x)).eval y = _
        have h1 := eval_fromBivar g₀ ![0, x, y]
        change eval ![0, x, y] g₃ = (g₀.map (Polynomial.evalRingHom x)).eval y at h1
        rw [← h1]
        exact eval_congr_vars fun i hi ↦ by
          fin_cases i
          · rfl
          · rfl
          · exact absurd hi hnot
      rw [hgx_const, Polynomial.natDegree_C] at hgx_deg
      omega
    have hg₃_ne : g₃ ≠ 0 := fun h0 ↦ by
      rw [h0, MvPolynomial.vars_0] at hg₃_has2; exact Finset.notMem_empty _ hg₃_has2
    obtain ⟨f, hf_prime, hf_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors g₃ hg₃_ne
    obtain ⟨r, hr_mem, hr_has2⟩ : ∃ r ∈ f, (2 : Fin 3) ∈ r.vars := by
      by_contra hnone; push Not at hnone
      obtain ⟨u_unit, hu_eq⟩ := hf_assoc
      have hprod_not : (2 : Fin 3) ∉ (f.prod : MvPolynomial (Fin 3) K).vars := by
        clear u_unit hu_eq hf_prime
        induction f using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          rw [Multiset.prod_cons]
          intro hm
          rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
          · exact hnone a (Multiset.mem_cons_self a s) h1
          · exact ih (fun b hb ↦ hnone b (Multiset.mem_cons_of_mem hb)) h2
      have hu_not : (2 : Fin 3) ∉ (u_unit : MvPolynomial (Fin 3) K).vars := fun hm ↦
        dvd_not_of_var_notMem 2 (one_ne_zero (α := MvPolynomial (Fin 3) K)) (by simp) hm u_unit.isUnit.dvd
      rw [← hu_eq] at hg₃_has2
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hg₃_has2) with h1 | h2
      · exact hprod_not h1
      · exact hu_not h2
    have hr_prime : Prime r := hf_prime r hr_mem
    have hr_dvd_g₃ : r ∣ g₃ := (Multiset.dvd_prod hr_mem).trans hf_assoc.dvd
    have hr_dvd_P₃ : r ∣ P₃ := by
      have h1 : r ∣ c₁ * P₃ := hr_dvd_g₃.trans ⟨fromBivar qP₀, hP3_eq⟩
      rcases hr_prime.dvd_or_dvd h1 with hrc | hrP
      · exact absurd hrc (dvd_not_of_var_notMem 2 hc₁_ne (notMem_vars_fromBivar_C _) hr_has2)
      · exact hrP
    have hr_dvd_S₃ : r ∣ S₃ := by
      have h1 : r ∣ c₂ * S₃ := hr_dvd_g₃.trans ⟨fromBivar qS₀, hS3_eq⟩
      rcases hr_prime.dvd_or_dvd h1 with hrc | hrS
      · exact absurd hrc (dvd_not_of_var_notMem 2 hc₂_ne (notMem_vars_fromBivar_C _) hr_has2)
      · exact hrS
    exact hr_prime.not_isUnit (hcop r hr_dvd_P₃ hr_dvd_S₃)

/-- Extract coprime `S₃, P₃` independent of `x₁` from `allDegAlpha Q ≠ 0` and `wronskian0 Q = 0`. -/
private theorem exists_coprime_SP_of_wronskian0 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) (hW0 : wronskian0 Q = 0) :
    ∃ (d S₃ P₃ : MvPolynomial (Fin 3) K),
      d ≠ 0 ∧ S₃ ≠ 0 ∧ allDegAlpha Q = d * S₃ ∧ allDegBeta Q = -(d * P₃) ∧
      (∀ r : MvPolynomial (Fin 3) K, r ∣ P₃ → r ∣ S₃ → IsUnit r) ∧
      (0 : Fin 3) ∉ S₃.vars ∧ (0 : Fin 3) ∉ P₃.vars := by
  obtain ⟨d, S₃, P₃, hd, hS3, hα_eq, hβ_eq, hcop⟩ :=
    exists_coprime_factor (allDegAlpha Q) (-allDegBeta Q) hα
  have hβ_neg : allDegBeta Q = -(d * P₃) := by linear_combination -hβ_eq
  have hmul : d * d * (P₃ * pderiv 0 S₃ - S₃ * pderiv 0 P₃) = 0 := by
    have hW := hW0
    unfold wronskian0 at hW
    rw [hα_eq, hβ_neg, map_neg, Derivation.leibniz, Derivation.leibniz] at hW
    simp only [smul_eq_mul] at hW
    linear_combination hW
  have hcross : P₃ * pderiv 0 S₃ = S₃ * pderiv 0 P₃ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hd hd))
  have hrel : IsRelPrime S₃ P₃ := fun r hrS hrP ↦ hcop r hrS hrP
  have hS_dvd : S₃ ∣ pderiv 0 S₃ :=
    hrel.dvd_of_dvd_mul_left ⟨pderiv 0 P₃, by rw [hcross]⟩
  have hpdS : pderiv 0 S₃ = 0 := pderiv_eq_zero_of_dvd_pderiv_h0 0 hS3 hS_dvd
  have hpdP : pderiv 0 P₃ = 0 := by
    rw [hpdS, mul_zero] at hcross
    exact (mul_eq_zero.mp hcross.symm).resolve_left hS3
  exact ⟨d, S₃, P₃, hd, hS3, hα_eq, hβ_neg, fun r hrP hrS ↦ hcop r hrS hrP,
    notMem_vars_of_pderiv_eq_zero_h0 0 hpdS, notMem_vars_of_pderiv_eq_zero_h0 0 hpdP⟩

private theorem vars_pderiv_subset_h0 {σ : Type*} [DecidableEq σ] (i : σ) (P : MvPolynomial σ K) :
    (pderiv i P).vars ⊆ P.vars := by
  intro j hj
  obtain ⟨m, hm_supp, hmj⟩ := (mem_vars_iff_mem_support j).mp hj
  have hcoeff_ne : (pderiv i P).coeff m ≠ 0 := mem_support_iff.mp hm_supp
  rw [coeff_pderiv] at hcoeff_ne
  have hm1_supp : m + Finsupp.single i 1 ∈ P.support := mem_support_iff.mpr (left_ne_zero_of_mul hcoeff_ne)
  have hmj1 : j ∈ (m + Finsupp.single i 1).support := by
    rw [Finsupp.mem_support_iff, Finsupp.add_apply]
    have hpos : 0 < m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmj)
    omega
  exact (mem_vars_iff_mem_support j).mpr ⟨m + Finsupp.single i 1, hm1_supp, hmj1⟩

end BivariateRatPhi

/-! ## Section 3. Theorem B1 — Unconditional Exclusion of `H ≡ 0` on `Sing {1}` -/

section TheoremB1

variable {K : Type*} [Field K]

/-- **`H = (h₀₂, h₀₃, h₂₃) ≡ 0` on the layered locus:**
For each inactive lag pair `(i, j) ∈ {(0, 2), (0, 3), (2, 3)}`, the mixed second partial
`∂_{l_i} ∂_{l_j} Q` vanishes identically at the layered solution `splitProfX Q x`.
(Since `∂_{l_i} Q = ∂_{l_j} Q = 0` at `splitProfX Q x` on `SingW3SuppEq Q {1}`, this is
equivalent to vanishing of the inactive lag Hessian `∂_{l_i} ∂_{l_j} τ = -(∂_{l_i} ∂_{l_j} Q) / A`.) -/
def InactiveLagHessZero (Q : MvPolynomial (Vertex 4) K) : Prop :=
  (∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 →
    eval (splitProfX Q x) (pderiv (lagW3 0) (pderiv (lagW3 2) Q)) = 0) ∧
  (∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 →
    eval (splitProfX Q x) (pderiv (lagW3 0) (pderiv (lagW3 3) Q)) = 0) ∧
  (∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 →
    eval (splitProfX Q x) (pderiv (lagW3 2) (pderiv (lagW3 3) Q)) = 0)

/-- Stratum `core` of `O1SingCell1` (`Dom = ∅`): `W₃ = {1}`, `W₁ = 0`, `W₂ = 0`. -/
def Sing1DomEmptyCore (Q : MvPolynomial (Vertex 4) K) : Prop :=
  SingW3SuppEq Q {1} ∧
    (∀ p : Fin 4, clearedGradX Q (singV p) = 0) ∧
    (∀ r : Fin 6, clearedGradX Q (w2V r) = 0)

/-- Stratum `w02` of `O1SingCell1` (`Dom = ∅`): `W₃ = {1}`, `W₁ = 0`, `W₂ = {w₀₂}` (`w2V 4`). -/
def Sing1DomEmptyW02 (Q : MvPolynomial (Vertex 4) K) : Prop :=
  SingW3SuppEq Q {1} ∧
    (∀ p : Fin 4, clearedGradX Q (singV p) = 0) ∧
    clearedGradX Q (w2V 4) ≠ 0 ∧
    (∀ r : Fin 6, r ≠ 4 → clearedGradX Q (w2V r) = 0)

/-- Stratum `w01` of `O1SingCell1` (`Dom = ∅`): `W₃ = {1}`, `W₁ = 0`, `W₂ = {w₀₁}` (`w2V 5`). -/
def Sing1DomEmptyW01 (Q : MvPolynomial (Vertex 4) K) : Prop :=
  SingW3SuppEq Q {1} ∧
    (∀ p : Fin 4, clearedGradX Q (singV p) = 0) ∧
    clearedGradX Q (w2V 5) ≠ 0 ∧
    (∀ r : Fin 6, r ≠ 5 → clearedGradX Q (w2V r) = 0)

/-- Stratum `cancel` of `O1SingCell1` (`Dom = ∅`): `W₃ = {1}`, `W₁ = 0`, `W₂ = {w₀₂, w₀₁}` with
cancelling sum `a₀₂ + a₀₁ = 0`. -/
def Sing1DomEmptyCancel (Q : MvPolynomial (Vertex 4) K) : Prop :=
  SingW3SuppEq Q {1} ∧
    (∀ p : Fin 4, clearedGradX Q (singV p) = 0) ∧
    clearedGradX Q (w2V 4) ≠ 0 ∧
    clearedGradX Q (w2V 5) ≠ 0 ∧
    (∀ r : Fin 6, r ≠ 4 → r ≠ 5 → clearedGradX Q (w2V r) = 0) ∧
    (∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 →
      eval (splitProfX Q x) (pderiv (w2V 4) Q) + eval (splitProfX Q x) (pderiv (w2V 5) Q) = 0)

/-- Embed a `NonTop4` polynomial into `MvPolynomial (Fin 4) K` at fixed top-profile base `(x₀, x₁, x₂)`,
keeping the four lags `(l₀, l₁, l₂, l₃)` as variables `0, 1, 2, 3 : Fin 4`. -/
private def tpLagPoly (R : MvPolynomial NonTop4 K) (x₀ x₁ x₂ : K) : MvPolynomial (Fin 4) K :=
  MvPolynomial.aeval (fun u : NonTop4 ↦
    if Cube.weight u.1 = 0 then C x₀
    else if Cube.weight u.1 = 1 then C x₁
    else if Cube.weight u.1 = 2 then C x₂
    else X (GlobalO1LevelIdeal.lagW3Idx u.1)) R

private theorem eval_tpLagPoly (R : MvPolynomial NonTop4 K) (x₀ x₁ x₂ : K) (y : Fin 4 → K) :
    eval y (tpLagPoly R x₀ x₁ x₂) =
      eval (fun u : NonTop4 ↦
        if Cube.weight u.1 = 0 then x₀
        else if Cube.weight u.1 = 1 then x₁
        else if Cube.weight u.1 = 2 then x₂
        else y (GlobalO1LevelIdeal.lagW3Idx u.1)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [tpLagPoly]
  | add p q hp hq =>
    unfold tpLagPoly at hp hq ⊢
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p u ih =>
    unfold tpLagPoly at ih ⊢
    rw [map_mul, map_mul, map_mul, ih, aeval_X, eval_X]
    congr 1; split_ifs <;> simp

omit [Field K] in
private theorem tpLagProf_diag_eq_wLow (x₀ x₁ x₂ v : K) :
    (fun u : NonTop4 ↦
      if Cube.weight u.1 = 0 then x₀
      else if Cube.weight u.1 = 1 then x₁
      else if Cube.weight u.1 = 2 then x₂
      else (fun _ : Fin 4 ↦ v) (GlobalO1LevelIdeal.lagW3Idx u.1)) =
      wLowNonTop x₀ x₁ x₂ v := by
  funext u; unfold wLowNonTop wLowCollapse
  have hlt : Cube.weight u.1 < 4 := (show ∀ w : NonTop4, Cube.weight w.1 < 4 by decide) u
  by_cases h0 : Cube.weight u.1 = 0
  · simp [h0]
  · by_cases h1 : Cube.weight u.1 = 1
    · simp [h1]
    · by_cases h2 : Cube.weight u.1 = 2
      · simp [h2]
      · have h3 : Cube.weight u.1 = 3 := by omega
        simp [h3]

private theorem pderiv_tpLagPoly (i : Fin 4) (R : MvPolynomial NonTop4 K) (x₀ x₁ x₂ : K) :
    pderiv i (tpLagPoly R x₀ x₁ x₂) = tpLagPoly (pderiv (w3Sub i) R) x₀ x₁ x₂ := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [tpLagPoly]
  | add p q hp hq =>
    unfold tpLagPoly at hp hq ⊢
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p u ih =>
    unfold tpLagPoly at ih ⊢
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X, ih]
    by_cases hu : u = w3Sub i
    · subst hu
      have hwt : Cube.weight (w3Sub i).1 = 3 := (show ∀ j : Fin 4, Cube.weight (w3Sub j).1 = 3 by decide) i
      have hidx : GlobalO1LevelIdeal.lagW3Idx (w3Sub i).1 = i :=
        (show ∀ j : Fin 4, GlobalO1LevelIdeal.lagW3Idx (w3Sub j).1 = j by decide) i
      simp [hwt, hidx]
    · have hne : pderiv i (if Cube.weight u.1 = 0 then (C x₀ : MvPolynomial (Fin 4) K)
          else if Cube.weight u.1 = 1 then C x₁
          else if Cube.weight u.1 = 2 then C x₂
          else X (GlobalO1LevelIdeal.lagW3Idx u.1)) = 0 := by
        split_ifs with h0 h1 h2
        · simp
        · simp
        · simp
        · have hidx_ne : GlobalO1LevelIdeal.lagW3Idx u.1 ≠ i := fun h ↦ hu <| by
            have hc : ∀ (v : NonTop4) (j : Fin 4), Cube.weight v.1 ≠ 0 → Cube.weight v.1 ≠ 1 →
                Cube.weight v.1 ≠ 2 → GlobalO1LevelIdeal.lagW3Idx v.1 = j → v = w3Sub j := by decide
            exact hc u i h0 h1 h2 h
          simp [Pi.single_eq_of_ne hidx_ne]
      simp [Pi.single_eq_of_ne hu, hne]

private theorem degreeOf_tpLagPoly_le_one [Infinite K] {R : MvPolynomial NonTop4 K}
    (hR : ∀ u, R.degreeOf u ≤ 1) (x₀ x₁ x₂ : K) (i : Fin 4) :
    (tpLagPoly R x₀ x₁ x₂).degreeOf i ≤ 1 := by
  have h1 := eq_X_mul_pderiv_add_evalZeroVar (hR (w3Sub i))
  have hnot_vars (G : MvPolynomial NonTop4 K) (hG : w3Sub i ∉ G.vars) :
      i ∉ (tpLagPoly G x₀ x₁ x₂).vars := by
    have hvars : ∀ P : MvPolynomial NonTop4 K, w3Sub i ∉ P.vars →
        i ∉ (tpLagPoly P x₀ x₁ x₂).vars := by
      intro P hP
      have hPas : P = ∑ m ∈ P.support, monomial m (P.coeff m) := P.as_sum
      rw [hPas]
      unfold tpLagPoly; rw [map_sum]
      intro hi
      obtain ⟨m, hm_supp, hm_hi⟩ : ∃ m ∈ P.support,
          i ∈ (MvPolynomial.aeval (fun u : NonTop4 ↦
            if Cube.weight u.1 = 0 then (C x₀ : MvPolynomial (Fin 4) K)
            else if Cube.weight u.1 = 1 then C x₁
            else if Cube.weight u.1 = 2 then C x₂
            else X (GlobalO1LevelIdeal.lagW3Idx u.1)) (monomial m (P.coeff m))).vars := by
        -- Use induction on Finset for `vars_sum_subset`
        have hsub : (∑ m ∈ P.support, MvPolynomial.aeval (fun u : NonTop4 ↦
            if Cube.weight u.1 = 0 then (C x₀ : MvPolynomial (Fin 4) K)
            else if Cube.weight u.1 = 1 then C x₁
            else if Cube.weight u.1 = 2 then C x₂
            else X (GlobalO1LevelIdeal.lagW3Idx u.1)) (monomial m (P.coeff m))).vars ⊆
            P.support.biUnion (fun m ↦ (MvPolynomial.aeval (fun u : NonTop4 ↦
            if Cube.weight u.1 = 0 then (C x₀ : MvPolynomial (Fin 4) K)
            else if Cube.weight u.1 = 1 then C x₁
            else if Cube.weight u.1 = 2 then C x₂
            else X (GlobalO1LevelIdeal.lagW3Idx u.1)) (monomial m (P.coeff m))).vars) :=
          MvPolynomial.vars_sum_subset _ _
        exact Finset.mem_biUnion.mp (hsub hi)
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq] at hm_hi
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm_hi) with hC | hprod
      · rw [MvPolynomial.vars_C] at hC; exact Finset.notMem_empty _ hC
      · rw [Finsupp.prod] at hprod
        have hsubp := MvPolynomial.vars_prod
          (fun u ↦ (if Cube.weight u.1 = 0 then (C x₀ : MvPolynomial (Fin 4) K)
            else if Cube.weight u.1 = 1 then C x₁
            else if Cube.weight u.1 = 2 then C x₂
            else X (GlobalO1LevelIdeal.lagW3Idx u.1)) ^ m u) hprod
        obtain ⟨u, hu_m, hui_pow⟩ := Finset.mem_biUnion.mp hsubp
        have hui := MvPolynomial.vars_pow _ (m u) hui_pow
        have hu_in_P : u ∈ P.vars := (mem_vars_iff_mem_support u).mpr ⟨m, hm_supp, hu_m⟩
        have hne : u ≠ w3Sub i := fun heq ↦ hP (heq ▸ hu_in_P)
        split_ifs at hui with h0 h1' h2'
        · rw [MvPolynomial.vars_C] at hui; exact Finset.notMem_empty _ hui
        · rw [MvPolynomial.vars_C] at hui; exact Finset.notMem_empty _ hui
        · rw [MvPolynomial.vars_C] at hui; exact Finset.notMem_empty _ hui
        · rw [MvPolynomial.vars_X] at hui
          have hidx := Finset.mem_singleton.mp hui
          have hc : ∀ (v : NonTop4) (j : Fin 4), Cube.weight v.1 ≠ 0 → Cube.weight v.1 ≠ 1 →
              Cube.weight v.1 ≠ 2 → GlobalO1LevelIdeal.lagW3Idx v.1 = j → v = w3Sub j := by decide
          exact hne (hc u i h0 h1' h2' hidx.symm)
    exact hvars G hG
  have hpd_not : w3Sub i ∉ (pderiv (w3Sub i) R).vars := notMem_vars_pderiv_of_deg_le_one (hR (w3Sub i))
  have hdeg0 (G : MvPolynomial NonTop4 K) (hG : w3Sub i ∉ G.vars) :
      (tpLagPoly G x₀ x₁ x₂).degreeOf i = 0 := by
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
    by_contra hpos
    have hmi : i ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
    exact hnot_vars G hG ((mem_vars_iff_mem_support i).mpr ⟨m, hm, hmi⟩)
  have htp : tpLagPoly R x₀ x₁ x₂ =
      X i * tpLagPoly (pderiv (w3Sub i) R) x₀ x₁ x₂ + tpLagPoly (evalZeroVar (w3Sub i) R) x₀ x₁ x₂ := by
    conv_lhs => rw [h1]
    have hwt : Cube.weight (w3Sub i).1 = 3 := (show ∀ j : Fin 4, Cube.weight (w3Sub j).1 = 3 by decide) i
    have hidx : GlobalO1LevelIdeal.lagW3Idx (w3Sub i).1 = i :=
      (show ∀ j : Fin 4, GlobalO1LevelIdeal.lagW3Idx (w3Sub j).1 = j by decide) i
    simp [tpLagPoly, hwt, hidx]
  rw [htp]
  refine (MvPolynomial.degreeOf_add_le i _ _).trans
    (max_le ?_ (by rw [hdeg0 _ (notMem_vars_evalZeroVar _ _)]; omega))
  exact (MvPolynomial.degreeOf_mul_le i _ _).trans
    (by rw [MvPolynomial.degreeOf_X, ite_eq_left rfl, hdeg0 _ hpd_not])

private theorem eval_extTop4_eq_h0 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (g : NonTop4 → K) (t : K) :
    eval (extTop4 g t) Q = eval g (topBSub Q) + t * eval g (topASub Q) := by
  have hlin := eval_update_linear (hMA top4V) (extTop4 g 0) t
  have hupd : update (extTop4 g 0) top4V t = extTop4 g t := by
    funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
  have hupd0 : update (extTop4 g 0) top4V 0 = extTop4 g 0 := by
    funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
  rw [hupd] at hlin
  rw [hlin, eval_topBSub_eq_eval_killVarBT, eval_topASub_eq_eval_pderiv, eval_killVarBT,
    eval_evalZeroVar, hupd0]

private theorem eval_pderiv_extTop4_h0 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (v : NonTop4) (g : NonTop4 → K) (t : K) :
    eval (extTop4 g t) (pderiv v.1 Q) =
      eval g (pderiv v (topBSub Q)) + t * eval g (pderiv v (topASub Q)) := by
  have hQ1 := eval_update_linear (hMA v.1) (extTop4 g t) 1
  have hQ0 := eval_update_linear (hMA v.1) (extTop4 g t) 0
  have hupd (s : K) : update (extTop4 g t) v.1 s = extTop4 (update g v s) t := by
    funext w; unfold extTop4
    by_cases hw : w = top4V
    · subst hw; rw [update_of_ne v.2.symm]; simp
    · by_cases hwv : w = v.1
      · subst hwv; simp [v.2]
      · have hne : (⟨w, hw⟩ : NonTop4) ≠ v := fun h' ↦ hwv (congrArg Subtype.val h')
        simp [hw, hwv, hne]
  rw [hupd 1, eval_extTop4_eq_h0 hMA] at hQ1
  rw [hupd 0, eval_extTop4_eq_h0 hMA] at hQ0
  have hB1 := eval_update_linear (degreeOf_topBSub_le_one hMA v) g 1
  have hB0 := eval_update_linear (degreeOf_topBSub_le_one hMA v) g 0
  have hA1 := eval_update_linear (degreeOf_topASub_le_one hMA v) g 1
  have hA0 := eval_update_linear (degreeOf_topASub_le_one hMA v) g 0
  linear_combination -(hQ1 - hQ0) + (hB1 - hB0) + t * (hA1 - hA0)

private theorem eval_pderiv2_extTop4_h0 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (u v : NonTop4) (g : NonTop4 → K) (t : K) :
    eval (extTop4 g t) (pderiv u.1 (pderiv v.1 Q)) =
      eval g (pderiv u (pderiv v (topBSub Q))) + t * eval g (pderiv u (pderiv v (topASub Q))) := by
  have hdegQ : (pderiv v.1 Q).degreeOf u.1 ≤ 1 := (degreeOf_pderiv_le' v.1 u.1 Q).trans (hMA u.1)
  have hdegB : (pderiv v (topBSub Q)).degreeOf u ≤ 1 :=
    (degreeOf_pderiv_le' v u _).trans (degreeOf_topBSub_le_one hMA u)
  have hdegA : (pderiv v (topASub Q)).degreeOf u ≤ 1 :=
    (degreeOf_pderiv_le' v u _).trans (degreeOf_topASub_le_one hMA u)
  have hQ1 := eval_update_linear hdegQ (extTop4 g t) 1
  have hQ0 := eval_update_linear hdegQ (extTop4 g t) 0
  have hupd (s : K) : update (extTop4 g t) u.1 s = extTop4 (update g u s) t := by
    funext w; unfold extTop4
    by_cases hw : w = top4V
    · subst hw; rw [update_of_ne u.2.symm]; simp
    · by_cases hwu : w = u.1
      · subst hwu; simp [u.2]
      · have hne : (⟨w, hw⟩ : NonTop4) ≠ u := fun h' ↦ hwu (congrArg Subtype.val h')
        simp [hw, hwu, hne]
  rw [hupd 1, eval_pderiv_extTop4_h0 hMA v] at hQ1
  rw [hupd 0, eval_pderiv_extTop4_h0 hMA v] at hQ0
  have hB1 := eval_update_linear hdegB g 1
  have hB0 := eval_update_linear hdegB g 0
  have hA1 := eval_update_linear hdegA g 1
  have hA0 := eval_update_linear hdegA g 0
  linear_combination -(hQ1 - hQ0) + (hB1 - hB0) + t * (hA1 - hA0)

private theorem eval_wLow_topASub_eq_allDegA [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (x₀ x₁ x₂ x₃ : K) :
    eval (wLowNonTop x₀ x₁ x₂ x₃) (topASub Q) = eval ![x₀, x₁, x₂, x₃] (allDegA Q) := by
  have hlay (b : K) :
      eval ![x₀, x₁, x₂, x₃, b] (layerPoly Q) =
        eval (wLowNonTop x₀ x₁ x₂ x₃) (topBSub Q) + b * eval (wLowNonTop x₀ x₁ x₂ x₃) (topASub Q) := by
    rw [eval_layerPoly]
    have harg : (fun w : Vertex 4 ↦ (![x₀, x₁, x₂, x₃, b] : Fin 5 → K) (weightFin5 w)) =
        extTop4 (wLowNonTop x₀ x₁ x₂ x₃) b := by
      funext w; unfold extTop4 wLowNonTop wLowCollapse; fin_cases w <;> rfl
    rw [harg, eval_extTop4_eq_h0 hMA]
  have hdec (b : K) :
      eval ![x₀, x₁, x₂, x₃, b] (layerPoly Q) =
        eval ![x₀, x₁, x₂, x₃] (allDegA Q) * b +
        (eval ![x₁, x₂, x₃] (allDegBeta Q) * x₀ + eval ![x₁, x₂, x₃] (allDegDelta Q)) := by
    rw [layerPoly_eq_allDegDecomp hMA]
    have hm : ((![x₀, x₁, x₂, x₃, b] : Fin 5 → K) ∘ midToFin5) = ![x₁, x₂, x₃] := by
      funext i; fin_cases i <;> rfl
    have hmid : (![x₀, x₁, x₂, x₃] : Fin 4 → K) ∘ (Fin.succ : Fin 3 → Fin 4) = ![x₁, x₂, x₃] := by
      funext i; fin_cases i <;> rfl
    simp only [map_add, map_mul, eval_rename, eval_X, hm]
    have hA_ev : eval ![x₀, x₁, x₂, x₃] (allDegA Q) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * x₀ + eval ![x₁, x₂, x₃] (allDegGamma Q) := by
      unfold allDegA; simp only [map_add, map_mul, eval_rename, eval_X, hmid]; rfl
    rw [hA_ev]
    have h0 : (![x₀, x₁, x₂, x₃, b] : Fin 5 → K) 0 = x₀ := rfl
    have h4 : (![x₀, x₁, x₂, x₃, b] : Fin 5 → K) 4 = b := rfl
    rw [h0, h4]; ring
  have e0 := (hlay 0).symm.trans (hdec 0)
  have e1 := (hlay 1).symm.trans (hdec 1)
  linear_combination e1 - e0

/-- Helper: `wronskian2 Q ≠ 0` under `SingW3SuppEq Q {1}`. -/
private theorem wronskian2_ne_zero_of_singW3Supp_1 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hSupp : SingW3SuppEq Q {1}) :
    wronskian2 Q ≠ 0 := by
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
    hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hg1 : clearedGradX Q (lagW3 1) ≠ 0 := (hSupp 1).mpr (by simp)
  have hg0 : clearedGradX Q (lagW3 0) = 0 := by
    by_contra hne; exact absurd ((hSupp 0).mp hne) (by decide)
  have hg2 : clearedGradX Q (lagW3 2) = 0 := by
    by_contra hne; exact absurd ((hSupp 2).mp hne) (by decide)
  have hg3 : clearedGradX Q (lagW3 3) = 0 := by
    by_contra hne; exact absurd ((hSupp 3).mp hne) (by decide)
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hα4 hg1)
  rw [map_mul, eval_rename] at hx
  have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := by funext i; fin_cases i <;> rfl
  rw [hmid] at hx
  have hxα : eval (midTriple x) (allDegAlpha Q) ≠ 0 := left_ne_zero_of_mul hx
  have hxg1 : eval x (clearedGradX Q (lagW3 1)) ≠ 0 := right_ne_zero_of_mul hx
  rw [eval_clearedGradX Q (lagW3 1) x hxα] at hxg1
  have hpd1_ne : eval (splitProfX Q x) (pderiv (lagW3 1) Q) ≠ 0 := right_ne_zero_of_mul hxg1
  have hpd_zero (q : Fin 4) (hq : clearedGradX Q (lagW3 q) = 0) :
      eval (splitProfX Q x) (pderiv (lagW3 q) Q) = 0 := by
    have h := congrArg (MvPolynomial.eval x) hq
    rw [map_zero, eval_clearedGradX Q (lagW3 q) x hxα] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hxα)
  have hsum := sum_layer_pderiv_splitProfX_eq_wronskian hMA hΔ 2 hxα
  have hfilt : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 2) =
      {lagW3 0, lagW3 1, lagW3 2, lagW3 3} := by decide
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    hpd_zero 0 hg0, hpd_zero 2 hg2, hpd_zero 3 hg3, zero_add, add_zero, add_zero] at hsum
  intro hW2
  have hev : eval (midTriple x) (wronskian2 Q) = 0 := by rw [hW2, map_zero]
  change eval (midTriple x) (allDegAlpha Q) ^ 2 * eval (splitProfX Q x) (pderiv (lagW3 1) Q) =
    eval x (allDegA Q) * eval (midTriple x) (wronskian2 Q) at hsum
  rw [hev, mul_zero] at hsum
  exact mul_ne_zero (pow_ne_zero 2 hxα) hpd1_ne hsum

private theorem topProfCollapse_uniq_y0_h0 : ∀ u : NonTop4,
    topProfCollapse u = topProfCollapse (w3Sub 0) ↔ u = w3Sub 0 := by decide

private theorem topProfCollapse_fix_y0_h0 : topProfCollapse (w3Sub 0) = w3Sub 0 := by decide

private theorem embS_inj_h0 : Injective (![w1Sub 0, w2Sub 0 1 (by decide), w3Sub 1] : Fin 3 → NonTop4) := by
  decide

private theorem inj023_h0 : Injective (![0, 2, 3] : Fin 3 → Fin 4) := by decide
private theorem inj012_h0 : Injective (![0, 1, 2] : Fin 3 → Fin 4) := by decide

omit [Field K] in
private theorem topProf_eval_eq_h0 (g : NonTop4 → K) (l₀ : K) :
    (fun u : NonTop4 ↦
      if Cube.weight u.1 = 0 then g bSub
      else if Cube.weight u.1 = 1 then g (w1Sub 0)
      else if Cube.weight u.1 = 2 then g (w2Sub 0 1 (by decide))
      else (![l₀, g (w3Sub 1), g (w3Sub 2), g (w3Sub 3)] : Fin 4 → K)
        (GlobalO1LevelIdeal.lagW3Idx u.1)) =
      update g (w3Sub 0) l₀ ∘ topProfCollapse := by
  funext u; dsimp only [Function.comp_apply, topProfCollapse]
  have hlt : Cube.weight u.1 < 4 := (show ∀ w : NonTop4, Cube.weight w.1 < 4 by decide) u
  by_cases h0 : Cube.weight u.1 = 0
  · have hub : u = bSub := (show ∀ w : NonTop4, Cube.weight w.1 = 0 → w = bSub by decide) u h0
    subst hub; simp [h0, show bSub ≠ w3Sub 0 by decide]
  · by_cases h1 : Cube.weight u.1 = 1
    · simp [h1, show w1Sub 0 ≠ w3Sub 0 by decide]
    · by_cases h2 : Cube.weight u.1 = 2
      · simp [h2, show w2Sub 0 1 (by decide) ≠ w3Sub 0 by decide]
      · have h3 : Cube.weight u.1 = 3 := by omega
        simp only [h3, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
          ↓reduceIte]
        have hcases : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 :=
          (show ∀ w : NonTop4, Cube.weight w.1 = 3 →
            w = w3Sub 0 ∨ w = w3Sub 1 ∨ w = w3Sub 2 ∨ w = w3Sub 3 by decide) u h3
        rcases hcases with rfl | rfl | rfl | rfl
        · simp [show GlobalO1LevelIdeal.lagW3Idx (w3Sub 0).1 = 0 by decide]
        · simp [show GlobalO1LevelIdeal.lagW3Idx (w3Sub 1).1 = 1 by decide,
            show w3Sub 1 ≠ w3Sub 0 by decide]
        · simp [show GlobalO1LevelIdeal.lagW3Idx (w3Sub 2).1 = 2 by decide,
            show w3Sub 2 ≠ w3Sub 0 by decide]
        · simp [show GlobalO1LevelIdeal.lagW3Idx (w3Sub 3).1 = 3 by decide,
            show w3Sub 3 ≠ w3Sub 0 by decide]

set_option maxHeartbeats 1200000 in
/-- **Theorem B1 (`AllDegCandidate` form, `[CharZero K]` — NO `[IsAlgClosed K]` needed!):**
Unconditional exclusion of `H ≡ 0` on `SingW3SuppEq Q {1}` for any `AllDegCandidate Q`
satisfying the layered singularity hypotheses `allDegAlpha Q ≠ 0`, `allDegDisc Q = 0`,
`wronskian0 Q = 0`, and `clearedA1 Q = 0`. -/
theorem false_of_allDeg_sing1_hZero [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hA1 : clearedA1 Q = 0)
    (hSupp : SingW3SuppEq Q {1}) (hH : InactiveLagHessZero Q) : False := by
  classical
  have hMA := hC.multiAffine
  have hg1 : clearedGradX Q (lagW3 1) ≠ 0 := (hSupp 1).mpr (by simp)
  have hg0 : clearedGradX Q (lagW3 0) = 0 := by
    by_contra hne; exact absurd ((hSupp 0).mp hne) (by decide)
  have hg2 : clearedGradX Q (lagW3 2) = 0 := by
    by_contra hne; exact absurd ((hSupp 2).mp hne) (by decide)
  have hg3 : clearedGradX Q (lagW3 3) = 0 := by
    by_contra hne; exact absurd ((hSupp 3).mp hne) (by decide)
  -- Step 1: Theorem TP0 gives `l₀` alive on the top profile!
  have hTP0 : rename topProfCollapse (wronskianSub Q (w3Sub 0)) ≠ 0 :=
    tpAlive_y0_of_allDeg_clearedGradX hC hα hΔ hg1
  -- Step 2: Factor `allDegAlpha = d * S₃`, `allDegBeta = -(d * P₃)` with `S₃, P₃` coprime and free of `x₁`.
  obtain ⟨d, S₃, P₃, hd_ne, hS3_ne, hα_eq, hβ_eq, hcop3, hS0, hP0⟩ :=
    exists_coprime_SP_of_wronskian0 hα hW0
  obtain ⟨uB, vB, RB, hRB_ne, hBez⟩ := exists_bivar_bezout hS3_ne hP0 hS0 hcop3
  -- Define univariate specializations `S_at x₂`, `P_at x₂ : Polynomial K` in variable `z = x₃`.
  let S₂ : Polynomial (Polynomial K) := toBivar S₃
  let P₂ : Polynomial (Polynomial K) := toBivar P₃
  let S_at (x₂ : K) : Polynomial K := S₂.map (Polynomial.evalRingHom x₂)
  let P_at (x₂ : K) : Polynomial K := P₂.map (Polynomial.evalRingHom x₂)
  have hS_at_ev (x₂ v : K) : (S_at x₂).eval v = eval ![0, x₂, v] S₃ := by
    have := eval_fromBivar S₂ ![0, x₂, v]
    rw [fromBivar_toBivar hS0] at this; exact this.symm
  have hP_at_ev (x₂ v : K) : (P_at x₂).eval v = eval ![0, x₂, v] P₃ := by
    have := eval_fromBivar P₂ ![0, x₂, v]
    rw [fromBivar_toBivar hP0] at this; exact this.symm
  have hS3_indep0 (x₁ x₂ v : K) : eval ![x₁, x₂, v] S₃ = eval ![0, x₂, v] S₃ := by
    refine eval_congr_vars fun i hi ↦ ?_
    fin_cases i
    · exact absurd hi hS0
    · rfl
    · rfl
  have hP3_indep0 (x₁ x₂ v : K) : eval ![x₁, x₂, v] P₃ = eval ![0, x₂, v] P₃ := by
    refine eval_congr_vars fun i hi ↦ ?_
    fin_cases i
    · exact absurd hi hP0
    · rfl
    · rfl
  have hcop_at (x₂ : K) (hR : RB.eval x₂ ≠ 0) :
      ∀ r : Polynomial K, r ∣ P_at x₂ → r ∣ S_at x₂ → IsUnit r := by
    intro r ⟨a, ha⟩ ⟨b, hb⟩
    have hmap := congrArg (Polynomial.map (Polynomial.evalRingHom x₂)) hBez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.coe_evalRingHom] at hmap
    change P_at x₂ * uB.map (Polynomial.evalRingHom x₂) +
        S_at x₂ * vB.map (Polynomial.evalRingHom x₂) = Polynomial.C (RB.eval x₂) at hmap
    have hdvd : r ∣ Polynomial.C (RB.eval x₂) := by
      rw [← hmap, ha, hb]
      exact ⟨a * uB.map (Polynomial.evalRingHom x₂) + b * vB.map (Polynomial.evalRingHom x₂), by ring⟩
    exact isUnit_of_dvd_unit hdvd (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hR))
  -- Step 3: Verify the 7 vanishing conditions on the layered locus `wLowNonTop x₀ x₁ x₂ v`,
  -- yielding `(A16)` for EVERY `(x₀, x₁, x₂, v, l₀, l₂, l₃)`!
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
    hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hS3_4 (x : Fin 4 → K) : eval (midTriple x) S₃ = eval ![0, x 2, x 3] S₃ := by
    have hm : midTriple x = ![x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
    rw [hm, hS3_indep0]
  have hP3_4 (x : Fin 4 → K) : eval (midTriple x) P₃ = eval ![0, x 2, x 3] P₃ := by
    have hm : midTriple x = ![x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
    rw [hm, hP3_indep0]
  have hx4_rel (x : Fin 4 → K) (hxα : eval (midTriple x) (allDegAlpha Q) ≠ 0) :
      eval ![0, x 2, x 3] S₃ * x4Val Q x = eval ![0, x 2, x 3] P₃ := by
    have hαv := congrArg (MvPolynomial.eval (midTriple x)) hα_eq
    have hβv := congrArg (MvPolynomial.eval (midTriple x)) hβ_eq
    rw [map_mul, hS3_4] at hαv
    rw [map_neg, map_mul, hP3_4] at hβv
    have hd_ev : eval (midTriple x) d ≠ 0 := left_ne_zero_of_mul (hαv ▸ hxα)
    unfold x4Val; rw [hαv, hβv]
    field_simp [hd_ev, right_ne_zero_of_mul (hαv ▸ hxα)]
  have hclear_wLow (R_B R_A : MvPolynomial NonTop4 K)
      (hvan : ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 →
        eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) R_B +
          x4Val Q x * eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) R_A = 0) :
      ∀ x₀ x₁ x₂ v : K,
        (S_at x₂).eval v * eval (wLowNonTop x₀ x₁ x₂ v) R_B +
          (P_at x₂).eval v * eval (wLowNonTop x₀ x₁ x₂ v) R_A = 0 := by
    have hpoly0 : rename (Fin.succ : Fin 3 → Fin 4) S₃ * rename wLowCollapse R_B +
        rename (Fin.succ : Fin 3 → Fin 4) P₃ * rename wLowCollapse R_A = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα4 fun x hx ↦ ?_
      have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := by funext i; fin_cases i <;> rfl
      rw [eval_rename, hmid] at hx
      have hx_eq : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
      rw [map_add, map_mul, map_mul]
      have hRBx : eval x (rename wLowCollapse R_B) = eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) R_B := by
        conv_lhs => rw [hx_eq]
        exact eval_rename_wLowCollapse R_B _ _ _ _
      have hRAx : eval x (rename wLowCollapse R_A) = eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) R_A := by
        conv_lhs => rw [hx_eq]
        exact eval_rename_wLowCollapse R_A _ _ _ _
      rw [hRBx, hRAx, eval_rename, eval_rename, hmid, hS3_4, hP3_4]
      have hv := hvan x hx
      have hrel := hx4_rel x hx
      linear_combination eval ![0, x 2, x 3] S₃ * hv -
        eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) R_A * hrel
    intro x₀ x₁ x₂ v
    have hev := congrArg (MvPolynomial.eval ![x₀, x₁, x₂, v]) hpoly0
    rw [map_zero, map_add, map_mul, map_mul, eval_rename_wLowCollapse, eval_rename_wLowCollapse,
      eval_rename, eval_rename] at hev
    have hmid : (![x₀, x₁, x₂, v] : Fin 4 → K) ∘ (Fin.succ : Fin 3 → Fin 4) = ![x₁, x₂, v] := by
      funext i; fin_cases i <;> rfl
    rw [hmid, hS3_indep0, hP3_indep0, ← hS_at_ev, ← hP_at_ev] at hev
    exact hev
  have hprof_split (x : Fin 4 → K) :
      splitProfX Q x = extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) := by
    funext w; rw [splitProfX_eq_weightFin5]
    unfold extTop4 wLowNonTop wLowCollapse; fin_cases w <;> rfl
  have hval_all : ∀ x₀ x₁ x₂ v : K,
      (S_at x₂).eval v * eval (wLowNonTop x₀ x₁ x₂ v) (topBSub Q) +
        (P_at x₂).eval v * eval (wLowNonTop x₀ x₁ x₂ v) (topASub Q) = 0 := by
    refine hclear_wLow (topBSub Q) (topASub Q) fun x hxα ↦ ?_
    rw [← eval_extTop4_eq_h0 hMA, ← hprof_split x, splitProfX_eq_weightFin5, ← eval_layerPoly,
      layerPoly_eq_allDegDecomp hMA]
    have hm : (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) ∘ midToFin5 = midTriple x := by
      funext i; fin_cases i <;> rfl
    simp only [map_add, map_mul, eval_rename, eval_X, hm]
    have h0 : (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) 0 = x 0 := rfl
    have h4 : (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) 4 = x4Val Q x := rfl
    rw [h0, h4]
    have hdisc : eval (midTriple x) (allDegAlpha Q) * eval (midTriple x) (allDegDelta Q) -
        eval (midTriple x) (allDegBeta Q) * eval (midTriple x) (allDegGamma Q) = 0 := by
      have := congrArg (MvPolynomial.eval (midTriple x)) hΔ; simpa [allDegDisc] using this
    unfold x4Val; field_simp [hxα]; linear_combination hdisc
  have hd_all (q : Fin 4) (hq : clearedGradX Q (lagW3 q) = 0) :
      ∀ x₀ x₁ x₂ v : K,
        (S_at x₂).eval v * eval (wLowNonTop x₀ x₁ x₂ v) (pderiv (w3Sub q) (topBSub Q)) +
          (P_at x₂).eval v * eval (wLowNonTop x₀ x₁ x₂ v) (pderiv (w3Sub q) (topASub Q)) = 0 := by
    refine hclear_wLow _ _ fun x hxα ↦ ?_
    rw [← eval_pderiv_extTop4_h0 hMA (w3Sub q), ← hprof_split x]
    have h := congrArg (MvPolynomial.eval x) hq
    rw [map_zero, eval_clearedGradX Q (lagW3 q) x hxα] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hxα)
  have hd2_all (i j : Fin 4)
      (hij : ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 →
        eval (splitProfX Q x) (pderiv (lagW3 i) (pderiv (lagW3 j) Q)) = 0) :
      ∀ x₀ x₁ x₂ v : K,
        (S_at x₂).eval v * eval (wLowNonTop x₀ x₁ x₂ v) (pderiv (w3Sub i) (pderiv (w3Sub j) (topBSub Q))) +
          (P_at x₂).eval v * eval (wLowNonTop x₀ x₁ x₂ v) (pderiv (w3Sub i) (pderiv (w3Sub j) (topASub Q))) = 0 := by
    refine hclear_wLow _ _ fun x hxα ↦ ?_
    rw [← eval_pderiv2_extTop4_h0 hMA (w3Sub i) (w3Sub j), ← hprof_split x]
    exact hij x hxα
  -- Assemble the polynomial `T_poly : MvPolynomial (Fin 4) K` in `(x₀, x₁, x₂, v)`.
  let R_B3 : MvPolynomial NonTop4 K := pderiv (w3Sub 0) (pderiv (w3Sub 2) (pderiv (w3Sub 3) (topBSub Q)))
  let R_A3 : MvPolynomial NonTop4 K := pderiv (w3Sub 0) (pderiv (w3Sub 2) (pderiv (w3Sub 3) (topASub Q)))
  let T_poly : MvPolynomial (Fin 4) K :=
    rename (Fin.succ : Fin 3 → Fin 4) S₃ * rename wLowCollapse R_B3 +
      rename (Fin.succ : Fin 3 → Fin 4) P₃ * rename wLowCollapse R_A3
  have hT_poly_ev (x₀ x₁ x₂ v : K) :
      eval ![x₀, x₁, x₂, v] T_poly =
        (S_at x₂).eval v * eval (wLowNonTop x₀ x₁ x₂ v) R_B3 +
          (P_at x₂).eval v * eval (wLowNonTop x₀ x₁ x₂ v) R_A3 := by
    dsimp only [T_poly]
    rw [map_add, map_mul, map_mul, eval_rename_wLowCollapse, eval_rename_wLowCollapse,
      eval_rename, eval_rename]
    have hm : (![x₀, x₁, x₂, v] : Fin 4 → K) ∘ (Fin.succ : Fin 3 → Fin 4) = ![x₁, x₂, v] := by
      funext i; fin_cases i <;> rfl
    rw [hm, hS3_indep0, hP3_indep0, ← hS_at_ev, ← hP_at_ev]
  -- Exact `(A16)` for every `(x₀, x₁, x₂, l₀, v, l₂, l₃)`!
  have hA16_all (x₀ x₁ x₂ l₀ v l₂ l₃ : K) :
      (S_at x₂).eval v * eval ![l₀, v, l₂, l₃] (tpLagPoly (topBSub Q) x₀ x₁ x₂) +
        (P_at x₂).eval v * eval ![l₀, v, l₂, l₃] (tpLagPoly (topASub Q) x₀ x₁ x₂) =
        eval ![x₀, x₁, x₂, v] T_poly * (l₀ - v) * (l₂ - v) * (l₃ - v) := by
    have h := multiaffine_A16_expansion
      (degreeOf_tpLagPoly_le_one (degreeOf_topASub_le_one hMA) x₀ x₁ x₂ 0)
      (degreeOf_tpLagPoly_le_one (degreeOf_topASub_le_one hMA) x₀ x₁ x₂ 2)
      (degreeOf_tpLagPoly_le_one (degreeOf_topASub_le_one hMA) x₀ x₁ x₂ 3)
      (degreeOf_tpLagPoly_le_one (degreeOf_topBSub_le_one hMA) x₀ x₁ x₂ 0)
      (degreeOf_tpLagPoly_le_one (degreeOf_topBSub_le_one hMA) x₀ x₁ x₂ 2)
      (degreeOf_tpLagPoly_le_one (degreeOf_topBSub_le_one hMA) x₀ x₁ x₂ 3)
      (S_at x₂) (P_at x₂) v
      (by simp only [eval_tpLagPoly, tpLagProf_diag_eq_wLow]; exact hval_all x₀ x₁ x₂ v)
      (by simp only [pderiv_tpLagPoly, eval_tpLagPoly, tpLagProf_diag_eq_wLow]; exact hd_all 0 hg0 x₀ x₁ x₂ v)
      (by simp only [pderiv_tpLagPoly, eval_tpLagPoly, tpLagProf_diag_eq_wLow]; exact hd_all 2 hg2 x₀ x₁ x₂ v)
      (by simp only [pderiv_tpLagPoly, eval_tpLagPoly, tpLagProf_diag_eq_wLow]; exact hd_all 3 hg3 x₀ x₁ x₂ v)
      (by simp only [pderiv_tpLagPoly, eval_tpLagPoly, tpLagProf_diag_eq_wLow]; exact hd2_all 0 2 hH.1 x₀ x₁ x₂ v)
      (by simp only [pderiv_tpLagPoly, eval_tpLagPoly, tpLagProf_diag_eq_wLow]; exact hd2_all 0 3 hH.2.1 x₀ x₁ x₂ v)
      (by simp only [pderiv_tpLagPoly, eval_tpLagPoly, tpLagProf_diag_eq_wLow]; exact hd2_all 2 3 hH.2.2 x₀ x₁ x₂ v)
      l₀ l₂ l₃
    simp only [pderiv_tpLagPoly, eval_tpLagPoly, tpLagProf_diag_eq_wLow] at h
    rw [eval_tpLagPoly, eval_tpLagPoly, hT_poly_ev]; exact h
  -- Step 4: Case split on `T_poly = 0` vs `T_poly ≠ 0`!
  by_cases hT0 : T_poly = 0
  · -- **Case `T_poly = 0`:** contradicts Theorem TP0!
    apply hTP0
    let embS : Fin 3 → NonTop4 := ![w1Sub 0, w2Sub 0 1 (by decide), w3Sub 1]
    have hS_ne_tp : rename embS S₃ ≠ 0 := fun h0 ↦
      hS3_ne (MvPolynomial.rename_injective embS embS_inj_h0 (h0.trans (map_zero _).symm))
    have hdeg_tp (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (w3Sub 0) ≤ 1) :
        (rename topProfCollapse R).degreeOf (w3Sub 0) ≤ 1 := by
      have h1 := degreeOf_rename_le_of_unique_preimage topProfCollapse R (w3Sub 0)
        (fun u hu ↦ (topProfCollapse_uniq_y0_h0 u).mp hu)
      rw [topProfCollapse_fix_y0_h0] at h1; exact h1.trans hR
    have hdegA := hdeg_tp (topASub Q) (degreeOf_topASub_le_one hMA (w3Sub 0))
    have hdegB := hdeg_tp (topBSub Q) (degreeOf_topBSub_le_one hMA (w3Sub 0))
    have hW_ren : rename topProfCollapse (wronskianSub Q (w3Sub 0)) =
        pderiv (w3Sub 0) (rename topProfCollapse (topASub Q)) *
          evalZeroVar (w3Sub 0) (rename topProfCollapse (topBSub Q)) -
        evalZeroVar (w3Sub 0) (rename topProfCollapse (topASub Q)) *
          pderiv (w3Sub 0) (rename topProfCollapse (topBSub Q)) := by
      unfold wronskianSub
      have hpd (R : MvPolynomial NonTop4 K) :
          pderiv (w3Sub 0) (rename topProfCollapse R) = rename topProfCollapse (pderiv (w3Sub 0) R) := by
        induction R using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p u ih =>
          simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
          by_cases hu : u = w3Sub 0
          · subst hu; simp [topProfCollapse_fix_y0_h0]
          · have hne : topProfCollapse u ≠ w3Sub 0 :=
              fun h ↦ hu ((topProfCollapse_uniq_y0_h0 u).mp (h.trans topProfCollapse_fix_y0_h0.symm))
            simp [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hne]
      rw [map_sub, map_mul, map_mul, ← hpd, ← hpd]
      have hlinA := eq_X_mul_pderiv_add_evalZeroVar hdegA
      have hlinB := eq_X_mul_pderiv_add_evalZeroVar hdegB
      linear_combination pderiv (w3Sub 0) (rename topProfCollapse (topASub Q)) * hlinB -
        pderiv (w3Sub 0) (rename topProfCollapse (topBSub Q)) * hlinA
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hS_ne_tp fun g hg ↦ ?_
    rw [eval_rename] at hg
    have hgS : (S_at (g (w2Sub 0 1 (by decide)))).eval (g (w3Sub 1)) ≠ 0 := by
      rw [hS_at_ev, ← hS3_indep0 (g (w1Sub 0))]
      have hcomp : g ∘ embS = ![g (w1Sub 0), g (w2Sub 0 1 (by decide)), g (w3Sub 1)] := by
        funext i; fin_cases i <;> rfl
      rwa [hcomp] at hg
    have hrel_l0 (l₀ : K) :
        (S_at (g (w2Sub 0 1 (by decide)))).eval (g (w3Sub 1)) *
          eval (update g (w3Sub 0) l₀) (rename topProfCollapse (topBSub Q)) +
        (P_at (g (w2Sub 0 1 (by decide)))).eval (g (w3Sub 1)) *
          eval (update g (w3Sub 0) l₀) (rename topProfCollapse (topASub Q)) = 0 := by
      have h := hA16_all (g bSub) (g (w1Sub 0)) (g (w2Sub 0 1 (by decide)))
        l₀ (g (w3Sub 1)) (g (w3Sub 2)) (g (w3Sub 3))
      rw [hT0, map_zero, zero_mul, zero_mul, zero_mul] at h
      rw [eval_tpLagPoly, eval_tpLagPoly, topProf_eval_eq_h0 g l₀, ← eval_rename, ← eval_rename] at h
      exact h
    have r0 := hrel_l0 0
    have r1 := hrel_l0 1
    rw [eval_update_linear hdegB, eval_update_linear hdegA] at r0 r1
    have hc0 : (S_at (g (w2Sub 0 1 (by decide)))).eval (g (w3Sub 1)) *
        eval g (evalZeroVar (w3Sub 0) (rename topProfCollapse (topBSub Q))) +
        (P_at (g (w2Sub 0 1 (by decide)))).eval (g (w3Sub 1)) *
        eval g (evalZeroVar (w3Sub 0) (rename topProfCollapse (topASub Q))) = 0 := by
      linear_combination r0
    have hc1 : (S_at (g (w2Sub 0 1 (by decide)))).eval (g (w3Sub 1)) *
        eval g (pderiv (w3Sub 0) (rename topProfCollapse (topBSub Q))) +
        (P_at (g (w2Sub 0 1 (by decide)))).eval (g (w3Sub 1)) *
        eval g (pderiv (w3Sub 0) (rename topProfCollapse (topASub Q))) = 0 := by
      linear_combination r1 - r0
    rw [hW_ren, map_sub, map_mul, map_mul]
    have hmul : (S_at (g (w2Sub 0 1 (by decide)))).eval (g (w3Sub 1)) *
        (eval g (pderiv (w3Sub 0) (rename topProfCollapse (topASub Q))) *
          eval g (evalZeroVar (w3Sub 0) (rename topProfCollapse (topBSub Q))) -
        eval g (evalZeroVar (w3Sub 0) (rename topProfCollapse (topASub Q))) *
          eval g (pderiv (w3Sub 0) (rename topProfCollapse (topBSub Q)))) = 0 := by
      linear_combination
        eval g (pderiv (w3Sub 0) (rename topProfCollapse (topASub Q))) * hc0 -
        eval g (evalZeroVar (w3Sub 0) (rename topProfCollapse (topASub Q))) * hc1
    exact (mul_eq_zero.mp hmul).resolve_left hgS
  · -- **Case `T_poly ≠ 0`:** apply `(A18)` at `U(x) = shift4Val Q x` and contradict `hA1`!
    let T₀ : MvPolynomial (Fin 3) K := MvPolynomial.aeval ![X 0, X 1, X 2, (0 : MvPolynomial (Fin 3) K)] T_poly
    have hT₀_ev (x₀ x₁ x₂ : K) : eval ![x₀, x₁, x₂] T₀ = eval ![x₀, x₁, x₂, 0] T_poly := by
      have haux : ∀ F : MvPolynomial (Fin 4) K,
          eval ![x₀, x₁, x₂] (MvPolynomial.aeval ![X 0, X 1, X 2, (0 : MvPolynomial (Fin 3) K)] F) =
            eval ![x₀, x₁, x₂, 0] F := fun F ↦ by
        induction F using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
        | mul_X p i ih =>
          rw [map_mul, map_mul, map_mul, aeval_X, eval_X, ih]
          congr 1; fin_cases i <;> simp
      exact haux T_poly
    have hT_const_at (x₀ x₁ x₂ : K) (hR : RB.eval x₂ ≠ 0) :
        (∀ v : K, eval ![x₀, x₁, x₂, v] T_poly = eval ![x₀, x₁, x₂] T₀) ∧
        (eval ![x₀, x₁, x₂] T₀ ≠ 0 →
          (S_at x₂).natDegree ≤ 2 ∧ (P_at x₂).natDegree ≤ 2 ∧
          sylvesterDet2 (S_at x₂) (P_at x₂) ≠ 0 ∧
          ∀ z : K,
            sylvesterDet2 (S_at x₂) (P_at x₂) * eval ![x₀, x₁, x₂, z] (allDegA Q) =
              eval ![x₀, x₁, x₂] T₀ * (S_at x₂).eval z *
                ((P_at x₂).derivative.eval z * (S_at x₂).eval z -
                  (P_at x₂).eval z * (S_at x₂).derivative.eval z)) := by
      let Tv : Polynomial K := polyInVar 3 ![x₀, x₁, x₂, 0] T_poly
      have hTv_ev (v : K) : Tv.eval v = eval ![x₀, x₁, x₂, v] T_poly := by
        dsimp only [Tv]; rw [eval_polyInVar]
        exact congrArg (fun f ↦ eval f T_poly) (funext fun i ↦ by fin_cases i <;> rfl)
      by_cases hTv0 : Tv = 0
      · have h0 (v : K) : eval ![x₀, x₁, x₂, v] T_poly = 0 := by
          rw [← hTv_ev v, hTv0, Polynomial.eval_zero]
        refine ⟨fun v ↦ by rw [h0 v, hT₀_ev, h0 0], fun hne ↦ absurd (by rw [hT₀_ev, h0 0]) hne⟩
      · have hS_at_ne : S_at x₂ ≠ 0 := by
          intro hS0'
          have hmap := congrArg (Polynomial.map (Polynomial.evalRingHom x₂)) hBez
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.coe_evalRingHom] at hmap
          change P_at x₂ * uB.map (Polynomial.evalRingHom x₂) +
            S_at x₂ * vB.map (Polynomial.evalRingHom x₂) = Polynomial.C (RB.eval x₂) at hmap
          rw [hS0', zero_mul, add_zero] at hmap
          have hP_unit : IsUnit (P_at x₂) :=
            isUnit_of_dvd_unit ⟨uB.map (Polynomial.evalRingHom x₂), hmap.symm⟩
              (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hR))
          have hP_deg0 : (P_at x₂).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hP_unit
          have hP_eq : P_at x₂ * slot1Poly (tpLagPoly (topASub Q) x₀ x₁ x₂) 0 0 0 =
              Tv * (-Polynomial.X ^ 3) := by
            refine poly_eq_of_eval_eq_inf fun v ↦ ?_
            simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_pow,
              Polynomial.eval_X, eval_slot1Poly, hTv_ev]
            have h := hA16_all x₀ x₁ x₂ 0 v 0 0
            rw [hS0', Polynomial.eval_zero, zero_mul, zero_add] at h
            linear_combination h
          have hlhs_deg : (P_at x₂ * slot1Poly (tpLagPoly (topASub Q) x₀ x₁ x₂) 0 0 0).natDegree ≤ 1 := by
            refine (Polynomial.natDegree_mul_le).trans ?_
            rw [hP_deg0, zero_add]
            exact natDegree_slot1Poly_le_one
              (degreeOf_tpLagPoly_le_one (degreeOf_topASub_le_one hMA) x₀ x₁ x₂ 1) 0 0 0
          have hrhs_deg : (Tv * (-Polynomial.X ^ 3)).natDegree ≥ 3 := by
            have hne3 : (-Polynomial.X ^ 3 : Polynomial K) ≠ 0 :=
              neg_ne_zero.mpr (pow_ne_zero 3 Polynomial.X_ne_zero)
            rw [Polynomial.natDegree_mul hTv0 hne3, Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
            omega
          rw [hP_eq] at hlhs_deg; omega
        have hdiag := diag_adjugate_A18_of_A16
          (degreeOf_tpLagPoly_le_one (degreeOf_topASub_le_one hMA) x₀ x₁ x₂ 1)
          (degreeOf_tpLagPoly_le_one (degreeOf_topBSub_le_one hMA) x₀ x₁ x₂ 1)
          hS_at_ne hTv0 (hcop_at x₂ hR)
          (fun l₀ v l₂ l₃ ↦ by rw [hTv_ev]; exact hA16_all x₀ x₁ x₂ l₀ v l₂ l₃)
        obtain ⟨hdeg0, _, hS2, hP2, _, hΔ_ne, hA18⟩ := hdiag
        have hTv_C : Tv = Polynomial.C (Tv.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hT0_eq : eval ![x₀, x₁, x₂] T₀ = Tv.coeff 0 := by
          rw [hT₀_ev, ← hTv_ev 0, hTv_C, Polynomial.eval_C, Polynomial.coeff_C_zero]
        refine ⟨fun v ↦ by rw [← hTv_ev v, hTv_C, Polynomial.eval_C, hT0_eq],
          fun _ ↦ ⟨hS2, hP2, hΔ_ne, fun z ↦ ?_⟩⟩
        have hz := (hA18 z).1
        rw [eval_tpLagPoly, tpLagProf_diag_eq_wLow, eval_wLow_topASub_eq_allDegA hMA, ← hT0_eq] at hz
        exact hz
    have hT₀_ne : T₀ ≠ 0 := by
      intro h0; apply hT0
      have hRB4 : Polynomial.aeval (X (2 : Fin 4) : MvPolynomial (Fin 4) K) RB ≠ 0 := by
        intro hr0
        obtain ⟨x₂, hx₂⟩ := Infinite.exists_notMem_finset RB.roots.toFinset
        have hne : RB.eval x₂ ≠ 0 := fun h ↦ hx₂ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hRB_ne).mpr h))
        have hev := congrArg (MvPolynomial.eval (fun _ : Fin 4 ↦ x₂)) hr0
        rw [map_zero] at hev
        have hpe : ∀ f : Polynomial K, eval (fun _ : Fin 4 ↦ x₂)
            (Polynomial.aeval (X (2 : Fin 4) : MvPolynomial (Fin 4) K) f) = f.eval x₂ := fun f ↦ by
          induction f using Polynomial.induction_on' with
          | add a b ha hb => simp [ha, hb]
          | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
        rw [hpe] at hev; exact hne hev
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hRB4 fun x hx ↦ ?_
      have hpe : ∀ f : Polynomial K, eval x
          (Polynomial.aeval (X (2 : Fin 4) : MvPolynomial (Fin 4) K) f) = f.eval (x 2) := fun f ↦ by
        induction f using Polynomial.induction_on' with
        | add a b ha hb => simp [ha, hb]
        | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
      rw [hpe] at hx
      have hx_eq : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
      rw [hx_eq, (hT_const_at (x 0) (x 1) (x 2) hx).1 (x 3), h0, map_zero]
    let W₃ : MvPolynomial (Fin 3) K := pderiv 2 P₃ * S₃ - P₃ * pderiv 2 S₃
    have hW₃_ne : W₃ ≠ 0 := by
      intro h0
      apply wronskian2_ne_zero_of_singW3Supp_1 hMA hα hΔ hSupp
      unfold wronskian2
      rw [hα_eq, hβ_eq, map_neg, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul]
      linear_combination -(d * d) * h0
    have hW₃_indep0 (x₁ x₂ z : K) : eval ![x₁, x₂, z] W₃ = eval ![0, x₂, z] W₃ := by
      have h0W : (0 : Fin 3) ∉ W₃.vars := by
        intro hm
        dsimp only [W₃] at hm
        rw [sub_eq_add_neg] at hm
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm) with h1 | h2
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h1a | h1b
          · exact hP0 (vars_pderiv_subset_h0 2 P₃ h1a)
          · exact hS0 h1b
        · rw [MvPolynomial.vars_neg] at h2
          rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with h2a | h2b
          · exact hP0 h2a
          · exact hS0 (vars_pderiv_subset_h0 2 S₃ h2b)
      refine eval_congr_vars fun i hi ↦ ?_
      fin_cases i
      · exact absurd hi h0W
      · rfl
      · rfl
    have hW_at_ev (x₂ z : K) :
        (P_at x₂).derivative.eval z * (S_at x₂).eval z -
          (P_at x₂).eval z * (S_at x₂).derivative.eval z = eval ![0, x₂, z] W₃ := by
      have hpd_at (F : MvPolynomial (Fin 3) K) (hF0 : (0 : Fin 3) ∉ F.vars) :
          ((toBivar F).map (Polynomial.evalRingHom x₂)).derivative.eval z =
            eval ![0, x₂, z] (pderiv 2 F) := by
        have hpoly : (toBivar F).map (Polynomial.evalRingHom x₂) = polyInVar 2 ![0, x₂, 0] F := by
          refine poly_eq_of_eval_eq_inf fun t ↦ ?_
          rw [eval_polyInVar]
          have h1 := eval_fromBivar (toBivar F) ![0, x₂, t]
          rw [fromBivar_toBivar hF0] at h1
          change eval ![0, x₂, t] F = ((toBivar F).map (Polynomial.evalRingHom x₂)).eval t at h1
          rw [← h1]
          exact congrArg (fun f ↦ eval f F) (funext fun i ↦ by fin_cases i <;> rfl)
        rw [hpoly, ← polyInVar_pderiv_eq_derivative_h0, eval_polyInVar]
        exact congrArg (fun f ↦ eval f (pderiv 2 F)) (funext fun i ↦ by fin_cases i <;> rfl)
      rw [hpd_at P₃ hP0, hpd_at S₃ hS0, hS_at_ev, hP_at_ev]
      dsimp only [W₃]; simp [map_sub, map_mul]
    have hA_upper0 (x : Fin 4 → K) (hxα : eval (midTriple x) (allDegAlpha Q) ≠ 0) :
        eval (shift4Val Q x) (allDegA Q) = 0 := by
      have h := congrArg (MvPolynomial.eval x) hA1
      rw [map_zero, eval_clearedA1 Q x hxα] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hxα)
    -- Step 5: Split on `wronskian1 Q = 0` (`core`/`cancel`) vs `wronskian1 Q ≠ 0` (`w02`/`w01`)!
    by_cases hW1 : wronskian1 Q = 0
    · -- **Subcase A (`wronskian1 Q = 0` — covers `core` and `cancel`):**
      have h1_not : (1 : Fin 3) ∉ S₃.vars ∧ (1 : Fin 3) ∉ P₃.vars := by
        have hmul : d * d * (P₃ * pderiv 1 S₃ - S₃ * pderiv 1 P₃) = 0 := by
          have hW := hW1; unfold wronskian1 at hW
          rw [hα_eq, hβ_eq, map_neg, Derivation.leibniz, Derivation.leibniz] at hW
          simp only [smul_eq_mul] at hW; linear_combination hW
        have hcross : P₃ * pderiv 1 S₃ = S₃ * pderiv 1 P₃ :=
          sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hd_ne hd_ne))
        have hrel : IsRelPrime S₃ P₃ := fun r hrS hrP ↦ hcop3 r hrP hrS
        have hpdS := pderiv_eq_zero_of_dvd_pderiv_h0 1 hS3_ne
          (hrel.dvd_of_dvd_mul_left ⟨pderiv 1 P₃, by rw [hcross]⟩)
        have hpdP : pderiv 1 P₃ = 0 := by
          rw [hpdS, mul_zero] at hcross
          exact (mul_eq_zero.mp hcross.symm).resolve_left hS3_ne
        exact ⟨notMem_vars_of_pderiv_eq_zero_h0 1 hpdS, notMem_vars_of_pderiv_eq_zero_h0 1 hpdP⟩
      obtain ⟨x₂g, hx₂g⟩ := Infinite.exists_notMem_finset RB.roots.toFinset
      let S_u : Polynomial K := S_at x₂g
      let P_u : Polynomial K := P_at x₂g
      have hS_const (x₂ : K) : S_at x₂ = S_u := poly_eq_of_eval_eq_inf fun v ↦ by
        rw [hS_at_ev, hS_at_ev]
        refine eval_congr_vars fun i hi ↦ ?_
        fin_cases i
        · exact absurd hi hS0
        · exact absurd hi h1_not.1
        · rfl
      have hP_const (x₂ : K) : P_at x₂ = P_u := poly_eq_of_eval_eq_inf fun v ↦ by
        rw [hP_at_ev, hP_at_ev]
        refine eval_congr_vars fun i hi ↦ ?_
        fin_cases i
        · exact absurd hi hP0
        · exact absurd hi h1_not.2
        · rfl
      let W_u : Polynomial K := P_u.derivative * S_u - P_u * S_u.derivative
      have hSu_ne : S_u ≠ 0 := by
        intro h0; apply hS3_ne
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := (1 : MvPolynomial (Fin 3) K)) one_ne_zero fun m _ ↦ ?_
        have hm : m = ![m 0, m 1, m 2] := by funext i; fin_cases i <;> rfl
        rw [hm, hS3_indep0, ← hS_at_ev, hS_const, h0, Polynomial.eval_zero]
      have hWu_ne : W_u ≠ 0 := by
        intro h0; apply hW₃_ne
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := (1 : MvPolynomial (Fin 3) K)) one_ne_zero fun m _ ↦ ?_
        have hm : m = ![m 0, m 1, m 2] := by funext i; fin_cases i <;> rfl
        rw [hm, hW₃_indep0, ← hW_at_ev, hS_const, hP_const]
        have := congrArg (fun f : Polynomial K ↦ f.eval (m 2)) h0
        simpa [W_u] using this
      obtain ⟨m₀, hm₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hT₀_ne hα)
      rw [map_mul] at hm₀
      let x₁ := m₀ 0; let x₂ := m₀ 1
      let T_t : Polynomial K := polyInVar 2 m₀ T₀
      let α_t : Polynomial K := polyInVar 2 m₀ (allDegAlpha Q)
      have hTt_ne : T_t ≠ 0 := fun h0 ↦ left_ne_zero_of_mul hm₀ (by
        have := congrArg (fun f : Polynomial K ↦ f.eval (m₀ 2)) h0
        rwa [Polynomial.eval_zero, eval_polyInVar, update_eq_self] at this)
      have hαt_ne : α_t ≠ 0 := fun h0 ↦ right_ne_zero_of_mul hm₀ (by
        have := congrArg (fun f : Polynomial K ↦ f.eval (m₀ 2)) h0
        rwa [Polynomial.eval_zero, eval_polyInVar, update_eq_self] at this)
      have hSW_ne : S_u * W_u ≠ 0 := mul_ne_zero hSu_ne hWu_ne
      have hlin_ne (c : K) : P_u - Polynomial.C c * S_u ≠ 0 := by
        intro h0
        have hPeq : P_u = Polynomial.C c * S_u := sub_eq_zero.mp h0
        apply hWu_ne
        dsimp only [W_u]; rw [hPeq, Polynomial.derivative_C_mul]; ring
      let bad : Finset K :=
        T_t.roots.toFinset ∪ α_t.roots.toFinset ∪ S_u.roots.toFinset ∪ RB.roots.toFinset ∪
        (S_u * W_u).roots.toFinset.biUnion fun c ↦ (P_u - Polynomial.C c * S_u).roots.toFinset
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
      have ht_T : T_t.eval t ≠ 0 := fun h ↦ ht (by
        simp only [bad, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hTt_ne).mpr h))))))
      have ht_α : α_t.eval t ≠ 0 := fun h ↦ ht (by
        simp only [bad, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hαt_ne).mpr h))))))
      have ht_S : S_u.eval t ≠ 0 := fun h ↦ ht (by
        simp only [bad, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hSu_ne).mpr h)))))
      have ht_R : RB.eval t ≠ 0 := fun h ↦ ht (by
        simp only [bad, Finset.mem_union]
        exact Or.inl (Or.inr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hRB_ne).mpr h))))
      let x : Fin 4 → K := ![0, x₁, x₂, t]
      have hmid_x : midTriple x = update m₀ 2 t := by
        funext i; fin_cases i <;> rfl
      have hxα : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by
        rwa [hmid_x, ← eval_polyInVar]
      have hxT : eval ![x₁, x₂, t] T₀ ≠ 0 := by
        have hm1 : (![x₁, x₂, t] : Fin 3 → K) = update m₀ 2 t := by
          funext i; fin_cases i <;> rfl
        rwa [hm1, ← eval_polyInVar]
      let z : K := x4Val Q x
      have hz_eq : z = P_u.eval t / S_u.eval t := by
        have hrel := hx4_rel x hxα
        change eval ![0, x₂, t] S₃ * z = eval ![0, x₂, t] P₃ at hrel
        rw [← hS_at_ev, ← hP_at_ev, hS_const, hP_const] at hrel
        field_simp [ht_S]; linear_combination hrel
      have hz_SW : (S_u * W_u).eval z ≠ 0 := by
        intro h0
        have hz_mem : z ∈ (S_u * W_u).roots.toFinset :=
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hSW_ne).mpr h0)
        have ht_root : (P_u - Polynomial.C z * S_u).eval t = 0 := by
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hz_eq]
          field_simp [ht_S]; ring
        apply ht
        simp only [bad, Finset.mem_union, Finset.mem_biUnion]
        exact Or.inr ⟨z, hz_mem, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hlin_ne z)).mpr ht_root)⟩
      have hA18 := ((hT_const_at x₁ x₂ t ht_R).2 hxT).2.2.2 z
      have hshift : shift4Val Q x = ![x₁, x₂, t, z] := by
        funext i; fin_cases i <;> rfl
      rw [← hshift, hA_upper0 x hxα, mul_zero, hS_const, hP_const] at hA18
      have hrhs_eq : eval ![x₁, x₂, t] T₀ * (S_u * W_u).eval z = 0 := by
        simp only [W_u, Polynomial.eval_mul, Polynomial.eval_sub]
        linear_combination -hA18
      exact mul_ne_zero hxT hz_SW hrhs_eq
    · -- **Subcase B (`wronskian1 Q ≠ 0` — covers `w02` and `w01`):**
      let W₁ : MvPolynomial (Fin 3) K := pderiv 1 P₃ * S₃ - P₃ * pderiv 1 S₃
      have hW₁_ne : W₁ ≠ 0 := by
        intro h0; apply hW1
        unfold wronskian1
        rw [hα_eq, hβ_eq, map_neg, Derivation.leibniz, Derivation.leibniz]
        simp only [smul_eq_mul]
        linear_combination -(d * d) * h0
      let pRB : MvPolynomial (Fin 4) K := Polynomial.aeval (X (2 : Fin 4) : MvPolynomial (Fin 4) K) RB
      let pW₃ : MvPolynomial (Fin 4) K := rename ![0, 2, 3] W₃
      let pT₀ : MvPolynomial (Fin 4) K := rename ![0, 1, 2] T₀
      let pα  : MvPolynomial (Fin 4) K := rename ![0, 1, 2] (allDegAlpha Q)
      let pW₁ : MvPolynomial (Fin 4) K := rename ![0, 1, 2] W₁
      let pS₃ : MvPolynomial (Fin 4) K := rename ![0, 1, 2] S₃
      have hpRB_ne : pRB ≠ 0 := by
        intro h0
        obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset RB.roots.toFinset
        have hne : RB.eval c ≠ 0 := fun h ↦ hc (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hRB_ne).mpr h))
        have hev := congrArg (MvPolynomial.eval (fun _ : Fin 4 ↦ c)) h0
        rw [map_zero] at hev
        have hpe : ∀ f : Polynomial K, eval (fun _ : Fin 4 ↦ c)
            (Polynomial.aeval (X (2 : Fin 4) : MvPolynomial (Fin 4) K) f) = f.eval c := fun f ↦ by
          induction f using Polynomial.induction_on' with
          | add a b ha hb => simp [ha, hb]
          | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
        rw [hpe] at hev; exact hne hev
      have hpW₃_ne : pW₃ ≠ 0 := fun h ↦ hW₃_ne (MvPolynomial.rename_injective _ inj023_h0 (h.trans (map_zero _).symm))
      have hpT₀_ne : pT₀ ≠ 0 := fun h ↦ hT₀_ne (MvPolynomial.rename_injective _ inj012_h0 (h.trans (map_zero _).symm))
      have hpα_ne : pα ≠ 0 := fun h ↦ hα (MvPolynomial.rename_injective _ inj012_h0 (h.trans (map_zero _).symm))
      have hpW₁_ne : pW₁ ≠ 0 := fun h ↦ hW₁_ne (MvPolynomial.rename_injective _ inj012_h0 (h.trans (map_zero _).symm))
      have hpS₃_ne : pS₃ ≠ 0 := fun h ↦ hS3_ne (MvPolynomial.rename_injective _ inj012_h0 (h.trans (map_zero _).symm))
      obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hpRB_ne hpW₃_ne) hpT₀_ne) hpα_ne) hpW₁_ne) hpS₃_ne)
      simp only [map_mul] at hw₀
      have hwS₃ : eval w₀ pS₃ ≠ 0 := right_ne_zero_of_mul hw₀
      have h5 := left_ne_zero_of_mul hw₀
      have hwW₁ : eval w₀ pW₁ ≠ 0 := right_ne_zero_of_mul h5
      have h4 := left_ne_zero_of_mul h5
      have hwα : eval w₀ pα ≠ 0 := right_ne_zero_of_mul h4
      have h3 := left_ne_zero_of_mul h4
      have hwT₀ : eval w₀ pT₀ ≠ 0 := right_ne_zero_of_mul h3
      have h2 := left_ne_zero_of_mul h3
      have hwW₃ : eval w₀ pW₃ ≠ 0 := right_ne_zero_of_mul h2
      have hwRB : eval w₀ pRB ≠ 0 := left_ne_zero_of_mul h2
      let x₁ := w₀ 0; let x₂₀ := w₀ 1; let x₃ := w₀ 2; let z₀ := w₀ 3
      have hRx₃ : RB.eval x₃ ≠ 0 := by
        have hpe : ∀ f : Polynomial K, eval w₀
            (Polynomial.aeval (X (2 : Fin 4) : MvPolynomial (Fin 4) K) f) = f.eval (w₀ 2) := fun f ↦ by
          induction f using Polynomial.induction_on' with
          | add a b ha hb => simp [ha, hb]
          | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
        rwa [hpe] at hwRB
      let S_3 : Polynomial K := S_at x₃
      let P_3 : Polynomial K := P_at x₃
      let W_3 : Polynomial K := P_3.derivative * S_3 - P_3 * S_3.derivative
      have hW3_ne : W_3 ≠ 0 := by
        intro h0
        have hev := congrArg (fun f : Polynomial K ↦ f.eval z₀) h0
        simp only [W_3, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero] at hev
        rw [hW_at_ev x₃ z₀] at hev
        rw [eval_rename] at hwW₃
        have hcomp : w₀ ∘ (![0, 2, 3] : Fin 3 → Fin 4) = ![x₁, x₃, z₀] := by
          funext i; fin_cases i <;> rfl
        rw [hcomp, hW₃_indep0] at hwW₃
        exact hwW₃ hev
      have hS3_at_ne : S_3 ≠ 0 := by
        intro h0; apply hW3_ne
        dsimp only [W_3]; rw [h0, Polynomial.derivative_zero, mul_zero, mul_zero, sub_zero]
      have hSW3_ne : S_3 * W_3 ≠ 0 := mul_ne_zero hS3_at_ne hW3_ne
      let base3 : Fin 3 → K := ![x₁, x₂₀, x₃]
      have hcomp012 : w₀ ∘ (![0, 1, 2] : Fin 3 → Fin 4) = base3 := by
        funext i; fin_cases i <;> rfl
      have hbase1 : base3 1 = x₂₀ := rfl
      let T_t : Polynomial K := polyInVar 1 base3 T₀
      let α_t : Polynomial K := polyInVar 1 base3 (allDegAlpha Q)
      let p_t : Polynomial K := polyInVar 1 base3 P₃
      let s_t : Polynomial K := polyInVar 1 base3 S₃
      have hTt_ne : T_t ≠ 0 := fun h0 ↦ hwT₀ (by
        rw [eval_rename, hcomp012]
        have := congrArg (fun f : Polynomial K ↦ f.eval (base3 1)) h0
        rwa [Polynomial.eval_zero, eval_polyInVar, update_eq_self] at this)
      have hαt_ne : α_t ≠ 0 := fun h0 ↦ hwα (by
        rw [eval_rename, hcomp012]
        have := congrArg (fun f : Polynomial K ↦ f.eval (base3 1)) h0
        rwa [Polynomial.eval_zero, eval_polyInVar, update_eq_self] at this)
      have hst_ne : s_t ≠ 0 := fun h0 ↦ hwS₃ (by
        rw [eval_rename, hcomp012]
        have := congrArg (fun f : Polynomial K ↦ f.eval (base3 1)) h0
        rwa [Polynomial.eval_zero, eval_polyInVar, update_eq_self] at this)
      have hwron_t_ne : p_t.derivative * s_t - p_t * s_t.derivative ≠ 0 := by
        intro h0; apply hwW₁
        rw [eval_rename, hcomp012]
        have h1 := congrArg (fun f : Polynomial K ↦ f.eval (base3 1)) h0
        dsimp only [p_t, s_t] at h1
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_zero,
          ← polyInVar_pderiv_eq_derivative_h0, ← polyInVar_pderiv_eq_derivative_h0,
          eval_polyInVar, eval_polyInVar, eval_polyInVar, eval_polyInVar, update_eq_self] at h1
        simpa [W₁, map_sub, map_mul] using h1
      have hlin_t_ne (c : K) : p_t - Polynomial.C c * s_t ≠ 0 := by
        intro h0
        have hpeq : p_t = Polynomial.C c * s_t := sub_eq_zero.mp h0
        apply hwron_t_ne
        rw [hpeq, Polynomial.derivative_C_mul]; ring
      let bad : Finset K :=
        T_t.roots.toFinset ∪ α_t.roots.toFinset ∪ s_t.roots.toFinset ∪
        (S_3 * W_3).roots.toFinset.biUnion fun c ↦ (p_t - Polynomial.C c * s_t).roots.toFinset
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
      have ht_T : T_t.eval t ≠ 0 := fun h ↦ ht (by
        simp only [bad, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hTt_ne).mpr h)))))
      have ht_α : α_t.eval t ≠ 0 := fun h ↦ ht (by
        simp only [bad, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hαt_ne).mpr h)))))
      have ht_s : s_t.eval t ≠ 0 := fun h ↦ ht (by
        simp only [bad, Finset.mem_union]
        exact Or.inl (Or.inr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hst_ne).mpr h))))
      let x : Fin 4 → K := ![0, x₁, t, x₃]
      have hmid_x : midTriple x = update base3 1 t := by
        funext i; fin_cases i <;> rfl
      have hbase_t : (![x₁, t, x₃] : Fin 3 → K) = update base3 1 t := by
        funext i; fin_cases i <;> rfl
      have hxα : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by
        rwa [hmid_x, ← eval_polyInVar]
      have hxT : eval ![x₁, t, x₃] T₀ ≠ 0 := by
        rwa [hbase_t, ← eval_polyInVar]
      let z : K := x4Val Q x
      have hz_eq : z = p_t.eval t / s_t.eval t := by
        have hrel := hx4_rel x hxα
        change eval ![0, t, x₃] S₃ * z = eval ![0, t, x₃] P₃ at hrel
        have hs_ev : s_t.eval t = eval ![0, t, x₃] S₃ := by
          dsimp only [s_t]; rw [eval_polyInVar, ← hbase_t, hS3_indep0]
        have hp_ev : p_t.eval t = eval ![0, t, x₃] P₃ := by
          dsimp only [p_t]; rw [eval_polyInVar, ← hbase_t, hP3_indep0]
        rw [← hs_ev, ← hp_ev] at hrel
        field_simp [ht_s]; linear_combination hrel
      have hz_SW : (S_3 * W_3).eval z ≠ 0 := by
        intro h0
        have hz_mem : z ∈ (S_3 * W_3).roots.toFinset :=
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hSW3_ne).mpr h0)
        have ht_root : (p_t - Polynomial.C z * s_t).eval t = 0 := by
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hz_eq]
          field_simp [ht_s]; ring
        apply ht
        simp only [bad, Finset.mem_union, Finset.mem_biUnion]
        exact Or.inr ⟨z, hz_mem, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hlin_t_ne z)).mpr ht_root)⟩
      have hA18 := ((hT_const_at x₁ t x₃ hRx₃).2 hxT).2.2.2 z
      have hshift : shift4Val Q x = ![x₁, t, x₃, z] := by
        funext i; fin_cases i <;> rfl
      rw [← hshift, hA_upper0 x hxα, mul_zero] at hA18
      have hrhs_eq : eval ![x₁, t, x₃] T₀ * (S_3 * W_3).eval z = 0 := by
        simp only [S_3, P_3, W_3, Polynomial.eval_mul, Polynomial.eval_sub]
        linear_combination -hA18
      exact mul_ne_zero hxT hz_SW hrhs_eq

/-- **Theorem B1 (`SingData` form — unconditional exclusion of `H ≡ 0` on `Sing {1}`):**
For any `Q` satisfying `SingData Q` over `[CharZero K] [IsAlgClosed K]` with
`SingW3SuppEq Q {1}` and `InactiveLagHessZero Q`, `False`. -/
theorem false_of_sing1_hZero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hSupp : SingW3SuppEq Q {1}) (hH : InactiveLagHessZero Q) : False :=
  false_of_allDeg_sing1_hZero (allDegCandidate_of_isBHCCPoly h.hQ).1
    h.hα h.hΔ h.hW0 h.hA1 hSupp hH

/-- **Theorem B1 on stratum `core` (`Dom = ∅`):** `H ≡ 0` is impossible. -/
theorem false_of_sing1_core_hZero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hS : Sing1DomEmptyCore Q) (hH : InactiveLagHessZero Q) : False :=
  false_of_sing1_hZero h hS.1 hH

/-- **Theorem B1 on stratum `w02` (`Dom = ∅`):** `H ≡ 0` is impossible. -/
theorem false_of_sing1_w02_hZero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hS : Sing1DomEmptyW02 Q) (hH : InactiveLagHessZero Q) : False :=
  false_of_sing1_hZero h hS.1 hH

/-- **Theorem B1 on stratum `w01` (`Dom = ∅`):** `H ≡ 0` is impossible. -/
theorem false_of_sing1_w01_hZero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hS : Sing1DomEmptyW01 Q) (hH : InactiveLagHessZero Q) : False :=
  false_of_sing1_hZero h hS.1 hH

/-- **Theorem B1 on stratum `cancel` (`Dom = ∅`):** `H ≡ 0` is impossible. -/
theorem false_of_sing1_cancel_hZero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hS : Sing1DomEmptyCancel Q) (hH : InactiveLagHessZero Q) : False :=
  false_of_sing1_hZero h hS.1 hH

/-- **Theorem B1 (All four `Dom = ∅` strata of `O1SingCell1`):**
Unconditional exclusion of `H ≡ 0` on `core`, `w02`, `w01`, and `cancel`. -/
theorem false_of_sing1_domEmpty_hZero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hDom0 : Sing1DomEmptyCore Q ∨ Sing1DomEmptyW02 Q ∨ Sing1DomEmptyW01 Q ∨ Sing1DomEmptyCancel Q)
    (hH : InactiveLagHessZero Q) : False := by
  rcases hDom0 with h1 | h2 | h3 | h4
  · exact false_of_sing1_core_hZero h h1 hH
  · exact false_of_sing1_w02_hZero h h2 hH
  · exact false_of_sing1_w01_hZero h h3 hH
  · exact false_of_sing1_cancel_hZero h h4 hH

end TheoremB1

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
