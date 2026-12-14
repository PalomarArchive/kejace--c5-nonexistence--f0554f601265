module

public import IntegrableSystems.BHCC.GlobalO1LevelProp.FourFaceK2Blowup
public import IntegrableSystems.BHCC.GlobalO1LevelProp.FourFaceK2ZeroPos

/-!
# Master 4-Face Engine at `k_up = 2` (`FourFaceK2Core.lean`)

Zero `sorry`, zero `native_decide`, zero custom axioms!

Combines `FourFaceK2Blowup.lean` (Stage 1 / Stage 2 polynomial nonvanishing + `revPoly` swap),
`FourFaceK2ZeroPos.lean` (Case II: `k₁ = 0 ∧ 1 ≤ k₂`), and `Fw1CrossKill.lean` to prove
**`fourFace_k2_false`**: NO `AllDegCandidate P` can satisfy
`topA P x₀ x₁ x₂ = (X 1 - X 2) * HA`, `topB P x₀ x₁ x₂ = (X 1 - X 2) * HB` with `HA(c, c) ≢ 0`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelProp

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1LevelProp.PinComb

section FourFaceK2Core

variable {K : Type*} [Field K]

private lemma weight_insertNth_true_0 (v : Vertex 4) :
    Cube.weight (Fin.insertNth (0 : Fin 5) true v) = Cube.weight v + 1 := by
  revert v; decide

private lemma weight_insertNth_true_2' (v : Vertex 4) :
    Cube.weight (Fin.insertNth (2 : Fin 5) true v) = Cube.weight v + 1 := by
  revert v; decide

private lemma pderiv_eq_zero_of_deg0' {σ : Type*} [DecidableEq σ] {Q : MvPolynomial σ K}
    {i : σ} (h0 : Q.degreeOf i = 0) : pderiv i Q = 0 := by
  ext d; rw [coeff_pderiv, MvPolynomial.coeff_zero]
  by_cases hmem : d + Finsupp.single i 1 ∈ Q.support
  · exfalso; have hle := (monomial_le_degreeOf i hmem).trans h0.le
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  · simp [MvPolynomial.notMem_support_iff.mp hmem]

private lemma degreeOf_pderiv_le_k2 {σ : Type*} [DecidableEq σ] (Q : MvPolynomial σ K) (v w : σ) :
    (pderiv v Q).degreeOf w ≤ Q.degreeOf w := by
  rw [degreeOf_eq_sup]; refine Finset.sup_le fun d hd ↦ ?_
  have hm : d + Finsupp.single v 1 ∈ Q.support := by
    rw [mem_support_iff] at hd ⊢; rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
  have hle := monomial_le_degreeOf w hm; simp only [Finsupp.add_apply] at hle; omega

private lemma eval_aeval_poly_k2 {σ : Type*} (f : σ → Polynomial K) (Q : MvPolynomial σ K) (x : K) :
    (aeval f Q).eval x = eval (fun i ↦ (f i).eval x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma mv_X_sub_C_ne_zero_k2 {n : ℕ} (i : Fin n) (c : K) :
    (X i - C c : MvPolynomial (Fin n) K) ≠ 0 := fun h0 ↦ by
  have := congrArg (eval (fun _ ↦ c + 1)) h0; simp at this

private lemma eval_pderiv_topA_k2 {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₀ x₁ x₂ : K) (y : Fin 4 → K) (m : Fin 4) :
    eval y (pderiv m (topA P x₀ x₁ x₂)) =
      eval (topProfile x₀ x₁ x₂ y 0) (pderiv (lagW3 m) (pderiv top4V P)) := by
  have hMA1 := isMultiAffine_topA hMA x₀ x₁ x₂ m
  have hMA2 := isMultiAffine_pderiv_top4V hMA (lagW3 m)
  have h1 := eval_update_of_degreeOf_le_one hMA1 y 1
  have h2 := eval_update_of_degreeOf_le_one hMA2 (topProfile x₀ x₁ x₂ y 0) 1
  have htp (c : K) : topProfile x₀ x₁ x₂ (Function.update y m c) 0 =
      Function.update (topProfile x₀ x₁ x₂ y 0) (lagW3 m) c := by
    funext v; by_cases hv : v = lagW3 m
    · subst hv; simp [topProfile, weight_lagW3_eq m, lagW3Idx_lagW3]
    · rw [Function.update_of_ne hv]; unfold topProfile; split_ifs with h0' h1' h2' h3'
      · rfl
      · rfl
      · rfl
      · have hne : lagW3Idx v ≠ m := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3', hm])
        simp [hne]
      · rfl
  rw [eval_topA, eval_topA, htp 1, htp 0] at h1; linear_combination h2 - h1

private lemma eval_pderiv_topB_k2 {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₀ x₁ x₂ : K) (y : Fin 4 → K) (m : Fin 4) :
    eval y (pderiv m (topB P x₀ x₁ x₂)) =
      eval (topProfile x₀ x₁ x₂ y 0) (pderiv (lagW3 m) P) := by
  have hMA1 := isMultiAffine_topB hMA x₀ x₁ x₂ m
  have hMA2 := hMA (lagW3 m)
  have h1 := eval_update_of_degreeOf_le_one hMA1 y 1
  have h2 := eval_update_of_degreeOf_le_one hMA2 (topProfile x₀ x₁ x₂ y 0) 1
  have htp (c : K) : topProfile x₀ x₁ x₂ (Function.update y m c) 0 =
      Function.update (topProfile x₀ x₁ x₂ y 0) (lagW3 m) c := by
    funext v; by_cases hv : v = lagW3 m
    · subst hv; simp [topProfile, weight_lagW3_eq m, lagW3Idx_lagW3]
    · rw [Function.update_of_ne hv]; unfold topProfile; split_ifs with h0' h1' h2' h3'
      · rfl
      · rfl
      · rfl
      · have hne : lagW3Idx v ≠ m := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3', hm])
        simp [hne]
      · rfl
  rw [eval_topB, eval_topB, htp 1, htp 0] at h1; linear_combination h2 - h1

private lemma fin4_cases_k2 (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp

/-- **3-variable multiaffine Taylor expansion in `(lagW3 0, lagW3 1, lagW3 2)`** (for `upper_0` at `d_2 → 0`!):
For `A` multiaffine, expanding around `p0` (which has `y_0, y_1, y_2` at slots `0, 1, 2`) by `(t_0, t_1, t_2)`:
specifically when `t_2` is large (i.e. `d_2 → 0` residue of `b_2 + c_2 / d_2`!), the coefficient of `t_2` is
`eval (update (update p0 (lagW3 0) (p0 (lagW3 0) + t_0)) (lagW3 1) (p0 (lagW3 1) + t_1)) (pderiv (lagW3 2) A)`! -/
private lemma k2_multiaffine_taylor_012 {A : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine A)
    (p0 : Vertex 4 → K) (t0 t1 t2 : K) :
    eval (Function.update (Function.update (Function.update p0 (lagW3 0) (p0 (lagW3 0) + t0))
      (lagW3 1) (p0 (lagW3 1) + t1)) (lagW3 2) (p0 (lagW3 2) + t2)) A =
    eval (Function.update (Function.update p0 (lagW3 0) (p0 (lagW3 0) + t0)) (lagW3 1) (p0 (lagW3 1) + t1)) A +
    t2 * (eval p0 (pderiv (lagW3 2) A) +
          t0 * eval p0 (pderiv (lagW3 0) (pderiv (lagW3 2) A)) +
          t1 * eval p0 (pderiv (lagW3 1) (pderiv (lagW3 2) A)) +
          t0 * t1 * eval p0 (pderiv (lagW3 0) (pderiv (lagW3 1) (pderiv (lagW3 2) A)))) := by
  have h1 := eval_update_of_degreeOf_le_one (hMA (lagW3 2))
    (Function.update (Function.update p0 (lagW3 0) (p0 (lagW3 0) + t0)) (lagW3 1) (p0 (lagW3 1) + t1)) (p0 (lagW3 2) + t2)
  have h10 := eval_update_of_degreeOf_le_one (hMA (lagW3 2))
    (Function.update (Function.update p0 (lagW3 0) (p0 (lagW3 0) + t0)) (lagW3 1) (p0 (lagW3 1) + t1)) (p0 (lagW3 2))
  have hs10 : Function.update (Function.update (Function.update p0 (lagW3 0) (p0 (lagW3 0) + t0)) (lagW3 1) (p0 (lagW3 1) + t1)) (lagW3 2) (p0 (lagW3 2)) =
      Function.update (Function.update p0 (lagW3 0) (p0 (lagW3 0) + t0)) (lagW3 1) (p0 (lagW3 1) + t1) := by
    rw [Function.update_eq_self_iff, Function.update_of_ne (by decide : lagW3 (2 : Fin 4) ≠ lagW3 1),
        Function.update_of_ne (by decide : lagW3 (2 : Fin 4) ≠ lagW3 0)]
  rw [hs10] at h10
  -- Now expand `A2 := pderiv (lagW3 2) A` bilinearly in `(lagW3 0, lagW3 1)`:
  set A2 := pderiv (lagW3 2) A
  have hMA2 (w : Vertex 4) : A2.degreeOf w ≤ 1 := (degreeOf_pderiv_le_k2 A (lagW3 2) w).trans (hMA w)
  have h2 := eval_update_of_degreeOf_le_one (hMA2 (lagW3 1)) (Function.update p0 (lagW3 0) (p0 (lagW3 0) + t0)) (p0 (lagW3 1) + t1)
  have h20 := eval_update_of_degreeOf_le_one (hMA2 (lagW3 1)) (Function.update p0 (lagW3 0) (p0 (lagW3 0) + t0)) (p0 (lagW3 1))
  have hs20 : Function.update (Function.update p0 (lagW3 0) (p0 (lagW3 0) + t0)) (lagW3 1) (p0 (lagW3 1)) =
      Function.update p0 (lagW3 0) (p0 (lagW3 0) + t0) := by
    rw [Function.update_eq_self_iff, Function.update_of_ne (by decide : lagW3 (1 : Fin 4) ≠ lagW3 0)]
  rw [hs20] at h20
  have h3a := eval_update_of_degreeOf_le_one (hMA2 (lagW3 0)) p0 (p0 (lagW3 0) + t0)
  have h3a0 := eval_update_of_degreeOf_le_one (hMA2 (lagW3 0)) p0 (p0 (lagW3 0))
  rw [Function.update_eq_self] at h3a0
  have h3b := eval_update_of_degreeOf_le_one ((degreeOf_pderiv_le_k2 A2 (lagW3 1) (lagW3 0)).trans (hMA2 (lagW3 0))) p0 (p0 (lagW3 0) + t0)
  have h3b0 := eval_update_of_degreeOf_le_one ((degreeOf_pderiv_le_k2 A2 (lagW3 1) (lagW3 0)).trans (hMA2 (lagW3 0))) p0 (p0 (lagW3 0))
  rw [Function.update_eq_self] at h3b0
  linear_combination (h1 - h10) + t2 * ((h2 - h20) + (h3a - h3a0) + t1 * (h3b - h3b0))

set_option maxHeartbeats 1600000 in
/-- **CLEAN `k2_Aup_SD_ne` LEMMA (`d_2 → 0`, handles BOTH `k₁ < k₂` AND `k₁ = k₂` simultaneously!)**! -/
private lemma k2_Aup_SD_ne [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (isStage2 : Bool)
    (Ck1 : MvPolynomial (Fin 16) K) (g : Fin 24 → K) (y3 : K)
    (hβ_g : ∀ r : Fin 4, eval g (βPolyK2 P isStage2 r) ≠ 0)
    (hβ1l2_g : eval g (β1Low2PolyK2 P isStage2) ≠ 0)
    (hQ_g : eval g (QBranch2K2 P isStage2 Ck1 y3) ≠ 0)
    (hA0_z : A0Low2PolyRawK2 P isStage2 = 0)
    (hWlow_ne : Wlow2PolyK2 P isStage2 Ck1 ≠ 0)
    (A2_k β1_l2 dB1_l2 C_W δ : K) (bMob cMob : Fin 4 → K)
    (hβ1_l2_ne : β1_l2 ≠ 0) (hcMob_ne : ∀ r, cMob r ≠ 0)
    (hβ1_ev : eval g (β1Low2PolyK2 P isStage2) = (eval g (DβK2 P isStage2)) ^ (pderiv (lagW3 1) (pderiv top4V P)).totalDegree * β1_l2)
    (hdB1_ev : eval g (dB1Low2PolyK2 P isStage2) = (eval g (DβK2 P isStage2)) ^ (pderiv (lagW3 1) P).totalDegree * dB1_l2)
    (hb1_eq : bMob 1 = -eval g (dB1Base1PolyK2 P isStage2) / eval g (βPolyK2 P isStage2 1))
    (hc1_eq : cMob 1 = -eval g (rename (embLowK2 1) Ck1) / (eval g (βPolyK2 P isStage2 1)) ^ 2)
    (hCW_eq : C_W = -(eval g (Wlow2PolyK2 P isStage2 Ck1) / (eval g (DβK2 P isStage2)) ^ Ck1.totalDegree) / β1_l2) :
    let A := pderiv top4V P
    let z2_star := -dB1_l2 / β1_l2
    let linS : MvPolynomial (Fin 3) K := C A2_k + C β1_l2 * (X 0 - C δ * X 1)
    let D3 : MvPolynomial (Fin 3) K := linS * X 0 * X 1 * X 2
    let z1Num3 : MvPolynomial (Fin 3) K := (C (bMob 1) * X 0 + C (cMob 1)) * linS * X 1 * X 2
    let z2Num3 : MvPolynomial (Fin 3) K := (C z2_star * linS + C C_W) * X 0 * X 1 * X 2
    let z3Num3 : MvPolynomial (Fin 3) K := (C (bMob 2) * X 1 + C (cMob 2)) * linS * X 0 * X 2
    let z4Num3 : MvPolynomial (Fin 3) K := (C (bMob 3) * X 2 + C (cMob 3)) * linS * X 0 * X 1
    let up0Sub3 : Vertex 4 → MvPolynomial (Fin 3) K := fun v ↦
      if hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4 then
        C (eval 0 (up0SubZK2 P isStage2 g 0 v)) * D3
      else if Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4 then
        match lagW3Idx v with
        | 0 => z1Num3 | 1 => z2Num3 | 2 => z3Num3 | 3 => z4Num3
      else 0
    clearEvalMv up0Sub3 D3 A ≠ 0 := by
  classical
  intro A z2_star linS D3 z1Num3 z2Num3 z3Num3 z4Num3 up0Sub3 h0
  have hDβ_g : eval g (DβK2 P isStage2) ≠ 0 := by
    dsimp only [DβK2]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hβ_g r
  have hDall_g : eval g (Dall2K2 P isStage2) ≠ 0 := by
    dsimp only [Dall2K2]; rw [map_mul, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hDβ_g) hβ1l2_g) (hβ_g 1)
  have hMA_A : IsMultiAffine A := isMultiAffine_pderiv_top4V hMA
  -- Define the base evaluation `p0` on `upper_0` at `(bMob 1, z2_star, bMob 2, y3)`!
  let p0 : Vertex 4 → K := fun v ↦
    if hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4 then eval 0 (up0SubZK2 P isStage2 g 0 v)
    else if Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4 then
      match lagW3Idx v with | 0 => bMob 1 | 1 => z2_star | 2 => bMob 2 | 3 => y3
    else 0
  -- For ANY `(d1, d2)` with `d1 ≠ 0, d2 ≠ 0, A2_k + β1_l2 * (d1 - δ * d2) ≠ 0`, and ANY `d3 ≠ 0`:
  -- `eval ![d1, d2, d3] (clearEvalMv up0Sub3 D3 A) = 0` gives `eval (p0 + (c1/d1, C_W/S, c2/d2, ...)) A = 0`!
  -- Specialize `d3` so `z4 = y3`? What if `y3 = bMob 3`? No problem: keep `z4` as a free variable!
  -- Wait: `A(upper_0)` cleared in `(d1, d2, z4)` vanishes for ALL `z4 ≠ bMob 3`, hence at `z4 = y3` TOO!
  have hA_zero_y3 (d1 d2 : K) (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hl : A2_k + β1_l2 * (d1 - δ * d2) ≠ 0) :
      eval (Function.update (Function.update (Function.update p0 (lagW3 0) (p0 (lagW3 0) + cMob 1 / d1))
        (lagW3 1) (p0 (lagW3 1) + C_W / (A2_k + β1_l2 * (d1 - δ * d2)))) (lagW3 2) (p0 (lagW3 2) + cMob 2 / d2)) A = 0 := by
    let pZ4 : Polynomial K := aeval (fun v : Vertex 4 ↦
      if v = lagW3 3 then Polynomial.X
      else Polynomial.C (Function.update (Function.update (Function.update p0 (lagW3 0) (p0 (lagW3 0) + cMob 1 / d1))
        (lagW3 1) (p0 (lagW3 1) + C_W / (A2_k + β1_l2 * (d1 - δ * d2)))) (lagW3 2) (p0 (lagW3 2) + cMob 2 / d2) v)) A
    have hpZ4_ev (z4 : K) : pZ4.eval z4 = eval (Function.update (Function.update (Function.update (Function.update p0
        (lagW3 0) (p0 (lagW3 0) + cMob 1 / d1)) (lagW3 1) (p0 (lagW3 1) + C_W / (A2_k + β1_l2 * (d1 - δ * d2))))
        (lagW3 2) (p0 (lagW3 2) + cMob 2 / d2)) (lagW3 3) z4) A := by
      dsimp only [pZ4]; rw [eval_aeval_poly_k2]; congr 2; funext v; by_cases hv : v = lagW3 3 <;> simp [hv]
    have hpZ4_zero : ∀ z4 : K, z4 ≠ bMob 3 → pZ4.eval z4 = 0 := by
      intro z4 hz4
      set d3 := cMob 3 / (z4 - bMob 3)
      have hd3 : d3 ≠ 0 := div_ne_zero (hcMob_ne 3) (sub_ne_zero.mpr hz4)
      have hD3_ne : eval ![d1, d2, d3] D3 ≠ 0 := by
        dsimp only [D3, linS]; simp only [map_mul, map_add, map_sub, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hl hd1) hd2) hd3
      have hev := congrArg (eval ![d1, d2, d3]) h0
      rw [map_zero, clearEvalMv_eval _ _ _ _ hD3_ne] at hev
      have hA_z := (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hD3_ne)
      rw [hpZ4_ev z4, ← hA_z]; congr 2; funext v
      have hD3_eq : eval ![d1, d2, d3] D3 = (A2_k + β1_l2 * (d1 - δ * d2)) * d1 * d2 * d3 := by
        dsimp only [D3, linS]; simp
      dsimp only [up0Sub3]
      by_cases hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4
      · rw [dif_pos hv]
        have hne0 : v ≠ lagW3 0 := fun hc ↦ by rw [hc, weight_insertNth_true_0, weight_lagW3_eq] at hv; omega
        have hne1 : v ≠ lagW3 1 := fun hc ↦ by rw [hc, weight_insertNth_true_0, weight_lagW3_eq] at hv; omega
        have hne2 : v ≠ lagW3 2 := fun hc ↦ by rw [hc, weight_insertNth_true_0, weight_lagW3_eq] at hv; omega
        have hne3 : v ≠ lagW3 3 := fun hc ↦ by rw [hc, weight_insertNth_true_0, weight_lagW3_eq] at hv; omega
        rw [Function.update_of_ne hne3, Function.update_of_ne hne2, Function.update_of_ne hne1, Function.update_of_ne hne0]
        dsimp only [p0]; rw [dif_pos hv, map_mul, eval_C]; field_simp [hD3_ne]
      · rw [dif_neg hv]
        by_cases h4 : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4
        · rw [if_pos h4]
          have h3v : Cube.weight v = 3 := by have := weight_insertNth_true_0 v; omega
          have hp0_l (m : Fin 4) : p0 (lagW3 m) = match m with | 0 => bMob 1 | 1 => z2_star | 2 => bMob 2 | 3 => y3 := by
            dsimp only [p0]; have hwt4 : Cube.weight (Fin.insertNth (0 : Fin 5) true (lagW3 m)) = 4 := by rw [weight_insertNth_true_0, weight_lagW3_eq]
            rw [dif_neg (by omega), if_pos hwt4, lagW3Idx_lagW3]
          set S := A2_k + β1_l2 * (d1 - δ * d2)
          have hlinS_ev : eval ![d1, d2, d3] linS = S := by dsimp only [linS, S]; simp
          rcases fin4_cases_k2 (lagW3Idx v) with hm | hm | hm | hm
          · have hv0 : v = lagW3 0 := by rw [← lagW3_lagW3Idx h3v, hm]
            subst hv0; simp only [lagW3Idx_lagW3, Function.update_of_ne (by decide : lagW3 (0 : Fin 4) ≠ lagW3 3),
              Function.update_of_ne (by decide : lagW3 (0 : Fin 4) ≠ lagW3 2), Function.update_of_ne (by decide : lagW3 (0 : Fin 4) ≠ lagW3 1),
              Function.update_self, hp0_l 0]
            dsimp only [z1Num3]; simp only [map_mul, map_add, eval_C, eval_X, hlinS_ev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            rw [hD3_eq]; field_simp [hl, hd1, hd2, hd3]
          · have hv1 : v = lagW3 1 := by rw [← lagW3_lagW3Idx h3v, hm]
            subst hv1; simp only [lagW3Idx_lagW3, Function.update_of_ne (by decide : lagW3 (1 : Fin 4) ≠ lagW3 3),
              Function.update_of_ne (by decide : lagW3 (1 : Fin 4) ≠ lagW3 2), Function.update_self, hp0_l 1]
            dsimp only [z2Num3]; simp only [map_mul, map_add, eval_C, eval_X, hlinS_ev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            rw [hD3_eq]; field_simp [hl, hd1, hd2, hd3]
          · have hv2 : v = lagW3 2 := by rw [← lagW3_lagW3Idx h3v, hm]
            subst hv2; simp only [lagW3Idx_lagW3, Function.update_of_ne (by decide : lagW3 (2 : Fin 4) ≠ lagW3 3),
              Function.update_self, hp0_l 2]
            dsimp only [z3Num3]; simp only [map_mul, map_add, eval_C, eval_X, hlinS_ev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            rw [hD3_eq]; field_simp [hl, hd1, hd2, hd3]
          · have hv3 : v = lagW3 3 := by rw [← lagW3_lagW3Idx h3v, hm]
            subst hv3; simp only [lagW3Idx_lagW3, Function.update_self]
            dsimp only [z4Num3]; simp only [map_mul, map_add, eval_C, eval_X, hlinS_ev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            rw [hD3_eq]; have h1 : (bMob 3 * d3 + cMob 3) * S * d1 * d2 / (S * d1 * d2 * d3) = bMob 3 + cMob 3 / d3 := by field_simp [hl, hd1, hd2, hd3]
            rw [h1]; dsimp only [d3]; have hc3 := hcMob_ne 3; have hzb := sub_ne_zero.mpr hz4
            field_simp [hc3, hzb]; ring
        · rw [if_neg h4]
          have hne0 : v ≠ lagW3 0 := fun hc ↦ h4 (by rw [hc, weight_insertNth_true_0, weight_lagW3_eq])
          have hne1 : v ≠ lagW3 1 := fun hc ↦ h4 (by rw [hc, weight_insertNth_true_0, weight_lagW3_eq])
          have hne2 : v ≠ lagW3 2 := fun hc ↦ h4 (by rw [hc, weight_insertNth_true_0, weight_lagW3_eq])
          have hne3 : v ≠ lagW3 3 := fun hc ↦ h4 (by rw [hc, weight_insertNth_true_0, weight_lagW3_eq])
          rw [Function.update_of_ne hne3, Function.update_of_ne hne2, Function.update_of_ne hne1, Function.update_of_ne hne0]
          dsimp only [p0]; rw [dif_neg hv, if_neg h4]; simp
    have hpZ4_eq0 : pZ4 = 0 := by
      by_contra hne
      let bad : Finset K := pZ4.roots.toFinset ∪ {bMob 3}
      obtain ⟨z4, hz4⟩ := (Set.infinite_univ.sdiff bad.finite_toSet).nonempty
      simp only [Set.mem_diff, Set.mem_univ, true_and, Finset.mem_coe, bad, Finset.mem_union,
        Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, Finset.mem_singleton, not_or] at hz4
      exact hz4.1 (hpZ4_zero z4 hz4.2)
    have hev := congrArg (Polynomial.eval y3) hpZ4_eq0
    rw [Polynomial.eval_zero, hpZ4_ev y3] at hev
    have hself : Function.update (Function.update (Function.update (Function.update p0
        (lagW3 0) (p0 (lagW3 0) + cMob 1 / d1)) (lagW3 1) (p0 (lagW3 1) + C_W / (A2_k + β1_l2 * (d1 - δ * d2))))
        (lagW3 2) (p0 (lagW3 2) + cMob 2 / d2)) (lagW3 3) y3 =
      Function.update (Function.update (Function.update p0
        (lagW3 0) (p0 (lagW3 0) + cMob 1 / d1)) (lagW3 1) (p0 (lagW3 1) + C_W / (A2_k + β1_l2 * (d1 - δ * d2))))
        (lagW3 2) (p0 (lagW3 2) + cMob 2 / d2) := by
      rw [Function.update_eq_self_iff, Function.update_of_ne (by decide : lagW3 (3 : Fin 4) ≠ lagW3 2),
          Function.update_of_ne (by decide : lagW3 (3 : Fin 4) ≠ lagW3 1),
          Function.update_of_ne (by decide : lagW3 (3 : Fin 4) ≠ lagW3 0)]
      dsimp only [p0]; have hwt4 : Cube.weight (Fin.insertNth (0 : Fin 5) true (lagW3 3)) = 4 := by rw [weight_insertNth_true_0, weight_lagW3_eq]
      rw [dif_neg (by omega), if_pos hwt4, lagW3Idx_lagW3]
    rwa [hself] at hev
  -- Now extract the `d_2 → 0` residue via `k2_multiaffine_taylor_012`:
  -- For ANY `d1 ≠ 0` with `A2_k + β1_l2 * d1 ≠ 0`:
  -- `eval p0 (pderiv 2 A) + (c1/d1) * eval p0 (pderiv 0 2 A) + (C_W/(A2_k + β1_l2 * d1)) * eval p0 (pderiv 1 2 A) + (c1*C_W/(d1*(A2_k + β1_l2*d1))) * eval p0 (pderiv 0 1 2 A) = 0`!
  set v2_val := eval p0 (pderiv (lagW3 2) A)
  set u02_val := eval p0 (pderiv (lagW3 0) (pderiv (lagW3 2) A))
  set u12_val := eval p0 (pderiv (lagW3 1) (pderiv (lagW3 2) A))
  set u012_val := eval p0 (pderiv (lagW3 0) (pderiv (lagW3 1) (pderiv (lagW3 2) A)))
  have hres_d2 (d1 : K) (hd1 : d1 ≠ 0) (hl1 : A2_k + β1_l2 * d1 ≠ 0) :
      v2_val + (cMob 1 / d1) * u02_val + (C_W / (A2_k + β1_l2 * d1)) * u12_val +
        (cMob 1 / d1) * (C_W / (A2_k + β1_l2 * d1)) * u012_val = 0 := by
    -- Build univariate poly in `d2` clearing `(A2_k + β1_l2 * (d1 - δ * d2)) * d2`, vanishing for all `d2 ≠ 0` with `A2_k + β1_l2*(d1 - δ d2) ≠ 0`,
    -- hence at `d2 = 0`!
    let pS : Polynomial K := Polynomial.C (A2_k + β1_l2 * d1) - Polynomial.C (β1_l2 * δ) * Polynomial.X
    let cA0 : K := eval (Function.update p0 (lagW3 0) (p0 (lagW3 0) + cMob 1 / d1)) A
    let cA1 : K := eval (Function.update p0 (lagW3 0) (p0 (lagW3 0) + cMob 1 / d1)) (pderiv (lagW3 1) A)
    let pD2 : Polynomial K :=
      Polynomial.X * (pS * Polynomial.C cA0 + Polynomial.C (C_W * cA1)) +
      Polynomial.C (cMob 2) * (pS * Polynomial.C (v2_val + (cMob 1 / d1) * u02_val) +
        Polynomial.C (C_W * (u12_val + (cMob 1 / d1) * u012_val)))
    have hpD2_zero : ∀ d2 : K, d2 ≠ 0 → A2_k + β1_l2 * (d1 - δ * d2) ≠ 0 → pD2.eval d2 = 0 := by
      intro d2 hd2 hl
      have hA0 := hA_zero_y3 d1 d2 hd1 hd2 hl
      rw [k2_multiaffine_taylor_012 hMA_A p0 (cMob 1 / d1) (C_W / (A2_k + β1_l2 * (d1 - δ * d2))) (cMob 2 / d2)] at hA0
      have hlin1 := eval_update_of_degreeOf_le_one (hMA_A (lagW3 1))
        (Function.update p0 (lagW3 0) (p0 (lagW3 0) + cMob 1 / d1)) (p0 (lagW3 1) + C_W / (A2_k + β1_l2 * (d1 - δ * d2)))
      have hlin10 := eval_update_of_degreeOf_le_one (hMA_A (lagW3 1))
        (Function.update p0 (lagW3 0) (p0 (lagW3 0) + cMob 1 / d1)) (p0 (lagW3 1))
      have hs10 : Function.update (Function.update p0 (lagW3 0) (p0 (lagW3 0) + cMob 1 / d1)) (lagW3 1) (p0 (lagW3 1)) =
          Function.update p0 (lagW3 0) (p0 (lagW3 0) + cMob 1 / d1) := by
        rw [Function.update_eq_self_iff, Function.update_of_ne (by decide : lagW3 (1 : Fin 4) ≠ lagW3 0)]
      rw [hs10] at hlin10
      have hmul := congrArg (fun x ↦ d2 * (A2_k + β1_l2 * (d1 - δ * d2)) * x) hA0
      simp only [mul_zero] at hmul
      dsimp only [pD2, pS]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hlin_diff : eval (Function.update (Function.update p0 (lagW3 0) (p0 (lagW3 0) + cMob 1 / d1))
          (lagW3 1) (p0 (lagW3 1) + C_W / (A2_k + β1_l2 * (d1 - δ * d2)))) A =
          cA0 + (C_W / (A2_k + β1_l2 * (d1 - δ * d2))) * cA1 := by
        dsimp only [cA0, cA1]; linear_combination hlin1 - hlin10
      rw [hlin_diff] at hmul
      set S := A2_k + β1_l2 * (d1 - δ * d2)
      have hS_eq : A2_k + β1_l2 * d1 - β1_l2 * δ * d2 = S := by dsimp only [S]; ring
      rw [hS_eq]
      field_simp [hd1, hd2, hl] at hmul ⊢; linear_combination hmul
    have hpD2_eq0 : pD2 = 0 := by
      by_contra hne
      let bad : Finset K := pD2.roots.toFinset ∪ {0} ∪ (if δ = 0 then ∅ else {(A2_k + β1_l2 * d1) / (β1_l2 * δ)})
      obtain ⟨d2, hd2⟩ := (Set.infinite_univ.sdiff bad.finite_toSet).nonempty
      simp only [Set.mem_diff, Set.mem_univ, true_and, Finset.mem_coe, bad, Finset.mem_union,
        Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, Finset.mem_singleton, not_or] at hd2
      have hl : A2_k + β1_l2 * (d1 - δ * d2) ≠ 0 := by
        by_cases hδ : δ = 0
        · subst hδ; simpa using hl1
        · simp only [hδ, ↓reduceIte, Finset.mem_singleton] at hd2
          intro hc; apply hd2.2; field_simp [hβ1_l2_ne, hδ]; linear_combination -hc
      exact hd2.1.1 (hpD2_zero d2 hd2.1.2 hl)
    have hev0 := congrArg (Polynomial.eval 0) hpD2_eq0
    dsimp only [pD2, pS] at hev0
    simp only [Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_zero, sub_zero, zero_mul, zero_add] at hev0
    have hbr := (mul_eq_zero.mp hev0).resolve_left (hcMob_ne 2)
    field_simp [hd1, hl1] at hbr ⊢; linear_combination hbr
  -- Build univariate poly in `d1` of degree ≤ 2:
  -- `β1_l2 * v2_val * d1^2 + (A2_k * v2_val + β1_l2 * cMob 1 * u02_val + C_W * u12_val) * d1 + (A2_k * cMob 1 * u02_val + cMob 1 * C_W * u012_val) = 0`!
  let qD1 : Polynomial K :=
    Polynomial.C (β1_l2 * v2_val) * Polynomial.X ^ 2 +
    Polynomial.C (A2_k * v2_val + β1_l2 * cMob 1 * u02_val + C_W * u12_val) * Polynomial.X +
    Polynomial.C (A2_k * cMob 1 * u02_val + cMob 1 * C_W * u012_val)
  have hqD1_eq0 : qD1 = 0 := by
    by_contra hne
    let bad : Finset K := qD1.roots.toFinset ∪ {0, -A2_k / β1_l2}
    obtain ⟨d1, hd1⟩ := (Set.infinite_univ.sdiff bad.finite_toSet).nonempty
    simp only [Set.mem_diff, Set.mem_univ, true_and, Finset.mem_coe, bad, Finset.mem_union,
      Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, Finset.mem_insert, Finset.mem_singleton, not_or] at hd1
    have hl1 : A2_k + β1_l2 * d1 ≠ 0 := fun hc ↦ hd1.2.2 (by field_simp [hβ1_l2_ne]; linear_combination hc)
    have hr := hres_d2 d1 hd1.2.1 hl1
    apply hd1.1; dsimp only [qD1]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    have hmul := congrArg (fun x ↦ d1 * (A2_k + β1_l2 * d1) * x) hr
    simp only [mul_zero] at hmul
    set S1 := A2_k + β1_l2 * d1
    have hl1' : S1 ≠ 0 := hl1
    field_simp [hd1.2.1, hl1'] at hmul; dsimp only [S1] at hmul; linear_combination hmul
  have hv2_0 : v2_val = 0 := by
    have hc2 := congrArg (fun p : Polynomial K ↦ p.coeff 2) hqD1_eq0
    dsimp only [qD1] at hc2; simp only [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc2
    simp only [↓reduceIte, show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 0 by decide, mul_one, mul_zero, add_zero] at hc2
    exact (mul_eq_zero.mp hc2).resolve_left hβ1_l2_ne
  have hE_0 : β1_l2 * cMob 1 * u02_val + C_W * u12_val = 0 := by
    have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hqD1_eq0
    dsimp only [qD1] at hc1; simp only [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc1
    simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, mul_zero, zero_add, mul_one, add_zero, hv2_0] at hc1
    linear_combination hc1
  -- Match `v2PolyK2`, `u02PolyK2`, `u12PolyK2` at `g` with `v2_val`, `u02_val`, `u12_val`!
  have hb1_div : eval g (b1NumK2 P isStage2) / eval g (Dall2K2 P isStage2) = bMob 1 := by
    rw [hb1_eq]; dsimp only [b1NumK2, Dall2K2]; simp only [map_mul, map_neg, map_pow]
    have h1 := hβ_g 1; field_simp [hDβ_g, hβ1l2_g, h1]
  have hz2_div : eval g (z2NumK2 P isStage2) / eval g (Dall2K2 P isStage2) = z2_star := by
    dsimp only [z2_star, z2NumK2, Dall2K2]; simp only [map_mul, map_neg, map_pow, pow_succ]
    rw [hdB1_ev, hβ1_ev]; have h1 := hβ_g 1; field_simp [hDβ_g, hβ1_l2_ne, h1]
  have hy3_div : eval g (C y3 * Dall2K2 P isStage2) / eval g (Dall2K2 P isStage2) = y3 := by
    rw [map_mul, eval_C]; field_simp [hDall_g]
  have hup_base_eq (v : Vertex 4) (hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4) :
      eval g (up0SubBaseK2 P isStage2 (fun _ ↦ 0) v) / eval g (DβK2 P isStage2) = eval 0 (up0SubZK2 P isStage2 g 0 v) := by
    unfold up0SubBaseK2 up0SubZK2; rw [dif_pos hv, dif_pos hv]
    by_cases h0' : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 0
    · simp only [h0', ↓reduceIte, map_mul, eval_X, eval_C, gX₀K2]; field_simp [hDβ_g]
    · by_cases h1' : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 1
      · simp only [h0', h1', show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, map_mul, eval_X, eval_C, gX₁K2]; field_simp [hDβ_g]
      · by_cases h2' : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 2
        · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true v 2 = true
          · cases isStage2 <;> (simp only [h0', h1', h2', show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hb, Bool.false_eq_true, ↓reduceIte, map_mul, eval_X, eval_C, gE2K2]; field_simp [hDβ_g])
          · simp only [h0', h1', h2', show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hb, Bool.false_eq_true, ↓reduceIte, map_mul, eval_X, eval_C, gX₂K2]; field_simp [hDβ_g]
        · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true v 2 = true
          · simp only [h0', h1', h2', hb, ↓reduceIte, map_mul, eval_X, eval_C, gWK2]; field_simp [hDβ_g]
          · simp only [h0', h1', h2', hb, Bool.false_eq_true, ↓reduceIte, eval_C]
            set r := u2Idx5 ⟨Fin.insertNth (0 : Fin 5) true v, hv⟩
            dsimp only [tNumK2, DβK2]; simp only [map_mul, map_neg, map_prod]
            rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval g (βPolyK2 P isStage2 s)) (Finset.mem_univ r)]
            have hpr : (∏ s ∈ Finset.univ.erase r, eval g (βPolyK2 P isStage2 s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ_g s
            field_simp [hβ_g r, hpr]
  have hv2_g : eval g (v2PolyK2 P isStage2 y3) = (eval g (Dall2K2 P isStage2)) ^ (pderiv (lagW3 2) A).totalDegree * v2_val := by
    dsimp only [v2PolyK2]; rw [k2_up0SubB2_ev _ _ _ _ _ _ _ _ hβ_g hβ1l2_g]; congr 1
    have harg : (fun v ↦ if hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4 then eval g (up0SubBaseK2 P isStage2 (fun _ ↦ 0) v) / eval g (DβK2 P isStage2)
        else if Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4 then match lagW3Idx v with
          | 0 => eval g (b1NumK2 P isStage2) / eval g (Dall2K2 P isStage2)
          | 1 => eval g (z2NumK2 P isStage2) / eval g (Dall2K2 P isStage2)
          | 2 => eval g (0 : MvPolynomial (Fin 24) K) / eval g (Dall2K2 P isStage2)
          | 3 => eval g (C y3 * Dall2K2 P isStage2) / eval g (Dall2K2 P isStage2)
        else 0) = Function.update p0 (lagW3 2) 0 := by
      funext v; by_cases hv2 : v = lagW3 2
      · subst hv2; rw [Function.update_self]; have hwt4 : Cube.weight (Fin.insertNth (0 : Fin 5) true (lagW3 2)) = 4 := by rw [weight_insertNth_true_0, weight_lagW3_eq]
        rw [dif_neg (by omega), if_pos hwt4, lagW3Idx_lagW3]; simp
      · rw [Function.update_of_ne hv2]; dsimp only [p0]
        by_cases hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4
        · rw [dif_pos hv, dif_pos hv]; exact hup_base_eq v hv
        · rw [dif_neg hv, dif_neg hv]; by_cases h4 : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4
          · rw [if_pos h4, if_pos h4]; have h3v : Cube.weight v = 3 := by have := weight_insertNth_true_0 v; omega
            have hn2 : lagW3Idx v ≠ 2 := fun hm ↦ hv2 (by rw [← lagW3_lagW3Idx h3v, hm])
            rcases fin4_cases_k2 (lagW3Idx v) with hm | hm | hm | hm
            · simp only [hm, hb1_div]
            · simp only [hm, hz2_div]
            · exact absurd hm hn2
            · simp only [hm, hy3_div]
          · rw [if_neg h4, if_neg h4]
    change eval (fun v ↦ if hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4 then eval g (up0SubBaseK2 P isStage2 (fun _ ↦ 0) v) / eval g (DβK2 P isStage2)
        else if Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4 then match lagW3Idx v with
          | 0 => eval g (b1NumK2 P isStage2) / eval g (Dall2K2 P isStage2)
          | 1 => eval g (z2NumK2 P isStage2) / eval g (Dall2K2 P isStage2)
          | 2 => eval g (0 : MvPolynomial (Fin 24) K) / eval g (Dall2K2 P isStage2)
          | 3 => eval g (C y3 * Dall2K2 P isStage2) / eval g (Dall2K2 P isStage2)
        else 0) (pderiv (lagW3 2) A) = v2_val
    rw [harg, eval_update_of_degreeOf_zero' (degreeOf_pderiv_self_zero (hMA_A (lagW3 2)))]
  have hu02_g : eval g (u02PolyK2 P isStage2 y3) = (eval g (Dall2K2 P isStage2)) ^ (pderiv (lagW3 0) (pderiv (lagW3 2) A)).totalDegree * u02_val := by
    dsimp only [u02PolyK2]; rw [k2_up0SubB2_ev _ _ _ _ _ _ _ _ hβ_g hβ1l2_g]; congr 1
    have harg : (fun v ↦ if hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4 then eval g (up0SubBaseK2 P isStage2 (fun _ ↦ 0) v) / eval g (DβK2 P isStage2)
        else if Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4 then match lagW3Idx v with
          | 0 => eval g (0 : MvPolynomial (Fin 24) K) / eval g (Dall2K2 P isStage2)
          | 1 => eval g (z2NumK2 P isStage2) / eval g (Dall2K2 P isStage2)
          | 2 => eval g (0 : MvPolynomial (Fin 24) K) / eval g (Dall2K2 P isStage2)
          | 3 => eval g (C y3 * Dall2K2 P isStage2) / eval g (Dall2K2 P isStage2)
        else 0) = Function.update (Function.update p0 (lagW3 2) 0) (lagW3 0) 0 := by
      funext v; by_cases hv0 : v = lagW3 0
      · subst hv0; rw [Function.update_self]; have hwt4 : Cube.weight (Fin.insertNth (0 : Fin 5) true (lagW3 0)) = 4 := by rw [weight_insertNth_true_0, weight_lagW3_eq]
        rw [dif_neg (by omega), if_pos hwt4, lagW3Idx_lagW3]; simp
      · rw [Function.update_of_ne hv0]; by_cases hv2 : v = lagW3 2
        · subst hv2; rw [Function.update_self]; have hwt4 : Cube.weight (Fin.insertNth (0 : Fin 5) true (lagW3 2)) = 4 := by rw [weight_insertNth_true_0, weight_lagW3_eq]
          rw [dif_neg (by omega), if_pos hwt4, lagW3Idx_lagW3]; simp
        · rw [Function.update_of_ne hv2]; dsimp only [p0]
          by_cases hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4
          · rw [dif_pos hv, dif_pos hv]; exact hup_base_eq v hv
          · rw [dif_neg hv, dif_neg hv]; by_cases h4 : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4
            · rw [if_pos h4, if_pos h4]; have h3v : Cube.weight v = 3 := by have := weight_insertNth_true_0 v; omega
              have hn0 : lagW3Idx v ≠ 0 := fun hm ↦ hv0 (by rw [← lagW3_lagW3Idx h3v, hm])
              have hn2 : lagW3Idx v ≠ 2 := fun hm ↦ hv2 (by rw [← lagW3_lagW3Idx h3v, hm])
              rcases fin4_cases_k2 (lagW3Idx v) with hm | hm | hm | hm
              · exact absurd hm hn0
              · simp only [hm, hz2_div]
              · exact absurd hm hn2
              · simp only [hm, hy3_div]
            · rw [if_neg h4, if_neg h4]
    have hd0 : (pderiv (lagW3 0) (pderiv (lagW3 2) A)).degreeOf (lagW3 0) = 0 :=
      degreeOf_pderiv_self_zero ((degreeOf_pderiv_le_k2 A (lagW3 2) (lagW3 0)).trans (hMA_A (lagW3 0)))
    have hd2 : (pderiv (lagW3 0) (pderiv (lagW3 2) A)).degreeOf (lagW3 2) = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_k2 _ (lagW3 0) (lagW3 2)).trans (le_of_eq (degreeOf_pderiv_self_zero (hMA_A (lagW3 2)))))
    change eval (fun v ↦ if hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4 then eval g (up0SubBaseK2 P isStage2 (fun _ ↦ 0) v) / eval g (DβK2 P isStage2)
        else if Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4 then match lagW3Idx v with
          | 0 => eval g (0 : MvPolynomial (Fin 24) K) / eval g (Dall2K2 P isStage2)
          | 1 => eval g (z2NumK2 P isStage2) / eval g (Dall2K2 P isStage2)
          | 2 => eval g (0 : MvPolynomial (Fin 24) K) / eval g (Dall2K2 P isStage2)
          | 3 => eval g (C y3 * Dall2K2 P isStage2) / eval g (Dall2K2 P isStage2)
        else 0) (pderiv (lagW3 0) (pderiv (lagW3 2) A)) = u02_val
    rw [harg, eval_update_of_degreeOf_zero' hd0, eval_update_of_degreeOf_zero' hd2]
  have hu12_g : eval g (u12PolyK2 P isStage2 y3) = (eval g (Dall2K2 P isStage2)) ^ (pderiv (lagW3 1) (pderiv (lagW3 2) A)).totalDegree * u12_val := by
    dsimp only [u12PolyK2]; rw [k2_up0SubB2_ev _ _ _ _ _ _ _ _ hβ_g hβ1l2_g]; congr 1
    have harg : (fun v ↦ if hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4 then eval g (up0SubBaseK2 P isStage2 (fun _ ↦ 0) v) / eval g (DβK2 P isStage2)
        else if Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4 then match lagW3Idx v with
          | 0 => eval g (b1NumK2 P isStage2) / eval g (Dall2K2 P isStage2)
          | 1 => eval g (0 : MvPolynomial (Fin 24) K) / eval g (Dall2K2 P isStage2)
          | 2 => eval g (0 : MvPolynomial (Fin 24) K) / eval g (Dall2K2 P isStage2)
          | 3 => eval g (C y3 * Dall2K2 P isStage2) / eval g (Dall2K2 P isStage2)
        else 0) = Function.update (Function.update p0 (lagW3 2) 0) (lagW3 1) 0 := by
      funext v; by_cases hv1 : v = lagW3 1
      · subst hv1; rw [Function.update_self]; have hwt4 : Cube.weight (Fin.insertNth (0 : Fin 5) true (lagW3 1)) = 4 := by rw [weight_insertNth_true_0, weight_lagW3_eq]
        rw [dif_neg (by omega), if_pos hwt4, lagW3Idx_lagW3]; simp
      · rw [Function.update_of_ne hv1]; by_cases hv2 : v = lagW3 2
        · subst hv2; rw [Function.update_self]; have hwt4 : Cube.weight (Fin.insertNth (0 : Fin 5) true (lagW3 2)) = 4 := by rw [weight_insertNth_true_0, weight_lagW3_eq]
          rw [dif_neg (by omega), if_pos hwt4, lagW3Idx_lagW3]; simp
        · rw [Function.update_of_ne hv2]; dsimp only [p0]
          by_cases hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4
          · rw [dif_pos hv, dif_pos hv]; exact hup_base_eq v hv
          · rw [dif_neg hv, dif_neg hv]; by_cases h4 : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4
            · rw [if_pos h4, if_pos h4]; have h3v : Cube.weight v = 3 := by have := weight_insertNth_true_0 v; omega
              have hn1 : lagW3Idx v ≠ 1 := fun hm ↦ hv1 (by rw [← lagW3_lagW3Idx h3v, hm])
              have hn2 : lagW3Idx v ≠ 2 := fun hm ↦ hv2 (by rw [← lagW3_lagW3Idx h3v, hm])
              rcases fin4_cases_k2 (lagW3Idx v) with hm | hm | hm | hm
              · simp only [hm, hb1_div]
              · exact absurd hm hn1
              · exact absurd hm hn2
              · simp only [hm, hy3_div]
            · rw [if_neg h4, if_neg h4]
    have hd1 : (pderiv (lagW3 1) (pderiv (lagW3 2) A)).degreeOf (lagW3 1) = 0 :=
      degreeOf_pderiv_self_zero ((degreeOf_pderiv_le_k2 A (lagW3 2) (lagW3 1)).trans (hMA_A (lagW3 1)))
    have hd2 : (pderiv (lagW3 1) (pderiv (lagW3 2) A)).degreeOf (lagW3 2) = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_k2 _ (lagW3 1) (lagW3 2)).trans (le_of_eq (degreeOf_pderiv_self_zero (hMA_A (lagW3 2)))))
    change eval (fun v ↦ if hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4 then eval g (up0SubBaseK2 P isStage2 (fun _ ↦ 0) v) / eval g (DβK2 P isStage2)
        else if Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4 then match lagW3Idx v with
          | 0 => eval g (b1NumK2 P isStage2) / eval g (Dall2K2 P isStage2)
          | 1 => eval g (0 : MvPolynomial (Fin 24) K) / eval g (Dall2K2 P isStage2)
          | 2 => eval g (0 : MvPolynomial (Fin 24) K) / eval g (Dall2K2 P isStage2)
          | 3 => eval g (C y3 * Dall2K2 P isStage2) / eval g (Dall2K2 P isStage2)
        else 0) (pderiv (lagW3 1) (pderiv (lagW3 2) A)) = u12_val
    rw [harg, eval_update_of_degreeOf_zero' hd1, eval_update_of_degreeOf_zero' hd2]
  dsimp only [QBranch2K2] at hQ_g
  rw [if_pos ⟨hA0_z, hWlow_ne⟩] at hQ_g
  split_ifs at hQ_g with hv2_ne
  · rw [hv2_g, hv2_0, mul_zero] at hQ_g; exact hQ_g rfl
  · apply hQ_g; dsimp only [badEPolyK2, u02sK2, u12sK2]
    simp only [map_add, map_mul, map_pow, hu02_g, hu12_g, hβ1_ev]
    rw [hc1_eq, hCW_eq] at hE_0
    have hD_pow : (eval g (DβK2 P isStage2)) ^ Ck1.totalDegree ≠ 0 := pow_ne_zero _ hDβ_g
    have hβ1_ne := hβ_g 1
    have hrel : (eval g (DβK2 P isStage2)) ^ Ck1.totalDegree * eval g (rename (embLowK2 1) Ck1) *
          ((eval g (DβK2 P isStage2)) ^ (pderiv (lagW3 1) A).totalDegree * β1_l2) ^ 2 * u02_val +
        (eval g (DβK2 P isStage2)) ^ (2 * (pderiv (lagW3 1) A).totalDegree) * eval g (Wlow2PolyK2 P isStage2 Ck1) *
          (eval g (βPolyK2 P isStage2 1)) ^ 2 * u12_val = 0 := by
      have hcle := congrArg (fun x ↦ x * ((eval g (DβK2 P isStage2)) ^ (Ck1.totalDegree + 2 * (pderiv (lagW3 1) A).totalDegree) * β1_l2 * (eval g (βPolyK2 P isStage2 1)) ^ 2)) hE_0
      simp only [zero_mul] at hcle
      have hp2 : (eval g (DβK2 P isStage2)) ^ (Ck1.totalDegree + 2 * (pderiv (lagW3 1) A).totalDegree) =
          (eval g (DβK2 P isStage2)) ^ Ck1.totalDegree * (eval g (DβK2 P isStage2)) ^ (2 * (pderiv (lagW3 1) A).totalDegree) := pow_add _ _ _
      rw [hp2] at hcle; field_simp [hβ1_l2_ne, hβ1_ne, hD_pow] at hcle
      have hp3 : ((eval g (DβK2 P isStage2)) ^ (pderiv (lagW3 1) A).totalDegree) ^ 2 = (eval g (DβK2 P isStage2)) ^ (2 * (pderiv (lagW3 1) A).totalDegree) := by
        rw [← pow_mul, mul_comm]
      rw [mul_pow, hp3]; linear_combination -hcle
    linear_combination (eval g (Dall2K2 P isStage2)) ^ ((pderiv (lagW3 0) (pderiv (lagW3 2) A)).totalDegree + (pderiv (lagW3 1) (pderiv (lagW3 2) A)).totalDegree) * hrel

set_option maxHeartbeats 2400000 in
/-- **UNIFIED ENGINE FOR `1 ≤ k₁ ≤ k₂` (BOTH Stage 1 AND Stage 2, BOTH `Wkill` AND `checkAupOnly`)!** -/
private theorem fourFace_k2_ge_one_aux [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hfact12 : ∀ x₀ x₁ x₂ : K,
      ∃ HA HB : MvPolynomial (Fin 4) K,
        HA.degreeOf 1 = 0 ∧ HA.degreeOf 2 = 0 ∧
        HB.degreeOf 1 = 0 ∧ HB.degreeOf 2 = 0 ∧
        topA P x₀ x₁ x₂ = (X 1 - X 2) * HA ∧
        topB P x₀ x₁ x₂ = (X 1 - X 2) * HB)
    (hdiag1 : ∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 1 ≠ 0)
    (isStage2 : Bool)
    (k₁ k₂ : ℕ) (hk₁_pos : 1 ≤ k₁) (hk12 : k₁ ≤ k₂)
    (hW1_lt : ∀ j < k₁, (evalLinPoly (aLK2 (K := K) isStage2 1) (bLK2 (K := K) isStage2 1) (solveWronskian P (lagW3 1))).coeff j = 0)
    (hW1_k : (evalLinPoly (aLK2 (K := K) isStage2 1) (bLK2 (K := K) isStage2 1) (solveWronskian P (lagW3 1))).coeff k₁ ≠ 0)
    (hW2_lt : ∀ j < k₂, (evalLinPoly (aLK2 (K := K) isStage2 2) (bLK2 (K := K) isStage2 2) (solveWronskian P (lagW3 2))).coeff j = 0)
    (hW2_k : (evalLinPoly (aLK2 (K := K) isStage2 2) (bLK2 (K := K) isStage2 2) (solveWronskian P (lagW3 2))).coeff k₂ ≠ 0)
    (checkAupOnly : Bool)
    (hchk_stage : checkAupOnly = true → isStage2 = false)
    (hGoal : if isStage2 then True
      else if checkAupOnly then aeval (subW1 (K := K)) (upperA4 (polyFn P) 0) = 0
      else ¬ OmegaZeroOnPin P F_w1 0) :
    False := by
  classical
  have hMA := h.multiAffine
  set A := pderiv top4V P
  set W₀ := solveWronskian P (lagW3 0)
  set W₁ := solveWronskian P (lagW3 1)
  set W₂ := solveWronskian P (lagW3 2)
  set Ck1 : MvPolynomial (Fin 16) K := (evalLinPoly (aLK2 isStage2 1) (bLK2 isStage2 1) W₁).coeff k₁
  set Ck2 : MvPolynomial (Fin 16) K := (evalLinPoly (aLK2 isStage2 2) (bLK2 isStage2 2) W₂).coeff k₂
  obtain ⟨q, hqA, hqB⟩ := k2_exists_diag_q hMA hdiag1
  let A0Low2Poly_raw := A0Low2PolyRawK2 P isStage2
  let A0Low2Poly : MvPolynomial (Fin 24) K := if A0Low2Poly_raw = 0 then 1 else A0Low2Poly_raw
  have hA0Low2_ne : A0Low2Poly ≠ 0 := by dsimp only [A0Low2Poly]; split_ifs with h0; exact one_ne_zero; exact h0
  let detUpPoly : MvPolynomial (Fin 24) K :=
    up0PolyAK2 P isStage2 ![q 4, 0, 0, q 4] * up0PolyAK2 P isStage2 ![q 4, 1, 1, q 4] -
    up0PolyAK2 P isStage2 ![q 4, 0, 1, q 4] * up0PolyAK2 P isStage2 ![q 4, 1, 0, q 4]
  have hdetUp_ne : detUpPoly ≠ 0 := k2_exists_detUp hMA isStage2 hfact12 q hqA hqB
  let Q_branch2 := QBranch2K2 P isStage2 Ck1 (q 4)
  have hQ_branch2_ne : Q_branch2 ≠ 0 := k2_Q_branch2_ne hMA isStage2 hfact12 Ck1 q hqA hqB
  let WkillPoly : MvPolynomial (Fin 28) K := if checkAupOnly then 1 else WkillPolyK2 P isStage2
  have hWkill_ne : WkillPoly ≠ 0 := by
    cases hc : checkAupOnly
    · dsimp only [WkillPoly]; rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact k2_Wkill_ne h isStage2 (by cases isStage2 <;> simpa [hc] using hGoal)
    · simp [WkillPoly, hc]
  let CkPoly (r : Fin 4) : MvPolynomial (Fin 24) K := rename (embLowK2 r) (if r.1 < 2 then Ck1 else Ck2)
  have hCkPoly_ne (r : Fin 4) : CkPoly r ≠ 0 := fun h0 ↦ by
    have hne : (if r.1 < 2 then Ck1 else Ck2) ≠ 0 := by split_ifs; exact hW1_k; exact hW2_k
    exact hne (MvPolynomial.rename_injective (embLowK2 r) (embLowK2_injective r) (by simpa [CkPoly] using h0))
  let emb24 : Fin 24 → Fin 28 := fun i ↦ ⟨i.1, by omega⟩
  have hemb24 : Function.Injective emb24 := fun a b h' ↦ Fin.ext (by simpa [emb24] using congrArg Fin.val h')
  let big24 : MvPolynomial (Fin 24) K :=
    DβK2 P isStage2 * (∏ r : Fin 4, CkPoly r) * β1Low2PolyK2 P isStage2 * A0Low2Poly * detUpPoly * Q_branch2
  have hbig24_ne : big24 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) (k2_β1Low2_ne hMA isStage2 hfact12 q hqA)) hA0Low2_ne) hdetUp_ne) hQ_branch2_ne
    · exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ k2_βPoly_ne hMA isStage2 hfact12 q hqA r
    · exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hCkPoly_ne r
  obtain ⟨G, hG⟩ := CubeType.exists_eval_ne_zero_iff.mpr
    (mul_ne_zero (fun h0 ↦ hbig24_ne (MvPolynomial.rename_injective emb24 hemb24 (by simpa using h0))) hWkill_ne)
  rw [map_mul, eval_rename] at hG
  set g : Fin 24 → K := G ∘ emb24
  have hbig_g : eval g big24 ≠ 0 := left_ne_zero_of_mul hG
  have hWk_G : eval G WkillPoly ≠ 0 := right_ne_zero_of_mul hG
  simp only [big24, map_mul, map_prod] at hbig_g
  have hDβ_g : eval g (DβK2 P isStage2) ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbig_g))))
  have hβ_g (r : Fin 4) : eval g (βPolyK2 P isStage2 r) ≠ 0 := by
    dsimp only [DβK2] at hDβ_g; rw [map_prod] at hDβ_g; exact Finset.prod_ne_zero_iff.mp hDβ_g r (Finset.mem_univ r)
  have hCk_g (r : Fin 4) : eval g (CkPoly r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbig_g))))) r (Finset.mem_univ r)
  have hβ1l2_g : eval g (β1Low2PolyK2 P isStage2) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbig_g)))
  have hA0Low2_g : eval g A0Low2Poly ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbig_g))
  have hdetUp_g : eval g detUpPoly ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hbig_g)
  have hQ_branch2_g : eval g Q_branch2 ≠ 0 := right_ne_zero_of_mul hbig_g
  -- Build `base r`, `rootSR r`, and `aCurve d`!
  let kr (r : Fin 4) : ℕ := if r.1 < 2 then k₁ else k₂
  have hkr_pos (r : Fin 4) : 1 ≤ kr r := by dsimp only [kr]; split_ifs <;> omega
  let base (r : Fin 4) := baseLowerSRK2 isStage2 g r
  have hβ_num0 (r : Fin 4) : (SmoothRat.evalMv (base r) (pderiv (lagW3 (activeSlotK2 r)) A)).num.eval 0 ≠ 0 := by
    rw [← k2_βPoly_ev P isStage2 g r]; exact hβ_g r
  have hW_lt_r (r : Fin 4) (j : ℕ) (hj : j < kr r) :
      (SmoothRat.evalMv (base r) (solveWronskian P (lagW3 (activeSlotK2 r)))).num.coeff j = 0 := by
    have hfun : base r = fun v ↦ SmoothRat.lin (eval (g ∘ embLowK2 r) (aLK2 isStage2 (activeSlotK2 r) v))
        (eval (g ∘ embLowK2 r) (bLK2 isStage2 (activeSlotK2 r) v)) := funext (k2_base_eq_lin isStage2 g r)
    rw [hfun, ← map_eval_evalLinPoly (aLK2 isStage2 (activeSlotK2 r)) (bLK2 isStage2 (activeSlotK2 r)) _ (g ∘ embLowK2 r), Polynomial.coeff_map]
    dsimp only [kr, activeSlotK2] at hj ⊢; split_ifs at hj ⊢
    · rw [hW1_lt j hj, map_zero]
    · rw [hW2_lt j hj, map_zero]
  have hW_k_r (r : Fin 4) :
      (SmoothRat.evalMv (base r) (solveWronskian P (lagW3 (activeSlotK2 r)))).num.coeff (kr r) ≠ 0 := by
    have hfun : base r = fun v ↦ SmoothRat.lin (eval (g ∘ embLowK2 r) (aLK2 isStage2 (activeSlotK2 r) v))
        (eval (g ∘ embLowK2 r) (bLK2 isStage2 (activeSlotK2 r) v)) := funext (k2_base_eq_lin isStage2 g r)
    rw [hfun, ← map_eval_evalLinPoly (aLK2 isStage2 (activeSlotK2 r)) (bLK2 isStage2 (activeSlotK2 r)) _ (g ∘ embLowK2 r), Polynomial.coeff_map]
    have h1 := hCk_g r; dsimp only [CkPoly] at h1; rw [eval_rename] at h1
    dsimp only [kr, activeSlotK2] at h1 ⊢; split_ifs at h1 ⊢ <;> exact h1
  let αSR (r : Fin 4) := SmoothRat.evalMv (Function.update (base r) (lagW3 (activeSlotK2 r)) (SmoothRat.const 0)) A
  let βSR (r : Fin 4) := SmoothRat.evalMv (base r) (pderiv (lagW3 (activeSlotK2 r)) A)
  let dBSR (r : Fin 4) := SmoothRat.evalMv (base r) (pderiv (lagW3 (activeSlotK2 r)) P)
  let WSR (r : Fin 4) := SmoothRat.evalMv (base r) (solveWronskian P (lagW3 (activeSlotK2 r)))
  let rootSR (r : Fin 4) : SmoothRat K := SmoothRat.div (SmoothRat.neg (αSR r)) (βSR r) (hβ_num0 r)
  let aCurve (d : Fin 4 → K) : Cube.InitialVertex 4 → SmoothRat K := fun w5 ↦
    if Cube.weight w5.1 = 0 then SmoothRat.const (gX₀K2 g)
    else if Cube.weight w5.1 = 1 then SmoothRat.lin (gX₁K2 g) (gDvK2 isStage2 g (w1Idx5 w5))
    else if Cube.weight w5.1 = 2 then
      if w5.1 2 then SmoothRat.lin (gE2K2 isStage2 g (e2Idx5 w5)) (gDe2K2 isStage2 g (e2Idx5 w5))
      else SmoothRat.lin (gX₂K2 g) (gDeK2 g (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 w5.1)))
    else
      if w5.1 2 then SmoothRat.const (gWK2 g (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 w5.1)))
      else SmoothRat.add (rootSR (u2Idx5 w5)) (SmoothRat.powX (kr (u2Idx5 w5)) (d (u2Idx5 w5)))
  have hlow_face (d : Fin 4 → K) (r : Fin 4) :
      SmoothRat.lowerFaceSR (aCurve d) ((2 : Fin 5).succAbove r) =
        Function.update (base r) (lagW3 (activeSlotK2 r)) (SmoothRat.add (rootSR r) (SmoothRat.powX (kr r) (d r))) := by
    funext v; unfold SmoothRat.lowerFaceSR
    by_cases hv : Cube.weight (Fin.insertNth ((2 : Fin 5).succAbove r) false v) < 4
    · rw [dif_pos hv]
      by_cases hva : v = lagW3 (activeSlotK2 r)
      · subst hva; rw [Function.update_self]; dsimp only [aCurve]
        have hwt : Cube.weight (Fin.insertNth ((2 : Fin 5).succAbove r) false (lagW3 (activeSlotK2 r))) = 3 := by
          rw [weight_insertNth_false_eq, weight_lagW3_eq]
        have hb2 : Fin.insertNth (α := fun _ ↦ Bool) ((2 : Fin 5).succAbove r) false (lagW3 (activeSlotK2 r)) 2 = false := by
          clear * -; revert r; decide
        have hidx : u2Idx5 ⟨Fin.insertNth ((2 : Fin 5).succAbove r) false (lagW3 (activeSlotK2 r)), hv⟩ = r := by
          clear * -; revert r hv; decide
        simp [hwt, hb2, hidx]
      · rw [Function.update_of_ne hva]; dsimp only [aCurve, base, baseLowerSRK2]; rw [dif_pos hv]
        have hwt := weight_insertNth_false_eq ((2 : Fin 5).succAbove r) v
        by_cases h0' : Cube.weight v = 0
        · simp [hwt, h0']
        · by_cases h1' : Cube.weight v = 1
          · simp [hwt, h0', h1']
          · by_cases h2' : Cube.weight v = 2
            · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) ((2 : Fin 5).succAbove r) false v 2 = true <;> simp [hwt, h0', h1', h2', hb]
            · have h3' : Cube.weight v = 3 := by omega
              have hne : lagW3Idx v ≠ activeSlotK2 r := fun hm ↦ hva (by rw [← lagW3_lagW3Idx h3', hm])
              have hb2 : Fin.insertNth (α := fun _ ↦ Bool) ((2 : Fin 5).succAbove r) false v 2 = true := by
                clear * - h3' hne; revert r v h3' hne; decide
              simp [hwt, h0', h1', h2', h3', hne, hb2]
    · rw [dif_neg hv]
      have hne : v ≠ lagW3 (activeSlotK2 r) := fun hc ↦ hv (by rw [hc, weight_insertNth_false_eq, weight_lagW3_eq]; omega)
      rw [Function.update_of_ne hne]; dsimp only [base, baseLowerSRK2]; rw [dif_neg hv]
  let cMob (r : Fin 4) : K := -((WSR r).num.coeff (kr r) / (WSR r).den.eval 0) / ((βSR r).val0 ^ 2)
  let bMob (r : Fin 4) : K := -(dBSR r).val0 / (βSR r).val0
  have hcMob_ne (r : Fin 4) : cMob r ≠ 0 := by
    dsimp only [cMob]
    have hβv : (βSR r).val0 ≠ 0 := div_ne_zero (hβ_num0 r) (βSR r).hden0
    exact div_ne_zero (neg_ne_zero.mpr (div_ne_zero (hW_k_r r) (WSR r).hden0)) (pow_ne_zero 2 hβv)
  have hzFace_props (d : Fin 4 → K) (hd : ∀ r, d r ≠ 0) (r : Fin 4) :
      let A_r := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d) ((2 : Fin 5).succAbove r)) A
      let B_r := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d) ((2 : Fin 5).succAbove r)) P
      ∃ (hAlt : ∀ j < kr r, A_r.num.coeff j = 0) (hBlt : ∀ j < kr r, B_r.num.coeff j = 0) (hAk : A_r.num.coeff (kr r) ≠ 0),
        (SmoothRat.solveOrderK (kr r) A_r B_r hAlt hBlt hAk).val0 = cMob r / d r + bMob r := by
    intro A_r B_r
    have hp := solveRootSR_props hMA (activeSlotK2 r) (base r) (baseLowerSRK2_top4V isStage2 g r) (kr r) (d r) (hd r)
      (hβ_num0 r) (hW_lt_r r)
    dsimp only at hp; rw [← hlow_face d r] at hp
    obtain ⟨hAlt, hAk_div, hAk, hBlt, hBk_div⟩ := hp
    refine ⟨hAlt, hBlt, hAk, ?_⟩
    rw [SmoothRat.solveOrderK_val0, hAk_div, hBk_div]
    dsimp only [cMob, bMob, WSR, βSR, dBSR, A]
    have hβv : (SmoothRat.evalMv (base r) (pderiv (lagW3 (activeSlotK2 r)) (pderiv top4V P))).val0 ≠ 0 :=
      div_ne_zero (hβ_num0 r) (βSR r).hden0
    field_simp [hd r, hβv]; ring
  -- `val0` of `lower_2` is `topProfile (g 0) (g 1) (g 2) (fun r ↦ -α_r / β_r) 0`!
  have hroot_val0 (r : Fin 4) : (rootSR r).val0 = -eval g (αPolyK2 P isStage2 r) / eval g (βPolyK2 P isStage2 r) := by
    dsimp only [rootSR, SmoothRat.div, SmoothRat.neg, SmoothRat.val0]; simp only [Polynomial.eval_mul, Polynomial.eval_neg]
    have hlin_b : base r = fun v ↦ SmoothRat.lin (eval (g ∘ embLowK2 r) (aLK2 isStage2 (activeSlotK2 r) v))
        (eval (g ∘ embLowK2 r) (bLK2 isStage2 (activeSlotK2 r) v)) := funext (k2_base_eq_lin isStage2 g r)
    have hβden1 : (βSR r).den = 1 := by dsimp only [βSR]; rw [hlin_b]; simp [SmoothRat.evalMv, SmoothRat.lin]
    have hαden1 : (αSR r).den = 1 := by
      dsimp only [αSR]; rw [hlin_b]
      have hupd : Function.update (fun v ↦ SmoothRat.lin (eval (g ∘ embLowK2 r) (aLK2 isStage2 (activeSlotK2 r) v))
          (eval (g ∘ embLowK2 r) (bLK2 isStage2 (activeSlotK2 r) v))) (lagW3 (activeSlotK2 r)) (SmoothRat.const 0) =
          fun v ↦ SmoothRat.lin (eval (g ∘ embLowK2 r) (aLK2 isStage2 (activeSlotK2 r) v))
            (eval (g ∘ embLowK2 r) (bLK2 isStage2 (activeSlotK2 r) v)) := by
        funext v; by_cases hv : v = lagW3 (activeSlotK2 r)
        · subst hv; simp [aLK2, bLK2, weight_lagW3_eq, lagW3Idx_lagW3, SmoothRat.const, SmoothRat.lin]
        · rw [Function.update_of_ne hv]
      rw [hupd]; simp [SmoothRat.evalMv, SmoothRat.lin]
    rw [k2_αPoly_ev, k2_βPoly_ev]; dsimp only [αSR, βSR, A] at *
    rw [hβden1, hαden1, Polynomial.eval_one, mul_one, one_mul]
  have hlow2_val0 (d : Fin 4 → K) :
      (fun v ↦ (SmoothRat.lowerFaceSR (aCurve d) 2 v).val0) =
        topProfile (g 0) (g 1) (g 2) (fun r ↦ -eval g (αPolyK2 P isStage2 r) / eval g (βPolyK2 P isStage2 r)) 0 := by
    funext v; unfold SmoothRat.lowerFaceSR topProfile
    by_cases hv : Cube.weight (Fin.insertNth (2 : Fin 5) false v) < 4
    · rw [dif_pos hv]; have hwt := weight_insertNth_false_eq 2 v
      have hb2 : Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) false v 2 = false := Fin.insertNth_apply_same (α := fun _ ↦ Bool) 2 false v
      dsimp only [aCurve]; rw [hwt]
      by_cases h0' : Cube.weight v = 0
      · simp [h0', gX₀K2, SmoothRat.val0_const]
      · by_cases h1' : Cube.weight v = 1
        · simp [h0', h1', gX₁K2, SmoothRat.val0_lin]
        · by_cases h2' : Cube.weight v = 2
          · simp [h0', h1', h2', hb2, gX₂K2, SmoothRat.val0_lin]
          · have hle := Cube.CountingCompletion.weight_le v; have h3' : Cube.weight v = 3 := by omega
            have hidx : u2Idx5 ⟨Fin.insertNth (2 : Fin 5) false v, hv⟩ = lagW3Idx v := by unfold u2Idx5; rw [Fin.removeNth_insertNth]
            simp only [h0', h1', h2', h3', show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, hb2, Bool.false_eq_true, hidx]
            have hadd0 : (SmoothRat.add (rootSR (lagW3Idx v)) (SmoothRat.powX (kr (lagW3Idx v)) (d (lagW3Idx v)))).val0 = (rootSR (lagW3Idx v)).val0 := by
              unfold SmoothRat.add SmoothRat.powX SmoothRat.val0; simp [zero_pow (by have := hkr_pos (lagW3Idx v); omega : kr (lagW3Idx v) ≠ 0), (rootSR _).hden0]
            rw [hadd0, hroot_val0]
    · rw [dif_neg hv, SmoothRat.val0_const]
      have h4v : Cube.weight v = 4 := by have := weight_insertNth_false_eq 2 v; have := Cube.CountingCompletion.weight_le v; omega
      simp [h4v]
  have hβ1_low2_ne (d : Fin 4 → K) :
      (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d) 2) (pderiv (lagW3 1) A)).num.eval 0 ≠ 0 := by
    have hv0 := SmoothRat.evalMv_val0 (SmoothRat.lowerFaceSR (aCurve d) 2) (pderiv (lagW3 1) A)
    rw [hlow2_val0 d] at hv0
    have hne : eval (topProfile (g 0) (g 1) (g 2) (fun r ↦ -eval g (αPolyK2 P isStage2 r) / eval g (βPolyK2 P isStage2 r)) 0) (pderiv (lagW3 1) A) ≠ 0 := by
      have h1 := k2_β1Low2_ev P isStage2 g hβ_g; intro h0'; rw [h0', mul_zero] at h1; exact hβ1l2_g h1
    intro h0'; unfold SmoothRat.val0 at hv0; rw [h0', zero_div] at hv0; exact hne hv0.symm
  -- Build `W4` (for `upper_2` at slot `0`) and `Aup4 z2_val` (for `upper_0`)!
  let up2OfZ (z : Fin 4 → K) : Vertex 4 → K := fun v ↦
    if Cube.weight v = 0 then g 1
    else if Cube.weight v = 1 then gE2K2 isStage2 g (lagW1Idx v)
    else if Cube.weight v = 2 then gWK2 g (lagW2Idx v)
    else if Cube.weight v = 3 then z (lagW3Idx v)
    else 0
  let W4 : MvPolynomial (Fin 4) K :=
    if checkAupOnly then 1
    else aeval (fun v : Vertex 4 ↦
      if Cube.weight v = 0 then C (g 1)
      else if Cube.weight v = 1 then C (gE2K2 isStage2 g (lagW1Idx v))
      else if Cube.weight v = 2 then C (gWK2 g (lagW2Idx v))
      else if Cube.weight v = 3 then X (lagW3Idx v)
      else 0) W₀
  have hW4_ev (hc : checkAupOnly = false) (z : Fin 4 → K) : eval z W4 = eval (up2OfZ z) W₀ := by
    dsimp only [W4]; rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte, eval_aeval_eq]
    congr 2; funext v; unfold up2OfZ; split_ifs <;> simp
  have hW4_ne : W4 ≠ 0 := by
    cases hc : checkAupOnly
    · intro h0; have hev := congrArg (eval (fun r : Fin 4 ↦ G ⟨24 + r.1, by omega⟩)) h0
      rw [map_zero, hW4_ev hc] at hev; apply hWk_G
      dsimp only [WkillPoly]; rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [WkillPolyK2]; rw [eval_aeval_eq]
      have harg : (fun v ↦ eval G (up2Sub28K2 isStage2 v)) = up2OfZ (fun r ↦ G ⟨24 + r.1, by omega⟩) := by
        funext v; unfold up2Sub28K2 up2OfZ gE2K2 gWK2 g emb24
        by_cases h0' : Cube.weight v = 0
        · simp [h0']
        · by_cases h1' : Cube.weight v = 1
          · cases isStage2 <;> simp [h0', h1']
          · by_cases h2' : Cube.weight v = 2
            · simp [h0', h1', h2']
            · by_cases h3' : Cube.weight v = 3
              · simp [h0', h1', h2', h3']
              · simp [h0', h1', h2', h3']
      rw [harg]; exact hev
    · simp [W4, hc]
  let Aup4 (z2_val : K) : MvPolynomial (Fin 4) K := aeval (up0SubZK2 P isStage2 g z2_val) A
  have hAup4_ne (z2_val : K) : Aup4 z2_val ≠ 0 := by
    have hup_ev (y : Fin 4 → K) (z : Fin 4 → K) (hz : z 1 = y 0 ∧ z 2 = y 2 ∧ z 3 = y 3) :
        eval g (up0PolyAK2 P isStage2 y) = (eval g (DβK2 P isStage2)) ^ A.totalDegree * eval z (Aup4 (y 1)) := by
      dsimp only [up0PolyAK2, Aup4]; rw [clearEvalMv_eval _ _ _ _ hDβ_g, eval_aeval_eq]; congr 1
      have harg : (fun v ↦ eval g (up0SubBaseK2 P isStage2 y v) / eval g (DβK2 P isStage2)) =
          (fun v ↦ eval z (up0SubZK2 P isStage2 g (y 1) v)) := by
        funext v; unfold up0SubBaseK2 up0SubZK2
        by_cases hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4
        · rw [dif_pos hv, dif_pos hv]
          by_cases h0' : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 0
          · simp only [h0', ↓reduceIte, map_mul, eval_X, eval_C, gX₀K2]; field_simp [hDβ_g]
          · by_cases h1' : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 1
            · simp only [h0', h1', show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, map_mul, eval_X, eval_C, gX₁K2]; field_simp [hDβ_g]
            · by_cases h2' : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 2
              · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true v 2 = true
                · cases isStage2 <;> (simp only [h0', h1', h2', show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hb, Bool.false_eq_true, ↓reduceIte, map_mul, eval_X, eval_C, gE2K2]; field_simp [hDβ_g])
                · simp only [h0', h1', h2', show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hb, Bool.false_eq_true, ↓reduceIte, map_mul, eval_X, eval_C, gX₂K2]; field_simp [hDβ_g]
              · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true v 2 = true
                · simp only [h0', h1', h2', hb, ↓reduceIte, map_mul, eval_X, eval_C, gWK2]; field_simp [hDβ_g]
                · simp only [h0', h1', h2', hb, Bool.false_eq_true, ↓reduceIte, eval_C]
                  set r' := u2Idx5 ⟨Fin.insertNth (0 : Fin 5) true v, hv⟩
                  dsimp only [tNumK2, DβK2]; simp only [map_mul, map_neg, map_prod]
                  rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval g (βPolyK2 P isStage2 s)) (Finset.mem_univ r')]
                  have hpr : (∏ s ∈ Finset.univ.erase r', eval g (βPolyK2 P isStage2 s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ_g s
                  field_simp [hβ_g r', hpr]
        · rw [dif_neg hv, dif_neg hv]
          by_cases h4 : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4
          · rw [if_pos h4, if_pos h4]
            rcases fin4_cases_k2 (lagW3Idx v) with hm | hm | hm | hm
            · simp only [hm, map_mul, eval_C, eval_X, hz.1]; field_simp [hDβ_g]
            · simp only [hm, map_mul, eval_C]; field_simp [hDβ_g]
            · simp only [hm, map_mul, eval_C, eval_X, hz.2.1]; field_simp [hDβ_g]
            · simp only [hm, map_mul, eval_C, eval_X, hz.2.2]; field_simp [hDβ_g]
          · rw [if_neg h4, if_neg h4]; simp
      rw [harg]
    intro h0
    have hlin_up (y2 : K) :
        eval g (up0PolyAK2 P isStage2 ![q 4, z2_val, y2, q 4]) =
          (1 - z2_val) * eval g (up0PolyAK2 P isStage2 ![q 4, 0, y2, q 4]) +
          z2_val * eval g (up0PolyAK2 P isStage2 ![q 4, 1, y2, q 4]) := by
      dsimp only [up0PolyAK2]; rw [clearEvalMv_eval _ _ _ _ hDβ_g, clearEvalMv_eval _ _ _ _ hDβ_g, clearEvalMv_eval _ _ _ _ hDβ_g]
      have harg_c (c : K) : (fun v ↦ eval g (up0SubBaseK2 P isStage2 ![q 4, c, y2, q 4] v) / eval g (DβK2 P isStage2)) =
          Function.update (fun v ↦ eval g (up0SubBaseK2 P isStage2 ![q 4, 0, y2, q 4] v) / eval g (DβK2 P isStage2)) (lagW3 1) c := by
        funext v; by_cases hv : v = lagW3 1
        · subst hv; rw [Function.update_self]; unfold up0SubBaseK2
          have hwt : Cube.weight (Fin.insertNth (0 : Fin 5) true (lagW3 1)) = 4 := by rw [weight_insertNth_true_0, weight_lagW3_eq]
          rw [dif_neg (by omega), if_pos hwt, lagW3Idx_lagW3]; simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, map_mul, eval_C]; field_simp [hDβ_g]
        · rw [Function.update_of_ne hv]; unfold up0SubBaseK2
          by_cases hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4
          · rw [dif_pos hlt, dif_pos hlt]
          · rw [dif_neg hlt, dif_neg hlt]; by_cases h4 : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4
            · rw [if_pos h4, if_pos h4]; have h3v : Cube.weight v = 3 := by have := weight_insertNth_true_0 v; omega
              have hne1 : lagW3Idx v ≠ 1 := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3v, hm])
              rcases fin4_cases_k2 (lagW3Idx v) with hm | hm | hm | hm
              · simp [hm]
              · exact absurd hm hne1
              · simp [hm]
              · simp [hm]
            · rw [if_neg h4, if_neg h4]
      rw [harg_c z2_val, harg_c 1]
      have h1 := eval_update_of_degreeOf_le_one (isMultiAffine_pderiv_top4V hMA (lagW3 1))
        (fun v ↦ eval g (up0SubBaseK2 P isStage2 ![q 4, 0, y2, q 4] v) / eval g (DβK2 P isStage2)) z2_val
      have h2 := eval_update_of_degreeOf_le_one (isMultiAffine_pderiv_top4V hMA (lagW3 1))
        (fun v ↦ eval g (up0SubBaseK2 P isStage2 ![q 4, 0, y2, q 4] v) / eval g (DβK2 P isStage2)) 1
      have h0' : Function.update (fun v ↦ eval g (up0SubBaseK2 P isStage2 ![q 4, 0, y2, q 4] v) / eval g (DβK2 P isStage2)) (lagW3 1) 0 =
          fun v ↦ eval g (up0SubBaseK2 P isStage2 ![q 4, 0, y2, q 4] v) / eval g (DβK2 P isStage2) := (harg_c 0).symm
      rw [h0'] at h1 h2; linear_combination (eval g (DβK2 P isStage2)) ^ A.totalDegree * (h1 - z2_val * h2)
    have h0y := hup_ev ![q 4, z2_val, 0, q 4] ![0, q 4, 0, q 4] ⟨rfl, rfl, rfl⟩
    have h1y := hup_ev ![q 4, z2_val, 1, q 4] ![0, q 4, 1, q 4] ⟨rfl, rfl, rfl⟩
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] at h0y h1y
    rw [h0, map_zero, mul_zero] at h0y h1y
    rw [hlin_up 0] at h0y; rw [hlin_up 1] at h1y
    apply hdetUp_g; dsimp only [detUpPoly]; rw [map_sub, map_mul, map_mul]
    by_cases hz : z2_val = 0
    · rw [hz] at h0y h1y; simp at h0y h1y; rw [h0y, h1y]; ring
    · have hcomb : z2_val * (eval g (up0PolyAK2 P isStage2 ![q 4, 0, 0, q 4]) * eval g (up0PolyAK2 P isStage2 ![q 4, 1, 1, q 4]) -
          eval g (up0PolyAK2 P isStage2 ![q 4, 0, 1, q 4]) * eval g (up0PolyAK2 P isStage2 ![q 4, 1, 0, q 4])) = 0 := by
        linear_combination eval g (up0PolyAK2 P isStage2 ![q 4, 0, 0, q 4]) * h1y -
          eval g (up0PolyAK2 P isStage2 ![q 4, 0, 1, q 4]) * h0y
      exact (mul_eq_zero.mp hcomb).resolve_left hz
  -- Shared final contradiction helper `hfinish` (handles BOTH `checkAupOnly = false` AND `checkAupOnly = true`!)
  have hfinish (d_base : Fin 4 → K) (hd_other : ∀ j : Fin 4, j ≠ 0 → d_base j ≠ 0) (z2_val : K) (m₂ : ℕ) (hm₂_le : m₂ ≤ k₁)
      (hW4_ne_d : eval (fun r ↦ cMob r / d_base r + bMob r) W4 ≠ 0)
      (hAup_ne_d : eval (fun r ↦ cMob r / d_base r + bMob r) (Aup4 z2_val) ≠ 0)
      (hz2_of_d0 : ∀ d0 : K, d0 ≠ 0 →
        let d' := Function.update d_base 0 d0
        let A2 := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) A
        let B2 := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) P
        ∃ (hA_lt : ∀ j < m₂, A2.num.coeff j = 0) (hB_lt : ∀ j < m₂, B2.num.coeff j = 0) (hAm : A2.num.coeff m₂ ≠ 0),
          (SmoothRat.solveOrderK m₂ A2 B2 hA_lt hB_lt hAm).val0 = z2_val) : False := by
    have hup0_indep (u : K) (v : Vertex 4) :
        eval (Function.update (fun r ↦ cMob r / d_base r + bMob r) 0 u) (up0SubZK2 P isStage2 g z2_val v) =
          eval (fun r ↦ cMob r / d_base r + bMob r) (up0SubZK2 P isStage2 g z2_val v) := by
      unfold up0SubZK2
      by_cases hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4
      · rw [dif_pos hv]
        by_cases h0' : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 0
        · simp only [h0', ↓reduceIte, eval_C]
        · by_cases h1' : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 1
          · simp only [h0', h1', show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, eval_C]
          · by_cases h2' : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 2
            · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true v 2 = true <;> simp only [h0', h1', h2', show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hb, Bool.false_eq_true, ↓reduceIte, eval_C]
            · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true v 2 = true <;> simp only [h0', h1', h2', hb, Bool.false_eq_true, ↓reduceIte, eval_C]
      · rw [dif_neg hv]; by_cases h4 : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4
        · rw [if_pos h4]; rcases fin4_cases_k2 (lagW3Idx v) with hm | hm | hm | hm <;> simp [hm]
        · rw [if_neg h4]; simp
    have hbuild_zSR (d0 : K) (hd0 : d0 ≠ 0) :
        let d' := Function.update d_base 0 d0
        let z_vec := Function.update (fun r ↦ cMob r / d_base r + bMob r) 0 (cMob 0 / d0 + bMob 0)
        ∃ zSR : Fin 5 → SmoothRat K,
          (∀ f : Fin 5, (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') f) A).num ≠ 0) ∧
          (∀ f ε, ε ≠ 0 → (∀ w, (aCurve d' w).den.eval ε ≠ 0) → (zSR f).den.eval ε ≠ 0 →
            eval (lower4 (fun w ↦ (aCurve d' w).evalAt ε) f) A ≠ 0 →
            (zSR f).evalAt ε = -eval (lower4 (fun w ↦ (aCurve d' w).evalAt ε) f) P / eval (lower4 (fun w ↦ (aCurve d' w).evalAt ε) f) A) ∧
          (fun v ↦ (SmoothRat.upperFaceSR (aCurve d') zSR 2 v).val0) = up2OfZ z_vec ∧
          (fun v ↦ (SmoothRat.upperFaceSR (aCurve d') zSR 0 v).val0) = (fun v ↦ eval z_vec (up0SubZK2 P isStage2 g z2_val v)) := by
      intro d' z_vec
      have hd'_ne (r : Fin 4) : d' r ≠ 0 := by
        by_cases hr : r = 0
        · subst hr; simp [d', hd0]
        · simp [d', Function.update_of_ne hr, hd_other r hr]
      obtain ⟨hA2_lt, hB2_lt, hA2_m, hz2_eq⟩ := hz2_of_d0 d0 hd0
      let zSR2 := SmoothRat.solveOrderK m₂
        (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) A)
        (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) P) hA2_lt hB2_lt hA2_m
      let zFace (r : Fin 4) : SmoothRat K := SmoothRat.solveOrderK (kr r)
        (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') ((2 : Fin 5).succAbove r)) A)
        (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') ((2 : Fin 5).succAbove r)) P)
        (hzFace_props d' hd'_ne r).choose
        (hzFace_props d' hd'_ne r).choose_spec.choose
        (hzFace_props d' hd'_ne r).choose_spec.choose_spec.choose
      let zSR (f : Fin 5) : SmoothRat K :=
        match f with
        | 0 => zFace 0 | 1 => zFace 1 | 2 => zSR2 | 3 => zFace 2 | 4 => zFace 3
      have hz_v (r : Fin 4) : (zSR ((2 : Fin 5).succAbove r)).val0 = z_vec r := by
        have h1 := (hzFace_props d' hd'_ne r).choose_spec.choose_spec.choose_spec
        have heq : zSR ((2 : Fin 5).succAbove r) = zFace r := by fin_cases r <;> rfl
        rw [heq, h1]; dsimp only [z_vec, d']
        by_cases hr : r = 0
        · subst hr; simp
        · simp [Function.update_of_ne hr]
      refine ⟨zSR, ?_, ?_, ?_, ?_⟩
      · intro f; fin_cases f <;> intro h0
        · exact (hzFace_props d' hd'_ne 0).choose_spec.choose_spec.choose (by change (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') ((2 : Fin 5).succAbove 0)) A).num = 0 at h0; rw [h0, Polynomial.coeff_zero])
        · exact (hzFace_props d' hd'_ne 1).choose_spec.choose_spec.choose (by change (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') ((2 : Fin 5).succAbove 1)) A).num = 0 at h0; rw [h0, Polynomial.coeff_zero])
        · exact hA2_m (by change (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) A).num = 0 at h0; rw [h0, Polynomial.coeff_zero])
        · exact (hzFace_props d' hd'_ne 2).choose_spec.choose_spec.choose (by change (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') ((2 : Fin 5).succAbove 2)) A).num = 0 at h0; rw [h0, Polynomial.coeff_zero])
        · exact (hzFace_props d' hd'_ne 3).choose_spec.choose_spec.choose (by change (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') ((2 : Fin 5).succAbove 3)) A).num = 0 at h0; rw [h0, Polynomial.coeff_zero])
      · intro f ε hε0 ha_d hz_d hA_ne
        have hlow_d : ∀ v, (SmoothRat.lowerFaceSR (aCurve d') f v).den.eval ε ≠ 0 := fun v ↦ by
          unfold SmoothRat.lowerFaceSR; split_ifs; exact ha_d _; simp [SmoothRat.const]
        have hden_ev (Q : MvPolynomial (Vertex 4) K) : (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') f) Q).den.eval ε ≠ 0 := by
          dsimp only [SmoothRat.evalMv]; rw [Polynomial.eval_pow, Polynomial.eval_prod]
          exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hlow_d v)
        have hA_ev := SmoothRat.evalMv_evalAt (SmoothRat.lowerFaceSR (aCurve d') f) A ε hlow_d
        have hB_ev := SmoothRat.evalMv_evalAt (SmoothRat.lowerFaceSR (aCurve d') f) P ε hlow_d
        rw [SmoothRat.lowerFaceSR_evalAt] at hA_ev hB_ev
        have hnum_ne : (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') f) A).num.eval ε ≠ 0 := fun h0 ↦
          hA_ne (by rw [← hA_ev]; unfold SmoothRat.evalAt; rw [h0, zero_div])
        fin_cases f
        · exact (SmoothRat.solveOrderK_evalAt (kr 0) _ _ _ _ _ ε hε0 (hden_ev A) (hden_ev P) hnum_ne).trans (congrArg₂ (fun x y ↦ -x / y) hB_ev hA_ev)
        · exact (SmoothRat.solveOrderK_evalAt (kr 1) _ _ _ _ _ ε hε0 (hden_ev A) (hden_ev P) hnum_ne).trans (congrArg₂ (fun x y ↦ -x / y) hB_ev hA_ev)
        · exact (SmoothRat.solveOrderK_evalAt m₂ _ _ hA2_lt hB2_lt hA2_m ε hε0 (hden_ev A) (hden_ev P) hnum_ne).trans (congrArg₂ (fun x y ↦ -x / y) hB_ev hA_ev)
        · exact (SmoothRat.solveOrderK_evalAt (kr 2) _ _ _ _ _ ε hε0 (hden_ev A) (hden_ev P) hnum_ne).trans (congrArg₂ (fun x y ↦ -x / y) hB_ev hA_ev)
        · exact (SmoothRat.solveOrderK_evalAt (kr 3) _ _ _ _ _ ε hε0 (hden_ev A) (hden_ev P) hnum_ne).trans (congrArg₂ (fun x y ↦ -x / y) hB_ev hA_ev)
      · funext v; unfold SmoothRat.upperFaceSR up2OfZ
        have hwt_t := weight_insertNth_true_2' v
        by_cases h0' : Cube.weight v = 0
        · have hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v) < 4 := by omega
          simp [hlt, hwt_t, h0', aCurve, gX₁K2, SmoothRat.val0_lin]
        · by_cases h1' : Cube.weight v = 1
          · have hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v) < 4 := by omega
            have hb2 : Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) true v 2 = true := Fin.insertNth_apply_same (α := fun _ ↦ Bool) 2 true v
            have he2 : e2Idx5 ⟨Fin.insertNth (2 : Fin 5) true v, hlt⟩ = lagW1Idx v := by unfold e2Idx5; rw [Fin.removeNth_insertNth]
            simp [hlt, hwt_t, h0', h1', aCurve, hb2, he2, SmoothRat.val0_lin]
          · by_cases h2' : Cube.weight v = 2
            · have hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v) < 4 := by omega
              have hb2 : Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) true v 2 = true := Fin.insertNth_apply_same (α := fun _ ↦ Bool) 2 true v
              have hrem : Fin.removeNth (α := fun _ ↦ Bool) 2 (Fin.insertNth (2 : Fin 5) true v) = v := Fin.removeNth_insertNth (α := fun _ ↦ Bool) 2 true v
              simp [hlt, hwt_t, h0', h1', h2', aCurve, hb2, hrem, SmoothRat.val0_const]
            · by_cases h3' : Cube.weight v = 3
              · have hlt : ¬ Cube.weight (Fin.insertNth (2 : Fin 5) true v) < 4 := by omega
                have h4 : Cube.weight (Fin.insertNth (2 : Fin 5) true v) = 4 := by omega
                have hmiss : missCoord (Fin.insertNth (2 : Fin 5) true v) = (2 : Fin 5).succAbove (lagW3Idx v) := by
                  have haux : ∀ m : Fin 4, missCoord (Fin.insertNth (2 : Fin 5) true (lagW3 m)) = (2 : Fin 5).succAbove m := by decide
                  have hveq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx h3').symm
                  conv_lhs => rw [hveq]
                  exact haux (lagW3Idx v)
                simp only [hlt, ↓reduceDIte, h4, h0', h1', h2', h3', ↓reduceIte, hmiss]; exact hz_v (lagW3Idx v)
              · have hle := Cube.CountingCompletion.weight_le v; have h4v : Cube.weight v = 4 := by omega
                simp [show ¬ Cube.weight (Fin.insertNth (2 : Fin 5) true v) < 4 by omega,
                  show Cube.weight (Fin.insertNth (2 : Fin 5) true v) ≠ 4 by omega, h0', h1', h2', h3', SmoothRat.val0_const]
      · funext v; unfold SmoothRat.upperFaceSR up0SubZK2
        by_cases hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4
        · rw [dif_pos hv, dif_pos hv]; dsimp only [aCurve]
          by_cases h0' : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 0
          · simp only [h0', ↓reduceIte, SmoothRat.val0_const, eval_C]
          · by_cases h1' : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 1
            · simp only [h0', h1', show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, SmoothRat.val0_lin, eval_C]
            · by_cases h2' : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 2
              · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true v 2 = true <;>
                  simp only [h0', h1', h2', show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hb, Bool.false_eq_true, ↓reduceIte, SmoothRat.val0_lin, SmoothRat.val0_const, eval_C]
              · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true v 2 = true
                · simp only [h0', h1', h2', hb, ↓reduceIte, SmoothRat.val0_const, eval_C]
                · simp only [h0', h1', h2', hb, Bool.false_eq_true, ↓reduceIte, eval_C]
                  set r' := u2Idx5 ⟨Fin.insertNth (0 : Fin 5) true v, hv⟩
                  have hadd0 : (SmoothRat.add (rootSR r') (SmoothRat.powX (kr r') (d' r'))).val0 = (rootSR r').val0 := by
                    unfold SmoothRat.add SmoothRat.powX SmoothRat.val0; simp [zero_pow (by have := hkr_pos r'; omega : kr r' ≠ 0), (rootSR r').hden0]
                  rw [hadd0, hroot_val0 r']
        · rw [dif_neg hv, dif_neg hv]
          by_cases h4 : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4
          · rw [if_pos h4, if_pos h4]
            have h3v : Cube.weight v = 3 := by have := weight_insertNth_true_0 v; omega
            have hmiss : missCoord (Fin.insertNth (0 : Fin 5) true v) = (0 : Fin 5).succAbove (lagW3Idx v) := by
              have haux : ∀ m : Fin 4, missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 m)) = (0 : Fin 5).succAbove m := by decide
              have hveq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx h3v).symm
              conv_lhs => rw [hveq]
              exact haux (lagW3Idx v)
            rw [hmiss]; rcases fin4_cases_k2 (lagW3Idx v) with hm | hm | hm | hm
            · simp only [hm, eval_X]; exact hz_v 1
            · simp only [hm, eval_C]; exact hz2_eq
            · simp only [hm, eval_X]; exact hz_v 2
            · simp only [hm, eval_X]; exact hz_v 3
          · rw [if_neg h4, if_neg h4, SmoothRat.val0_const, map_zero]
    cases hc : checkAupOnly with
    | true =>
      have hst : isStage2 = false := hchk_stage hc
      have hAup_subW1_zero : aeval (subW1 (K := K)) (upperA4 (polyFn P) 0) = 0 := by simpa [hst, hc] using hGoal
      obtain ⟨zSR, hlowA_ne, hsolve_at, _, hup0_eq⟩ := hbuild_zSR 1 one_ne_zero
      let d' := Function.update d_base 0 1
      let U_A := SmoothRat.evalMv (SmoothRat.upperFaceSR (aCurve d') zSR 0) A
      have hUA_num_ne : U_A.num ≠ 0 := by
        intro h0; have hv0 := SmoothRat.evalMv_val0 (SmoothRat.upperFaceSR (aCurve d') zSR 0) A
        rw [hup0_eq] at hv0
        have harg : (fun v ↦ eval (Function.update (fun r ↦ cMob r / d_base r + bMob r) 0 (cMob 0 / 1 + bMob 0)) (up0SubZK2 P isStage2 g z2_val v)) =
            (fun v ↦ eval (fun r ↦ cMob r / d_base r + bMob r) (up0SubZK2 P isStage2 g z2_val v)) := funext (hup0_indep _)
        rw [harg, ← eval_aeval_eq] at hv0
        have hval0 : U_A.val0 = 0 := by unfold SmoothRat.val0; rw [h0, Polynomial.eval_zero, zero_div]
        exact hAup_ne_d (by rw [← hv0]; exact hval0)
      let badPoly : Polynomial K :=
        Polynomial.X * (∏ w : Cube.InitialVertex 4, (aCurve d' w).den) * (∏ f : Fin 5, (zSR f).den) *
        (∏ f : Fin 5, (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') f) A).num) * U_A.num
      have hbad_ne : badPoly ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) ?_) ?_) hUA_num_ne
        · exact Finset.prod_ne_zero_iff.mpr fun w _ h0 ↦ (aCurve d' w).hden0 (by rw [h0, Polynomial.eval_zero])
        · exact Finset.prod_ne_zero_iff.mpr fun f _ h0 ↦ (zSR f).hden0 (by rw [h0, Polynomial.eval_zero])
        · exact Finset.prod_ne_zero_iff.mpr fun f _ ↦ hlowA_ne f
      obtain ⟨ε, hε⟩ : ∃ ε : K, badPoly.eval ε ≠ 0 := by
        by_contra hall; push Not at hall
        exact Set.infinite_univ (badPoly.roots.toFinset.finite_toSet.subset fun x _ ↦ Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hbad_ne).mpr (hall x)))
      simp only [badPoly, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod] at hε
      have hε0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hε)))
      have ha_d (w) := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hε)))) w (Finset.mem_univ w)
      have hz_d (f) := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hε))) f (Finset.mem_univ f)
      have hlowA_ev (f) := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hε)) f (Finset.mem_univ f)
      have hUA_ev := right_ne_zero_of_mul hε
      let a_ε : Cube.InitialData 4 K := fun w ↦ (aCurve d' w).evalAt ε
      have ha_w1 : a_ε = aW1 (gX₁K2 g) a_ε := by
        funext w; unfold aW1; split_ifs with h1
        · dsimp only [a_ε, aCurve]; rw [if_neg (by omega), if_pos h1, SmoothRat.evalAt_lin]; dsimp only [gDvK2]; rw [hst]; simp
        · rfl
      have hlow_d (f : Fin 5) (v : Vertex 4) : (SmoothRat.lowerFaceSR (aCurve d') f v).den.eval ε ≠ 0 := by
        unfold SmoothRat.lowerFaceSR; split_ifs; exact ha_d _; simp [SmoothRat.const]
      have hA_low_ne (f : Fin 5) : eval (lower4 a_ε f) A ≠ 0 := by
        have h1 := SmoothRat.evalMv_evalAt (SmoothRat.lowerFaceSR (aCurve d') f) A ε (hlow_d f)
        rw [SmoothRat.lowerFaceSR_evalAt] at h1; intro h0; rw [h0] at h1; unfold SmoothRat.evalAt at h1
        have hd : (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') f) A).den.eval ε ≠ 0 := by
          dsimp only [SmoothRat.evalMv]; rw [Polynomial.eval_pow, Polynomial.eval_prod]; exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hlow_d f v)
        exact hlowA_ev f ((div_eq_zero_iff.mp h1).resolve_right hd)
      have hslope_ne (f : Fin 5) : slope4 (polyFn P) (lower4 a_ε f) ≠ 0 := by
        have hs : slope4 (polyFn P) (lower4 a_ε f) = eval (lower4 a_ε f) A := by
          unfold slope4 polyFn; have hu := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 a_ε f) 1
          rw [lower4_update_top] at hu ⊢; linear_combination hu
        rw [hs]; exact hA_low_ne f
      have hz_eq (f : Fin 5) : (zSR f).evalAt ε = lowerVal4 (polyFn P) a_ε f := by
        rw [hsolve_at f ε hε0 ha_d (hz_d f) (hA_low_ne f)]; unfold lowerVal4 solve4
        have hs : slope4 (polyFn P) (lower4 a_ε f) = eval (lower4 a_ε f) A := by
          unfold slope4 polyFn; have hu := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 a_ε f) 1
          rw [lower4_update_top] at hu ⊢; linear_combination hu
        rw [hs, lower4_update_top]; rfl
      have hup_eq : (fun v ↦ (SmoothRat.upperFaceSR (aCurve d') zSR 0 v).evalAt ε) = upper4 (polyFn P) a_ε 0 := by
        funext v; unfold SmoothRat.upperFaceSR upper4 ext1
        by_cases hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4
        · rw [dif_pos hv, dif_pos hv]
        · rw [dif_neg hv, dif_neg hv]
          by_cases h4 : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4
          · rw [if_pos h4, if_pos h4, hz_eq]
          · rw [if_neg h4, if_neg h4, SmoothRat.evalAt_const]
      have hup_d (v : Vertex 4) : (SmoothRat.upperFaceSR (aCurve d') zSR 0 v).den.eval ε ≠ 0 := by
        unfold SmoothRat.upperFaceSR; split_ifs; exact ha_d _; exact hz_d _; simp [SmoothRat.const]
      have hA_up_ne : eval (upper4 (polyFn P) a_ε 0) A ≠ 0 := by
        have h1 := SmoothRat.evalMv_evalAt (SmoothRat.upperFaceSR (aCurve d') zSR 0) A ε hup_d
        rw [hup_eq] at h1; intro h0; rw [h0] at h1; unfold SmoothRat.evalAt at h1
        have hUd : U_A.den.eval ε ≠ 0 := by
          dsimp only [U_A, SmoothRat.evalMv]; rw [Polynomial.eval_pow, Polynomial.eval_prod]
          exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hup_d v)
        exact hUA_ev ((div_eq_zero_iff.mp h1).resolve_right hUd)
      have hsu_ne : slope4 (polyFn P) (upper4 (polyFn P) a_ε 0) ≠ 0 := by
        have h0 : Function.update (upper4 (polyFn P) a_ε 0) top4V 0 = upper4 (polyFn P) a_ε 0 := by
          funext u; by_cases hu : u = top4V
          · subst hu; have hwt5 : Cube.weight (Fin.insertNth (0 : Fin 5) true top4V) = 5 := by rw [weight_insertNth_true_0, weight_top4V_eq]
            rw [Function.update_self]; unfold upper4 ext1
            rw [dif_neg (by omega), if_neg (by omega)]
          · simp [hu]
        have hs : slope4 (polyFn P) (upper4 (polyFn P) a_ε 0) = eval (upper4 (polyFn P) a_ε 0) A := by
          have hu := eval_update_of_degreeOf_le_one (hMA top4V) (upper4 (polyFn P) a_ε 0) 1
          rw [h0] at hu
          change eval (Function.update (upper4 (polyFn P) a_ε 0) top4V 1) P -
            eval (Function.update (upper4 (polyFn P) a_ε 0) top4V 0) P = eval (upper4 (polyFn P) a_ε 0) A
          rw [h0]; linear_combination hu
        rw [hs]; exact hA_up_ne
      have hQ : MultiAffine4 (polyFn P) := multiAffine4_polyFn hMA
      have hev_ne : eval a_ε (upperA4 (polyFn P) 0) ≠ 0 := by
        rw [eval_upperA4 hQ a_ε hslope_ne 0]; exact mul_ne_zero (upperScale4_ne_zero hQ a_ε hslope_ne 0) hsu_ne
      apply hev_ne; rw [ha_w1, ← eval_aeval_subW1, hAup_subW1_zero, map_zero]
    | false =>
      have hrun (d0 : K) (hd0 : d0 ≠ 0) :
          let u := cMob 0 / d0 + bMob 0
          let z_vec := Function.update (fun r ↦ cMob r / d_base r + bMob r) 0 u
          eval (up2OfZ z_vec) P * eval (fun v ↦ eval (fun r ↦ cMob r / d_base r + bMob r) (up0SubZK2 P isStage2 g z2_val v)) A =
            eval (fun v ↦ eval (fun r ↦ cMob r / d_base r + bMob r) (up0SubZK2 P isStage2 g z2_val v)) P * eval (up2OfZ z_vec) A := by
        intro u z_vec
        obtain ⟨zSR, hlowA_ne, hsolve_at, hup2_eq, hup0_eq⟩ := hbuild_zSR d0 hd0
        have hcross := SmoothRat.smoothRat_upper_cross_eq h (aCurve (Function.update d_base 0 d0)) zSR hlowA_ne hsolve_at 2 0
        rw [hup2_eq, hup0_eq] at hcross
        have harg : (fun v ↦ eval z_vec (up0SubZK2 P isStage2 g z2_val v)) =
            (fun v ↦ eval (fun r ↦ cMob r / d_base r + bMob r) (up0SubZK2 P isStage2 g z2_val v)) := funext (hup0_indep u)
        rwa [harg] at hcross
      have h1 := hrun 1 one_ne_zero
      have h2 := hrun 2 (by norm_num)
      have hu_ne : cMob 0 / 1 + bMob 0 ≠ cMob 0 / 2 + bMob 0 := by
        intro heq; apply hcMob_ne 0; have h2ne : (2 : K) ≠ 0 := by norm_num
        have hsub : cMob 0 / 1 - cMob 0 / 2 = 0 := by linear_combination heq
        field_simp [h2ne] at hsub; linear_combination hsub
      have hAup_ne' : eval (fun v ↦ eval (fun r ↦ cMob r / d_base r + bMob r) (up0SubZK2 P isStage2 g z2_val v)) A ≠ 0 := by
        rwa [← eval_aeval_eq]
      have hup2_upd (u : K) : up2OfZ (Function.update (fun r ↦ cMob r / d_base r + bMob r) 0 u) =
          Function.update (up2OfZ (fun r ↦ cMob r / d_base r + bMob r)) (lagW3 0) u := by
        funext v; by_cases hv : v = lagW3 0
        · subst hv; simp [up2OfZ, weight_lagW3_eq 0, lagW3Idx_lagW3]
        · rw [Function.update_of_ne hv]; dsimp only [up2OfZ]; split_ifs with h0' h1' h2' h3'
          · rfl
          · rfl
          · rfl
          · have hne0 : lagW3Idx v ≠ 0 := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3', hm])
            rw [Function.update_of_ne hne0]
          · rfl
      dsimp only at h1 h2
      rw [hup2_upd] at h1 h2
      have hcross12 : eval (Function.update (up2OfZ (fun r ↦ cMob r / d_base r + bMob r)) (lagW3 0) (cMob 0 / 1 + bMob 0)) P *
          eval (Function.update (up2OfZ (fun r ↦ cMob r / d_base r + bMob r)) (lagW3 0) (cMob 0 / 2 + bMob 0)) A =
        eval (Function.update (up2OfZ (fun r ↦ cMob r / d_base r + bMob r)) (lagW3 0) (cMob 0 / 2 + bMob 0)) P *
          eval (Function.update (up2OfZ (fun r ↦ cMob r / d_base r + bMob r)) (lagW3 0) (cMob 0 / 1 + bMob 0)) A := by
        apply mul_left_cancel₀ hAup_ne'
        linear_combination eval (Function.update (up2OfZ (fun r ↦ cMob r / d_base r + bMob r)) (lagW3 0) (cMob 0 / 2 + bMob 0)) A * h1 -
          eval (Function.update (up2OfZ (fun r ↦ cMob r / d_base r + bMob r)) (lagW3 0) (cMob 0 / 1 + bMob 0)) A * h2
      have htop0 : up2OfZ (fun r ↦ cMob r / d_base r + bMob r) top4V = 0 := by simp [up2OfZ, weight_top4V_eq]
      have hWk0 := eval_solveWronskian_eq_zero_of_two_points hMA 0 htop0 hu_ne hcross12
      exact hW4_ne_d ((hW4_ev hc _).trans hWk0)
  -- **CASE SPLIT ON `A0Low2Poly_raw = 0`!**
  by_cases hA0_z : A0Low2Poly_raw = 0
  · -- **CASE 2 (`A0Low2Poly_raw = 0`)**: `A(lower_2)` vanishes at `ε = 0`!
    -- Show `W₁(lower_2)` vanishes to order `< k₁` and its `k₁`-th coeff is `eval g Wlow2Poly / Dβ^{deg Ck1}`!
    have hW_low2_props (d : Fin 4 → K) :
        (∀ j < k₁, (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d) 2) W₁).num.coeff j = 0) ∧
        ((SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d) 2) W₁).num.coeff k₁ /
         (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d) 2) W₁).den.eval 0 =
         eval g (Wlow2PolyK2 P isStage2 Ck1) / (eval g (DβK2 P isStage2)) ^ Ck1.totalDegree) := by
      let sub16 : Fin 16 → SmoothRat K := fun i ↦
        if i.1 = 0 then SmoothRat.const (gX₀K2 g)
        else if i.1 = 1 then SmoothRat.const (gX₁K2 g)
        else if i.1 = 2 then SmoothRat.const (gX₂K2 g)
        else if h1 : i.1 < 7 then SmoothRat.const (gDvK2 isStage2 g ((2 : Fin 5).succAbove ⟨i.1 - 3, by omega⟩))
        else if h2 : i.1 < 10 then
          if isStage2 then SmoothRat.lin (gX₂K2 g) (gDeK2 g (lagW2Idx (w2ActVert 1 ⟨i.1 - 7, by omega⟩)))
          else SmoothRat.const (gDeK2 g (lagW2Idx (w2ActVert 1 ⟨i.1 - 7, by omega⟩)))
        else if h3 : i.1 < 13 then SmoothRat.const (gDeK2 g (lagW2Idx (w2OthVert 1 ⟨i.1 - 10, by omega⟩)))
        else
          let r : Fin 4 := (1 : Fin 4).succAbove ⟨i.1 - 13, by omega⟩
          SmoothRat.add (rootSR r) (SmoothRat.powX (kr r) (d r))
      let pW := evalLinPoly (aLK2 (K := K) isStage2 1) (bLK2 (K := K) isStage2 1) W₁
      let termSR (n : ℕ) : SmoothRat K := SmoothRat.mul (SmoothRat.powX n 1) (SmoothRat.evalMv sub16 (pW.coeff n))
      have hsum_exists (S : Finset ℕ) (hS : ∀ n ∈ S, k₁ ≤ n) :
          ∃ R : SmoothRat K,
            (∀ j' < k₁, R.num.coeff j' = 0) ∧
            (R.num.coeff k₁ / R.den.eval 0 = if k₁ ∈ S then eval (fun i ↦ (sub16 i).val0) Ck1 else 0) ∧
            (∀ ε : K, (∀ i, (sub16 i).den.eval ε ≠ 0) → R.den.eval ε ≠ 0 →
              R.evalAt ε = ∑ n ∈ S, ε ^ n * eval (fun i ↦ (sub16 i).evalAt ε) (pW.coeff n)) := by
        induction S using Finset.induction with
        | empty => exact ⟨SmoothRat.const 0, fun _ _ ↦ by simp [SmoothRat.const], by simp [SmoothRat.const], fun _ _ _ ↦ by simp [SmoothRat.evalAt_const]⟩
        | @insert n S hn ih =>
          obtain ⟨R₀, hR₀_lt, hR₀_k, hR₀_ev⟩ := ih fun m hm ↦ hS m (Finset.mem_insert_of_mem hm)
          have hkn : k₁ ≤ n := hS n (Finset.mem_insert_self n S)
          let T := termSR n; let R := SmoothRat.add T R₀
          have hT_lt : ∀ j'' < k₁, T.num.coeff j'' = 0 := fun j'' hj'' ↦ by
            dsimp only [T, termSR, SmoothRat.mul, SmoothRat.powX]
            rw [map_one, one_mul, mul_comm (Polynomial.X ^ n), Polynomial.coeff_mul_X_pow', if_neg (not_le.mpr (lt_of_lt_of_le hj'' hkn))]
          have hT_k : T.num.coeff k₁ / T.den.eval 0 = if n = k₁ then eval (fun i ↦ (sub16 i).val0) Ck1 else 0 := by
            dsimp only [T, termSR, SmoothRat.mul, SmoothRat.powX]
            rw [map_one, one_mul, mul_comm (Polynomial.X ^ n), Polynomial.coeff_mul_X_pow']
            by_cases hnk : n = k₁
            · subst hnk; simp only [le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_one, one_mul]
              exact SmoothRat.evalMv_val0 sub16 Ck1
            · simp [hnk, not_le.mpr (lt_of_le_of_ne hkn (Ne.symm hnk))]
          have hsum_k (r s : Polynomial K) (hr : ∀ j < k₁, r.coeff j = 0) : (r * s).coeff k₁ = r.coeff k₁ * s.eval 0 := by
            rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ (show (k₁, 0) ∈ Finset.antidiagonal k₁ by simp)]
            have hrest : ∑ x ∈ (Finset.antidiagonal k₁).erase (k₁, 0), r.coeff x.1 * s.coeff x.2 = 0 :=
              Finset.sum_eq_zero fun x hx ↦ by
                have hmem := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
                have hne := (Finset.mem_erase.mp hx).1
                rw [hr x.1 (by by_contra hge; exact hne (Prod.ext (by omega) (by omega))), zero_mul]
            rw [hrest, add_zero, Polynomial.coeff_zero_eq_eval_zero]
          refine ⟨R, fun j' hj' ↦ ?_, ?_, fun ε hsub_d hRd ↦ ?_⟩
          · dsimp only [R, SmoothRat.add]; rw [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
            have hs1 : ∑ x ∈ Finset.antidiagonal j', T.num.coeff x.1 * R₀.den.coeff x.2 = 0 :=
              Finset.sum_eq_zero fun x hx ↦ by rw [hT_lt x.1 (lt_of_le_of_lt (by have := Finset.mem_antidiagonal.mp hx; omega) hj'), zero_mul]
            have hs2 : ∑ x ∈ Finset.antidiagonal j', R₀.num.coeff x.1 * T.den.coeff x.2 = 0 :=
              Finset.sum_eq_zero fun x hx ↦ by rw [hR₀_lt x.1 (lt_of_le_of_lt (by have := Finset.mem_antidiagonal.mp hx; omega) hj'), zero_mul]
            rw [hs1, hs2, add_zero]
          · have hRk : R.num.coeff k₁ / R.den.eval 0 = T.num.coeff k₁ / T.den.eval 0 + R₀.num.coeff k₁ / R₀.den.eval 0 := by
              dsimp only [R, SmoothRat.add]; rw [Polynomial.coeff_add, hsum_k T.num R₀.den hT_lt, hsum_k R₀.num T.den hR₀_lt, Polynomial.eval_mul]
              have hTd0 := T.hden0; have hR0d0 := R₀.hden0; field_simp [hTd0, hR0d0]
            rw [hRk, hT_k, hR₀_k]; by_cases hnk : n = k₁; subst hnk; simp [hn]; simp [hnk, Finset.mem_insert, Ne.symm hnk]
          · dsimp only [R, SmoothRat.add] at hRd; rw [Polynomial.eval_mul] at hRd
            have hTd := left_ne_zero_of_mul hRd; have hR0d := right_ne_zero_of_mul hRd
            have hAdd : R.evalAt ε = T.evalAt ε + R₀.evalAt ε := by
              unfold R SmoothRat.add SmoothRat.evalAt; simp only [Polynomial.eval_add, Polynomial.eval_mul]; field_simp [hTd, hR0d]
            have hTev : T.evalAt ε = ε ^ n * eval (fun i ↦ (sub16 i).evalAt ε) (pW.coeff n) := by
              dsimp only [T, termSR]; unfold SmoothRat.mul SmoothRat.powX SmoothRat.evalAt
              simp only [Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_mul]
              rw [mul_div_assoc, ← SmoothRat.evalAt, SmoothRat.evalMv_evalAt sub16 (pW.coeff n) ε hsub_d]; rfl
            rw [Finset.sum_insert hn, hAdd, hTev, hR₀_ev ε hsub_d hR0d]
      obtain ⟨R, hR_lt, hR_k, hR_ev⟩ := hsum_exists pW.support fun n hn ↦ by
        by_contra hlt; push Not at hlt; exact (Polynomial.mem_support_iff.mp hn) (hW1_lt n hlt)
      let bad0 : Polynomial K := (∏ i : Fin 16, (sub16 i).den) * (∏ v : Vertex 4, (SmoothRat.lowerFaceSR (aCurve d) 2 v).den)
      have hbad0_ne : bad0 ≠ 0 := mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ (sub16 i).hden0 (by rw [h0, Polynomial.eval_zero]))
        (Finset.prod_ne_zero_iff.mpr fun v _ h0 ↦ (SmoothRat.lowerFaceSR (aCurve d) 2 v).hden0 (by rw [h0, Polynomial.eval_zero]))
      have hpoly0 : R.num * (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d) 2) W₁).den =
          (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d) 2) W₁).num * R.den := by
        refine smoothRat_poly_eq_of_cofinite bad0 hbad0_ne fun ε hb hRd _ ↦ ?_
        simp only [bad0, Polynomial.eval_mul, Polynomial.eval_prod] at hb
        have hsub_d : ∀ i, (sub16 i).den.eval ε ≠ 0 := fun i ↦ Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hb) i (Finset.mem_univ i)
        have hlow_d : ∀ v, (SmoothRat.lowerFaceSR (aCurve d) 2 v).den.eval ε ≠ 0 := fun v ↦ Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hb) v (Finset.mem_univ v)
        rw [hR_ev ε hsub_d hRd, SmoothRat.evalMv_evalAt _ _ ε hlow_d]
        have hsum_eq : ∑ n ∈ pW.support, ε ^ n * eval (fun i ↦ (sub16 i).evalAt ε) (pW.coeff n) =
            (pW.map (eval (fun i ↦ (sub16 i).evalAt ε))).eval ε := by
          rw [Polynomial.eval_eq_sum_range' (n := pW.natDegree + 1) (Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_self _))]
          rw [← Finset.sum_subset (fun n hn ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp n hn)))]
          · refine Finset.sum_congr rfl fun n _ ↦ by rw [Polynomial.coeff_map, mul_comm]
          · intro n _ hns; rw [Polynomial.coeff_map, Polynomial.notMem_support_iff.mp hns, map_zero, zero_mul]
        rw [hsum_eq, map_eval_evalLinPoly (aLK2 isStage2 1) (bLK2 isStage2 1) W₁ (fun i ↦ (sub16 i).evalAt ε)]
        have hden1 : (SmoothRat.evalMv (fun v ↦ SmoothRat.lin (eval (fun i ↦ (sub16 i).evalAt ε) (aLK2 isStage2 1 v))
            (eval (fun i ↦ (sub16 i).evalAt ε) (bLK2 isStage2 1 v))) W₁).den = 1 := by simp [SmoothRat.evalMv, SmoothRat.lin]
        have hlin_ev : (SmoothRat.evalMv (fun v ↦ SmoothRat.lin (eval (fun i ↦ (sub16 i).evalAt ε) (aLK2 isStage2 1 v))
            (eval (fun i ↦ (sub16 i).evalAt ε) (bLK2 isStage2 1 v))) W₁).num.eval ε =
            eval (fun v ↦ eval (fun i ↦ (sub16 i).evalAt ε) (aLK2 isStage2 1 v) + eval (fun i ↦ (sub16 i).evalAt ε) (bLK2 isStage2 1 v) * ε) W₁ := by
          have h1 := SmoothRat.evalMv_evalAt (fun v ↦ SmoothRat.lin (eval (fun i ↦ (sub16 i).evalAt ε) (aLK2 isStage2 1 v))
              (eval (fun i ↦ (sub16 i).evalAt ε) (bLK2 isStage2 1 v))) W₁ ε (fun _ ↦ by simp [SmoothRat.lin])
          rw [SmoothRat.evalAt, hden1, Polynomial.eval_one, div_one] at h1; simpa [SmoothRat.evalAt_lin] using h1
        rw [hlin_ev]
        have harg : (fun v ↦ eval (fun i ↦ (sub16 i).evalAt ε) (aLK2 isStage2 1 v) + eval (fun i ↦ (sub16 i).evalAt ε) (bLK2 isStage2 1 v) * ε) =
            Function.update (fun v ↦ (SmoothRat.lowerFaceSR (aCurve d) 2 v).evalAt ε) (lagW3 1) 0 := by
          funext v; by_cases hv0 : Cube.weight v = 0
          · have hneL : v ≠ lagW3 1 := fun hL' ↦ by rw [hL', weight_lagW3_eq] at hv0; omega
            rw [Function.update_of_ne hneL]
            have hlt : Cube.weight (Fin.insertNth (2 : Fin 5) false v) < 4 := by rw [weight_insertNth_false_eq]; omega
            simp [aLK2, bLK2, hv0, SmoothRat.lowerFaceSR, hlt, weight_insertNth_false_eq, aCurve, sub16, SmoothRat.evalAt_const]
          · by_cases hv1 : Cube.weight v = 1
            · have hneL : v ≠ lagW3 1 := fun hL' ↦ by rw [hL', weight_lagW3_eq] at hv1; omega
              rw [Function.update_of_ne hneL]
              have hlt : Cube.weight (Fin.insertNth (2 : Fin 5) false v) < 4 := by rw [weight_insertNth_false_eq]; omega
              have hw1_id : w1Idx5 ⟨Fin.insertNth (2 : Fin 5) false v, hlt⟩ = (2 : Fin 5).succAbove (lagW1Idx v) := by
                clear * - hlt hv1; revert v hlt hv1; decide
              simp only [aLK2, bLK2, hv0, hv1, ↓reduceIte, SmoothRat.lowerFaceSR, hlt, ↓reduceDIte, weight_insertNth_false_eq, aCurve, hw1_id, SmoothRat.evalAt_lin]
              cases isStage2
              · simp [sub16, SmoothRat.evalAt_const, SmoothRat.evalAt_lin, gDvK2]
              · have hc : 3 + (lagW1Idx v).1 ≠ 0 ∧ 3 + (lagW1Idx v).1 ≠ 1 ∧ 3 + (lagW1Idx v).1 ≠ 2 ∧ 3 + (lagW1Idx v).1 < 7 := by omega
                simp [sub16, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, SmoothRat.evalAt_const, SmoothRat.evalAt_lin,
                  show (⟨3 + (lagW1Idx v).1 - 3, by omega⟩ : Fin 4) = lagW1Idx v from Fin.ext (by dsimp; omega)]
            · by_cases hv2 : Cube.weight v = 2
              · have hneL : v ≠ lagW3 1 := fun hL' ↦ by rw [hL', weight_lagW3_eq] at hv2; omega
                rw [Function.update_of_ne hneL]
                have hlt : Cube.weight (Fin.insertNth (2 : Fin 5) false v) < 4 := by rw [weight_insertNth_false_eq]; omega
                have hb2 : Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) false v 2 = false := Fin.insertNth_apply_same (α := fun _ ↦ Bool) 2 false v
                have hrem : Fin.removeNth (α := fun _ ↦ Bool) 2 (Fin.insertNth (2 : Fin 5) false v) = v := Fin.removeNth_insertNth (α := fun _ ↦ Bool) 2 false v
                simp only [aLK2, bLK2, hv0, hv1, hv2, ↓reduceIte, SmoothRat.lowerFaceSR, hlt, ↓reduceDIte, weight_insertNth_false_eq, aCurve, hb2, Bool.false_eq_true, hrem, SmoothRat.evalAt_lin]
                by_cases hv1b : v 1 = true
                · have hv2eq : w2ActVert 1 (w2ActIdx 1 v) = v := by clear * - hv2 hv1b; revert v hv2 hv1b; decide
                  have hc : 7 + (w2ActIdx 1 v).1 ≠ 0 ∧ 7 + (w2ActIdx 1 v).1 ≠ 1 ∧ 7 + (w2ActIdx 1 v).1 ≠ 2 ∧ ¬ 7 + (w2ActIdx 1 v).1 < 7 ∧ 7 + (w2ActIdx 1 v).1 < 10 := by omega
                  cases isStage2 <;>
                    simp [hv1b, sub16, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
                      show (⟨7 + (w2ActIdx 1 v).1 - 7, by omega⟩ : Fin 3) = w2ActIdx 1 v from Fin.ext (by dsimp; omega), hv2eq, SmoothRat.evalAt_const, SmoothRat.evalAt_lin]
                · have hv2eq : w2OthVert 1 (w2OthIdx 1 v) = v := by clear * - hv2 hv1b; revert v hv2 hv1b; decide
                  have hc : 10 + (w2OthIdx 1 v).1 ≠ 0 ∧ 10 + (w2OthIdx 1 v).1 ≠ 1 ∧ 10 + (w2OthIdx 1 v).1 ≠ 2 ∧ ¬ 10 + (w2OthIdx 1 v).1 < 7 ∧ ¬ 10 + (w2OthIdx 1 v).1 < 10 ∧ 10 + (w2OthIdx 1 v).1 < 13 := by omega
                  simp [hv1b, sub16, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2,
                    show (⟨10 + (w2OthIdx 1 v).1 - 10, by omega⟩ : Fin 3) = w2OthIdx 1 v from Fin.ext (by dsimp; omega), hv2eq, SmoothRat.evalAt_const, SmoothRat.evalAt_lin]
              · by_cases hv3 : Cube.weight v = 3
                · by_cases hm1 : lagW3Idx v = 1
                  · have hv_eq : v = lagW3 1 := by rw [← lagW3_lagW3Idx hv3, hm1]
                    subst hv_eq; simp [aLK2, bLK2, weight_lagW3_eq 1, lagW3Idx_lagW3]
                  · have hneL : v ≠ lagW3 1 := fun hL' ↦ hm1 (by rw [hL', lagW3Idx_lagW3])
                    rw [Function.update_of_ne hneL]
                    have hlt : Cube.weight (Fin.insertNth (2 : Fin 5) false v) < 4 := by rw [weight_insertNth_false_eq]; omega
                    have hb2 : Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) false v 2 = false := Fin.insertNth_apply_same (α := fun _ ↦ Bool) 2 false v
                    have hidx : u2Idx5 ⟨Fin.insertNth (2 : Fin 5) false v, hlt⟩ = lagW3Idx v := by unfold u2Idx5; rw [Fin.removeNth_insertNth]
                    have hsucc : (1 : Fin 4).succAbove (w3OthIdx 1 v) = lagW3Idx v := by clear * - hv3 hm1; revert v hv3 hm1; decide
                    have hc : 13 + (w3OthIdx 1 v).1 ≠ 0 ∧ 13 + (w3OthIdx 1 v).1 ≠ 1 ∧ 13 + (w3OthIdx 1 v).1 ≠ 2 ∧ ¬ 13 + (w3OthIdx 1 v).1 < 7 ∧ ¬ 13 + (w3OthIdx 1 v).1 < 10 ∧ ¬ 13 + (w3OthIdx 1 v).1 < 13 := by omega
                    simp only [aLK2, bLK2, hv0, hv1, hv2, hv3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, show (3 : ℕ) < 4 by omega,
                      hm1, ↓reduceIte, map_zero, zero_mul, add_zero, eval_X, SmoothRat.lowerFaceSR, hlt, ↓reduceDIte, weight_insertNth_false_eq, aCurve, hb2, Bool.false_eq_true, hidx, sub16, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2,
                      show (⟨13 + (w3OthIdx 1 v).1 - 13, by omega⟩ : Fin 3) = w3OthIdx 1 v from Fin.ext (by dsimp; omega), hsucc]
                · have hle := Cube.CountingCompletion.weight_le v; have h4v : Cube.weight v = 4 := by omega
                  have hT : v = top4V := (weight_eq_four_iff v).mp h4v; subst hT
                  have hlt : ¬ Cube.weight (Fin.insertNth (2 : Fin 5) false top4V) < 4 := by decide
                  simp [aLK2, bLK2, hv0, hv1, hv2, hv3, SmoothRat.lowerFaceSR, hlt, SmoothRat.evalAt_const, Function.update_of_ne (lagW3_ne_top4V 1).symm]
        rw [harg, eval_update_solveWronskian_self hMA (lagW3 1)]
      refine ⟨smoothRat_coeff_eq_zero_of_poly_eq hpoly0 hR_lt, ?_⟩
      rw [← smoothRat_coeff_k_div_eq_of_poly_eq hpoly0 hR_lt, hR_k, if_pos (Polynomial.mem_support_iff.mpr hW1_k)]
      dsimp only [Wlow2PolyK2]; rw [clearEvalMv_eval _ _ _ _ hDβ_g, mul_div_cancel_left₀ _ (pow_ne_zero _ hDβ_g)]
      congr 2; funext i; dsimp only [sub16, sub16Low2K2]
      by_cases h0' : i.1 = 0
      · simp only [h0', ↓reduceIte, SmoothRat.val0_const, map_mul, eval_X, gX₀K2]; field_simp [hDβ_g]
      · by_cases h1' : i.1 = 1
        · simp [h1', SmoothRat.val0_const, gX₁K2, hDβ_g]
        · by_cases h2' : i.1 = 2
          · simp [h2', SmoothRat.val0_const, gX₂K2, hDβ_g]
          · by_cases h3' : i.1 < 7
            · cases isStage2 <;> simp [h0', h1', h2', h3', SmoothRat.val0_const, gDvK2, hDβ_g]
            · by_cases h4' : i.1 < 10
              · cases isStage2 <;> simp [h0', h1', h2', h3', h4', SmoothRat.val0_const, SmoothRat.val0_lin, gX₂K2, gDeK2, hDβ_g]
              · by_cases h5' : i.1 < 13
                · simp [h0', h1', h2', h3', h4', h5', SmoothRat.val0_const, gDeK2, hDβ_g]
                · simp only [h0', h1', h2', h3', h4', h5', ↓reduceIte, ↓reduceDIte]
                  set r : Fin 4 := (1 : Fin 4).succAbove ⟨i.1 - 13, by omega⟩
                  have hadd0 : (SmoothRat.add (rootSR r) (SmoothRat.powX (kr r) (d r))).val0 = (rootSR r).val0 := by
                    unfold SmoothRat.add SmoothRat.powX SmoothRat.val0; simp [zero_pow (by have := hkr_pos r; omega : kr r ≠ 0), (rootSR r).hden0]
                  rw [hadd0, hroot_val0 r]; dsimp only [tNumK2, DβK2]; simp only [map_mul, map_neg, map_prod]
                  rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval g (βPolyK2 P isStage2 s)) (Finset.mem_univ r)]
                  have hpr : (∏ s ∈ Finset.univ.erase r, eval g (βPolyK2 P isStage2 s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ_g s
                  field_simp [hβ_g r, hpr]
    -- Show `A(lower_2)` at order `< k₁` is independent of `d`, and at order `k₁` equals `A2_k + β1_l2 * (d 1 - δ * d 2)`!
    let dZero : Fin 4 → K := fun _ ↦ 0
    let A2_ref := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve dZero) 2) A
    let δ : K := if k₁ = k₂ then 1 else 0
    set t_g : Fin 4 → K := fun r ↦ -eval g (αPolyK2 P isStage2 r) / eval g (βPolyK2 P isStage2 r)
    have ht12_eq : t_g 1 = t_g 2 := by
      have hA0_ev := congrArg (eval g) hA0_z
      rw [map_zero] at hA0_ev; dsimp only [A0Low2Poly_raw, A0Low2PolyRawK2] at hA0_ev
      rw [clearEvalMv_eval _ _ _ _ hDβ_g] at hA0_ev
      have harg : (fun v ↦ eval g (if Cube.weight v = 0 then X 0 * DβK2 P isStage2 else if Cube.weight v = 1 then X 1 * DβK2 P isStage2
          else if Cube.weight v = 2 then X 2 * DβK2 P isStage2 else if Cube.weight v = 3 then tNumK2 P isStage2 (lagW3Idx v) else 0) / eval g (DβK2 P isStage2)) =
          topProfile (g 0) (g 1) (g 2) t_g 0 := by
        funext v; unfold topProfile; split_ifs with h0' h1' h2' h3'
        · simp only [map_mul, eval_X]; field_simp [hDβ_g]
        · simp only [map_mul, eval_X]; field_simp [hDβ_g]
        · simp only [map_mul, eval_X]; field_simp [hDβ_g]
        · set r := lagW3Idx v; dsimp only [tNumK2, DβK2, t_g]; simp only [map_mul, map_neg, map_prod]
          rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval g (βPolyK2 P isStage2 s)) (Finset.mem_univ r)]
          have hpr : (∏ s ∈ Finset.univ.erase r, eval g (βPolyK2 P isStage2 s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ_g s
          field_simp [hβ_g r, hpr]
        · simp
      rw [harg, ← eval_topA] at hA0_ev
      have h0' := (mul_eq_zero.mp hA0_ev).resolve_left (pow_ne_zero _ hDβ_g)
      obtain ⟨HA_g, _, hHAg1, _, _, _, htopA_g, _⟩ := hfact12 (g 0) (g 1) (g 2)
      rw [htopA_g, map_mul, map_sub, eval_X, eval_X] at h0'
      have hHA_ne : eval t_g HA_g ≠ 0 := by
        have h1 := k2_β1Low2_ev P isStage2 g hβ_g; intro h0''
        apply hβ1l2_g; rw [h1, ← eval_pderiv_topA_k2 hMA]
        have hd1 : pderiv (1 : Fin 4) (topA P (g 0) (g 1) (g 2)) = HA_g := by
          rw [htopA_g, Derivation.leibniz, pderiv_eq_zero_of_deg0' hHAg1, smul_zero, zero_add]; simp [pderiv_X]
        rw [hd1, h0'', mul_zero]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0').resolve_right hHA_ne)
    -- Step-by-step multiaffine expansion on `lower_2` (updating 4 vertices `lagW3 0, 1, 2, 3` by `d r * ε^{kr r}`)!
    have hlow2_step (d' : Fin 4 → K) :
        (∀ m ≤ k₁, (∀ j < m, A2_ref.num.coeff j = 0) →
          (∀ j < m, (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) A).num.coeff j = 0) ∧
          (m < k₁ → (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) A).num.coeff m /
            (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) A).den.eval 0 = A2_ref.num.coeff m / A2_ref.den.eval 0)) ∧
        ((∀ j < k₁, A2_ref.num.coeff j = 0) →
          (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) A).num.coeff k₁ /
            (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) A).den.eval 0 =
          A2_ref.num.coeff k₁ / A2_ref.den.eval 0 +
            eval (topProfile (g 0) (g 1) (g 2) t_g 0) (pderiv (lagW3 1) A) * (d' 1 - δ * d' 2)) := by
      let f0 := SmoothRat.lowerFaceSR (aCurve dZero) 2
      let f1 := Function.update f0 (lagW3 0) (SmoothRat.add (f0 (lagW3 0)) (SmoothRat.powX (kr 0) (d' 0)))
      let f2 := Function.update f1 (lagW3 1) (SmoothRat.add (f1 (lagW3 1)) (SmoothRat.powX (kr 1) (d' 1)))
      let f3 := Function.update f2 (lagW3 2) (SmoothRat.add (f2 (lagW3 2)) (SmoothRat.powX (kr 2) (d' 2)))
      let f4 := Function.update f3 (lagW3 3) (SmoothRat.add (f3 (lagW3 3)) (SmoothRat.powX (kr 3) (d' 3)))
      have hf4_eq : f4 = SmoothRat.lowerFaceSR (aCurve d') 2 := by
        funext v; by_cases hv : Cube.weight (Fin.insertNth (2 : Fin 5) false v) < 4
        · by_cases h3 : Cube.weight v = 3
          · have hb2 : Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) false v 2 = false := Fin.insertNth_apply_same (α := fun _ ↦ Bool) 2 false v
            have hidx : u2Idx5 ⟨Fin.insertNth (2 : Fin 5) false v, hv⟩ = lagW3Idx v := by unfold u2Idx5; rw [Fin.removeNth_insertNth]
            have hadd0 (r : Fin 4) : SmoothRat.add (rootSR r) (SmoothRat.powX (kr r) 0) = rootSR r := by
              cases hsr : rootSR r; simp [SmoothRat.add, SmoothRat.powX]
            rcases fin4_cases_k2 (lagW3Idx v) with hr | hr | hr | hr
            · have hv0 : v = lagW3 0 := by rw [← lagW3_lagW3Idx h3, hr]
              subst hv0; simp only [f4, f3, f2, f1, f0, Function.update_of_ne (by decide : lagW3 (0 : Fin 4) ≠ lagW3 3),
                Function.update_of_ne (by decide : lagW3 (0 : Fin 4) ≠ lagW3 2), Function.update_of_ne (by decide : lagW3 (0 : Fin 4) ≠ lagW3 1),
                Function.update_self, SmoothRat.lowerFaceSR, hv, ↓reduceDIte, aCurve, weight_insertNth_false_eq, h3, hb2, hidx, hr, dZero, hadd0]
              simp
            · have hv1 : v = lagW3 1 := by rw [← lagW3_lagW3Idx h3, hr]
              subst hv1; simp only [f4, f3, f2, f1, f0, Function.update_of_ne (by decide : lagW3 (1 : Fin 4) ≠ lagW3 3),
                Function.update_of_ne (by decide : lagW3 (1 : Fin 4) ≠ lagW3 2), Function.update_self,
                Function.update_of_ne (by decide : lagW3 (1 : Fin 4) ≠ lagW3 0), SmoothRat.lowerFaceSR, hv, ↓reduceDIte, aCurve, weight_insertNth_false_eq, h3, hb2, hidx, hr, dZero, hadd0]
              simp
            · have hv2 : v = lagW3 2 := by rw [← lagW3_lagW3Idx h3, hr]
              subst hv2; simp only [f4, f3, f2, f1, f0, Function.update_of_ne (by decide : lagW3 (2 : Fin 4) ≠ lagW3 3),
                Function.update_self, Function.update_of_ne (by decide : lagW3 (2 : Fin 4) ≠ lagW3 1),
                Function.update_of_ne (by decide : lagW3 (2 : Fin 4) ≠ lagW3 0), SmoothRat.lowerFaceSR, hv, ↓reduceDIte, aCurve, weight_insertNth_false_eq, h3, hb2, hidx, hr, dZero, hadd0]
              simp
            · have hv3 : v = lagW3 3 := by rw [← lagW3_lagW3Idx h3, hr]
              subst hv3; simp only [f4, f3, f2, f1, f0, Function.update_self, Function.update_of_ne (by decide : lagW3 (3 : Fin 4) ≠ lagW3 2),
                Function.update_of_ne (by decide : lagW3 (3 : Fin 4) ≠ lagW3 1), Function.update_of_ne (by decide : lagW3 (3 : Fin 4) ≠ lagW3 0),
                SmoothRat.lowerFaceSR, hv, ↓reduceDIte, aCurve, weight_insertNth_false_eq, h3, hb2, hidx, hr, dZero, hadd0]
              simp
          · have hne (r : Fin 4) : v ≠ lagW3 r := fun hc ↦ h3 (by rw [hc, weight_lagW3_eq])
            simp only [f4, f3, f2, f1, f0, Function.update_of_ne (hne _), SmoothRat.lowerFaceSR, hv, ↓reduceDIte, aCurve, weight_insertNth_false_eq]
            by_cases h0' : Cube.weight v = 0
            · simp [h0']
            · by_cases h1' : Cube.weight v = 1
              · simp [h0', h1']
              · by_cases h2' : Cube.weight v = 2
                · simp [h0', h1', h2']
                · have hle := Cube.CountingCompletion.weight_le v; have := weight_insertNth_false_eq 2 v; omega
        · have hne (r : Fin 4) : v ≠ lagW3 r := fun hc ↦ hv (by rw [hc, weight_insertNth_false_eq, weight_lagW3_eq]; omega)
          simp only [f4, f3, f2, f1, f0, Function.update_of_ne (hne _), SmoothRat.lowerFaceSR, hv, ↓reduceDIte]
      have hval0_f (f' : Vertex 4 → SmoothRat K) (r : Fin 4) (c : K) :
          (fun v ↦ (Function.update f' (lagW3 r) (SmoothRat.add (f' (lagW3 r)) (SmoothRat.powX (kr r) c)) v).val0) =
            (fun v ↦ (f' v).val0) := by
        funext v; by_cases hv : v = lagW3 r
        · subst hv; rw [Function.update_self]; unfold SmoothRat.add SmoothRat.powX SmoothRat.val0
          simp [zero_pow (by have := hkr_pos r; omega : kr r ≠ 0), (f' _).hden0]
        · rw [Function.update_of_ne hv]
      have hv0_0 : (fun v ↦ (f0 v).val0) = topProfile (g 0) (g 1) (g 2) t_g 0 := hlow2_val0 dZero
      have hv0_1 : (fun v ↦ (f1 v).val0) = topProfile (g 0) (g 1) (g 2) t_g 0 := (hval0_f f0 0 (d' 0)).trans hv0_0
      have hv0_2 : (fun v ↦ (f2 v).val0) = topProfile (g 0) (g 1) (g 2) t_g 0 := (hval0_f f1 1 (d' 1)).trans hv0_1
      have hv0_3 : (fun v ↦ (f3 v).val0) = topProfile (g 0) (g 1) (g 2) t_g 0 := (hval0_f f2 2 (d' 2)).trans hv0_2
      have hpd_tg : eval (topProfile (g 0) (g 1) (g 2) t_g 0) (pderiv (lagW3 0) A) = 0 ∧
          eval (topProfile (g 0) (g 1) (g 2) t_g 0) (pderiv (lagW3 2) A) = -eval (topProfile (g 0) (g 1) (g 2) t_g 0) (pderiv (lagW3 1) A) ∧
          eval (topProfile (g 0) (g 1) (g 2) t_g 0) (pderiv (lagW3 3) A) = 0 := by
        obtain ⟨HA_g, _, hHAg1, hHAg2, _, _, htopA_g, _⟩ := hfact12 (g 0) (g 1) (g 2)
        rw [← eval_pderiv_topA_k2 hMA, ← eval_pderiv_topA_k2 hMA, ← eval_pderiv_topA_k2 hMA, ← eval_pderiv_topA_k2 hMA, htopA_g]
        have hd0 : pderiv (0 : Fin 4) ((X 1 - X 2) * HA_g) = (X 1 - X 2) * pderiv 0 HA_g := by
          rw [Derivation.leibniz, map_sub, pderiv_X, pderiv_X]; simp [smul_eq_mul]
        have hd1 : pderiv (1 : Fin 4) ((X 1 - X 2) * HA_g) = HA_g := by
          rw [Derivation.leibniz, pderiv_eq_zero_of_deg0' hHAg1, smul_zero, zero_add]; simp [pderiv_X]
        have hd2 : pderiv (2 : Fin 4) ((X 1 - X 2) * HA_g) = -HA_g := by
          rw [Derivation.leibniz, pderiv_eq_zero_of_deg0' hHAg2, smul_zero, zero_add]; simp [pderiv_X]
        have hd3 : pderiv (3 : Fin 4) ((X 1 - X 2) * HA_g) = (X 1 - X 2) * pderiv 3 HA_g := by
          rw [Derivation.leibniz, map_sub, pderiv_X, pderiv_X]; simp [smul_eq_mul]
        rw [hd0, hd1, hd2, hd3]; simp [ht12_eq]
      have hstep (f' : Vertex 4 → SmoothRat K) (r : Fin 4) (c : K) (m : ℕ) (hm : m ≤ k₁)
          (h0f : ∀ j < m, (SmoothRat.evalMv f' A).num.coeff j = 0) :
          (∀ j < m, (SmoothRat.evalMv (Function.update f' (lagW3 r) (SmoothRat.add (f' (lagW3 r)) (SmoothRat.powX (kr r) c))) A).num.coeff j = 0) ∧
          (SmoothRat.evalMv (Function.update f' (lagW3 r) (SmoothRat.add (f' (lagW3 r)) (SmoothRat.powX (kr r) c))) A).num.coeff m /
            (SmoothRat.evalMv (Function.update f' (lagW3 r) (SmoothRat.add (f' (lagW3 r)) (SmoothRat.powX (kr r) c))) A).den.eval 0 =
          (SmoothRat.evalMv f' A).num.coeff m / (SmoothRat.evalMv f' A).den.eval 0 +
            if m = kr r then c * eval (fun v ↦ (f' v).val0) (pderiv (lagW3 r) A) else 0 := by
        have hm_le : m ≤ kr r := hm.trans (by dsimp only [kr]; split_ifs <;> omega)
        have hup := evalMv_update_powX_props (isMultiAffine_pderiv_top4V hMA (lagW3 r)) f' (kr r) c
        refine ⟨(hup.1 m hm_le h0f).1, ?_⟩
        by_cases hmk : m = kr r
        · subst hmk; rw [if_pos rfl, ← SmoothRat.evalMv_val0]; exact hup.2 h0f
        · rw [if_neg hmk, add_zero]; exact (hup.1 m hm_le h0f).2 (lt_of_le_of_ne hm_le hmk)
      constructor
      · intro m hm hA0
        have s1 := hstep f0 0 (d' 0) m hm hA0
        have s2 := hstep f1 1 (d' 1) m hm s1.1
        have s3 := hstep f2 2 (d' 2) m hm s2.1
        have s4 := hstep f3 3 (d' 3) m hm s3.1
        have hf4' : Function.update f3 (lagW3 3) (SmoothRat.add (f3 (lagW3 3)) (SmoothRat.powX (kr 3) (d' 3))) = SmoothRat.lowerFaceSR (aCurve d') 2 := hf4_eq
        rw [hf4'] at s4
        refine ⟨s4.1, fun hlt ↦ ?_⟩
        have hneq (r : Fin 4) : m ≠ kr r := by dsimp only [kr]; split_ifs <;> omega
        rw [s4.2, if_neg (hneq 3), add_zero, s3.2, if_neg (hneq 2), add_zero, s2.2, if_neg (hneq 1), add_zero, s1.2, if_neg (hneq 0), add_zero]
      · intro hA0
        have s1 := hstep f0 0 (d' 0) k₁ le_rfl hA0
        have s2 := hstep f1 1 (d' 1) k₁ le_rfl s1.1
        have s3 := hstep f2 2 (d' 2) k₁ le_rfl s2.1
        have s4 := hstep f3 3 (d' 3) k₁ le_rfl s3.1
        have hf4' : Function.update f3 (lagW3 3) (SmoothRat.add (f3 (lagW3 3)) (SmoothRat.powX (kr 3) (d' 3))) = SmoothRat.lowerFaceSR (aCurve d') 2 := hf4_eq
        rw [hf4'] at s4
        rw [s4.2, s3.2, s2.2, s1.2, hv0_0, hv0_1, hv0_2, hv0_3, hpd_tg.1, hpd_tg.2.1, hpd_tg.2.2]
        have hkr0 : kr 0 = k₁ := by simp [kr]
        have hkr1 : kr 1 = k₁ := by simp [kr]
        have hkr2 : kr 2 = k₂ := by simp [kr]
        have hkr3 : kr 3 = k₂ := by simp [kr]
        rw [hkr0, hkr1, hkr2, hkr3]; simp only [↓reduceIte, mul_zero, add_zero]
        dsimp only [δ]; split_ifs <;> ring
    -- Split on whether `A2_ref` has a nonzero coefficient `< k₁` (`m₂ < k₁`, constant `z_2`) vs `m₂ = k₁`!
    by_cases hlt_ex : ∃ j < k₁, A2_ref.num.coeff j ≠ 0
    · -- **`m₂ < k₁`**: `z_2` is CONSTANT in `d`!
      set m₂ := Nat.find hlt_ex
      have hm₂_lt : m₂ < k₁ := (Nat.find_spec hlt_ex).1
      have hm₂_ne : A2_ref.num.coeff m₂ ≠ 0 := (Nat.find_spec hlt_ex).2
      have hm₂_min : ∀ j < m₂, A2_ref.num.coeff j = 0 := fun j hj ↦ by
        by_contra hne; exact Nat.find_min hlt_ex hj ⟨lt_trans hj hm₂_lt, hne⟩
      have hB2_ref_lt : ∀ j < m₂, (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve dZero) 2) P).num.coeff j = 0 :=
        lower0_B_lt_of_W_order hMA 1 (SmoothRat.lowerFaceSR (aCurve dZero) 2)
          (by unfold SmoothRat.lowerFaceSR; rw [dif_neg (by decide)]) hm₂_lt.le (hβ1_low2_ne dZero) (hW_low2_props dZero).1 hm₂_min
      set z2_val := (SmoothRat.solveOrderK m₂ A2_ref (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve dZero) 2) P) hm₂_min hB2_ref_lt hm₂_ne).val0
      have hprod_ne : W4 * Aup4 z2_val * (∏ r : Fin 4, (X r - C (bMob r))) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hW4_ne (hAup4_ne z2_val)) (Finset.prod_ne_zero_iff.mpr fun r _ ↦ mv_X_sub_C_ne_zero_k2 r (bMob r))
      obtain ⟨z_t, hz_t⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
      simp only [map_mul, map_prod, map_sub, eval_X, eval_C] at hz_t
      have hW4_z := left_ne_zero_of_mul (left_ne_zero_of_mul hz_t)
      have hAup_z := right_ne_zero_of_mul (left_ne_zero_of_mul hz_t)
      have hzb_ne (r : Fin 4) : z_t r - bMob r ≠ 0 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz_t) r (Finset.mem_univ r)
      let d_base : Fin 4 → K := fun r ↦ cMob r / (z_t r - bMob r)
      have hd_base_ne (r : Fin 4) : d_base r ≠ 0 := div_ne_zero (hcMob_ne r) (hzb_ne r)
      have hzd_eq : (fun r ↦ cMob r / d_base r + bMob r) = z_t := funext fun r ↦ by dsimp only [d_base]; field_simp [hcMob_ne r, hzb_ne r]; ring
      exact hfinish d_base (fun j _ ↦ hd_base_ne j) z2_val m₂ hm₂_lt.le (by rwa [hzd_eq]) (by rwa [hzd_eq]) fun d0 _ ↦ by
        let d' := Function.update d_base 0 d0
        have hst := (hlow2_step d').1 m₂ hm₂_lt.le hm₂_min
        have hA_eq := hst.2 hm₂_lt
        have hAm : (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) A).num.coeff m₂ ≠ 0 := fun h0 ↦
          hm₂_ne (by rw [h0, zero_div] at hA_eq; exact (div_eq_zero_iff.mp hA_eq.symm).resolve_right A2_ref.hden0)
        have hB_lt := lower0_B_lt_of_W_order hMA 1 (SmoothRat.lowerFaceSR (aCurve d') 2)
          (by unfold SmoothRat.lowerFaceSR; rw [dif_neg (by decide)]) hm₂_lt.le (hβ1_low2_ne d') (hW_low2_props d').1 hst.1
        have hBm_rel : (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) (pderiv (lagW3 1) A)).val0 *
            ((SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) P).num.coeff m₂ /
              (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) P).den.eval 0) =
            (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) (pderiv (lagW3 1) P)).val0 *
              ((SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) A).num.coeff m₂ /
                (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) A).den.eval 0) := by
          have hk := lower0_k_coeff_of_W_order hMA 1 (SmoothRat.lowerFaceSR (aCurve d') 2)
            (by unfold SmoothRat.lowerFaceSR; rw [dif_neg (by decide)]) m₂
            (fun j hj ↦ (hW_low2_props d').1 j (lt_trans hj hm₂_lt)) hst.1 hB_lt
          dsimp only at hk; rw [(hW_low2_props d').1 m₂ hm₂_lt, zero_div, add_zero] at hk; exact hk
        have hBm_ref : (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve dZero) 2) (pderiv (lagW3 1) A)).val0 *
            ((SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve dZero) 2) P).num.coeff m₂ /
              (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve dZero) 2) P).den.eval 0) =
            (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve dZero) 2) (pderiv (lagW3 1) P)).val0 *
              (A2_ref.num.coeff m₂ / A2_ref.den.eval 0) := by
          have hk := lower0_k_coeff_of_W_order hMA 1 (SmoothRat.lowerFaceSR (aCurve dZero) 2)
            (by unfold SmoothRat.lowerFaceSR; rw [dif_neg (by decide)]) m₂
            (fun j hj ↦ (hW_low2_props dZero).1 j (lt_trans hj hm₂_lt)) hm₂_min hB2_ref_lt
          dsimp only at hk; rw [(hW_low2_props dZero).1 m₂ hm₂_lt, zero_div, add_zero] at hk; exact hk
        refine ⟨hst.1, hB_lt, hAm, ?_⟩
        dsimp only [z2_val]; rw [SmoothRat.solveOrderK_val0, SmoothRat.solveOrderK_val0]
        have hv1 : (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) (pderiv (lagW3 1) A)).val0 =
            (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve dZero) 2) (pderiv (lagW3 1) A)).val0 := by
          rw [SmoothRat.evalMv_val0, SmoothRat.evalMv_val0, hlow2_val0 d', hlow2_val0 dZero]
        have hv2 : (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) (pderiv (lagW3 1) P)).val0 =
            (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve dZero) 2) (pderiv (lagW3 1) P)).val0 := by
          rw [SmoothRat.evalMv_val0, SmoothRat.evalMv_val0, hlow2_val0 d', hlow2_val0 dZero]
        have hβne : (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve dZero) 2) (pderiv (lagW3 1) A)).val0 ≠ 0 :=
          div_ne_zero (hβ1_low2_ne dZero) (SmoothRat.evalMv _ _).hden0
        have hAdiv_ne : A2_ref.num.coeff m₂ / A2_ref.den.eval 0 ≠ 0 := div_ne_zero hm₂_ne A2_ref.hden0
        rw [hA_eq, hv1, hv2] at hBm_rel; rw [hA_eq]
        have hB_eq : (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) P).num.coeff m₂ /
            (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) P).den.eval 0 =
            (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve dZero) 2) P).num.coeff m₂ /
            (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve dZero) 2) P).den.eval 0 := by
          apply mul_left_cancel₀ hβne; linear_combination hBm_rel - hBm_ref
        rw [hB_eq]
    · -- **`m₂ = k₁`**: `z_2(d) = z2_star + C_W / (A2_k + β1_l2 * (d 1 - δ * d 2))`!
      push Not at hlt_ex
      set A2_k := A2_ref.num.coeff k₁ / A2_ref.den.eval 0
      set β1_l2 := eval (topProfile (g 0) (g 1) (g 2) t_g 0) (pderiv (lagW3 1) A)
      set dB1_l2 := eval (topProfile (g 0) (g 1) (g 2) t_g 0) (pderiv (lagW3 1) P)
      set W_k_l2 := eval g (Wlow2PolyK2 P isStage2 Ck1) / (eval g (DβK2 P isStage2)) ^ Ck1.totalDegree
      have hβ1_l2_ne : β1_l2 ≠ 0 := by
        have hv0 := SmoothRat.evalMv_val0 (SmoothRat.lowerFaceSR (aCurve dZero) 2) (pderiv (lagW3 1) A)
        rw [hlow2_val0 dZero] at hv0; dsimp only [β1_l2]; rw [← hv0]; exact div_ne_zero (hβ1_low2_ne dZero) (SmoothRat.evalMv _ _).hden0
      set z2_star := -dB1_l2 / β1_l2
      set C_W := -W_k_l2 / β1_l2
      have hz2_k_formula (d' : Fin 4 → K) (hAk_ne : A2_k + β1_l2 * (d' 1 - δ * d' 2) ≠ 0) :
          let A2 := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) A
          let B2 := SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) P
          ∃ (hA_lt : ∀ j < k₁, A2.num.coeff j = 0) (hB_lt : ∀ j < k₁, B2.num.coeff j = 0) (hAm : A2.num.coeff k₁ ≠ 0),
            (SmoothRat.solveOrderK k₁ A2 B2 hA_lt hB_lt hAm).val0 = z2_star + C_W / (A2_k + β1_l2 * (d' 1 - δ * d' 2)) := by
        intro A2 B2
        have hst := hlow2_step d'
        have hA_lt := (hst.1 k₁ le_rfl hlt_ex).1
        have hA_k : A2.num.coeff k₁ / A2.den.eval 0 = A2_k + β1_l2 * (d' 1 - δ * d' 2) := hst.2 hlt_ex
        have hAm : A2.num.coeff k₁ ≠ 0 := fun h0 ↦ hAk_ne (by rw [← hA_k, h0, zero_div])
        have hB_lt := lower0_B_lt_of_W_order hMA 1 (SmoothRat.lowerFaceSR (aCurve d') 2)
          (by unfold SmoothRat.lowerFaceSR; rw [dif_neg (by decide)]) le_rfl (hβ1_low2_ne d') (hW_low2_props d').1 hA_lt
        have hk_id := lower0_k_coeff_of_W_order hMA 1 (SmoothRat.lowerFaceSR (aCurve d') 2)
          (by unfold SmoothRat.lowerFaceSR; rw [dif_neg (by decide)]) k₁ (hW_low2_props d').1 hA_lt hB_lt
        dsimp only at hk_id; rw [SmoothRat.evalMv_val0, SmoothRat.evalMv_val0, hlow2_val0 d', (hW_low2_props d').2] at hk_id
        refine ⟨hA_lt, hB_lt, hAm, ?_⟩
        rw [SmoothRat.solveOrderK_val0, hA_k]
        have hB_k : B2.num.coeff k₁ / B2.den.eval 0 = (dB1_l2 * (A2_k + β1_l2 * (d' 1 - δ * d' 2)) + W_k_l2) / β1_l2 := by
          rw [← hA_k]; field_simp [hβ1_l2_ne]; linear_combination hk_id
        rw [hB_k]; dsimp only [z2_star, C_W]; field_simp [hβ1_l2_ne, hAk_ne]; ring
      -- Split on `Wlow2PolyK2 = 0` (`C_W = 0`) vs `Wlow2PolyK2 ≠ 0` (use `k2_Aup_SD_ne`!)
      by_cases hWlow_z : Wlow2PolyK2 P isStage2 Ck1 = 0
      · have hCW0 : C_W = 0 := by simp [C_W, W_k_l2, hWlow_z]
        let linAk : MvPolynomial (Fin 4) K :=
          C A2_k * (X 1 - C (bMob 1)) * (X 2 - C (bMob 2)) +
          C (β1_l2 * cMob 1) * (X 2 - C (bMob 2)) -
          C (β1_l2 * δ * cMob 2) * (X 1 - C (bMob 1))
        have hlinAk_ne : linAk ≠ 0 := by
          intro h0; have hev := congrArg (eval (fun r ↦ if r = 1 then bMob 1 else bMob 2 + 1)) h0
          simp only [map_zero, linAk, map_sub, map_add, map_mul, eval_C, eval_X, ↓reduceIte, show (2 : Fin 4) ≠ 1 by decide, sub_self, mul_zero, zero_mul, zero_add, add_sub_cancel_left, mul_one, sub_zero] at hev
          exact mul_ne_zero hβ1_l2_ne (hcMob_ne 1) hev
        have hprod_ne : W4 * Aup4 z2_star * linAk * (∏ r : Fin 4, (X r - C (bMob r))) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hW4_ne (hAup4_ne z2_star)) hlinAk_ne)
            (Finset.prod_ne_zero_iff.mpr fun r _ ↦ mv_X_sub_C_ne_zero_k2 r (bMob r))
        obtain ⟨z_t, hz_t⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
        simp only [map_mul, map_prod, map_sub, eval_X, eval_C] at hz_t
        have hW4_z := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz_t))
        have hAup_z := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz_t))
        have hlin_z := right_ne_zero_of_mul (left_ne_zero_of_mul hz_t)
        have hzb_ne (r : Fin 4) : z_t r - bMob r ≠ 0 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz_t) r (Finset.mem_univ r)
        let d_base : Fin 4 → K := fun r ↦ cMob r / (z_t r - bMob r)
        have hd_base_ne (r : Fin 4) : d_base r ≠ 0 := div_ne_zero (hcMob_ne r) (hzb_ne r)
        have hzd_eq : (fun r ↦ cMob r / d_base r + bMob r) = z_t := funext fun r ↦ by dsimp only [d_base]; field_simp [hcMob_ne r, hzb_ne r]; ring
        have hAk_d : A2_k + β1_l2 * (d_base 1 - δ * d_base 2) ≠ 0 := by
          intro h0; apply hlin_z; dsimp only [linAk, d_base] at h0 ⊢
          simp only [map_sub, map_add, map_mul, eval_C, eval_X]
          have h11 := hzb_ne 1; have h22 := hzb_ne 2; field_simp [h11, h22] at h0; linear_combination h0
        exact hfinish d_base (fun j _ ↦ hd_base_ne j) z2_star k₁ le_rfl (by rwa [hzd_eq]) (by rwa [hzd_eq]) fun d0 _ ↦ by
          have hupd : Function.update d_base 0 d0 1 = d_base 1 ∧ Function.update d_base 0 d0 2 = d_base 2 :=
            ⟨Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩
          have hAk' : A2_k + β1_l2 * (Function.update d_base 0 d0 1 - δ * Function.update d_base 0 d0 2) ≠ 0 := by
            rw [hupd.1, hupd.2]; exact hAk_d
          obtain ⟨hAlt, hBlt, hAm, hval⟩ := hz2_k_formula (Function.update d_base 0 d0) hAk'
          exact ⟨hAlt, hBlt, hAm, by rw [hval, hCW0, zero_div, add_zero]⟩
      · -- **`Wlow2PolyK2 ≠ 0`**: build cleared `(d_1, d_2, d_3)` polynomials `W4_SD` and `Aup_SD`!
        let linS : MvPolynomial (Fin 3) K := C A2_k + C β1_l2 * (X 0 - C δ * X 1)
        let D3 : MvPolynomial (Fin 3) K := linS * X 0 * X 1 * X 2
        let z1Num3 : MvPolynomial (Fin 3) K := (C (bMob 1) * X 0 + C (cMob 1)) * linS * X 1 * X 2
        let z2Num3 : MvPolynomial (Fin 3) K := (C z2_star * linS + C C_W) * X 0 * X 1 * X 2
        let z3Num3 : MvPolynomial (Fin 3) K := (C (bMob 2) * X 1 + C (cMob 2)) * linS * X 0 * X 2
        let z4Num3 : MvPolynomial (Fin 3) K := (C (bMob 3) * X 2 + C (cMob 3)) * linS * X 0 * X 1
        let subZ3 (r : Fin 4) : MvPolynomial (Fin 3) K :=
          match r with | 0 => 0 | 1 => z1Num3 | 2 => z3Num3 | 3 => z4Num3
        let W4_SD : MvPolynomial (Fin 3) K := clearEvalMv subZ3 D3 W4
        let up0Sub3 : Vertex 4 → MvPolynomial (Fin 3) K := fun v ↦
          if hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4 then
            C (eval 0 (up0SubZK2 P isStage2 g 0 v)) * D3
          else if Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4 then
            match lagW3Idx v with | 0 => z1Num3 | 1 => z2Num3 | 2 => z3Num3 | 3 => z4Num3
          else 0
        let Aup_SD : MvPolynomial (Fin 3) K := clearEvalMv up0Sub3 D3 A
        have hlinS_ne : linS ≠ 0 := fun h0 ↦ hβ1_l2_ne (by
          have h1 := congrArg (eval ![0, 0, 0]) h0; have h2 := congrArg (eval ![1, 0, 0]) h0
          simp only [linS, map_zero, map_add, map_sub, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_zero, sub_zero, add_zero, mul_one] at h1 h2
          rw [h1, zero_add] at h2; exact h2)
        have hD3_ne : D3 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hlinS_ne (X_ne_zero 0)) (X_ne_zero 1)) (X_ne_zero 2)
        have hW4_SD_ne : W4_SD ≠ 0 := by
          cases hc : checkAupOnly with
          | true =>
            obtain ⟨p, hp⟩ := CubeType.exists_eval_ne_zero_iff.mpr hD3_ne
            intro h0; have hev := congrArg (eval p) h0; rw [map_zero] at hev
            dsimp only [W4_SD] at hev; rw [clearEvalMv_eval _ _ _ _ hp] at hev
            dsimp only [W4] at hev; rw [hc] at hev; simp only [↓reduceIte, map_one, mul_one] at hev
            exact pow_ne_zero _ hp hev
          | false =>
            let linAk : MvPolynomial (Fin 4) K :=
              C A2_k * (X 1 - C (bMob 1)) * (X 2 - C (bMob 2)) +
              C (β1_l2 * cMob 1) * (X 2 - C (bMob 2)) -
              C (β1_l2 * δ * cMob 2) * (X 1 - C (bMob 1))
            have hlinAk_ne : linAk ≠ 0 := by
              intro h0; have hev := congrArg (eval (fun r ↦ if r = 1 then bMob 1 else bMob 2 + 1)) h0
              simp only [map_zero, linAk, map_sub, map_add, map_mul, eval_C, eval_X, ↓reduceIte, show (2 : Fin 4) ≠ 1 by decide, sub_self, mul_zero, zero_mul, zero_add, add_sub_cancel_left, mul_one, sub_zero] at hev
              exact mul_ne_zero hβ1_l2_ne (hcMob_ne 1) hev
            obtain ⟨z_t, hz_t⟩ := CubeType.exists_eval_ne_zero_iff.mpr
              (mul_ne_zero (mul_ne_zero hW4_ne hlinAk_ne) (Finset.prod_ne_zero_iff.mpr fun r _ ↦ mv_X_sub_C_ne_zero_k2 r (bMob r)))
            simp only [map_mul, map_prod, map_sub, eval_X, eval_C] at hz_t
            have hWz := left_ne_zero_of_mul (left_ne_zero_of_mul hz_t)
            have hLz := right_ne_zero_of_mul (left_ne_zero_of_mul hz_t)
            have hzb (r : Fin 4) : z_t r - bMob r ≠ 0 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz_t) r (Finset.mem_univ r)
            set d1 := cMob 1 / (z_t 1 - bMob 1); set d2 := cMob 2 / (z_t 2 - bMob 2); set d3 := cMob 3 / (z_t 3 - bMob 3)
            have hd1 : d1 ≠ 0 := div_ne_zero (hcMob_ne 1) (hzb 1)
            have hd2 : d2 ≠ 0 := div_ne_zero (hcMob_ne 2) (hzb 2)
            have hd3 : d3 ≠ 0 := div_ne_zero (hcMob_ne 3) (hzb 3)
            have hlS : A2_k + β1_l2 * (d1 - δ * d2) ≠ 0 := by
              intro h0; apply hLz; dsimp only [linAk, d1, d2] at h0 ⊢
              simp only [map_sub, map_add, map_mul, eval_C, eval_X]
              have h11 := hzb 1; have h22 := hzb 2; field_simp [h11, h22] at h0; linear_combination h0
            have hD3_p : eval ![d1, d2, d3] D3 ≠ 0 := by
              dsimp only [D3, linS]; simp only [map_mul, map_add, map_sub, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero hlS hd1) hd2) hd3
            intro h0; have hev := congrArg (eval ![d1, d2, d3]) h0
            rw [map_zero] at hev; dsimp only [W4_SD] at hev; rw [clearEvalMv_eval _ _ _ _ hD3_p, hW4_ev hc] at hev
            have harg : up2OfZ (fun r ↦ eval ![d1, d2, d3] (subZ3 r) / eval ![d1, d2, d3] D3) = Function.update (up2OfZ z_t) (lagW3 0) 0 := by
              funext v; by_cases hv0 : v = lagW3 0
              · subst hv0; simp [up2OfZ, weight_lagW3_eq 0, lagW3Idx_lagW3, subZ3]
              · rw [Function.update_of_ne hv0]; unfold up2OfZ; split_ifs with h0' h1' h2' h3'
                · rfl
                · rfl
                · rfl
                · have hne0 : lagW3Idx v ≠ 0 := fun hm ↦ hv0 (by rw [← lagW3_lagW3Idx h3', hm])
                  have hD3_eq : eval ![d1, d2, d3] D3 = (A2_k + β1_l2 * (d1 - δ * d2)) * d1 * d2 * d3 := by dsimp only [D3, linS]; simp
                  set S := A2_k + β1_l2 * (d1 - δ * d2)
                  have hlinS_ev : eval ![d1, d2, d3] linS = S := by dsimp only [linS, S]; simp
                  rcases fin4_cases_k2 (lagW3Idx v) with hm | hm | hm | hm
                  · exact absurd hm hne0
                  · simp only [hm, subZ3]; dsimp only [z1Num3]; simp only [map_mul, map_add, eval_C, eval_X, hlinS_ev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
                    rw [hD3_eq]
                    have h1 : (bMob 1 * d1 + cMob 1) * S * d2 * d3 / (S * d1 * d2 * d3) = bMob 1 + cMob 1 / d1 := by field_simp [hlS, hd1, hd2, hd3]
                    rw [h1]; dsimp only [d1]; have h11 := hzb 1; have hc1 := hcMob_ne 1; field_simp [h11, hc1]; ring
                  · simp only [hm, subZ3]; dsimp only [z3Num3]; simp only [map_mul, map_add, eval_C, eval_X, hlinS_ev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
                    rw [hD3_eq]
                    have h2 : (bMob 2 * d2 + cMob 2) * S * d1 * d3 / (S * d1 * d2 * d3) = bMob 2 + cMob 2 / d2 := by field_simp [hlS, hd1, hd2, hd3]
                    rw [h2]; dsimp only [d2]; have h22 := hzb 2; have hc2 := hcMob_ne 2; field_simp [h22, hc2]; ring
                  · simp only [hm, subZ3]; dsimp only [z4Num3]; simp only [map_mul, map_add, eval_C, eval_X, hlinS_ev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
                    rw [hD3_eq]
                    have h3 : (bMob 3 * d3 + cMob 3) * S * d1 * d2 / (S * d1 * d2 * d3) = bMob 3 + cMob 3 / d3 := by field_simp [hlS, hd1, hd2, hd3]
                    rw [h3]; dsimp only [d3]; have h33 := hzb 3; have hc3 := hcMob_ne 3; field_simp [h33, hc3]; ring
                · rfl
            rw [harg, eval_update_solveWronskian_self hMA (lagW3 0), ← hW4_ev hc] at hev
            exact hWz ((mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hD3_p))
        have hAup_SD_ne : Aup_SD ≠ 0 := by
          have hdB1_ev : eval g (dB1Low2PolyK2 P isStage2) = (eval g (DβK2 P isStage2)) ^ (pderiv (lagW3 1) P).totalDegree * dB1_l2 := by
            dsimp only [dB1Low2PolyK2]; rw [clearEvalMv_eval _ _ _ _ hDβ_g]; congr 1
            have harg : (fun v ↦ eval g (if Cube.weight v = 0 then X 0 * DβK2 P isStage2 else if Cube.weight v = 1 then X 1 * DβK2 P isStage2
                else if Cube.weight v = 2 then X 2 * DβK2 P isStage2 else if Cube.weight v = 3 then tNumK2 P isStage2 (lagW3Idx v) else 0) / eval g (DβK2 P isStage2)) =
                topProfile (g 0) (g 1) (g 2) t_g 0 := by
              funext v; unfold topProfile; split_ifs with h0' h1' h2' h3'
              · simp only [map_mul, eval_X]; field_simp [hDβ_g]
              · simp only [map_mul, eval_X]; field_simp [hDβ_g]
              · simp only [map_mul, eval_X]; field_simp [hDβ_g]
              · set r := lagW3Idx v; dsimp only [tNumK2, DβK2, t_g]; simp only [map_mul, map_neg, map_prod]
                rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval g (βPolyK2 P isStage2 s)) (Finset.mem_univ r)]
                have hpr : (∏ s ∈ Finset.univ.erase r, eval g (βPolyK2 P isStage2 s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ_g s
                field_simp [hβ_g r, hpr]
              · simp
            rw [harg]
          have hbase1_den1 (Q : MvPolynomial (Vertex 4) K) : (SmoothRat.evalMv (base 1) Q).den = 1 := by
            rw [show base 1 = fun v ↦ SmoothRat.lin (eval (g ∘ embLowK2 1) (aLK2 isStage2 1 v)) (eval (g ∘ embLowK2 1) (bLK2 isStage2 1 v)) from funext (k2_base_eq_lin isStage2 g 1)]
            simp [SmoothRat.evalMv, SmoothRat.lin]
          have hb1_eq : bMob 1 = -eval g (dB1Base1PolyK2 P isStage2) / eval g (βPolyK2 P isStage2 1) := by
            dsimp only [bMob, dBSR, βSR, SmoothRat.val0]
            rw [show activeSlotK2 1 = 1 by decide, hbase1_den1, hbase1_den1, Polynomial.eval_one, div_one, div_one]
            rw [← show eval g (βPolyK2 P isStage2 1) = (SmoothRat.evalMv (base 1) (pderiv (lagW3 1) A)).num.eval 0 from k2_βPoly_ev P isStage2 g 1]
            congr 2; dsimp only [dB1Base1PolyK2]; rw [eval_rename, eval_aeval_eq]
            have h1 := SmoothRat.evalMv_val0 (base 1) (pderiv (lagW3 1) P)
            unfold SmoothRat.val0 at h1; rw [hbase1_den1, Polynomial.eval_one, div_one] at h1; rw [h1]
            congr 2; funext v; dsimp only [base]; rw [k2_base_eq_lin isStage2 g 1 v, show activeSlotK2 1 = 1 by decide]; simp [SmoothRat.lin]
          have hc1_eq : cMob 1 = -eval g (rename (embLowK2 1) Ck1) / (eval g (βPolyK2 P isStage2 1)) ^ 2 := by
            dsimp only [cMob, WSR, βSR, SmoothRat.val0]
            rw [show activeSlotK2 1 = 1 by decide, show kr 1 = k₁ by simp [kr], hbase1_den1, hbase1_den1, Polynomial.eval_one, div_one, div_one]
            rw [← show eval g (βPolyK2 P isStage2 1) = (SmoothRat.evalMv (base 1) (pderiv (lagW3 1) A)).num.eval 0 from k2_βPoly_ev P isStage2 g 1]
            congr 2
            have hfun : base 1 = fun v ↦ SmoothRat.lin (eval (g ∘ embLowK2 1) (aLK2 isStage2 1 v)) (eval (g ∘ embLowK2 1) (bLK2 isStage2 1 v)) :=
              funext (k2_base_eq_lin isStage2 g 1)
            rw [hfun, ← map_eval_evalLinPoly (aLK2 isStage2 1) (bLK2 isStage2 1) W₁ (g ∘ embLowK2 1), Polynomial.coeff_map, eval_rename]
          exact k2_Aup_SD_ne hMA isStage2 Ck1 g (q 4) hβ_g hβ1l2_g hQ_branch2_g hA0_z hWlow_z
            A2_k β1_l2 dB1_l2 C_W δ bMob cMob hβ1_l2_ne hcMob_ne
            (k2_β1Low2_ev P isStage2 g hβ_g) hdB1_ev hb1_eq hc1_eq rfl
        -- Pick ONE `p3 = ![d1, d2, d3]` avoiding `W4_SD = 0, Aup_SD = 0, D3 = 0` and call `hfinish`!
        obtain ⟨p3, hp3⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hW4_SD_ne hAup_SD_ne) hD3_ne)
        simp only [map_mul] at hp3
        have hW4_p := left_ne_zero_of_mul (left_ne_zero_of_mul hp3)
        have hAup_p := right_ne_zero_of_mul (left_ne_zero_of_mul hp3)
        have hD3_p := right_ne_zero_of_mul hp3
        set d1 := p3 0; set d2 := p3 1; set d3 := p3 2
        have hD3_unpack : A2_k + β1_l2 * (d1 - δ * d2) ≠ 0 ∧ d1 ≠ 0 ∧ d2 ≠ 0 ∧ d3 ≠ 0 := by
          dsimp only [D3, linS] at hD3_p; simp only [map_mul, map_add, map_sub, eval_C, eval_X] at hD3_p
          exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hD3_p)),
            right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hD3_p)),
            right_ne_zero_of_mul (left_ne_zero_of_mul hD3_p), right_ne_zero_of_mul hD3_p⟩
        let d_base : Fin 4 → K := ![1, d1, d2, d3]
        have hd_other (j : Fin 4) (hj : j ≠ 0) : d_base j ≠ 0 := by
          fin_cases j
          · exact absurd rfl hj
          · exact hD3_unpack.2.1
          · exact hD3_unpack.2.2.1
          · exact hD3_unpack.2.2.2
        set z2_val := z2_star + C_W / (A2_k + β1_l2 * (d1 - δ * d2))
        have hW4_d : eval (fun r ↦ cMob r / d_base r + bMob r) W4 ≠ 0 := by
          cases hc : checkAupOnly with
          | true => simp [W4, hc]
          | false =>
            dsimp only [W4_SD] at hW4_p; rw [clearEvalMv_eval _ _ _ _ hD3_p, hW4_ev hc] at hW4_p
            have hWp := right_ne_zero_of_mul hW4_p
            rw [hW4_ev hc]
            have hD3_eq : eval p3 D3 = (A2_k + β1_l2 * (d1 - δ * d2)) * d1 * d2 * d3 := by dsimp only [D3, linS, d1, d2, d3]; simp
            have harg : up2OfZ (fun r ↦ eval p3 (subZ3 r) / eval p3 D3) = Function.update (up2OfZ (fun r ↦ cMob r / d_base r + bMob r)) (lagW3 0) 0 := by
              funext v; by_cases hv0 : v = lagW3 0
              · subst hv0; simp [up2OfZ, weight_lagW3_eq 0, lagW3Idx_lagW3, subZ3]
              · rw [Function.update_of_ne hv0]; unfold up2OfZ; split_ifs with h0' h1' h2' h3'
                · rfl
                · rfl
                · rfl
                · have hne0 : lagW3Idx v ≠ 0 := fun hm ↦ hv0 (by rw [← lagW3_lagW3Idx h3', hm])
                  have hp0 : p3 0 = d1 := rfl
                  have hp1 : p3 1 = d2 := rfl
                  have hp2 : p3 2 = d3 := rfl
                  set S := A2_k + β1_l2 * (d1 - δ * d2)
                  have hlinS_ev : eval p3 linS = S := by dsimp only [linS, S]; simp [hp0, hp1]
                  rcases fin4_cases_k2 (lagW3Idx v) with hm | hm | hm | hm
                  · exact absurd hm hne0
                  · simp only [hm, subZ3, d_base]; dsimp only [z1Num3]; simp only [map_mul, map_add, eval_C, eval_X, hlinS_ev, hp0, hp1, hp2, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
                    rw [hD3_eq]; field_simp [hD3_unpack.1, hD3_unpack.2.1, hD3_unpack.2.2.1, hD3_unpack.2.2.2]; ring
                  · simp only [hm, subZ3, d_base]; dsimp only [z3Num3]; simp only [map_mul, map_add, eval_C, eval_X, hlinS_ev, hp0, hp1, hp2, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
                    rw [hD3_eq]; field_simp [hD3_unpack.1, hD3_unpack.2.1, hD3_unpack.2.2.1, hD3_unpack.2.2.2]; ring
                  · simp only [hm, subZ3, d_base]; dsimp only [z4Num3]; simp only [map_mul, map_add, eval_C, eval_X, hlinS_ev, hp0, hp1, hp2, Matrix.cons_val]
                    rw [hD3_eq]; field_simp [hD3_unpack.1, hD3_unpack.2.1, hD3_unpack.2.2.1, hD3_unpack.2.2.2]; ring
                · rfl
            rwa [harg, eval_update_solveWronskian_self hMA (lagW3 0)] at hWp
        have hAup_d : eval (fun r ↦ cMob r / d_base r + bMob r) (Aup4 z2_val) ≠ 0 := by
          dsimp only [Aup_SD] at hAup_p; rw [clearEvalMv_eval _ _ _ _ hD3_p] at hAup_p
          have hAp := right_ne_zero_of_mul hAup_p
          dsimp only [Aup4]; rw [eval_aeval_eq]
          have hD3_eq : eval p3 D3 = (A2_k + β1_l2 * (d1 - δ * d2)) * d1 * d2 * d3 := by dsimp only [D3, linS, d1, d2, d3]; simp
          have hp0 : p3 0 = d1 := rfl
          have hp1 : p3 1 = d2 := rfl
          have hp2 : p3 2 = d3 := rfl
          set S := A2_k + β1_l2 * (d1 - δ * d2)
          have hlinS_ev : eval p3 linS = S := by dsimp only [linS, S]; simp [hp0, hp1]
          have harg : (fun v ↦ eval p3 (up0Sub3 v) / eval p3 D3) = (fun v ↦ eval (fun r ↦ cMob r / d_base r + bMob r) (up0SubZK2 P isStage2 g z2_val v)) := by
            funext v; dsimp only [up0Sub3]
            by_cases hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4
            · rw [dif_pos hv]; simp only [map_mul, eval_C]
              have hsame : eval 0 (up0SubZK2 P isStage2 g 0 v) = eval (fun r ↦ cMob r / d_base r + bMob r) (up0SubZK2 P isStage2 g z2_val v) := by
                unfold up0SubZK2; rw [dif_pos hv, dif_pos hv]
                by_cases h0' : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 0
                · simp only [h0', ↓reduceIte, eval_C]
                · by_cases h1' : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 1
                  · simp only [h0', h1', show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, eval_C]
                  · by_cases h2' : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 2
                    · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true v 2 = true <;> simp only [h0', h1', h2', show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hb, Bool.false_eq_true, ↓reduceIte, eval_C]
                    · by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true v 2 = true <;> simp only [h0', h1', h2', hb, Bool.false_eq_true, ↓reduceIte, eval_C]
              rw [hsame]; field_simp [hD3_p]
            · rw [dif_neg hv]; unfold up0SubZK2; rw [dif_neg hv]
              by_cases h4 : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4
              · rw [if_pos h4, if_pos h4]; rcases fin4_cases_k2 (lagW3Idx v) with hm | hm | hm | hm
                · simp only [hm, eval_X, d_base]; dsimp only [z1Num3]; simp only [map_mul, map_add, eval_C, eval_X, hlinS_ev, hp0, hp1, hp2, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
                  rw [hD3_eq]; field_simp [hD3_unpack.1, hD3_unpack.2.1, hD3_unpack.2.2.1, hD3_unpack.2.2.2]; ring
                · simp only [hm, eval_C]; dsimp only [z2Num3, z2_val]; simp only [map_mul, map_add, eval_C, eval_X, hlinS_ev, hp0, hp1, hp2]
                  rw [hD3_eq, show A2_k + β1_l2 * (d1 - δ * d2) = S from rfl]; field_simp [hD3_unpack.1, hD3_unpack.2.1, hD3_unpack.2.2.1, hD3_unpack.2.2.2]
                · simp only [hm, eval_X, d_base]; dsimp only [z3Num3]; simp only [map_mul, map_add, eval_C, eval_X, hlinS_ev, hp0, hp1, hp2, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
                  rw [hD3_eq]; field_simp [hD3_unpack.1, hD3_unpack.2.1, hD3_unpack.2.2.1, hD3_unpack.2.2.2]; ring
                · simp only [hm, eval_X, d_base]; dsimp only [z4Num3]; simp only [map_mul, map_add, eval_C, eval_X, hlinS_ev, hp0, hp1, hp2, Matrix.cons_val]
                  rw [hD3_eq]; field_simp [hD3_unpack.1, hD3_unpack.2.1, hD3_unpack.2.2.1, hD3_unpack.2.2.2]; ring
              · rw [if_neg h4, if_neg h4]; simp
          rwa [harg] at hAp
        exact hfinish d_base hd_other z2_val k₁ le_rfl hW4_d hAup_d fun d0 _ ↦ by
          have hupd : Function.update d_base 0 d0 1 = d1 ∧ Function.update d_base 0 d0 2 = d2 := ⟨rfl, rfl⟩
          have hAk' : A2_k + β1_l2 * (Function.update d_base 0 d0 1 - δ * Function.update d_base 0 d0 2) = A2_k + β1_l2 * (d1 - δ * d2) := by rw [hupd.1, hupd.2]
          obtain ⟨hAlt, hBlt, hAm, hval⟩ := hz2_k_formula (Function.update d_base 0 d0) (by rw [hAk']; exact hD3_unpack.1)
          exact ⟨hAlt, hBlt, hAm, by rw [hval, hAk']⟩
  · -- **CASE 1 (`A0Low2Poly_raw ≠ 0`)**: `m₂ = 0`, `z_2` is CONSTANT in `d`!
    have hA0_raw_g : eval g A0Low2Poly_raw ≠ 0 := by dsimp only [A0Low2Poly] at hA0Low2_g; rwa [if_neg hA0_z] at hA0Low2_g
    set t_g : Fin 4 → K := fun r ↦ -eval g (αPolyK2 P isStage2 r) / eval g (βPolyK2 P isStage2 r)
    have hA0_val_ne : eval (topProfile (g 0) (g 1) (g 2) t_g 0) A ≠ 0 := by
      intro h0; apply hA0_raw_g; dsimp only [A0Low2Poly_raw, A0Low2PolyRawK2]; rw [clearEvalMv_eval _ _ _ _ hDβ_g]
      have harg : (fun v ↦ eval g (if Cube.weight v = 0 then X 0 * DβK2 P isStage2 else if Cube.weight v = 1 then X 1 * DβK2 P isStage2
          else if Cube.weight v = 2 then X 2 * DβK2 P isStage2 else if Cube.weight v = 3 then tNumK2 P isStage2 (lagW3Idx v) else 0) / eval g (DβK2 P isStage2)) =
          topProfile (g 0) (g 1) (g 2) t_g 0 := by
        funext v; unfold topProfile; split_ifs with h0' h1' h2' h3'
        · simp only [map_mul, eval_X]; field_simp [hDβ_g]
        · simp only [map_mul, eval_X]; field_simp [hDβ_g]
        · simp only [map_mul, eval_X]; field_simp [hDβ_g]
        · set r := lagW3Idx v; dsimp only [tNumK2, DβK2, t_g]; simp only [map_mul, map_neg, map_prod]
          rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval g (βPolyK2 P isStage2 s)) (Finset.mem_univ r)]
          have hpr : (∏ s ∈ Finset.univ.erase r, eval g (βPolyK2 P isStage2 s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ_g s
          field_simp [hβ_g r, hpr]
        · simp
      rw [harg, h0, mul_zero]
    set z2_val := -eval (topProfile (g 0) (g 1) (g 2) t_g 0) P / eval (topProfile (g 0) (g 1) (g 2) t_g 0) A
    have hprod_ne : W4 * Aup4 z2_val * (∏ r : Fin 4, (X r - C (bMob r))) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hW4_ne (hAup4_ne z2_val)) (Finset.prod_ne_zero_iff.mpr fun r _ ↦ mv_X_sub_C_ne_zero_k2 r (bMob r))
    obtain ⟨z_t, hz_t⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
    simp only [map_mul, map_prod, map_sub, eval_X, eval_C] at hz_t
    have hW4_z := left_ne_zero_of_mul (left_ne_zero_of_mul hz_t)
    have hAup_z := right_ne_zero_of_mul (left_ne_zero_of_mul hz_t)
    have hzb_ne (r : Fin 4) : z_t r - bMob r ≠ 0 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz_t) r (Finset.mem_univ r)
    let d_base : Fin 4 → K := fun r ↦ cMob r / (z_t r - bMob r)
    have hd_base_ne (r : Fin 4) : d_base r ≠ 0 := div_ne_zero (hcMob_ne r) (hzb_ne r)
    have hzd_eq : (fun r ↦ cMob r / d_base r + bMob r) = z_t := funext fun r ↦ by dsimp only [d_base]; field_simp [hcMob_ne r, hzb_ne r]; ring
    exact hfinish d_base (fun j _ ↦ hd_base_ne j) z2_val 0 (Nat.zero_le k₁) (by rwa [hzd_eq]) (by rwa [hzd_eq]) fun d0 _ ↦ by
      let d' := Function.update d_base 0 d0
      have hA0_ne : (SmoothRat.evalMv (SmoothRat.lowerFaceSR (aCurve d') 2) A).num.coeff 0 ≠ 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        have hv0 := SmoothRat.evalMv_val0 (SmoothRat.lowerFaceSR (aCurve d') 2) A
        rw [hlow2_val0 d'] at hv0
        intro h0; unfold SmoothRat.val0 at hv0; rw [h0, zero_div] at hv0; exact hA0_val_ne hv0.symm
      refine ⟨fun j hj ↦ (Nat.not_lt_zero j hj).elim, fun j hj ↦ (Nat.not_lt_zero j hj).elim, hA0_ne, ?_⟩
      rw [SmoothRat.solveOrderK_val0, Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero]
      have hvA := SmoothRat.evalMv_val0 (SmoothRat.lowerFaceSR (aCurve d') 2) A
      have hvB := SmoothRat.evalMv_val0 (SmoothRat.lowerFaceSR (aCurve d') 2) P
      rw [hlow2_val0 d'] at hvA hvB; unfold SmoothRat.val0 at hvA hvB; rw [hvA, hvB]

/-- Helper: `revPoly` preserves `hfact12` and `hdiag1`! -/
private lemma k2_revPoly_preserves [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P)
    (hfact12 : ∀ x₀ x₁ x₂ : K,
      ∃ HA HB : MvPolynomial (Fin 4) K,
        HA.degreeOf 1 = 0 ∧ HA.degreeOf 2 = 0 ∧
        HB.degreeOf 1 = 0 ∧ HB.degreeOf 2 = 0 ∧
        topA P x₀ x₁ x₂ = (X 1 - X 2) * HA ∧
        topB P x₀ x₁ x₂ = (X 1 - X 2) * HB)
    (hdiag1 : ∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 1 ≠ 0) :
    (∀ x₀ x₁ x₂ : K,
      ∃ HA HB : MvPolynomial (Fin 4) K,
        HA.degreeOf 1 = 0 ∧ HA.degreeOf 2 = 0 ∧
        HB.degreeOf 1 = 0 ∧ HB.degreeOf 2 = 0 ∧
        topA (revPoly P) x₀ x₁ x₂ = (X 1 - X 2) * HA ∧
        topB (revPoly P) x₀ x₁ x₂ = (X 1 - X 2) * HB) ∧
    (∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA (revPoly P) x₀ x₁ x₂) 1 ≠ 0) := by
  have hrev_deg0 (Q : MvPolynomial (Fin 4) K) (h1 : Q.degreeOf 1 = 0) (h2 : Q.degreeOf 2 = 0) :
      (-(rename rev4 Q)).degreeOf 1 = 0 ∧ (-(rename rev4 Q)).degreeOf 2 = 0 := by
    have hmap_apply (d : Fin 4 →₀ ℕ) (m : Fin 4) : d.mapDomain rev4 (rev4 m) = d m := by
      induction d using Finsupp.induction with
      | zero => simp
      | single_add a b f _ _ ih =>
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.add_apply, ih,
          Finsupp.single_apply, Finsupp.single_apply]
        congr 1; by_cases ha : a = m
        · subst ha; simp
        · simp [ha, rev4_injective.ne ha]
    have hmap_inv (d : Fin 4 →₀ ℕ) : (d.mapDomain rev4).mapDomain rev4 = d := by
      ext i; conv_lhs => rw [← rev4_rev4 i]
      rw [hmap_apply, hmap_apply]
    have hr (m : Fin 4) (hm : Q.degreeOf (rev4 m) = 0) : (rename rev4 Q).degreeOf m = 0 := by
      rw [degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; refine Finset.sup_le fun d hd ↦ ?_
      rw [mem_support_iff] at hd
      have hne : Q.coeff (d.mapDomain rev4) ≠ 0 := by
        intro h0; apply hd; rw [MvPolynomial.coeff_rename_eq_zero]; intro d' hd'
        have hdd : d' = d.mapDomain rev4 := by rw [← hd', hmap_inv]
        rw [hdd]; exact h0
      have hle := (monomial_le_degreeOf (rev4 m) (mem_support_iff.mpr hne)).trans hm.le
      have hmap : d.mapDomain rev4 (rev4 m) = d m := hmap_apply d m
      omega
    have hneg_deg (R : MvPolynomial (Fin 4) K) (m : Fin 4) : (-R).degreeOf m = R.degreeOf m := by
      simp [degreeOf_eq_sup]
    rw [hneg_deg, hneg_deg]
    exact ⟨hr 1 (by simpa [rev4] using h2), hr 2 (by simpa [rev4] using h1)⟩
  constructor
  · intro x₀ x₁ x₂
    obtain ⟨HA, HB, hHA1, hHA2, hHB1, hHB2, htopA, htopB⟩ := hfact12 x₀ x₁ x₂
    have hA_rev : topA (revPoly P) x₀ x₁ x₂ = rename rev4 (topA P x₀ x₁ x₂) := by
      by_contra hne; obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
      rw [map_sub, eval_topA_revPoly, eval_rename, sub_self] at hy; exact hy rfl
    have hB_rev : topB (revPoly P) x₀ x₁ x₂ = rename rev4 (topB P x₀ x₁ x₂) := by
      by_contra hne; obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
      rw [map_sub, eval_topB_revPoly, eval_rename, sub_self] at hy; exact hy rfl
    refine ⟨-(rename rev4 HA), -(rename rev4 HB), (hrev_deg0 HA hHA1 hHA2).1, (hrev_deg0 HA hHA1 hHA2).2,
      (hrev_deg0 HB hHB1 hHB2).1, (hrev_deg0 HB hHB1 hHB2).2, ?_, ?_⟩
    · rw [hA_rev, htopA, map_mul, map_sub, rename_X, rename_X, show rev4 1 = 2 by decide, show rev4 2 = 1 by decide]; ring
    · rw [hB_rev, htopB, map_mul, map_sub, rename_X, rename_X, show rev4 1 = 2 by decide, show rev4 2 = 1 by decide]; ring
  · obtain ⟨x₀, x₁, x₂, x₃, hne⟩ := hdiag1
    refine ⟨x₀, x₁, x₂, x₃, ?_⟩
    rw [diagTaylor1Vec_topA_revPoly hMA, show rev4 1 = 2 by decide]
    obtain ⟨HA, _, hHA1, hHA2, _, _, htopA, _⟩ := hfact12 x₀ x₁ x₂
    unfold diagTaylor1Vec at hne ⊢; rw [htopA] at hne ⊢
    have hd1 : pderiv (1 : Fin 4) ((X 1 - X 2) * HA) = HA := by
      rw [Derivation.leibniz, pderiv_eq_zero_of_deg0' hHA1, smul_zero, zero_add]; simp [pderiv_X]
    have hd2 : pderiv (2 : Fin 4) ((X 1 - X 2) * HA) = -HA := by
      rw [Derivation.leibniz, pderiv_eq_zero_of_deg0' hHA2, smul_zero, zero_add]; simp [pderiv_X]
    rw [hd1] at hne; rw [hd2, map_neg, neg_ne_zero]; exact hne

/-- **MASTER `k_up = 2` EXCLUSION (`fourFace_k2_false`)**:
Closes the `(1, 2)` factorization case (`topA = (X 1 - X 2) * HA, topB = (X 1 - X 2) * HB, HA(c,c) ≢ 0`)
completely to `False`! -/
theorem fourFace_k2_false [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hfact12 : ∀ x₀ x₁ x₂ : K,
      ∃ HA HB : MvPolynomial (Fin 4) K,
        HA.degreeOf 1 = 0 ∧ HA.degreeOf 2 = 0 ∧
        HB.degreeOf 1 = 0 ∧ HB.degreeOf 2 = 0 ∧
        topA P x₀ x₁ x₂ = (X 1 - X 2) * HA ∧
        topB P x₀ x₁ x₂ = (X 1 - X 2) * HB)
    (hdiag1 : ∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 1 ≠ 0) :
    False := by
  -- Helper: close any `(P, h, hfact12, hdiag1)` assuming Stage 2 trailing orders satisfy `k₁ ≤ k₂`!
  have hrun_le : ∀ {Q : MvPolynomial (Vertex 4) K}, AllDegCandidate Q →
      (∀ x₀ x₁ x₂ : K, ∃ HA HB : MvPolynomial (Fin 4) K, HA.degreeOf 1 = 0 ∧ HA.degreeOf 2 = 0 ∧
        HB.degreeOf 1 = 0 ∧ HB.degreeOf 2 = 0 ∧ topA Q x₀ x₁ x₂ = (X 1 - X 2) * HA ∧ topB Q x₀ x₁ x₂ = (X 1 - X 2) * HB) →
      (∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA Q x₀ x₁ x₂) 1 ≠ 0) →
      ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
        (∀ j < k₁, (evalLinPoly (aLK2 (K := K) true 1) (bLK2 (K := K) true 1) (solveWronskian Q (lagW3 1))).coeff j = 0) →
        (evalLinPoly (aLK2 (K := K) true 1) (bLK2 (K := K) true 1) (solveWronskian Q (lagW3 1))).coeff k₁ ≠ 0 →
        (∀ j < k₂, (evalLinPoly (aLK2 (K := K) true 2) (bLK2 (K := K) true 2) (solveWronskian Q (lagW3 2))).coeff j = 0) →
        (evalLinPoly (aLK2 (K := K) true 2) (bLK2 (K := K) true 2) (solveWronskian Q (lagW3 2))).coeff k₂ ≠ 0 →
        False := by
    intro Q hQ hQfact hQdiag k₁ k₂ hk12 h1lt h1k h2lt h2k
    by_cases hk1 : 1 ≤ k₁
    · -- **Case I (`1 ≤ k₁ ≤ k₂`):** Stage 2 gives `False` directly!
      exact fourFace_k2_ge_one_aux hQ hQfact hQdiag true k₁ k₂ hk1 hk12 h1lt h1k h2lt h2k false (by simp) trivial
    · have hk1_0 : k₁ = 0 := by omega
      subst hk1_0
      by_cases hk2 : 1 ≤ k₂
      · -- **Case II (`k₁ = 0 ∧ 1 ≤ k₂`):** `fourFace_k2_zero_pos` gives `False` directly!
        exact fourFace_k2_zero_pos hQ hQfact hQdiag h1k k₂ hk2 h2lt h2k
      · -- **Case III (`k₁ = 0 ∧ k₂ = 0`):** BOTH `¬ Ω(F_w1, 1)` AND `¬ Ω(F_w1, 2)` hold!
        have hk2_0 : k₂ = 0 := by omega
        subst hk2_0
        have hnot1 : ¬ OmegaZeroOnPin Q F_w1 1 := k2_not_Fw1_of_coeff0_ne 1 h1k
        have hnot2 : ¬ OmegaZeroOnPin Q F_w1 2 := k2_not_Fw1_of_coeff0_ne 2 h2k
        have hOmU (s : Fin 4) (hs : s = 1 ∨ s = 2) : OmegaZeroOnPin Q Finset.univ s := by
          intro x₁ x₂ f; rw [pinProfile_univ_eq_topProfile]
          obtain ⟨HA, HB, hHA1, hHA2, hHB1, hHB2, htopA, htopB⟩ := hQfact (f (fun _ ↦ false)) x₁ x₂
          set y : Fin 4 → K := fun m ↦ f (lagW3 m)
          have htp_upd : Function.update (topProfile (f (fun _ ↦ false)) x₁ x₂ y (f top4V)) top4V 0 =
              topProfile (f (fun _ ↦ false)) x₁ x₂ y 0 := by
            funext v; by_cases hv : v = top4V
            · subst hv; simp [topProfile, weight_top4V_eq]
            · rw [Function.update_of_ne hv]; unfold topProfile; split_ifs with h0' h1' h2' h3'
              · rfl
              · rfl
              · rfl
              · rfl
              · have hle := Cube.CountingCompletion.weight_le v; exfalso; exact hv ((weight_eq_four_iff v).mp (by omega))
          have hB_ev : eval (topProfile (f (fun _ ↦ false)) x₁ x₂ y (f top4V)) (topFreeB Q) = eval y (topB Q (f (fun _ ↦ false)) x₁ x₂) := by
            rw [eval_topFreeB, htp_upd, eval_topB]
          have hdB_ev : eval (topProfile (f (fun _ ↦ false)) x₁ x₂ y (f top4V)) (pderiv (lagW3 s) (topFreeB Q)) =
              eval y (pderiv s (topB Q (f (fun _ ↦ false)) x₁ x₂)) := by
            rw [eval_pderiv_topB_k2 hQ.multiAffine]
            have h1 := eval_update_of_degreeOf_le_one (isMultiAffine_topFreeB hQ.multiAffine (lagW3 s)) (topProfile (f (fun _ ↦ false)) x₁ x₂ y (f top4V)) 1
            have h2 := eval_update_of_degreeOf_le_one (hQ.multiAffine (lagW3 s)) (topProfile (f (fun _ ↦ false)) x₁ x₂ y 0) 1
            have htop_u (c : K) : Function.update (Function.update (topProfile (f (fun _ ↦ false)) x₁ x₂ y (f top4V)) (lagW3 s) c) top4V 0 =
                Function.update (topProfile (f (fun _ ↦ false)) x₁ x₂ y 0) (lagW3 s) c := by
              rw [Function.update_comm (lagW3_ne_top4V s), htp_upd]
            rw [eval_topFreeB, eval_topFreeB, htop_u 1, htop_u 0] at h1; linear_combination h2 - h1
          have hA_ev : eval (topProfile (f (fun _ ↦ false)) x₁ x₂ y (f top4V)) (pderiv top4V Q) = eval y (topA Q (f (fun _ ↦ false)) x₁ x₂) := by
            rw [← eval_update_of_degreeOf_zero' (degreeOf_pderiv_self_zero (hQ.multiAffine top4V)) _ 0, htp_upd, eval_topA]
          have hdA_ev : eval (topProfile (f (fun _ ↦ false)) x₁ x₂ y (f top4V)) (pderiv (lagW3 s) (pderiv top4V Q)) =
              eval y (pderiv s (topA Q (f (fun _ ↦ false)) x₁ x₂)) := by
            have hd0 : (pderiv (lagW3 s) (pderiv top4V Q)).degreeOf top4V = 0 :=
              Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_k2 _ (lagW3 s) top4V).trans (le_of_eq (degreeOf_pderiv_self_zero (hQ.multiAffine top4V))))
            rw [← eval_update_of_degreeOf_zero' hd0 _ 0, htp_upd, eval_pderiv_topA_k2 hQ.multiAffine]
          unfold solveWronskian; simp only [map_sub, map_mul]
          rw [hB_ev, hdB_ev, hA_ev, hdA_ev, htopA, htopB]
          rcases hs with rfl | rfl
          · have hA1 : pderiv (1 : Fin 4) ((X 1 - X 2) * HA) = HA := by
              rw [Derivation.leibniz, pderiv_eq_zero_of_deg0' hHA1, smul_zero, zero_add]; simp [pderiv_X]
            have hB1 : pderiv (1 : Fin 4) ((X 1 - X 2) * HB) = HB := by
              rw [Derivation.leibniz, pderiv_eq_zero_of_deg0' hHB1, smul_zero, zero_add]; simp [pderiv_X]
            rw [hA1, hB1]; simp only [map_mul, map_sub, eval_X]; ring
          · have hA2 : pderiv (2 : Fin 4) ((X 1 - X 2) * HA) = -HA := by
              rw [Derivation.leibniz, pderiv_eq_zero_of_deg0' hHA2, smul_zero, zero_add]; simp [pderiv_X]
            have hB2 : pderiv (2 : Fin 4) ((X 1 - X 2) * HB) = -HB := by
              rw [Derivation.leibniz, pderiv_eq_zero_of_deg0' hHB2, smul_zero, zero_add]; simp [pderiv_X]
            rw [hA2, hB2]; simp only [map_mul, map_sub, map_neg, eval_X]; ring
        -- Stage 1 helper assuming `1 ≤ k₁' ≤ k₂'`:
        have hstage1_le : ∀ {R : MvPolynomial (Vertex 4) K}, AllDegCandidate R →
            (∀ x₀ x₁ x₂ : K, ∃ HA HB : MvPolynomial (Fin 4) K, HA.degreeOf 1 = 0 ∧ HA.degreeOf 2 = 0 ∧
              HB.degreeOf 1 = 0 ∧ HB.degreeOf 2 = 0 ∧ topA R x₀ x₁ x₂ = (X 1 - X 2) * HA ∧ topB R x₀ x₁ x₂ = (X 1 - X 2) * HB) →
            (∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA R x₀ x₁ x₂) 1 ≠ 0) →
            ¬ OmegaZeroOnPin R F_w1 1 → ¬ OmegaZeroOnPin R F_w1 2 →
            ∀ k₁' k₂' : ℕ, 1 ≤ k₁' → k₁' ≤ k₂' →
              (∀ j < k₁', (evalLinPoly (aLK2 (K := K) false 1) (bLK2 (K := K) false 1) (solveWronskian R (lagW3 1))).coeff j = 0) →
              (evalLinPoly (aLK2 (K := K) false 1) (bLK2 (K := K) false 1) (solveWronskian R (lagW3 1))).coeff k₁' ≠ 0 →
              (∀ j < k₂', (evalLinPoly (aLK2 (K := K) false 2) (bLK2 (K := K) false 2) (solveWronskian R (lagW3 2))).coeff j = 0) →
              (evalLinPoly (aLK2 (K := K) false 2) (bLK2 (K := K) false 2) (solveWronskian R (lagW3 2))).coeff k₂' ≠ 0 →
              False := by
          intro R hR hRfact hRdiag hRn1 hRn2 k₁' k₂' hk1' hk12' h1lt' h1k' h2lt' h2k'
          have hOm0 : OmegaZeroOnPin R F_w1 0 := by
            by_contra hnot0
            exact fourFace_k2_ge_one_aux hR hRfact hRdiag false k₁' k₂' hk1' hk12' h1lt' h1k' h2lt' h2k' false (by simp) hnot0
          have hUA0 : aeval (subW1 (K := K)) (upperA4 (polyFn R) 0) ≠ 0 := fun h0 ↦
            fourFace_k2_ge_one_aux hR hRfact hRdiag false k₁' k₂' hk1' hk12' h1lt' h1k' h2lt' h2k' true (fun _ ↦ rfl) h0
          refine not_omegaZeroOnPin_F_w1_pair hR (k₁ := 2) (k₂ := 0) (by decide) ?_ ?_ ?_ hUA0
          · simpa [show slotOfFace (2 : Fin 5) 0 = 0 by decide] using hOm0
          · simpa [show slotOfFace (0 : Fin 5) 2 = 1 by decide] using hRn1
          · intro m hm
            have hcases : m = 1 ∨ m = 2 ∨ m = 3 := by
              rw [show slotOfFace (2 : Fin 5) 0 = 0 by decide] at hm
              have hne := (Finset.mem_erase.mp hm).1; fin_cases m <;> simp_all
            rcases hcases with rfl | rfl | rfl
            · simpa [show slotOfFace (1 : Fin 5) 2 = 1 by decide] using hRn1
            · simpa [show slotOfFace (3 : Fin 5) 2 = 2 by decide] using hRn2
            · simpa [show slotOfFace (4 : Fin 5) 2 = 2 by decide] using hRn2
        obtain ⟨k₁', hk1'_pos, h1lt', h1k'⟩ := k2_trailing_order_stage1 hQ.multiAffine 1 (hOmU 1 (Or.inl rfl)) hnot1
        obtain ⟨k₂', hk2'_pos, h2lt', h2k'⟩ := k2_trailing_order_stage1 hQ.multiAffine 2 (hOmU 2 (Or.inr rfl)) hnot2
        rcases le_total k₁' k₂' with hle | hle
        · exact hstage1_le hQ hQfact hQdiag hnot1 hnot2 k₁' k₂' hk1'_pos hle h1lt' h1k' h2lt' h2k'
        · obtain ⟨hRfact, hRdiag⟩ := k2_revPoly_preserves hQ.multiAffine hQfact hQdiag
          have hnot_rev (s : Fin 4) (hns : ¬ OmegaZeroOnPin Q F_w1 s) : ¬ OmegaZeroOnPin (revPoly Q) F_w1 (rev4 s) := by
            intro hOm; apply hns; intro x₁ x₂ f
            have h1 := hOm x₁ x₂ (f ∘ revVertex4)
            have hpin : pinProfile F_w1 x₁ x₂ (f ∘ revVertex4) = pinProfile F_w1 x₁ x₂ f ∘ revVertex4 := by
              funext v; simp only [Function.comp_apply, pinProfile_F_w1_eq, weight_revVertex4]
            rw [hpin] at h1
            have hrev_W : solveWronskian (revPoly Q) (lagW3 (rev4 s)) = rename revVertex4 (solveWronskian Q (lagW3 s)) := by
              have hrev_inj : Function.Injective revVertex4 := Function.LeftInverse.injective revVertex4_revVertex4
              have hpd_rev (S : MvPolynomial (Vertex 4) K) (v₀ : Vertex 4) :
                  pderiv (revVertex4 v₀) (rename revVertex4 S) = rename revVertex4 (pderiv v₀ S) := by
                induction S using MvPolynomial.induction_on with
                | C a => simp
                | add p q hp hq => simp [map_add, hp, hq]
                | mul_X p v hp =>
                  simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, hp]
                  congr 2; by_cases hv : v = v₀
                  · subst hv; simp
                  · simp [hv, hrev_inj.ne hv]
              have hB_rev : topFreeB (revPoly Q) = rename revVertex4 (topFreeB Q) := by
                unfold topFreeB revPoly
                have h1' : aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V (C 0)) (rename revVertex4 Q) =
                    aeval (fun v ↦ rename revVertex4 (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V (C 0) v)) Q := by
                  rw [aeval_rename]; congr 2; funext v; by_cases hv : v = top4V
                  · subst hv; simp [revVertex4_top4V]
                  · have hne : revVertex4 v ≠ top4V := by rw [← revVertex4_top4V]; exact hrev_inj.ne hv
                    simp [hv, hne]
                rw [h1']
                change aeval (fun v ↦ (rename (R := K) revVertex4 : MvPolynomial (Vertex 4) K →ₐ[K] _) _) Q =
                  (rename (R := K) revVertex4 : MvPolynomial (Vertex 4) K →ₐ[K] _) (aeval _ Q)
                rw [← AlgHom.comp_apply]; congr 1; apply MvPolynomial.algHom_ext; intro v; simp
              unfold solveWronskian
              have hA_rev : pderiv top4V (revPoly Q) = rename revVertex4 (pderiv top4V Q) := by
                unfold revPoly; rw [← revVertex4_top4V]; exact hpd_rev Q top4V
              rw [hB_rev, hA_rev, ← revVertex4_lagW3, hpd_rev _ (lagW3 s), hpd_rev _ (lagW3 s)]
              simp [map_sub, map_mul]
            rw [hrev_W, eval_rename] at h1
            have hcomp : (pinProfile F_w1 x₁ x₂ f ∘ revVertex4) ∘ revVertex4 = pinProfile F_w1 x₁ x₂ f := by
              funext v; simp [revVertex4_revVertex4]
            rwa [hcomp] at h1
          have h1lt_r : ∀ j < k₂', (evalLinPoly (aLK2 (K := K) false 1) (bLK2 (K := K) false 1) (solveWronskian (revPoly Q) (lagW3 1))).coeff j = 0 := fun j hj ↦ by
            rw [evalLinPoly_revPoly_slot1_eq_slot2 false j, h2lt' j hj, map_zero]
          have h1k_r : (evalLinPoly (aLK2 (K := K) false 1) (bLK2 (K := K) false 1) (solveWronskian (revPoly Q) (lagW3 1))).coeff k₂' ≠ 0 := by
            rw [evalLinPoly_revPoly_slot1_eq_slot2 false k₂']
            exact fun h0 ↦ h2k' (MvPolynomial.rename_injective revPerm16.symm revPerm16.symm.injective (by simpa using h0))
          have h2_rev (n : ℕ) : (evalLinPoly (aLK2 (K := K) false 2) (bLK2 (K := K) false 2) (solveWronskian (revPoly Q) (lagW3 2))).coeff n =
              rename revPerm16 ((evalLinPoly (aLK2 (K := K) false 1) (bLK2 (K := K) false 1) (solveWronskian Q (lagW3 1))).coeff n) := by
            have h1' := evalLinPoly_revPoly_slot1_eq_slot2 (P := revPoly Q) (K := K) false n
            rw [revPoly_revPoly] at h1'
            have h2' := congrArg (rename revPerm16) h1'.symm
            rwa [MvPolynomial.rename_rename, Equiv.self_comp_symm, MvPolynomial.rename_id] at h2'
          have h2lt_r : ∀ j < k₁', (evalLinPoly (aLK2 (K := K) false 2) (bLK2 (K := K) false 2) (solveWronskian (revPoly Q) (lagW3 2))).coeff j = 0 := fun j hj ↦ by
            rw [h2_rev j, h1lt' j hj, map_zero]
          have h2k_r : (evalLinPoly (aLK2 (K := K) false 2) (bLK2 (K := K) false 2) (solveWronskian (revPoly Q) (lagW3 2))).coeff k₁' ≠ 0 := by
            rw [h2_rev k₁']; exact fun h0 ↦ h1k' (MvPolynomial.rename_injective revPerm16 revPerm16.injective (by simpa using h0))
          exact hstage1_le (allDegCandidate_revPoly hQ) hRfact hRdiag
            (by simpa [show rev4 2 = 1 by decide] using hnot_rev 2 hnot2)
            (by simpa [show rev4 1 = 2 by decide] using hnot_rev 1 hnot1)
            k₂' k₁' hk2'_pos hle h1lt_r h1k_r h2lt_r h2k_r
  -- Now run `hrun_le` on `P` or `revPoly P` depending on `k₁ ≤ k₂` vs `k₂ ≤ k₁`!
  obtain ⟨k₁, h1lt, h1k⟩ := k2_trailing_order_stage2 h 1
  obtain ⟨k₂, h2lt, h2k⟩ := k2_trailing_order_stage2 h 2
  rcases le_total k₁ k₂ with hle | hle
  · exact hrun_le h hfact12 hdiag1 k₁ k₂ hle h1lt h1k h2lt h2k
  · obtain ⟨hRfact, hRdiag⟩ := k2_revPoly_preserves h.multiAffine hfact12 hdiag1
    have h1lt_r : ∀ j < k₂, (evalLinPoly (aLK2 (K := K) true 1) (bLK2 (K := K) true 1) (solveWronskian (revPoly P) (lagW3 1))).coeff j = 0 := fun j hj ↦ by
      rw [evalLinPoly_revPoly_slot1_eq_slot2 true j, h2lt j hj, map_zero]
    have h1k_r : (evalLinPoly (aLK2 (K := K) true 1) (bLK2 (K := K) true 1) (solveWronskian (revPoly P) (lagW3 1))).coeff k₂ ≠ 0 := by
      rw [evalLinPoly_revPoly_slot1_eq_slot2 true k₂]
      exact fun h0 ↦ h2k (MvPolynomial.rename_injective revPerm16.symm revPerm16.symm.injective (by simpa using h0))
    have h2_rev (n : ℕ) : (evalLinPoly (aLK2 (K := K) true 2) (bLK2 (K := K) true 2) (solveWronskian (revPoly P) (lagW3 2))).coeff n =
        rename revPerm16 ((evalLinPoly (aLK2 (K := K) true 1) (bLK2 (K := K) true 1) (solveWronskian P (lagW3 1))).coeff n) := by
      have h1' := evalLinPoly_revPoly_slot1_eq_slot2 (P := revPoly P) (K := K) true n
      rw [revPoly_revPoly] at h1'
      have h2' := congrArg (rename revPerm16) h1'.symm
      rwa [MvPolynomial.rename_rename, Equiv.self_comp_symm, MvPolynomial.rename_id] at h2'
    have h2lt_r : ∀ j < k₁, (evalLinPoly (aLK2 (K := K) true 2) (bLK2 (K := K) true 2) (solveWronskian (revPoly P) (lagW3 2))).coeff j = 0 := fun j hj ↦ by
      rw [h2_rev j, h1lt j hj, map_zero]
    have h2k_r : (evalLinPoly (aLK2 (K := K) true 2) (bLK2 (K := K) true 2) (solveWronskian (revPoly P) (lagW3 2))).coeff k₁ ≠ 0 := by
      rw [h2_rev k₁]; exact fun h0 ↦ h1k (MvPolynomial.rename_injective revPerm16 revPerm16.injective (by simpa using h0))
    exact hrun_le (allDegCandidate_revPoly h) hRfact hRdiag k₂ k₁ hle h1lt_r h1k_r h2lt_r h2k_r

end FourFaceK2Core

end IntegrableSystems.BHCC.GlobalO1LevelProp
